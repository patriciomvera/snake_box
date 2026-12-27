import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24446 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134700240912392) (lf 155653) (lf 155653)) (node (lf 7010591510958326464662) (lf 90163174998024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621479582) (lf 8781650071668893925418) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375445)) (node (node (lf 10134659219) (lf 138001058545686) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 7969660049559096819724) (lf 15235375299) (lf 15235375299)) (lf 2040009) (lf 126454307012636)) (node (node (lf 1302559) (lf 138001058676774) (lf 1302559) (lf 1302559)) (node (lf 7449862223) (lf 891795194289324054) (lf 7449862223) (lf 7449862223)) (lf 8523817079) (lf 139651399532616)) (node (node (lf 368683) (lf 1103496271203270726) (lf 368683) (lf 368683)) (node (lf 8120901705) (lf 8781415881189735350308) (lf 8120901705) (lf 8120901705)) (lf 3178761) (lf 116561655005256))) (node (node (node (lf 4630618117) (lf 138001460477960) (lf 4630618117) (lf 4630618117)) (node (lf 172627486654490) (lf 891806189405683720) (lf 172627486654490) (lf 172627486654490)) (node (lf 123709890961617) (lf 972888576092618800) (lf 123709890961617) (lf 123709890961617)) (lf 3457381)) (node (node (lf 14295474325) (lf 138001058578458) (lf 14295474325) (lf 14295474325)) (node (lf 6912811079) (lf 972854491231813644) (lf 6912811079) (lf 6912811079)) (lf 15906676909) (lf 105564659515436)) (node (node (lf 14966841503) (lf 138000118186026) (lf 14966841503) (lf 14966841503)) (node (lf 12396644407632502259728) (lf 882790193923620890) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2039929) (lf 126458870415456)) (node (node (lf 103915460059277) (lf 1103512765085892696) (lf 103915460059277) (lf 103915460059277)) (node (lf 52233044189259) (lf 7969885242734605287460) (lf 52233044189259) (lf 52233044189259)) (lf 3195157) (lf 9150620998433449492552))) (node (node (node (lf 95118293082253) (lf 137998104789004) (lf 95118293082253) (lf 95118293082253)) (node (lf 140200686117023) (lf 130854232637448) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789637) (lf 1071967774337515594) (lf 15369789637) (lf 15369789637)) (lf 3252619)) (node (node (lf 118759605059732) (lf 16443179040) (lf 118759605059732) (lf 118759605059732)) (node (lf 48933166948361) (lf 6125012668180596998164) (lf 48933166948361) (lf 48933166948361)) (lf 1941713) (lf 9150485875051465343020)) (node (node (lf 12013854883) (lf 138001997414448) (lf 12013854883) (lf 12013854883)) (node (lf 14698569923) (lf 972878684917268506) (lf 14698569923) (lf 14698569923)) (lf 2007261) (lf 139650191573046)) (node (node (lf 4228243495) (lf 882786895388639240) (lf 4228243495) (lf 4228243495)) (node (lf 9224371956933029609626) (lf 891813892429758502) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260711) (lf 139653010145376))) (node (node (node (lf 1140957193) (lf 137998641790996) (lf 1140957193) (lf 1140957193)) (node (lf 106115624304824) (lf 972891874627551240) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 7674737355146901635140) (lf 16040911047) (lf 16040911047)) (lf 3539325)) (node (node (lf 18143888236557) (lf 137999715532836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1486237360290619458) (lf 828753600833699860) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 2023635) (lf 9372062976718496792620)) (node (node (lf 6912532515) (lf 134704134553680) (lf 6912532515) (lf 6912532515)) (node (lf 9003002018649834406084) (lf 936856480001851424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140203773386943) (lf 8265042170506912530496)) (node (node (lf 12282388643) (lf 101165404733448) (lf 12282388643) (lf 12282388643)) (node (lf 1008927827197329564) (lf 7969930279830390702118) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3227973) (lf 9371954915616207143002)))) (node (node (node (node (lf 1597573) (lf 16844587016) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651826838) (lf 891802890870751240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 111063023042608) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 10403111059) (lf 1130512368188047382) (lf 10403111059) (lf 10403111059)) (node (lf 11953868501719538221060) (lf 6125012663782550487052) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7315480619) (lf 9150449837458353291292)) (node (node (lf 6375612447) (lf 1103490771497566246) (lf 6375612447) (lf 6375612447)) (node (lf 16040730831) (lf 828753600967917590) (lf 16040730831) (lf 16040730831)) (lf 8523800679) (lf 1867876)) (node (node (lf 11678351531) (lf 1130525565549002822) (lf 11678351531) (lf 11678351531)) (node (lf 66526963769417) (lf 936838887815643172) (lf 66526963769417) (lf 66526963769417)) (lf 3326217) (lf 136352864600136))) (node (node (node (lf 13221601413) (lf 138001997414408) (lf 13221601413) (lf 13221601413)) (node (lf 12684992669) (lf 107756703318024) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062288) (lf 972881985465417790) (lf 123709958062288) (lf 123709958062288)) (lf 3424615)) (node (node (lf 1237015) (lf 1130512368456482842) (lf 1237015) (lf 1237015)) (node (lf 126457260597442) (lf 828753600296828940) (lf 126457260597442) (lf 126457260597442)) (lf 7449927727) (lf 123156845821996)) (node (node (lf 10625612834976808796176) (lf 1130512369530224682) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15101206729) (lf 738675004505620506) (lf 15101206729) (lf 15101206729)) (lf 206716307144792) (lf 136354743648356)) (node (node (lf 1062952877763674276) (lf 693631310173929480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232909840411) (lf 8191327236412815376420) (lf 52232909840411) (lf 52232909840411)) (lf 3162395) (lf 123159530176596))) (node (node (node (lf 94567664820356) (lf 1130496974353940492) (lf 94567664820356) (lf 94567664820356)) (node (lf 1144019871287656622) (lf 972881979022753800) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676901) (lf 7305793463174249873470) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 6107144219) (lf 134703462531104) (lf 6107144219) (lf 6107144219)) (node (lf 119310502125765) (lf 7674539170375017906196) (lf 119310502125765) (lf 119310502125765)) (lf 974947) (lf 123156845821996)) (node (node (lf 8338730055520019054755) (lf 134704670638128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933972254741) (lf 91262686642208) (lf 48933972254741) (lf 48933972254741)) (lf 1810621) (lf 9371927874227233570870)) (node (node (lf 12819226795) (lf 82465519747080) (lf 12819226795) (lf 12819226795)) (node (lf 6510321755) (lf 999900283486847014) (lf 6510321755) (lf 6510321755)) (lf 3309873) (lf 139654620758136))) (node (node (node (lf 2214731785) (lf 1130514567077117972) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 5682263784414951669772) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 7969930296323065118788) (lf 15503777959) (lf 15503777959)) (lf 3441023)) (node (node (lf 10478164980977407000588) (lf 1103489671851704356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14631395522) (lf 7305793440084505690132) (lf 14631395522) (lf 14631395522)) (lf 2056371) (lf 109964048269376)) (node (node (lf 127005338427555) (lf 138004682702958) (lf 127005338427555) (lf 127005338427555)) (node (lf 9003002018649834291348) (lf 999907975236206624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1148555359906676926) (lf 136352327729216)) (node (node (lf 34638307581975) (lf 90162369658888) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620447) (lf 972870983906361386) (lf 8523620447) (lf 8523620447)) (lf 3342663) (lf 9372063002007264231514)))) (node (node (node (node (lf 106663500726404) (lf 137999849668616) (lf 106663500726404) (lf 106663500726404)) (node (lf 16711622839) (lf 91262686642184) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 891820483057057840) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 14161240211) (lf 1103500666028621846) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 7674539165976971395084) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545496207434) (lf 119857237147676)) (node (node (lf 4228112407) (lf 1130517866820010022) (lf 4228112407) (lf 4228112407)) (node (lf 14966972615) (lf 972878684648833046) (lf 14966972615) (lf 14966972615)) (lf 7986798647) (lf 123159530176596)) (node (node (lf 26941055131685) (lf 1130522267282505802) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762026697) (lf 891813892295540772) (lf 136903762026697) (lf 136903762026697)) (lf 3260685) (lf 9371900862525073948744))) (node (node (node (lf 882795696851353733) (lf 134704670638088) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8523358271) (lf 118753161773064) (lf 8523358271) (lf 8523358271)) (node (lf 827491) (lf 972885284000301124) (lf 827491) (lf 827491)) (lf 3441003)) (node (node (lf 100066162565266) (lf 1130525562596212762) (lf 100066162565266) (lf 100066162565266)) (node (lf 44535120453701) (lf 972854491231944716) (lf 44535120453701) (lf 44535120453701)) (lf 17114718439) (lf 139649520484396)) (node (node (lf 10625756967207516209168) (lf 1103512761998884906) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1008921229322158224) (lf 828753601236353050) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089211) (lf 8043645207327418089526)) (node (node (lf 1433647) (lf 76969035268104) (lf 1433647) (lf 1433647)) (node (lf 122610379350227) (lf 7305676356389798494246) (lf 122610379350227) (lf 122610379350227)) (lf 3391773) (lf 139652204838996))) (node (node (node (lf 1302673) (lf 1103490769752735756) (lf 1302673) (lf 1302673)) (node (lf 1144019320927797406) (lf 999906875724562440) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61029808136231) (lf 7674737351848366751806) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 120407060603027) (lf 134705073340448) (lf 120407060603027) (lf 120407060603027)) (node (lf 14564270279) (lf 101165002129428) (lf 14564270279) (lf 14564270279)) (lf 679987) (lf 9150539918246993887276)) (node (node (lf 125905692565637) (lf 134706147213360) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307530389) (lf 891806189405683744) (lf 119311307530389) (lf 119311307530389)) (lf 69826975096895) (lf 9371954895824997842998)) (node (node (lf 16040583343) (lf 855766396733407240) (lf 16040583343) (lf 16040583343)) (node (lf 6510321693) (lf 7674728331454972461094) (lf 6510321693) (lf 6510321693)) (lf 3244351) (lf 9150593983432754987092))) (node (node (node (lf 5436088337) (lf 137998775877654) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 6272559594774731063308) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 8191264204709729747014) (lf 16711999717) (lf 16711999717)) (lf 8043555121041219354652)) (node (node (lf 103914386186381) (lf 1103500666968145956) (lf 103914386186381) (lf 103914386186381)) (node (lf 5436465223) (lf 8191264177221939052564) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 126456722931776)) (node (node (lf 126456052433063) (lf 1103500668712976446) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375923735) (lf 747687701318516772) (lf 6375923735) (lf 6375923735)) (lf 3195139) (lf 8265123235300205346880)) (node (node (lf 105015777091751) (lf 12348293128) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202833862875) (lf 972878685991010346) (lf 140202833862875) (lf 140202833862875)) (lf 3244363) (lf 9372063008604333998182)))) (node (node (node (node (lf 2483101701) (lf 16844718088) (lf 2483101701) (lf 2483101701)) (node (lf 4228276251) (lf 936839987327189000) (lf 4228276251) (lf 4228276251)) (node (lf 12986944728738600517664) (lf 936857579513495600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3514795)) (node (node (lf 10537312403) (lf 1130493676758532122) (lf 10537312403) (lf 10537312403)) (node (lf 8412670170696942895236) (lf 101164465258508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 892973) (lf 136349911810076)) (node (node (lf 12819095707) (lf 1130525563401519142) (lf 12819095707) (lf 12819095707)) (node (lf 1712209) (lf 738675003700281370) (lf 1712209) (lf 1712209)) (lf 16712130743) (lf 126458467762266)) (node (node (lf 11068532859376786292772) (lf 1103500669920936016) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16711950553) (lf 7969849213937586257956) (lf 16711950553) (lf 16711950553)) (lf 3244303) (lf 9371927884122838220872))) (node (node (node (lf 1206980094371930116) (lf 138004682096648) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 106115691372719) (lf 111063023042568) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 999907981276201030) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309935)) (node (node (lf 14564139157) (lf 137999849668640) (lf 14564139157) (lf 14564139157)) (node (lf 44535120453641) (lf 7969885229540465754124) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452463) (lf 8412580083304722071596)) (node (node (lf 11476967587) (lf 134702925594672) (lf 11476967587) (lf 11476967587)) (node (lf 745555) (lf 891797393312710682) (lf 745555) (lf 745555)) (lf 2056429) (lf 9371810780636921724982)) (node (node (lf 7449485359) (lf 738671705165299720) (lf 7449485359) (lf 7449485359)) (node (lf 122610245001371) (lf 972868784883105830) (lf 122610245001371) (lf 122610245001371)) (lf 3277089) (lf 136354072559706))) (node (node (node (lf 1695903) (lf 137998641659924) (lf 1695903) (lf 1695903)) (node (lf 175926223028256) (lf 972886377069330440) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911075) (lf 7969903271426765963326) (lf 16040911075) (lf 16040911075)) (lf 3416479)) (node (node (lf 119857237680274) (lf 1130494776941264932) (lf 119857237680274) (lf 119857237680274)) (node (lf 14564335817) (lf 972858889278324756) (lf 14564335817) (lf 14564335817)) (lf 2007251) (lf 9150593961442522431532)) (node (node (lf 125355399856260) (lf 134703329247300) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510599237829) (lf 108863999754272) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563509310) (lf 9371981917422762115126)) (node (node (lf 4362477613) (lf 84664543035400) (lf 4362477613) (lf 4362477613)) (node (lf 14832853149) (lf 7969885243834116915238) (lf 14832853149) (lf 14832853149)) (lf 3440961) (lf 9150621005030519259220))) (node (node (node (lf 1204243) (lf 1130494776001740822) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (node (lf 16711999689) (lf 8781623065464292442182) (lf 16711999689) (lf 16711999689)) (lf 116558702215196)) (node (node (lf 990878240020267148) (lf 1130496976098770982) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6375989323) (lf 7305604289999667413014) (lf 6375989323) (lf 6375989323)) (lf 2040053) (lf 119860189937736)) (node (node (lf 3288653833) (lf 1103496271069052996) (lf 3288653833) (lf 3288653833)) (node (lf 5973385289) (lf 8191102056431446442020) (lf 5973385289) (lf 5973385289)) (lf 3318163) (lf 9150593972437638709312)) (node (node (lf 105015642841239) (lf 114354578259976) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612367) (lf 7969876238833885413418) (lf 140202699612367) (lf 140202699612367)) (lf 3211601) (lf 138004682154094))))) (node (node (node (node (node (lf 1161964990027153412) (lf 137998775795720) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 9076653869361651925158) (lf 101166075904008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9371954918371161129118) (lf 104465953177648) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391829)) (node (node (lf 10403094675) (lf 1130507970141470742) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 8191020978444014092300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136354878750920) (lf 136349911810076)) (node (node (lf 2214846491) (lf 1103486373450989606) (lf 2214846491) (lf 2214846491)) (node (lf 14027448523) (lf 6125057705276382412822) (lf 14027448523) (lf 14027448523)) (lf 8121147495) (lf 1736788)) (node (node (lf 96218878664867) (lf 1130517868967493702) (lf 96218878664867) (lf 96218878664867)) (node (lf 53332287332425) (lf 101166076002340) (lf 53332287332425) (lf 53332287332425)) (lf 3211529) (lf 119860189937736))) (node (node (node (lf 4630683653) (lf 134703328296968) (lf 4630683653) (lf 4630683653)) (node (lf 172626681348122) (lf 972870983906312200) (lf 172626681348122) (lf 172626681348122)) (node (lf 1013431976714764496) (lf 999917870841004080) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539301)) (node (node (lf 14295408773) (lf 1103486372645683226) (lf 14295408773) (lf 14295408773)) (node (lf 12027736546106405347394) (lf 6125057699778824273932) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1957999) (lf 1409068)) (node (node (lf 999903581552459926) (lf 138001058709546) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1513262256791027728) (lf 891797393312579610) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1693419988264583256) (lf 136354475212896)) (node (node (lf 103915460010125) (lf 1130534362850115672) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133398278219) (lf 8191246171619522560036) (lf 51133398278219) (lf 51133398278219)) (lf 3227925) (lf 9371981927318366765128))) (node (node (node (lf 95118293049477) (lf 1103472078054785036) (lf 95118293049477) (lf 95118293049477)) (node (lf 140200551833775) (lf 882809985133166600) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789605) (lf 972891881070067792) (lf 15369789605) (lf 15369789605)) (lf 3375481)) (node (node (lf 14497022102) (lf 16845832224) (lf 14497022102) (lf 14497022102)) (node (lf 48933703852041) (lf 828747003763834900) (lf 48933703852041) (lf 48933703852041)) (lf 15973843152) (lf 9371846803936382615596)) (node (node (lf 15235080355) (lf 138002265882672) (lf 15235080355) (lf 15235080355)) (node (lf 14698569875) (lf 8191264180520473935898) (lf 14698569875) (lf 14698569875)) (lf 2007229) (lf 8486457137089800208438)) (node (node (lf 7449468967) (lf 891794094777597960) (lf 7449468967) (lf 7449468967)) (node (lf 9224362949183415074970) (lf 909828290939273254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522857) (lf 136354743648356))) (node (node (node (lf 2214731789) (lf 1103486372243030036) (lf 2214731789) (lf 2214731789)) (node (lf 12953567420) (lf 999913472794427400) (lf 12953567420) (lf 12953567420)) (node (lf 16040911015) (lf 7969885260326791331908) (lf 16040911015) (lf 16040911015)) (lf 3359103)) (node (node (lf 15944730714125) (lf 134702523777060) (lf 15944730714125) (lf 15944730714125)) (node (lf 119860593516738) (lf 8191120062033862934548) (lf 119860593516738) (lf 119860593516738)) (lf 2023603) (lf 1490998)) (node (node (lf 3691372583) (lf 134704671424600) (lf 3691372583) (lf 3691372583)) (node (lf 9003002018649834406036) (lf 909835981346619424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678942) (lf 9150485886046581620800)) (node (node (lf 12282388627) (lf 855768595756695560) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 8781623047872106397734) (lf 1826911) (lf 1826911)) (lf 3342661) (lf 9371972930014716657754)))) (node (node (node (node (lf 1335443) (lf 134701180551176) (lf 1335443) (lf 1335443)) (node (lf 9076653868811560468630) (lf 936838887815544840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690051105) (lf 114361557975088) (lf 53332690051105) (lf 53332690051105)) (lf 3408215)) (node (node (lf 12013723795) (lf 1130514567211335702) (lf 12013723795) (lf 12013723795)) (node (lf 11953940559313576148996) (lf 828747003226963980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449894987) (lf 109961632350236)) (node (node (lf 2080595991) (lf 1130512369261789222) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 891795194289455126) (lf 13893198023) (lf 13893198023)) (lf 1040503) (lf 1884262)) (node (node (lf 11544125602) (lf 1103512763877933126) (lf 11544125602) (lf 11544125602)) (node (lf 123709622493385) (lf 972867685371478052) (lf 123709622493385) (lf 123709622493385)) (lf 3178765) (lf 139651399532616))) (node (node (node (lf 11074183301) (lf 134703730999304) (lf 11074183301) (lf 11074183301)) (node (lf 105565801250972) (lf 108856349163528) (lf 105565801250972) (lf 105565801250972)) (node (lf 123709823844560) (lf 1071961177267748926) (lf 123709823844560) (lf 123709823844560)) (lf 3457383)) (node (node (lf 1252030385236402194) (lf 1130514567479771162) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 126457663258823) (lf 7305658327697637818380) (lf 126457663258823) (lf 126457663258823)) (lf 8523735119) (lf 125355869110316)) (node (node (lf 10625756950164884652048) (lf 1130514568553513002) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 123709085524113) (lf 7305649328194964455450) (lf 123709085524113) (lf 123709085524113)) (lf 16712130745) (lf 139653278580836)) (node (node (lf 1062944631225090188) (lf 76967961526280) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 50033349713947) (lf 8781623046772594769956) (lf 50033349713947) (lf 50033349713947)) (lf 3195163) (lf 125358553464916))) (node (node (node (lf 94568470151309) (lf 134699570036748) (lf 94568470151309) (lf 94568470151309)) (node (lf 1144019871287656606) (lf 891820483057057800) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369543845) (lf 7674728344649111994430) (lf 15369543845) (lf 15369543845)) (lf 3473785)) (node (node (lf 6107127827) (lf 138002265882656) (lf 6107127827) (lf 6107127827)) (node (lf 13490512069) (lf 7969687075554907602964) (lf 13490512069) (lf 13490512069)) (lf 974931) (lf 125355869110316)) (node (node (lf 1351717) (lf 138003205521456) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400632900) (lf 101166210138144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1126034063100707004) (lf 8412724203990356328502)) (node (node (lf 16040452267) (lf 738672804676943880) (lf 16040452267) (lf 16040452267)) (node (lf 6241869909) (lf 1071957877524906022) (lf 6241869909) (lf 6241869909)) (lf 3359031) (lf 9150566961834990714964))) (node (node (node (lf 3288473609) (lf 1103500665894404116) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 666609712812425228) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 8191291225207982391364) (lf 131407143297191) (lf 131407143297191)) (lf 3539327)) (node (node (lf 86322065875085) (lf 1103490771363348516) (lf 86322065875085) (lf 86322065875085)) (node (lf 119860593516738) (lf 7674728321559367811092) (lf 119860593516738) (lf 119860593516738)) (lf 1859795) (lf 1572928)) (node (node (lf 100067236438178) (lf 1130512370872401982) (lf 100067236438178) (lf 100067236438178)) (node (lf 6376071239) (lf 1071965570347876384) (lf 6376071239) (lf 6376071239)) (lf 9408965512754617893054) (lf 8265096213702441074752)) (node (node (lf 11437512784544503578662) (lf 91262015504392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338079) (lf 855785095679164458) (lf 6510338079) (lf 6510338079)) (lf 3490121) (lf 8486529217773582450784)))) (node (node (node (node (lf 1089541) (lf 134701583253512) (lf 1089541) (lf 1089541)) (node (lf 16711688377) (lf 101166210138120) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800609) (lf 936856480001851440) (lf 53332555800609) (lf 53332555800609)) (lf 3408225)) (node (node (lf 1220629) (lf 1130525562327777302) (lf 1220629) (lf 1220629)) (node (lf 1026937276696404162) (lf 7969687071156861091852) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1630363545496207402) (lf 123155772080156)) (node (node (lf 6375596055) (lf 1103500667102363686) (lf 6375596055) (lf 6375596055)) (node (lf 16040714439) (lf 7305793441184017317910) (lf 16040714439) (lf 16040714439)) (lf 974903) (lf 136353669906516)) (node (node (lf 26941055131661) (lf 1130525565817438282) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564368585) (lf 936849888569327652) (lf 14564368585) (lf 14564368585)) (lf 3326221) (lf 8265123239698251857992))) (node (node (node (lf 1188989885118226436) (lf 138003205521416) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 69823350956087) (lf 104465953177608) (lf 69823350956087) (lf 69823350956087)) (node (lf 843875) (lf 909835988728627270) (lf 843875) (lf 843875)) (lf 3162479)) (node (node (lf 12416376981) (lf 1130534358689366042) (lf 12416376981) (lf 12416376981)) (node (lf 48933166964805) (lf 891813890684928012) (lf 48933166964805) (lf 48933166964805)) (lf 17114718415) (lf 100067101294636)) (node (node (lf 2617548835) (lf 1130534359763107882) (lf 2617548835) (lf 2617548835)) (node (lf 1728595) (lf 7969741122048971030554) (lf 1728595) (lf 1728595)) (lf 2056411) (lf 8412580088802280210486)) (node (node (lf 3288719403) (lf 891789696731021320) (lf 3288719403) (lf 3288719403)) (node (lf 122610379350171) (lf 101166210220070) (lf 122610379350171) (lf 122610379350171)) (lf 3178785) (lf 123159932829786))) (node (node (node (lf 1433745) (lf 1130514566540247052) (lf 1433745) (lf 1433745)) (node (lf 1581121) (lf 1071964470836232200) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 7969885257028256448574) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847)) (node (node (lf 86871888846994) (lf 138003608223776) (lf 86871888846994) (lf 86871888846994)) (node (lf 119311039013061) (lf 882786895388737556) (lf 119311039013061) (lf 119311039013061)) (lf 13651122103079349665842) (lf 9371900847131911159852)) (node (node (lf 94569074278532) (lf 138004682096688) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510330785989) (lf 108856349163552) (lf 121510330785989) (lf 121510330785989)) (lf 69826438225983) (lf 8486529194683838267446)) (node (node (lf 1071961176664260774) (lf 882787994900283400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820701) (lf 7969876236634862157862) (lf 6241820701) (lf 6241820701)) (lf 3350935) (lf 9371954912317672259668))) (node (node (node (lf 5436219409) (lf 1103472078725873686) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 666609713886167052) (lf 13624713411) (lf 13624713411)) (node (lf 15504023753) (lf 8781560015069509140550) (lf 15504023753) (lf 15504023753)) (lf 9150359765465805717532)) (node (node (lf 103914386137229) (lf 1103503965503078436) (lf 103914386137229) (lf 103914386137229)) (node (lf 6376005711) (lf 693636808134836246) (lf 6376005711) (lf 6376005711)) (lf 991349) (lf 136352327729216)) (node (node (lf 1035927981531652258) (lf 1130525565012131902) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104422856315781190) (lf 828753601907441700) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3219847) (lf 9150566950839874437184)) (node (node (lf 105015777091735) (lf 107756703186952) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195679) (lf 999900283755282474) (lf 123710025195679) (lf 123710025195679)) (lf 3293515) (lf 16845283336)))) (node (node (node (node (lf 4630585349) (lf 16443179016) (lf 4630585349) (lf 4630585349)) (node (lf 4228210715) (lf 972868784883023880) (lf 4228210715) (lf 4228210715)) (node (lf 123710025212121) (lf 972886377069330480) (lf 123710025212121) (lf 123710025212121)) (lf 3375461)) (node (node (lf 14295408787) (lf 1130494776270176282) (lf 14295408787) (lf 14295408787)) (node (lf 1026937276495052932) (lf 882782497342226444) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315693613) (lf 139648446742556)) (node (node (lf 14966579355) (lf 1103512761730449446) (lf 14966579355) (lf 14966579355)) (node (lf 12396644407632502259728) (lf 747682203089240090) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114783975) (lf 136354072559706)) (node (node (lf 11068532857727317475340) (lf 1130525566220091472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711885001) (lf 7305793448880598712356) (lf 16711885001) (lf 16711885001)) (lf 3260687) (lf 9150593976835685220424))) (node (node (node (lf 1206988890464952324) (lf 1103463281961631756) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 106115691372703) (lf 114361557975048) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 1071965575314260038) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 12349259924) (lf 138000118136864) (lf 12349259924) (lf 12349259924)) (node (lf 48933166964745) (lf 8191264172823892541452) (lf 48933166964745) (lf 48933166964745)) (lf 1144045712428351662) (lf 8486367059599694495788)) (node (node (lf 12013838499) (lf 138001460478000) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 972862187813339162) (lf 14698586323) (lf 14698586323)) (lf 2056413) (lf 116560447045686)) (node (node (lf 3154468903) (lf 747678904554258440) (lf 3154468903) (lf 3154468903)) (node (lf 120410684874907) (lf 1071947978161651750) (lf 120410684874907) (lf 120410684874907)) (lf 3293473) (lf 139652607492186))) (node (node (node (lf 1695919) (lf 1130493676355878932) (lf 1695919) (lf 1695919)) (node (lf 175926222913568) (lf 999907975236206600) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 8191327250706466537534) (lf 15504007367) (lf 15504007367)) (lf 3441021)) (node (node (lf 119857371898002) (lf 1103475378200330276) (lf 119857371898002) (lf 119857371898002)) (node (lf 972891882211819716) (lf 6125057704176870785044) (lf 972891882211819716) (lf 972891882211819716)) (lf 2007219) (lf 9371954890327439704108)) (node (node (lf 1026915284114751620) (lf 134703463465030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237781) (lf 891817184522125344) (lf 121510599237781) (lf 121510599237781)) (lf 140204310388959) (lf 9372062982216054931510)) (node (node (lf 11215908654132681342992) (lf 738675003700232200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305045) (lf 8191246172719034187814) (lf 15101305045) (lf 15101305045)) (lf 3522881) (lf 9372062998708729348180))) (node (node (node (lf 1543675923) (lf 1130496975025029142) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 7305577262904345001996) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 8781650087062056714310) (lf 2040037) (lf 2040037)) (lf 119857237147676)) (node (node (lf 990895282651873428) (lf 134701314867238) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7449731147) (lf 7969687076654419230742) (lf 7449731147) (lf 7449731147)) (lf 2007269) (lf 123158724870216)) (node (node (lf 3288637449) (lf 1103500669115629636) (lf 3288637449) (lf 3288637449)) (node (lf 8120901717) (lf 828755800930730020) (lf 8120901717) (lf 8120901717)) (lf 3350935) (lf 9371972915721065496640)) (node (node (lf 100617327796375) (lf 118753161641992) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612319) (lf 7453376411968333201450) (lf 140202699612319) (lf 140202699612319)) (lf 3244369) (lf 137998104625160))))) (node (node (node (node (node (lf 1204357) (lf 137999044263944) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 855774093314916360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621381278) (lf 107764488110128) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424597)) (node (node (lf 12013707411) (lf 1103489670912180246) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 8781316788803793485836) (lf 1613893) (lf 1613893)) (lf 7449976907) (lf 100066027552796)) (node (node (lf 2214846487) (lf 1130507971215212582) (lf 2214846487) (lf 2214846487)) (node (lf 14027448519) (lf 738672805482364950) (lf 14027448519) (lf 14027448519)) (lf 991351) (lf 1785946)) (node (node (lf 95669055742114) (lf 1103500669249847366) (lf 95669055742114) (lf 95669055742114)) (node (lf 66526963769429) (lf 855774093315014692) (lf 66526963769429) (lf 66526963769429)) (lf 3227913) (lf 123158724870216))) (node (node (node (lf 10000375941) (lf 138001863180296) (lf 10000375941) (lf 10000375941)) (node (lf 12953559213) (lf 12348424200) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1071975465952673840) (lf 123709958095064) (lf 123709958095064)) (lf 3359079)) (node (node (lf 117108525670533) (lf 1130507970409906202) (lf 117108525670533) (lf 117108525670533)) (node (lf 113263121064130) (lf 7305649320498383061004) (lf 113263121064130) (lf 113263121064130)) (lf 8523735143) (lf 116559775957036)) (node (node (lf 53328528793629) (lf 1130507971483648042) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027448521) (lf 936833390257373210) (lf 14027448521) (lf 14027448521)) (lf 206716307161204) (lf 139653010145376)) (node (node (lf 130303739076749) (lf 1130534363252768862) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398212635) (lf 8781541981979301953572) (lf 51133398212635) (lf 51133398212635)) (lf 3227927) (lf 9372062992111659581512))) (node (node (node (lf 774704907479523460) (lf 1130494775330652172) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 140200551833759) (lf 891817184522125320) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 999917876880851032) (lf 125909316706469) (lf 125909316706469)) (lf 3408249)) (node (node (lf 14497022100) (lf 134702925594656) (lf 14497022100) (lf 14497022100)) (node (lf 12101460473106039095304) (lf 7231817312605183361044) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 974965) (lf 116559775957036)) (node (node (lf 12013887651) (lf 134704133701680) (lf 12013887651) (lf 12013887651)) (node (lf 981901281160872082) (lf 747687700647411744) (lf 981901281160872082) (lf 981901281160872082)) (lf 1941725) (lf 8265123229802647207990)) (node (node (lf 7449600047) (lf 936830091722391560) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956382669815962) (lf 936849888703545382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522861) (lf 136354877866086))) (node (node (node (lf 3288473613) (lf 1130507970007253012) (lf 3288473613) (lf 3288473613)) (node (lf 12953567416) (lf 1071975465952673800) (lf 12953567416) (lf 12953567416)) (node (lf 16577781959) (lf 8191246189211708604484) (lf 16577781959) (lf 16577781959)) (lf 3383707)) (node (node (lf 18143888187405) (lf 1103486373316771876) (lf 18143888187405) (lf 18143888187405)) (node (lf 13826089154) (lf 891794094777827348) (lf 13826089154) (lf 13826089154)) (lf 2056419) (lf 119858981978166)) (node (node (lf 6912663591) (lf 134705074077790) (lf 6912663591) (lf 6912663591)) (node (lf 9002984002601856041108) (lf 936857579513495584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443678910) (lf 116561118134336)) (node (node (lf 100067571941522) (lf 891797393312530440) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510338139) (lf 101166478655530) (lf 6510338139) (lf 6510338139)) (lf 3162439) (lf 9150621008329054142554)))) (node (node (node (node (lf 1597587) (lf 137999715434504) (lf 1597587) (lf 1597587)) (node (lf 12953526455) (lf 972867685371379720) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 118759604551728) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 14161207443) (lf 1103496267982045206) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 7231817308207136849932) (lf 125908377182403) (lf 125908377182403)) (lf 7449698347) (lf 9150485866255372320796)) (node (node (lf 4228112411) (lf 1130514568285077542) (lf 4228112411) (lf 4228112411)) (node (lf 14966972619) (lf 972859988790083606) (lf 14966972619) (lf 14966972619)) (lf 8523800631) (lf 2031736)) (node (node (lf 11678343330) (lf 1130534361642156102) (lf 11678343330) (lf 11678343330)) (node (lf 136904298930389) (lf 855785095276511268) (lf 136904298930389) (lf 136904298930389)) (lf 3195149) (lf 8265096218100487585864))) (node (node (node (lf 13221666949) (lf 138002265882632) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 111055640854536) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 891820490707484740) (lf 1859683) (lf 1859683)) (lf 3359083)) (node (node (lf 12282159251) (lf 1130517866014703642) (lf 12282159251) (lf 12282159251)) (node (lf 126457663250626) (lf 7969759128750899150860) (lf 126457663250626) (lf 126457663250626)) (lf 69826438291535) (lf 126455380754476)) (node (node (lf 87046201075363972919820304) (lf 1130517867088445482) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027399313) (lf 7969732114849716273178) (lf 14027399313) (lf 14027399313)) (lf 16711884985) (lf 139653412798566)) (node (node (lf 1062952877763674252) (lf 738667307118723080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12765570287955625001034) (lf 765703199339659302) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244315) (lf 126458065109076))) (node (node (node (lf 94568470126724) (lf 137998104920076) (lf 94568470126724) (lf 94568470126724)) (node (lf 1144019871287591070) (lf 936856480001851400) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9003074083391570215076) (lf 7969876249829001691198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506553)) (node (node (lf 10404368998033204142098) (lf 138002668584992) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 119311039013063) (lf 738671705165398036) (lf 119311039013063) (lf 119311039013063)) (lf 974899) (lf 136350985551916)) (node (node (lf 6778363941) (lf 134705073340464) (lf 6778363941) (lf 6778363941)) (node (lf 102762974726248130400632852) (lf 891803990382395424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089087) (lf 8486511180285328752694)) (node (node (lf 12819226791) (lf 747680004065902600) (lf 12819226791) (lf 12819226791)) (node (lf 6241869853) (lf 7969849215037097885734) (lf 6241869853) (lf 6241869853)) (lf 3359035) (lf 9371927890719907987540))) (node (node (node (lf 5435957257) (lf 1130534358286712852) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 6051198665889813790732) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 8781623064364780814404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94568469331996)) (node (node (lf 103914386186389) (lf 1130514568150859812) (lf 103914386186389) (lf 103914386186389)) (node (lf 1695823) (lf 8191237155624174780436) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 119859653066816)) (node (node (lf 126455515504802) (lf 1130514569895690302) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376071191) (lf 999917870841004064) (lf 6376071191) (lf 6376071191)) (lf 3162371) (lf 9150539929242110165056)) (node (node (lf 105015777091763) (lf 93461307195400) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523604059) (lf 882806693443436586) (lf 8523604059) (lf 8523604059)) (lf 3162443) (lf 9371972933313251541088)))) (node (node (node (node (lf 872488965) (lf 138000118136840) (lf 872488965) (lf 872488965)) (node (lf 136352328261814) (lf 882796790993436680) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 972885277557686320) (lf 53332287299617) (lf 53332287299617)) (lf 3440993)) (node (node (lf 1243008891726479364) (lf 1130534358420930582) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 954873085387358340) (lf 738667307118886924) (lf 954873085387358340) (lf 954873085387358340)) (lf 1941613) (lf 125354795368476)) (node (node (lf 6375858207) (lf 1130522264866586662) (lf 6375858207) (lf 6375858207)) (node (lf 16040845519) (lf 7674728322658879438870) (lf 16040845519) (lf 16040845519)) (lf 17114800375) (lf 139652204838996)) (node (node (lf 24741897609229) (lf 1103512764146368586) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885013) (lf 972878685588357156) (lf 16711885013) (lf 16711885013)) (lf 3162383) (lf 8412697192288196706376))) (node (node (node (lf 1155085) (lf 134705073340424) (lf 1155085) (lf 1155085)) (node (lf 8523341879) (lf 107764488110088) (lf 8523341879) (lf 8523341879)) (node (lf 15369789635) (lf 936857586492899398) (lf 15369789635) (lf 15369789635)) (lf 3244399)) (node (node (lf 14563860629) (lf 137999715434528) (lf 14563860629) (lf 14563860629)) (node (lf 40136939708425) (lf 972878683977744396) (lf 40136939708425) (lf 40136939708425)) (lf 17114718383) (lf 105564659515436)) (node (node (lf 2886000675) (lf 16443179056) (lf 2886000675) (lf 2886000675)) (node (lf 696403) (lf 8191120065332397817882) (lf 696403) (lf 696403)) (lf 893021) (lf 8486367065097252634678)) (node (node (lf 3288719399) (lf 693635708220506120) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 891803990382477350) (lf 122610245066955) (lf 122610245066955)) (lf 3211553) (lf 125358956118106))) (node (node (node (lf 1695889) (lf 1130534357749841932) (lf 1695889) (lf 1695889)) (node (lf 35738356162593) (lf 909835981346619400) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 8191246185913173721150) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375485)) (node (node (lf 981871590655615122) (lf 138004682096672) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14027399365) (lf 891794094777696276) (lf 14027399365) (lf 14027399365)) (lf 2023669) (lf 9150566939844758159404)) (node (node (lf 125355869642914) (lf 134702926594110) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510330785941) (lf 114354578391072) (lf 121510330785941) (lf 121510330785941)) (lf 1720444884563640414) (lf 9371972910223507357750)) (node (node (lf 3288719405) (lf 891795194289242120) (lf 3288719405) (lf 3288719405)) (node (lf 15101305051) (lf 7453376409769309945894) (lf 15101305051) (lf 15101305051)) (lf 3375425) (lf 9150611997831264501844))) (node (node (node (lf 14026940557) (lf 1130493676490096662) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 828743704692031500) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 7969930297422576746566) (lf 2040039) (lf 2040039)) (lf 109961632350236)) (node (node (lf 121506572181645) (lf 1130525563267301412) (lf 121506572181645) (lf 121506572181645)) (node (lf 7449747535) (lf 6125012669280108625942) (lf 7449747535) (lf 7449747535)) (lf 958565) (lf 139650862661696)) (node (node (lf 3288653861) (lf 1130534361105285182) (lf 3288653861) (lf 3288653861)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 3252619) (lf 9371927879724791709760)) (node (node (lf 101717107859607) (lf 108856349032456) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862863) (lf 7969849217236121141290) (lf 140202833862863) (lf 140202833862863)) (lf 3342667) (lf 138000118751274)))) (node (node (node (node (lf 1409392645) (lf 16845832200) (lf 1409392645) (lf 1409392645)) (node (lf 172627486720042) (lf 93461709930504) (lf 172627486720042) (lf 172627486720042)) (node (lf 123710025212113) (lf 999907975236206640) (lf 123710025212113) (lf 123710025212113)) (lf 3391845)) (node (node (lf 117108525670547) (lf 1130496975293464602) (lf 117108525670547) (lf 117108525670547)) (node (lf 1026937276696404100) (lf 891789696731185164) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1941733) (lf 9371900838335818137628)) (node (node (lf 12819095703) (lf 1130534359494672422) (lf 12819095703) (lf 12819095703)) (node (lf 1513254010252492816) (lf 101165404782618) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 17114783927) (lf 139652607492186)) (node (node (lf 103915460059301) (lf 1130534362313244752) (lf 103915460059301) (lf 103915460059301)) (node (lf 1117015867454554312) (lf 7453376408669798318116) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293455) (lf 9371954905720602493000))) (node (node (node (lf 1206988891270283277) (lf 1130484879725854732) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 140200686117047) (lf 118759604551688) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604257418382426180) (lf 972888582535184458) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359091)) (node (node (lf 14496743572) (lf 16442064928) (lf 14496743572) (lf 14496743572)) (node (lf 48933703852101) (lf 8781559983183671934988) (lf 48933703852101) (lf 48933703852101)) (lf 1958125) (lf 9371810775139363586092)) (node (node (lf 15235063971) (lf 134703328297008) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 855785094605422618) (lf 14295916739) (lf 14295916739)) (lf 2056381) (lf 123157516910646)) (node (node (lf 4228243499) (lf 81367081844744) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956933029675210) (lf 855785095410728998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326241) (lf 125359358771296))) (node (node (node (lf 113261375897744) (lf 1130494775867523092) (lf 113261375897744) (lf 113261375897744)) (node (lf 106115691421881) (lf 1071965570347876360) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 8781623061066245931070) (lf 15504007335) (lf 15504007335)) (lf 3473789)) (node (node (lf 1286173) (lf 1130496975964553252) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 738671705970737172) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 9150620983040286703660)) (node (node (lf 125355869642884) (lf 138001998348358) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307415701) (lf 999903577189629984) (lf 119311307415701) (lf 119311307415701)) (lf 140204310388927) (lf 109964048269376)) (node (node (lf 1466419) (lf 765696601867108360) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 8781541983078813581350) (lf 15101304989) (lf 15101304989)) (lf 3547567) (lf 8412724223781565628506))) (node (node (node (lf 1812111379) (lf 134700241125398) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 7453151215494289850380) (lf 15235342531) (lf 15235342531)) (node (lf 1876169) (lf 8191291228506517274698) (lf 1876169) (lf 1876169)) (lf 123155772080156)) (node (node (lf 990895282651873420) (lf 137999849750566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6375989319) (lf 747680004065984534) (lf 6375989319) (lf 6375989319)) (lf 2007253) (lf 126457259802696)) (node (node (lf 162730942447652) (lf 1103503967650562116) (lf 162730942447652) (lf 162730942447652)) (node (lf 6510288969) (lf 7305676355290286866468) (lf 6510288969) (lf 6510288969)) (lf 3449251) (lf 9371981922920320254016)) (node (node (lf 105015642742935) (lf 747687700647411720) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621479630) (lf 7969885246033140170794) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260753) (lf 134700106678280))))) (node (node (node (node (node (lf 1335429) (lf 16441933832) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 882795691481792520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144036915530023070) (lf 108863999754288) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490133)) (node (node (lf 14161191059) (lf 1103490770423824406) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 6051225687487578062860) (lf 55531042054213) (lf 55531042054213)) (lf 7449976875) (lf 105563585773596)) (node (node (lf 4228128799) (lf 1103489671985922086) (lf 4228128799) (lf 4228128799)) (node (lf 14966989007) (lf 747680004737122326) (lf 14966989007) (lf 14966989007)) (lf 8121147447) (lf 1835104)) (node (node (lf 95669055742114) (lf 1103503967784779846) (lf 95669055742114) (lf 95669055742114)) (node (lf 66526426865737) (lf 891802890870849572) (lf 66526426865737) (lf 66526426865737)) (lf 3260681) (lf 125357748158536))) (node (node (node (lf 11074117765) (lf 134703462531080) (lf 11074117765) (lf 11074117765)) (node (lf 12953559197) (lf 104457765781512) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 909831590682116158) (lf 123709958095056) (lf 123709958095056)) (lf 3408231)) (node (node (lf 954848892909928580) (lf 1130511268944838682) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1035941177416278210) (lf 7969732107153134878732) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7449927759) (lf 119858310889516)) (node (node (lf 53330676293661) (lf 1130511270018580522) (lf 53330676293661) (lf 53330676293661)) (node (lf 15101206735) (lf 972862187813208090) (lf 15101206735) (lf 15101206735)) (lf 1693419988264583256) (lf 126459138850916)) (node (node (lf 846771849111306380) (lf 666609712007053320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909905995) (lf 7969930278730879074340) (lf 52232909905995) (lf 52232909905995)) (lf 3277079) (lf 119860995244116))) (node (node (node (lf 85771571798148) (lf 1103475376589717516) (lf 85771571798148) (lf 85771571798148)) (node (lf 864796144030826654) (lf 936853181466918920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676933) (lf 1071978769453793374) (lf 15906676933) (lf 15906676933)) (lf 3424633)) (node (node (lf 1269787) (lf 138001460477984) (lf 1269787) (lf 1269787)) (node (lf 114912455614661) (lf 7305604288900155785236) (lf 114912455614661) (lf 114912455614661)) (lf 958515) (lf 119858310889516)) (node (node (lf 15235113123) (lf 138002668585008) (lf 15235113123) (lf 15235113123)) (node (lf 1744981) (lf 90163174998048) (lf 1744981) (lf 1744981)) (lf 1941693) (lf 9150566945342316298294)) (node (node (lf 11745452199) (lf 693636807732150280) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 972878685722574886) (lf 1810525) (lf 1810525)) (lf 3211569) (lf 139653412798566))) (node (node (node (lf 5435957261) (lf 1103490770289606676) (lf 5435957261) (lf 5435957261)) (node (lf 12953551032) (lf 5534689831825006821388) (lf 12953551032) (lf 12953551032)) (node (lf 16577781927) (lf 8781541999571487998020) (lf 16577781927) (lf 16577781927)) (lf 3408255)) (node (node (lf 10478164982626875818004) (lf 1130507971080994852) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14631420107) (lf 972878684514615316) (lf 14631420107) (lf 14631420107)) (lf 2056403) (lf 125356540198966)) (node (node (lf 10847144912193109418018) (lf 138003608961118) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9003002017000365523092) (lf 972886377069330464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443547838) (lf 126456722931776)) (node (node (lf 1499191) (lf 972862187813158920) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 891806189405732906) (lf 69825498701915) (lf 69825498701915)) (lf 3227975) (lf 9371981937213971415130)))) (node (node (node (node (lf 1597603) (lf 134701314785288) (lf 1597603) (lf 1597603)) (node (lf 136902151184567) (lf 999889283538255880) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 130854232637488) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 12013756563) (lf 1130517865746268182) (lf 12013756563) (lf 12013756563)) (node (lf 125908377215173) (lf 7305604284502109274124) (lf 125908377215173) (lf 125908377215173)) (lf 6644391979) (lf 116558702215196)) (node (node (lf 6375596059) (lf 1103496269055787046) (lf 6375596059) (lf 6375596059)) (node (lf 16040714443) (lf 1071939182068629526) (lf 16040714443) (lf 16040714443)) (lf 974951) (lf 2080894)) (node (node (lf 1417261) (lf 1130517869235929162) (lf 1417261) (lf 1417261)) (node (lf 15101272277) (lf 882806693040783396) (lf 15101272277) (lf 15101272277)) (lf 3244301) (lf 9150539933640156676168))) (node (node (node (lf 13221798021) (lf 134704133701640) (lf 13221798021) (lf 13221798021)) (node (lf 4362592311) (lf 114354578391048) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 936856486981271620) (lf 6913040483) (lf 6913040483)) (lf 3391851)) (node (node (lf 12282224791) (lf 1130522264061280282) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 8191120057635816423436) (lf 1646665) (lf 1646665)) (lf 13503584176538181550126) (lf 136350985551916)) (node (node (lf 10625756967207516225552) (lf 1130525563669954602) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15101206673) (lf 8781388854094412939290) (lf 15101206673) (lf 15101206673)) (lf 1121531563521802424) (lf 139654620758136)) (node (node (lf 1062952877763625100) (lf 747674506507681800) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12765570287955625000986) (lf 828755801064947750) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277083) (lf 136353669906516))) (node (node (node (lf 1216014783430770704) (lf 1130507969470382092) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9371810785588483047582) (lf 972885277557686280) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 7453376422963449479230) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 120407194837147) (lf 134704670638112) (lf 120407194837147) (lf 120407194837147)) (node (lf 14027399367) (lf 747678904554356756) (lf 14027399367) (lf 14027399367)) (lf 811091) (lf 139649520484396)) (node (node (lf 125905692565667) (lf 138003608223792) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311307530437) (lf 936839987327189024) (lf 119311307530437) (lf 119311307530437)) (lf 69826975227967) (lf 9150593966940080570422)) (node (node (lf 16040452263) (lf 82466593488904) (lf 16040452263) (lf 16040452263)) (node (lf 6510321749) (lf 7305793449980110340134) (lf 6510321749) (lf 6510321749)) (lf 3391803) (lf 8412724220483030745172))) (node (node (node (lf 3288604689) (lf 1130488178931875862) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 6124985642184786214924) (lf 5033746499) (lf 5033746499)) (node (lf 1892581) (lf 7674755370644922777670) (lf 1892581) (lf 1892581)) (lf 94568469331996)) (node (node (lf 121506572230805) (lf 1103496268921569316) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436465227) (lf 7674737328758622568468) (lf 5436465227) (lf 5436465227)) (lf 1728691) (lf 125357211287616)) (node (node (lf 126456052375714) (lf 1130517868430622782) (lf 126456052375714) (lf 126456052375714)) (node (lf 5973270551) (lf 6272640672762163413028) (lf 5973270551) (lf 5973270551)) (lf 3187075) (lf 9371900858127027437632)) (node (node (lf 101717107957927) (lf 3221487624) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195727) (lf 891813892698193962) (lf 123710025195727) (lf 123710025195727)) (lf 3195211) (lf 9372063005305799114848)))) (node (node (node (node (lf 1409359877) (lf 16442064904) (lf 1409359877) (lf 1409359877)) (node (lf 4228276267) (lf 891803990382395400) (lf 4228276267) (lf 4228276267)) (node (lf 12986944728738600517712) (lf 909835981346619440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490145)) (node (node (lf 10182981046450943836164) (lf 137999044313114) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026930679425286276) (lf 747674506507845644) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 893029) (lf 126454307012636)) (node (node (lf 10671579287) (lf 1103503965637296166) (lf 10671579287) (lf 10671579287)) (node (lf 8781650092566125297862) (lf 7674737329858134196246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130791) (lf 123159932829786)) (node (node (lf 26941055082509) (lf 1130534361910591562) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272265) (lf 1071957877390688292) (lf 15101272265) (lf 15101272265)) (lf 3211535) (lf 9150566955237920948296))) (node (node (node (lf 9887652997286160605188) (lf 138003608223752) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 96114251527134608588390430) (lf 108863999754248) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 972886383511928902) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 14564139159) (lf 134701314785312) (lf 14564139159) (lf 14564139159)) (node (lf 48933703852103) (lf 7453376395475658784780) (lf 48933703852103) (lf 48933703852103)) (lf 140203773452495) (lf 8043645201829859950636)) (node (node (lf 11208532131) (lf 16845832240) (lf 11208532131) (lf 11208532131)) (node (lf 6107603027) (lf 101165404913690) (lf 6107603027) (lf 6107603027)) (lf 208914994790492) (lf 9150449851752004452406)) (node (node (lf 4228259887) (lf 81366008102920) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066907) (lf 909818389160394790) (lf 122610245066907) (lf 122610245066907)) (lf 3244321) (lf 126458467762266))) (node (node (node (lf 1433759) (lf 1130488178797658132) (lf 1433759) (lf 1433759)) (node (lf 175926223028272) (lf 936857579513495560) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 8781541996272953114686) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391869)) (node (node (lf 119857371906203) (lf 1103473179177041956) (lf 119857371906203) (lf 119857371906203)) (node (lf 14564270277) (lf 936830091722489876) (lf 14564270277) (lf 14564270277)) (lf 2007267) (lf 8412724198492798189612)) (node (node (lf 1026915284114751620) (lf 138001461477438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117112149942421) (lf 107764488110112) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640382) (lf 9150620988537844842550)) (node (node (lf 4362477615) (lf 936831191234035720) (lf 4362477615) (lf 4362477615)) (node (lf 14832853205) (lf 7674737338654227218470) (lf 14832853205) (lf 14832853205)) (lf 3408193) (lf 9371972926716181774420))) (node (node (node (lf 13959831692) (lf 1103473178237517846) (lf 13959831692) (lf 13959831692)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (node (lf 1892553) (lf 8191291226307494019142) (lf 1892553) (lf 1892553)) (lf 1277980)) (node (node (lf 846763051944411276) (lf 1130534359360454692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5302214727) (lf 7010456384819777716246) (lf 5302214727) (lf 5302214727)) (lf 958549) (lf 1638472)) (node (node (lf 2617548809) (lf 1103490773510832196) (lf 2617548809) (lf 2617548809)) (node (lf 6510288981) (lf 7969741127546529169444) (lf 6510288981) (lf 6510288981)) (lf 3285391) (lf 8486511185782886891584)) (node (node (lf 135802102669479) (lf 111055640723464) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862815) (lf 8781505956480817807402) (lf 140202833862815) (lf 140202833862815)) (lf 3178833) (lf 16845283376)))) (node (node (node (node (lf 2483134469) (lf 134702925594632) (lf 2483134469) (lf 2483134469)) (node (lf 172627486720026) (lf 101166478606344) (lf 172627486720026) (lf 172627486720026)) (node (lf 123710025179345) (lf 1071965570347876400) (lf 123710025179345) (lf 123710025179345)) (lf 3424613)) (node (node (lf 10537312389) (lf 137999044444186) (lf 10537312389) (lf 10537312389)) (node (lf 1630279) (lf 936825693675978764) (lf 1630279) (lf 1630279)) (lf 1941677) (lf 100067101294636)) (node (node (lf 14966579351) (lf 134701583302698) (lf 14966579351) (lf 14966579351)) (node (lf 1513262256791076880) (lf 855768595756744730) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577781943) (lf 125359358771296)) (node (node (lf 95119232770189) (lf 1103503968992739416) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794139) (lf 7674737337554715590692) (lf 1794139) (lf 1794139)) (lf 3326223) (lf 9150611991234194735176))) (node (node (node (lf 95117487743109) (lf 1130488178260787212) (lf 95117487743109) (lf 95117487743109)) (node (lf 140200686117039) (lf 122058139484168) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418382426148) (lf 999910180299456586) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391859)) (node (node (lf 118759605059732) (lf 16844718112) (lf 118759605059732) (lf 118759605059732)) (node (lf 44535120437257) (lf 6051225691885624573972) (lf 44535120437257) (lf 44535120437257)) (lf 1958097) (lf 109962706092076)) (node (node (lf 11476983971) (lf 134703462531120) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 891813891624452122) (lf 14295916691) (lf 14295916691)) (lf 2007277) (lf 136351656640566)) (node (node (lf 7449468971) (lf 855765297221763080) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675162) (lf 882806693175001126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227943) (lf 136354475212896))) (node (node (node (lf 1187857) (lf 1130496974890811412) (lf 1187857) (lf 1187857)) (node (lf 106115624304824) (lf 972888576092618760) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 7453376426261984362564) (lf 16577847527) (lf 16577847527)) (lf 3506557)) (node (node (lf 18143888236565) (lf 134701180649508) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107553867) (lf 747678905225494548) (lf 6107553867) (lf 6107553867)) (lf 2023651) (lf 9371981911925203976236)) (node (node (lf 1368103) (lf 138002266783818) (lf 1368103) (lf 1368103)) (node (lf 121510330671253) (lf 891820483057057824) (lf 121510330671253) (lf 121510330671253)) (lf 140204310257855) (lf 7822320312737077985344)) (node (node (lf 450611) (lf 84665616777224) (lf 450611) (lf 450611)) (node (lf 14832803997) (lf 7969903258232626429990) (lf 14832803997) (lf 14832803997)) (lf 3195205) (lf 9150593986731289870426))) (node (node (node (lf 1812127763) (lf 137998776008726) (lf 1812127763) (lf 1812127763)) (node (lf 14161633475) (lf 7674512144379207122956) (lf 14161633475) (lf 14161633475)) (lf 16711983305) (lf 125354795368476)) (node (node (lf 990895282651824268) (lf 134702523793446) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7449731143) (lf 855766396733489174) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 136352864600136)) (node (node (lf 1400875) (lf 1130514570432561222) (lf 1400875) (lf 1400875)) (node (lf 8120967257) (lf 7969759141945038684196) (lf 8120967257) (lf 8120967257)) (lf 3383707) (lf 9372062987713613070400)) (node (node (lf 135802505322647) (lf 765702099425329160) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926708908190) (lf 8781541985277836836906) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673) (lf 137998641561608))))))
set_option maxRecDepth 524288 in
private def p24446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35860e4818d027223640bd88109abf14cc17d82ff1abb243465c890a9aaf01e403f8d569ab714cc2988371080e24626acc6650b99355e683889a9aab01641284d5380de01ac4044d51820a042c44b4d4f921a11444bf4d4d8ca61632649c4d30a6e324c31e46558caa156268bc4d31a2e186a6a5c3111a5d35262ca86510b15351e1818d309a8b0bec17f897e9a8717a42bdc04f0af6167a6a0c599009d34ee135804f0546166469bc6410bcd34c629982e690ab14f429884e909ba081c42a4d2f8a6614c420348c38392063242dc53305f60bfc429c94319722502424ccb9131115ce125885b0ae6073429e85311092099c124824d03ce07f408081210232230a426c2ed0b912126125885b0ae624da338c30300b915ce6928d13039a14f429d85330a6207c4128816b00b204040908119001e04dc07e82eb1a5e15cc45f889f109a2384490894f128603841d481950ce115ce424848d0372232c42988ab132601bc07083010ae5212629e853b01fa14cc42488dd113a22ec495892f032e03841d486709a5f04746898d3110f5216e0e6885b026e34dc125853d0a6234bc0808121023a0464133824903ce34ea69fcd35009d34ce699804e9a7b19042d24d3b926e230e0dc88811186228403f806f015634ec69ac5a50c821662699c5770b3534be0e6853d0a6233da2e4c04f0b3a076c2bcc5790b9134b6085810f1125216e0e6853d0a62216c126825103e2099a43ac4a50d59216e697853d0a72073469681a9049601440808121023a046469a81bf10b605ac0f88d3290b7238443a8899116a23d403783010ae6037406f8045004a216a685c04f1a16160269dc9670602013a69cc1cd1a6f07c40b54d35839a05ac0f889228b5f18dc2d74d33926e05ec40e4d31801e14cc02c811d05d612344454d2f8a7a14e40e68d2d0352001c29c84c319d701d4024424b8a7a14e41258ceb19fe07340d48d2d827e0632695c2c7052d33fe67588f7123a05dc41c45778aee169c0554ceb92a633fc0e6813719d605aa694c10b0155349e10682668b57194c2d54d258a7a14e4691c1ad035e072468f4d21835e347e09c818c9a3b0c3420345e58ca217924b4c6530b2d092e12589689a3716cc0954d118252013c68585b299eb14cc06b485584ce0922125c9531a2624cc125819111ee064c42a802719ea235441c8d1101ba011468d8cfc9a2301bc68881b31a3a048408e8119134a22544598d030ae701fc02785950b2e15bc2b985b30b5604ac1f280cc9a3b14c41288d1b83e234660bc891c9a0f04643fc4cff99fe2472125c96912a6341c125853102aa23dc0ba891d1a3207c41284d198496073448e895302ea055447b4d078a660144090811d0232269444a8d07132e32e41b8898c9a2f199431e462f8cb218ba68ac5331a19344e0e4818882ab0554003815c9a2304042998103020a22cc68688949a1f101c4d24d0d8112036a685c6510b29341e45988d51a0e14f429d8533075219c4684c0fd01f600940244d0781ba037c070886d10aa341601280449a0714cc17e82f91a03263465c89968497092c67ac1cd19ea247267fc1791071092e125883912a605e40bd891d0afa23da67ec53119f70144029825099f307342bec13702d5092e2be824b0a5a25a2679c1cd0aff04dc0b6457d8afe14c4370822d107211bc36e84330a1233cc314857d0cd2155a679ccf308a915fe282857e99ef099c126457f845a092c1ba8cf10a62148c321857f0c4a11bc36f843308aa33d641c8cf382f2254a678c5010aae32266448522849711ec1254cef84e20aa24d1c009001e054a125c24b08fa268c29886c10dc211bc36e8509086633bc334857d0c52114c15d883899df14c4370822d0aad33b628485570cab198c2bf84738caa14da125c24b08e51fe629980da88e708b423946c38622101a239c89513461fe42988c8b19da1b0c23986df0866140c29286430afe18941b7845299db0e044d14c8b8a02322a675c1f112d1092e0f989688493092c02b824899d314c40e884bb19cf01641264143896215920a0c141028613c2672c4f9042614ba671c5010ab1331e66385cc99c3191c2be85d904ad337e2b785f70639337628782a106e5336e18c84c299b313e4108852e99af146427c820f0a5d3356653801099a715fc2ea4cd18272009c0ab4ccf8a1a15622e5c6650b95333609382589997028407d46058c921812664c5310a2a1592663c6650c8518263328608998b331427844bd897a152a662c00b001a10e2661c2270a9533062918cbf882e185632386490c2932f627b8379066a0d2a65dc005001a0a5265cc30b04f20baa65bc05100aa0ffa65ac3111967047c1ff4cb18a6232be112854a995b116c23284f09957047c1fe851d016132a629b861f0c92196a653c13b027a13c2652c30b0549328e18682ea99430c5402e4c9f85de0c7a64ec4f90a2a14ba64dc6510bed326620e854a992f20b41d4883685c709cc1714401860a0b1c13882a687fb100402c83fc85c70c0c1714c958a6e095c32b86590bad324e33286549923072c0c44185827e0612647c4f30a4a10fc646c6450c3b196430e4c8b8a4a155c644c643190f19943314c8581220352293c4f30a0e149a641c33d067e0042640c1df045e087263fc13f038e05ca1d6c3c907ca0ce41d6417d82ca05f2291c4f30a45) (q (ReplayFast.packedGroup 6 0x75c47e45c19aba2464090884f1209059e0af8179113e04040bc80691b32169c31b859b0b8205dc0b34841889e12ea0b3c10100b2015c29888e1026a06ec027816710b6113c25d89528b1b05e444f415f8202015c29981190236057c6de8d6d0b1a241448c88b91b8e23e467b818d031e002c06c80dd1082213e12a88fc908337246d281291b2216e46d1863710ba164443280371089163602c80570a6614c44c48d031b060464080858d124a22ec034884f1082013a427cd83036e2482420cdbd1b0622ec0348119124a35b42ca85990ca219042d985a51b5e0954490458d894e35b46de811902021634000884f015606f469f458d894e26246b68dbd0232040402b85330b1a036400580790156169c31b859b009e06f40df816d12ea11ac1b8896a8b1b129c08c885901ba2624080804f108206042c64859837a06cc49d48419ada36f408085330a6216542cc859b0ca2190431b85b30b4a02ac03d88411b6e04ac1f4871c9083210443288588b1b01844c48dbd0232040402c80371b36163415786530b2e013c1b881bd037e25ac4ba846b055526266c18d6d1b7a046c08c810112e6234c4978069037a262402785950b32194432085b30b4a36bc12a894e9313046c2998dd1132632e44c482f11a8e266a6e8c05900ae14c417b82fb131226946e7c46b097535b66b6811b03ce057c48c8d83125e016402b853302d6003c6dd82eb134a12344c94d6d82be015c6b68dc71b9b23e40c6813911b323640bd88fc9b8f057c6de805900ae14c46e3890d091a247425d8dcb86e211844854dc9802a005c422886510b9371e0af8dbd0a6632e41b8890a9abb14cc6ae4d0385f20c0417e8d03097611ac173897e9b8707144994d6d9ada079c6de805900ae14cc0b58171001e0bac234837112fd35b66c181e71b7a015c6e1848d02e211a46b64dc580ae15f26e1c1e71b7a015c0b883711b7611a44c64dc1856a0a8a6dfc411064136f644e815f10f2360c43d80590a6636ec44a848d05ce222a6ddc05900ae14c4682415f913a057c6d8c17910fd057e0af84a780d2354c45f415f9b62227408c84e909ba057c105811b0202016402b817902ee24ec4a788bf11c2129c31b85a70b7236dc3a48dae9b730c0468147498a6614c411887489b6f16e42d381010a6602ac03c83e501b203740954daf820214cc055812900f236ba6dac1e91b6705e449d4db1823222740bc8dac9b5f037406c4dad927607a443f44a7837604d4298859b0b82013c0b3844f094e12ec68189a492d3000c02789690ae123864708d1f1241178632085e09b5704e40d645e98ba617a26a4cd49009d36a6013819f1b4f04e40a94c9b8b2e013a2d0c04f0642326c2ca4095802e01a406f80330b4202526d2c0691171368e03e807b1136227443c4da19242367e10d893a9b3b03740944d39826e34e26cdc061006e00cc2c2858e9b3301fc0554d9787920ce41f283ae9b2b0f943f64d7d89e635f26c9c7f9010603fa12dc1d904b5173e32c85ce9b2301a408281290156363e69e85b69b1b17fc2e985929b170c146c4c2710549361e16782aa9b0b191c2ec457b8af617fa6c1c13f038e06326c0c5251aff14dc32286590cad35f628085249af715bc47e4d798cce183e32c860e8c8f19243234d778b3a013a6bac8a5113a220a6b9c20d04c1334e194842a8c07196430145cd99a6173268ac50b07d2156267bc18b0312002c02b87f8913b045c68a48658a662272427c533002a005c4278865113b020c07580d88cc719943318ce28b43168432985829103227424688aa813f22042b9809f120205e440e4881813e14f429881d1110233da64bcc97100922060e8809f0a62016408e812109762154235895d12ce0dc44404d71861201726b7c1b3036a23e26b6c3711251357617e82f91ab920fe298811d03e609422bac17b11b105760418d06813f15d42b781d10a7a14ec2988d6b00b2046425d883f01f6027c2b781d10a6235ac02c84bb02ba05ec231881082bb07442988d6b00b212ec6b688d908de05726b6c1d10a6235ac02c8d0588c612ea41fc66d00a220fc42b8d051ada038423188b89adb118c44d4d0588c6211242bc0511a0920fe0258d6d10ae20f406f883e90af039407088569adb216444b80e3108135ae2988d6a8aeb15d40e885311ad607442988059023a048425d8179100620dc230837110512136298884d097535ae128820d049935a61758d518606130a2dfc8cb020a222a2bac575020216fc6a887f9001600140a98d609aa33544437810310e116fe2ba81010a6614c40f98d1504a2016c2df810f0206101c46945bf82f220122bbc1011176040c082889d1a2a21ea2bac1790496344c6a988150b7e15d2256c5770b36170402784ad02cd336e29c8cda9a23048420345bf85f60bfc6884575849606e402785990aea16fc09a8531091a3444228816703ce172412982489acf14cc4958cb912513596055887a9ac305d40bc880c9aaf16dc2c2c6410b093446299882d197220a22b7c24b037215cc2988d5f1aae15bc08e8d1503e6226c12488b904a6040c059885d01be34422b7c5731aae21e42b781051171355e03788b88adf15cc43c824b1abe06e402785950b3215bc2ba85b30b4a358447c88b91aae14cc29880ab03ce0924129812f08120ff448c8371121632e46b1c48d1219) (ReplayFast.packedGroup 6 0x382e705821b12de0c144b54e0b925a0c14494498386120c4c4c14e09862a0c244cd4e079c0624aa6facdf50b2d38162038e0092bb0c4c4ae4e0384de0b82700c10d021e25ca6f8c5990c82179c6de8dbb1be225b26ffc53305da0b9c47349158aa61f9c1b582a1122a0b643cc4dfd8bee0c826fdc6530bdd37e629982f305de21226fbc02f052d37d632985ef05c137ce00682e89be309bc10d8dae9ad714c40e8815f049a14f46b582668e9314c40e884bb08c21d246f5c1791215032e06585330a62057c6f584069bdf07f41284ded8a660baa6f5c0cb0a720c1c6f4c3150985379e0dc81c311f9379615f831a9107073c4414de38a62073c6824de182f21d224c8c2bb0572264420f898e933b0c1c18a899c9bbf14cc6eec30d05cd34be0af8d2e9bb7057c29985310d86242a6ecc18d027215d26ebc179128d375618384069ba737444bf82ef097e260a6e8c2f705e212fc4c74dcf836e070447e4dcd8a62072c23084ba99b714cc298815f11b30c5420340cb819623646e6853319b6372c4cd4dcd91b2264c06588d9134a37346c1848d125d37366e088d9819623646a38dc49b970c0c1734d7b9af624026e3c90b02f225026c3cdb3120925d612589749a9f114425748d9875223646e383a91a9e086c4954d4f819636e408788d903620ea44a1806b1b06265c0e4896d0aa6016c6e58dc3089e361c6a74dc3809e1674681c6110c7212ba46cc0cb0752265c46c892b037e36e40878d03009e01ac4a14d0387522364495810f02be14c42cc86410b4a086c4b6825103ce370c681890c91b30ea446c4dcb819637126e3c96d039a36c26e2c5390985370e0bc89429a630c3c6984dc1929e05e448c4dbd85de09bc6ddc2b90545340e0fe8d991a05337e0278cdf0b2936c64af89429b4b250c231895f82f22432476c92b11b3360c47640cb8192032c4af8da51b62074446c89729b63224c0af853111b225cc128824d03ce094c6c888d29b4b14cc6d28db09b6f064404f4db19b620ea44af80cb0192057c2988d0312da0744128824d03ce094c6c888ca92bf257c46c897303a220fc4b348d9843624bc6c181cb031a236448c495f875236c42998da512da074441f895e9b6b072c0c6800f0a660c3c1754db184360ea42998da51b5f24ac6c181cb11d9369618782e691db0634486813902ee23b26d1c469055535b64d283711129357643d8d4586e224ba0afc4a702bd34fe16683308b3f167c0274d0391260ea44454d018a6634024abc2b90065252e04080a691ef0dc44454881910222ca44cc2191925225e0de8dc28e63079c0b545a1882216820b1c5850bf5057e0b1873102be24ec6dd8572910714c46e7415f82be1cc444f81631b06086c490473182c636ec3984857843622ea398c15f02c61cc42b98d83118e22ec10d88968e63057c0b18d830202015c29e853910ae23dc2b984c30af622640c781a9026e351c0b6816b08d2079c473804f0b92166412a8641114a1cc444148e79a8a263417b8996910725cc08f8882913305ec0b18d8302be252c44c88e69297058c02b894a91bb1654027485782c6016402b85330a62340c1f1815f02c6360c080805711ee15cc091857b02f6215c12a85c9031e252c44cc899043623724a5c13702da11bc0aa485790ae239a47bcdbb02c5215e4ab81f51b8915ee42c81b71249058e0af810100ae215c0b1811d11ee15ec44d88b9120a24646ae806911fa09542e4818f031235b22bdc57b10ae05e44a7474988c225022bdc74902f222fc03484bf0af60bcc4a3457b917e23dc080857b00b214c402b87490976118425f8941128e104415c8320924f14cc17c82fd12da32e44b548f782c6047447b81c1036a24ea47bc163023a24140db88fc8e93058c08e874911eb23d40e181c5120923d648e81c112e91d260b1811d00ae1d2448e897511ea24cc0c6813902ee23da47ac15f043622ca3a4c163023a215c0af8749123225cc45888f5043624ba424c849132523d602b818d11b304e40bb88f48e93129c0b1811d020214f429985310602098c3a48927009e166432085e711b234fc45c8905121a23f42a9894a9a7f015c0bc898982ee23824a5c25507521dd2493c15f0b191d260af87490b1b163444d48d980b2015c29982dd05d6003c1348273031a249c47c88d91acd1d260b1811d00b214cc173874891b311446e04749843612344b6416382c61d2242bc163023e1d266d888788c7f063c0c445c18cb218fc26941638b82058c3a44855827206ba3a4c179117d1cc62d28d988b83058c45c456f845e1d220b3c5330a621cc411a877482c7215c09085c102c602a402c80570a6223f442a856f02ce12ea42ec27106ba0a520b3cdcb1231058e090816710ba16e431b859b00d2040402c817902c6253c02782f91a62250a42ec10100d204a4097853102ce079c124853d04ce04840af8179113e253c06f840f10c202e44a5485790ae34fc0b348579a7e057c2e0889b120a01fc4c48d91108a037406f885d10ae23646b6c21b11f134fe6da8d3f120923660cf88d89a7f057c44d8057043637324c4c15f11361704034810100ae038409485b9043618dc47c85910312063c427c015006d170612985c1109e14c40f382491b69213e12985310b82079c124822f12091706034815f0202059c44d8d990b4e18dc2cd85c1009e))) (q (ReplayFast.packedGroup 6 0x167441f8d45091a35b241fc83f112921e64a18921091a254a430c5970196214c43c884110c20c5c46648798b2e23d4429853302be036c03c800b113a129c298846d080e165c47a8853113a129c299815f01b6002c03c846d10f2214c44e817919fd16764458371132511b602d818d08d9165e2ce8de30b3a165c429815f0a66036c006887b1216228623082ac90f716742cb885302be14cc06d800d02f225046f082ac90a7032c2c643a7874e0e8464945978b3a378c2ce885310c2129c43d81cb0b2e36c2430c0cb02be14cc29884071081165e13782f71b9e057c44e804f0b2e194c2b88e0f10c221e66ad887890c314cc0af80db010601e409a8003002e05e4430487b8a66057c29884bb00ba113c02f84bf080e373c06588411b620bdc2b788a090a7167406588ab0196227c0af85330a62101c06582f7036e01ac420804f0b2a19442fb84bf115a0ae418e459d8196057c299805b05da0c2418a831310a6210443d889d01b6002c03c818d0af616744a08889009e166432085a502f202ac398890a8b3b016c299815f10f6036c005859d10b3118c0b6457b90b215ec49048af90a6217c496801712ad1676184859d1143375c488459d85da373c065831510820c24429859c90f7032c18a88410612214c18982ed113e22b445888a9036e0ae402785950ca217dc190840d06e222bc43780b71141169e299815f01b601e444e82fb091a23e443d81e90156169c31b859b009e01a445d48c781962104299815f01b601e444e89a5118e36e42d386370b36013c03488d49103032c44048e190f6364445d48cd80b6032c0af8533060e267418688ad131e036c246800b031a24b2236c2ed08da013c2cc86410b4a231c246890d095a222a463c895095a2472236c2ed11f221ec0f4804f1a6a359218bc05b0a66057c06d800b031a01e444e84e909ba082c18b830d08da216e0888895111620fe246887a88db225c03682ed08da216c02785990c82169441f8451112a12b60f480aa88db0a7c26e84e508da01b4176805b0a6215bc4cb890d11da222c09a84ac862f0a7c299815f01b6003418c82e9062d12b60f484ad0eb1216e499845111f1214e034806d119921262f285809083044408a8893113a22c22cec2b919bd15be6a18dbc8197129c065856f0b3a092c2b985e70f3305e46af459d9ad615be06582ed02be14cc298856f124e101c4b9456f843616720b3c56f02cd1676065815f0b3a36e42f3879505fe0bec6a5853310911e564998d831a31179e42d89528b3b032c2ce85e71ace0be466d892e8bcf0bf46e88ddf125d16761768db51b9a374a065c795019616742b987988b3b032c2f3815f0a62074412888e1097e24440fe8de3111e260c1b88e088197032c42085e70a6616744b78975091a372c4b6459d8436032e2f3859d1b0624b449180cb1c1624a42f7c2cf1b45032e2f7859d1b062494065815f0a7a214c2b7826302cd214e6c185330a6207d42038d5c8bdf16746c185e7125a231c3ca857b009e165c32985ef01960c0c70348418bce167429881cf10a6086c420896e90a7073c6c18531125a21061848d04907f358c48e459d8f2a210447b85e7118e20fc47a804f0b3a184431c88e1123a242c6ed8911060a214c48c48f78f2a23dc3ca8841019620fc6e284dd09ca0a7c23687950a6614c4470891d11f224ec6978915123124ee02d8dd891c305e43ca48c7821a040c463483f897e1e542f3817912211e562f389470f2a20fc2b988fd12a605dc470848d1a8e250a470c921039223823cac5e7128e24ec086883f12a60714027859d0c2218e43ca8941060a24ec4a981c51a5e253c429c553095e0b3c22782aa8f2b20fc2f380cb0f2a360c6d04795928e1e541838d2e907f179c25f89468bcf179c17882f505de37e466d8d008fcf14cc42945e7863214e42f384c28f3305e46bd45e78bce057c298879903a209443f38de303e225723f3c83f0fce1d2241fc9410626220c3a447998bce1e646c18de3062625ac10d89288f33179c3cc88410436179c3cc87e71c1a37346e347e7862637aa3ccc941062637346d045e7863214e42f384c28f2b0a7c26e84e508da14cc298893b11fa254c4a7855308a21f9a2f3c5e70572032c2998531094620fc11681d1097611dc23784750f321e543cb84f5191520fe2f38de302be14cc2988e05107e367c47bc21b108305e4482483f907e21046e781b51209210641f85e70a62013c7068db5039621046f8483f927624846da8dae8bcf0c6429c84c3107e016c0af8531062a179c7008def1a59179e1878315107e360c02d815f0a622624126825104a607c40fe8d5d0bce06cc67f45e799fe259c2f388f699ff253c1b8887e93130ae46ff830f107e360c0658925124224ac0db8df4907f0c6429c883f098524de47a8de719fd20fe18a883f021e370241fc3151b8226240bf883f109b35bc0dd88fc907f26240af853100b6361c1268253061e20fc6d885e7809e166432085e71b7a113c0c0884c907f016c49b8371107e21fa4c4c05b1b0e383c0c681391c2226240da85749c23016c0af8531049a094c7078189031e0c3c02785990c82179c4c4884d089e05e46de890c9313016c4c488fc9c1f2484706c17911f1361e1878e0d1b0e36be0658dcf1b5e37d6027826f1be9383615c8dff90b2337a6a5cd4b1bfd) (q (ReplayFast.packedGroup 6 0xef629983bc889b13ec226436989fa0da21b2c4fd06c90d8627e836086cf13f41b3452f89f214ba1e2c53307891ce613c8ca48e63032c41c46c3819620ca35ec0cb10511ade06588248c7f032c40845f5819620322f3c0cb1011174606588028b7f032c3ff45a981961fea2d2c1d11ae1166e21a828281f308940d440f781f2152407b41e9821a07a46c7812883d304340f48d988b3317dc18f4595836e076a2bdcd3d0ba10b7e2a4825e8433174c2fa42178ca216a20b3c065032e007c01b404f81962084065882d05be360c2bd853d04c6086444e80cb1032354c40188090222095410b87ff00f6166c08d883705f2013c2ca85990ca219042d985a5025e02ac0f383e502cd166e06585330a6233d406e81290b7218dc2cd804f05da0be42038836842f032c40a88190fe614f429985310a72219404187fb035a1fe40c986b702361af4244848f042e20da16fc0cb1042032c4168219113a13a426e820b0a7a098c0b382df1b9e22740658533102220646a98803101207a40888255009e16542cc86510c8216cc2d285a70ffe020c6ce80d88b4f01ec055459d801a0a6a2cbc0cb1039163620a831a8433086418b4577826e073c42c446d801e0a6a10cc0cb104211b410c4551826e0562255c05100aa101a236cd8308d9086610c83178196201210cc219062d0eae0e584ba874b015c20342198aa2373c086853d09d2137429882630b1a015c10c890d1286265c465825500de165c4c9811f0416222c0f48739043612ac495863f0b9108662c680570a7a098c2a88577023e16740c48575033e086445c88bf02ea22d210cc18f09d2137410581671b9e043410c825500de0b7c2e4421989d2137410588fd0fee254c6d682190a6208c43a0421982ce0e941d585310431167627484dd041614f4131887910ae059c1d283ab0a62095441f859d091a122c24287f511f207a439c850b1131167610d89328aef032c2bb88188b2f232c4cb810d0a6614c46dc8553009e1dd42ca80c90ca216cc094458d8aa2153c2c685768433122c24282190e7116362998531080e14e42b945778a7a098c2a880cb0a6614c441c8809192e20dc12a85530ee915d629e85391a4206222b9c3070985154623681cb031a04e42a780cb1ac220422a7c0cb103112b6065882c894f166c027446d8196086c40a43a7872e10aa18bc0cb1041086610c854f1925092e6a4803a842f154410b83a682bf2054065c317095a0c5c0af85330a62032c42980db001a0bac02d830d049a094412981e708d9032e18b815f0a66214c06d800b1186214c44e8317094e092c0658577091a16fa253c31702be14cc29881d1049a094412981e711b211b6299815f01b601e467a80dd113a032c2368d910226234a236c8710212224a065c3170196129c2368d310ae511b6065815f0a66214c06d800d05d6016c176830f126e11b2065c317019612b60af8531039a09440f8824d0a7a099a065c4a7062e057c2998531095a06c4126825104a6079c065889d19ea036c06e800b00f2063442688e08197032c44d81b5113d12b618b815f0a66214c06d800b118612b418b857504961e6443c4575895a0bb418b853103a212ec3a482f71b4912b618b885308da07240e888790496383c246895e88db14cc0af80db00f233d406e889d062e14c4126825104a6079c02785950b32194432085b30b4a04a40558870862f032c0af8533062e229406d800d08da0ba44b6446d81960c5c6ba88a50a66057c06d80790016129c23689051b0624942bd848d12ea073c2ba84ad022625cc18a8de2895b12b4027457585da0bdc441896a895b166432085a50e6202aa236cdb3062f032c0af85330a6211b418b8d830af634c425685331972032c0af85390aea22a406d800d1ad115d6299815f0b1a15d46f980da8aeb032c0af85330a6221bc2ba8371080e22c22c6c0cb113a227c459806b05fe013c2ca86510b0215d46f68273114e006c15a80328aeb14e46a844ad9a3a210218bc53308da32e416e83171bd61f9a18bc46d095a14cc0af8853113a036c00682eb062e0c0c186888f06e2266a256c0cb02be0c3c6f6800d0ff21632236c59708da360c440889d10b6165c2368d83110214cc0af80db010601e4006800b094e227444b859d0a6212b44bf888b10d2005c2ba804f05da36e420389928aeb16542cc86510c8216042d2803301560abc0f38574895b165c2368d83110214cc0af80db010601e4006800b094e227444b859d0a6212b402782ed05f20bec68744ad9b0616542cc86510c8216042d284ad091a24a442f8d65002e079c01982af0aeb05ac02d82a4895b1654328858110da263400b8033055e11a4154446d8b3a032c0af85330a62214c44e846d02222104361888888db1674236895f0fcd11b62cb88f510a62274253853302be036c005807908da169c0bf84ad0bce0bec3ca44ad99ee063c299815f01b601e467a80dd094e227402785950b321944320858b0b4a12b40bc8dc9006e21140cf8574895b21fc25688fc8b4f169c69788c68b3b165c4308d8311022274253887910b62204299815f01b6020c44b829f11ce14c42ce887b10d2005c02785950ca2160401982b913222334201487b8a66057c2988407112e013c2ca86510b661604299815f01b6020c67a80dd060e22bc24688d504aa04a22cec881113a) (ReplayFast.packedGroup 6 0x27e415889f493af0ac44eb4d8582f230626bdc3e30849310e15c8c429af30b0c61a4d7582f22f3a6b8c177170d35be3318d7c9adb0dbc4e64d6b82ea28aa6b4c2b3145527fe0c9819713fd28760ca8a1c8b3318642cc4d679b6e057a5b0cb5f05722d826b2c46f0531358e2188497087d17ae2f5864c9ac305e45c54d5f820a2c6a617c2b5185d35765ed8d5b82f23072547ca8f1646038c54e4a8f81ca037c54748dd89f623726acc5010aa935461188ce2936f0d3c1ce49ab86760f5c05c8366935326a44db89a701c226d24d4c9a91356038c4ec49a981ca037c4d44447888e0a5a6a5cd43146d352619a8cdc9a8b08941334ae985720afc57449c193860ac44e04d4385720afc6164d35894232c2698c4a10a9534be19a834a96070dbc581484984d62122696ca171a532dd40bd8bb49a4305d40bb8a309a3b286c5bb817b1771177e2ef82889a37176c3354d198a960f7c14a4d0f87b2152a5c1c17902ee2e0a684c179180d34161ec80fe9a030f7c1b04cff86260a9a67ac4690afd33b60e68dee8ccb0154029866499b701f407180cc994b14742b24ca1837201946a04c97876e036a649c14102d531f614084f098df09cc016801098830ee465c4c15811a02c25ddc29100561132456c8ad0a512e2607688f695a308a407e888b0106036a561c30f05020b9255ec4b10a36158a55bc287154310c421e4a9187ba109a4d2c51d047a159a4cec54704c5266e2a385451a111676002859c932f08cc12c4993871e232a4c8c0290099263e5098bbf056a2f024c6cbaf178612345e54989872a14ba4c1c48d1775050e28d814292d309bc4b4497f83ca13c24bac3990a5d25ce1ff856892df2b4456180e114e925b656680e114d925ae218843e88b3116427849678c7a188421e457181ca037c548434d869a15c2303c6070695257e0718aa092bb2b9c5a080e31569255e0e3813f02d9254e24c84a519d9253e24c818108e6356410e4147828a051c2784947836635da2b6cceb0452011a099c1330ad9250e17c86189283019403789aa927701ac0368b8892670464069492f86260aaa331c6630c8524b66468524925735e41d74929802a00e2493c3a905c124960c9824a9247072402e4921893e012248ec08f01b52466017891588960562488c02f0021243608b80890161239e18588e6921704640e48246920b10bc21f48fd87ba109247cc3db06c123de04180d291eb0fbc17248ed86760d82473c279054d2386299854a91bb12742a5429d8452127c2a542938526002414e48d5805e0a72469c4e50a95196e01482730529181e303865a919b0f2420c48cb87ae0cec1b148c786760d9a45fc2310441184e30984168c0b1934291434d8c0a0d3245dc5010a4522e60e4824c916b10dc21a801091670cec1de48b1896a12cc02e832f084d22be25a805c915b361412c48ab81420d8a454c37b113d229e05c80fa914b04e40c3489f9afe148a44ec307065e017244dc2fb0c3122660028152912f09c416482a4912b00a4023489380560562447c0e5006d092e03280210495222e1ee80fe9093006c15a82a3109200ca444c88918360b046084889856a0aec60a4883957a114455b4881822e0224069487f876e321243dc3970851207601b881d025521e6225829705360b5c1eb836290e3034c06b8091077921be014804890db0e7c1ff4869860e1012432c86505e60bf4637486598fa0bc4638486187be152a42fc27d04f613c242ec2750529216e18282a690af12cc2b1485385ea0bc46208c3308c20b2c153484d85e61862422c11d00b9210600a82bf106d20fe1618033107316242e98320906f200c019483380b60cc2416c121048d20a60128046902304844084825810202c22d2c11d0b4920860958039103b35342da481983fe07e4278481586220ab2408c1d11941203618882aa901309c4402c3110549200e2c18d4d00710c8e2e983228fff00b442e47fb860a0a923fbc41502551fd616582a48fe70c1419847e78982152a3ccc0f30a95068e0d281a30a951e5603a80f5008d1dd623d81548ccb158425d466184e20a5232fc00f052d197627c854a8cb3186468d465784e20ab2329c027008d06ae653815a834f06ac2a381a68ca3009c324c075008d190622581548a6f009402642778a6e176c12c427584ee09d42784209804e069402442018402138c104456f85ee15ba31dc06d1bc918e61798dbe812b01f404a45a7820a169a31bc2f11b75032e0658c968c6700ac0a9434d89ee0d32292c4f30a4914a62798528869713dc1a5443d89ea10f221fc4f5087d18a632486288c3f192430f462d8cb2195a2d8c6590b61168e32085a28c33194446e456d8ca215b22f6c6510c65177632885ec8bb717742ed45c58bba17122e1c5dd0b85185e30c86168c1b186430646078c32181a2f5c6190bd518ae31d862a8c4318ec31044d38cca134a312c6650c5917fe33286248ba7174c2ff45e38ba6178a308c6110c7116e631b85b88007194c00145df8ca6177a29bc6610a6d196e32f85368caf195c29b463d8cba14da2b8c65b0a6d134e31e84d2800715c4001456d8ada000a3a4c07f1a511d061ef8cca8bdf0c142f741438a62050a2b5c5310ad515a629885688acb14c42b245638a62158a2b3c5310acd0d8e27e8362877f14cc1df43c18a660f021e1c5330785)))) (q (q (ReplayFast.packedGroup 6 0x31410a876d815e02f23b5c7230e360f9c3bb476389de080a3b0c7610ec61db41c187788ec31dac1c383850ec11f6e3d287db07061fba757c387070a1e72756c3ed0e353aae5d98b8314491dc61f487709d53079413a4ea7810a021c2784ea587b20ef23bbc70f0c8e1c323b8c7610ee21ddc1f682a118713a8e02080fc9d43017474fc04115a13a761f686ec9c9714946be8e4a9d3708c46454b3797ca300c10d8b369ab30f742a546478c8e356274cc11d073a02f271dc229008206b258ace3b0f612c4e1a082e48ebf0e043af49d3962a274c15c8b129d2f0c9c20348f591ea0f0a74ac39719a53a4e68d85569bf737ec2fc492b8a160fb419c892b0aa933961cc8ce49d231ee41e587ae9c730a1c3c448b187ba22c42b144d1850a38e21d7c4d1075d38de21884971c6d198e2808662991b125c6464e8f8bba162a4b5c96b0a513236291896b991a25aa2e1c6090c8505f631185c302f938c671887d29d13234474483fe8f9b0f3c1e487cc9d1b02841ca83628d77129435d44938862124a745c1cb199111560b284549d13332418a88d09d0f0c341ff4e8590be0ab221fc4f5087d3a0e02c83309d03016c0e589728c6313cc6f343a1874218c2735ce6b078539fe005800f068939f61e787029cf701542024e79861a0b9273bc4a30ac539d61bb87be9ce339c46f348a98a0a22a2719c3e30acd37ce7198df28d67126435946c589321b12739c007001e0a52738c4990d8d1b2624c86c88f371f4c1c487908ed71e6c3b547d183b2095a3cdc3890ebd1e363c6837706fe39c23c6c78d06f61e6a3c6c7d107021e323cdc3790f3539c61be878e9cdf140428385030eb136760078009086a3672736c30d061e38b2735c30d080939a61f483e50e39399e1f287049ccb13cc6f24e6387921c125e6cbcd02ee2922730c05b07fd397e13982e48d9f1264367461387ca184c1d64e5d89321b3272dc3df01420e4c1b44e59814203fa71cc33306c10e866be8def0c86321c1d08e389caf329c0a94c6b8a063952531cc6b18ee0ad45314dd181420da2119c2331a291dce3dc83c90f7d1c5e3a3877304661fa233ec3df1ba119ee33d867d079a1c5a33dc3c907a219ea6c0c4f31b013956279889e9ca732342914e5187ae0cec1b088cb04e6393e01682968c6318c47114e29893a38a2344c77907a21a22726c5011c97140c3e346b9892e1ae2724c39306c5391e3de83d10d29391638383d10ced390e1eb833b005e00ac1b34e1f893a387a64ac1d9192937ce6f987a68c3f187c0c34e41893a38d271fc49f098524b624b892d154137ce1e487a88c3f10dc6f945d98c3e176271ec3cb0e0938ee1e587ba9c7312942848554866f0cdc3034e37829a323a71acdff05cd38ce1e583cf0f6538c61e583cf0fc11ae624c86b890f70ca443d445385420e04291864b0c56114a6fac433094a37d23e7c37f0f9d181e27b86069c2f385c37a4e2f90ea1ac2716c5150ac538ae27a8d809c53387c70a4e278946130a712c027009931f613f8c7c8d97125c3654e1f801e002470f4e23886612942484e2189321a8a365c4990d95387e14082731b393876226847d0529386e70c868f07a21ea270cc3cf07a61a4a13bc12704ed385e25286f09c2b0b946ffc3031bfd384e237870a9c230c0c1724e0f8a3a159a654c3850f7910fe2188497195210fa706c4bf0ac5185620c86150a45382e27984f50e51184e30786128a1b143411985569b9f10cc28185c11b9d191e32386689c13045c04480d49b9f191429246318a02373c3184e078a5a27c2702c51510ad380600481589bff0c3c2614df99b82030a331c6630a4537d615084529be704e42264cbd850e32f2323c6471af937c627984f70e2537be31686451af937ae2808c8e91a314542b348cf919e103420a88d09bcf140444f4de59afe14a2467c8cf0822267a568c3dd15a121e60178878903b018c40e4db980da36e2410c0631041378e034812a8adf01b42b7409780fa025a55bc497156d248603a89209bc3019c01c488f803a223a420c067108118e603886389b3700546cd4c8b89e6322a6d8c2ef1b61100e08d84029bbf046c6cf4135803a04d2676c11d19d925060358940999f08cc667456d80ea15b26edc53301b2003406b805905d604640274c978236325a43fc11b10fd1e560128794830b071c0c24dd9862a072c02e4dd78622225a6e9c33b1ba302841b34dcf8c8e14926e6c23d1949126e0a6849b12093726005800502b1371e09b816e9b8b13bc1034dc1904a03126dfc07500952c9e01580a695270f2c1e9869092bf2a4c4af8b269b77143c282850b0fe1325e0488c969b730b0c2c64db7889604e40ab4db586760efa6d9c11b11ed32262808c889b6309b41704d7188c233fa694cd2902f235c2201c30d0772100a6d7c66d029a19fa14ec3dd053936b66d6876b06f61de26d6c37706fe1db26d2c22704c1368e1588a629b430f2c19b834a991332242aa4821803a2082670cce10a51367e1dc80d4884310842a54d9d82a611326ccc4fd09f20e726c8c8c304c5311e1a284f09527039406f8a92987f1384277820a97e7311c61f848d17e5363e08980aa8c1b08c46b746058a0a16b61b9860d0c0904d607285ac800704d400145ad80c600e204bc01d01c6025a2d1c5a30b59208607288209b0f13ac1b349f393e6) (q (ReplayFast.packedGroup 6 0x33c1ef86d1004e102c0a7866b01d6320c1b3440b804e033c3688153001604dc205866b07be03ac06d836706d2046408b84e109ba02ea335c0cf01e21d02205c3df1ba503c606783df0da211bc24e80f101e608a41b3836909c213ac277833b067a0cfc205844c8b4f0fb41f487de8817009c1548ebf08163b0c0138153026e36a41fe84dd0176080c058805905d6169c38b866b0dc21e945f68a1f056a2fba335c3ed17e5169e6158beb091a309a205c0271d860dd40138153026e36a415484dd0406102c59b86f488170ff45c187710462102a26ec66b0429095e51e8c0d02f22f1a067c6d10dba033c1ee825706ea10ac67588fd09ba00941938375080e047c05e44dd87ba127427d853307de3564078842b19d6002401382e5089a13ac1e14257819e1b74368846f093a13ec26e844d09ca10d421b8d5901e203cc44f82570f921b3c58a8df11bc9095e154889f1be2095c7378e5d1b761bcc74882310ca9095e1ee840901ba0f8c5488425064e0cbc25f825689bb1b740138153001e137212bcead031622e474e8257049208540b782310ff1095e6be864f0bb6169c05d80af00ba08c412b895302f6073451945a783ce35f432785db016e08c412b8259021201bc09585b71a7a05ec2d3817503e2285c1b889cc8b4f26fc2d389d0917322e42a98b2f04362e0245ccc231afa193c2ed8c8b04ae0764717489f89d60f7447a83be8ff328cc0bb8bbc8ed7080c335c0b70415137606783dd0dba11bc24e84fb004e054c005813b0ed61374013815300160d1433544dd87ba35642cb86c309ba0852335c02719d6054c29e8ca7084e13fc1f1866a8ed7009c675815300160f742998d5901e6109c21583e307e61dac05d80b10ff204dc09d80271d86080a3b5c3e30a66009c0a981370276085405b876b194e1fe627f866b8cd61fe4291872e8ff3190c30487150e5a3524380466b8cd63b3c379466b8ff23b4c33585db0462304a3fcce2719111dae2708ec3041508860e6816c819f1e3447086dd08de0884067424d83a212ea110c02702a604dc6d4804900a201547608bcd05ca0e743878405049a22e411086bb984a2f8c0bc8a64849b1fe4110823118b908862a98bf4819f1b4423786dd0ed6238424e84fb089a10dc38784eb07b21aec75283bf05ca2b0c067805b049a05b4110839d17551aee1ec85331cf2227a110c6bb018e22e40c08220913f227c1e146e183021b82611ce1719152db67638722881713cc6be8d6f1916193c2ed8259094a2db46f3840b0e412db624c8e2e8eb708bc3ad4b3796da2cda3b5c76b004e1b74237849d173333ac75d80488ed71bac24e86d108de113421b8c2318b2130c03a83311d72016c02c824d02da1e343b58b99073a1fe25ccc553073a2e6262cc4a30f1a1dae758876a98471b743e6c7790f9a1b3c73287c8983308c412c4c138fa21aba5b6c1d90d61238636e86d1093a36723fccb6d18b6095461147db945e304c15a8c188dbb1b44237849d09f608a43fc87db07ba35642728533089a0ba40cf86dd095a057c24687308fb7238422188e1086e08a424e81a9008208a40c681cb0fb503461ec80d091c31e3424e86d1089a053c3fc804318b20f6400880d1868603444708ec99cf20f0a62cc19f05d21c340208c5891c30f641df80d100211fe611486d108de127427d8435089a3b244708d590b2e139c1ee800d042a137421583271a8e0aac14144dd89ba229c05b8d070ff2082c02b857e91c31e3427d849d0da210d4226819f1d9608a44708ecc9da708c42ac4ed1819e0efa765c0411d961c3462cc39d0e1e1bac1188c8b0946130c198805b00b209345facc59091a2fd2764c49d086a1b44114846f09f613a47648ecb0a953b3e70b8c889d9b1c3c375870d0c1a39a673487069d970f6471a4ec9845213a46ac84ef00820a0c49787f309853b1e1f384a50e313b160ff80ba8da311bc368451f8a3e1b7c278473784621cda758c23119e13aae00b80328b9b2dec5f2817b143d088611887d10b9a0882718c2310fa12e0e3068eb092a73aac5018b8316e51e861c189530f411f363e68e309d870124760c05300a2093275dcbcd09853abe6068b9503222fc2737c6470c1a385a674c39d018931ae1c7842a913f03c42a547779cde227a36fc1e11d751b76674854a8da31ddc368849d1d82130a368c02919d51b0636086d907061b4236dc11f01851aee36d86df0d76183425286dc8dbf322436646db8db61b8436f86cf1d5e31aa760c77700523afe5e680489d7b02b405e4bcd80a6015425d4bab9756154c5cccbcd17312eae5d58a6502ee2f8a6e7c4f31b9d3aae68c8eaa8eef112c3bb4ebb83c6004275cc30706613ade0e7816c99d333a402747778452127427d87770cb609cc1ef88e105d13ad61ef833b078603ac4654737846a1cda3edc1a9098620cc0c64777845212740d480290452127427d877700b601643ed818c9173385c32386f28eef01040148eb507be02843bb8363071e00a402088b9093a3aca3bbc0a119060d3c0c187769d6b00a445c80410452127427d8295001e06340e4804f1ab23ace19884c29d6332246b78235094a1cd2757c3cf0f6134660bd8175142522e6114849d0352127427d81cb0756063402c830f0fb7003c45c804f1a311e6e1ef8c83002202741b147798fb63abc3cd477780ba) (ReplayFast.packedGroup 6 0x2cce0068296965f003c0068ea88fef01c43fb4b15827e071c0b54ae7861609e4156458d856e1632558c2731cf103e624f80f8955b0f541f883be8faf1f5c1c787ec954f073c0b84aa181ca03845738db3168123361f288cc94bf0bbc18e415b805e056a2aac503094a1552140c4eb077e0f0c1408e78913f14cc44f49d1847609924e6c22504c526fe1d48b30932703ac06a494f828205ba32bc4690cad032e00b807d01be01a406680cb006524de163880891eb01f408180cc906f0b0441b48ed881e04246f148e18112377a469c41f1d7122e603a8303008e002417548af87ae36d2455c3951939227e1ec865c9133127c658488f845a38ca445c0dd01a5214e1ef88aa8fbf105c18c8e3e8f9b03246cb47cb87be028472441eb83be07aa3d0c0690252355c019479b87262f1a3bfc3df19851de611380d28eef284c2288a368ee3077c11781ea8ec3361c226475f88d63ada067c3e3019d1d6e1ef8e8c8927125c24947318a622372392c49715411c6e031888e8e2f0f5c47646f58a3208444ba46f185de214a376c2bf003600ca35bc3d50d6d12e628d84b90ac91b860bf81a68dbb00b414a46d1896622ba361c3f510ad1b06120823f00b91ade1f884268833049c1e884188bab01040d745d1805200b407b45bf93ce2cb40bb8b32867f31141b88c36866f398c383415d87960cda065c5ab0b05026619d833f01b5000e06582290006127427d81ad035e04e42df809902b916fe001849d019608a40d781ad02720f740ae45598eb61dfa04ccd59111603f42e885330132074402c84c585ce013a1d0c4370b7d05760d6818d00a6016c0e58eb281e302841c7842501ee325c1b140cb88de1c34387815d0d6e156406580f10baa0dd40ae84c5074106660c0819887431ad424c84f30de20e8437646b782ba17541ba80f101961314306c37b0ebd133671e8702898b10941f1860c82bb17540ae87c906fe1c920aec15d098a17541ba80a1119513163c685d482bb032c2ea837501e213146e8815c898b032c2ea84c502ba0a4414685d500061adc1ba84cd00161e6a35bc0a101ed13361ba80ed0999131606585d501e2000c72c815d8ec237cc0ae84c50d5d184e1c784248bab1c3c2ea870c8b53153c04f85a88bab032c28085230c9e176c3518e310dd5156605089928aaf0f2430944c59cba1dcc1188e310bae17543168c87098a155c5b685588b7f12742df45f58bea2fa45588195171517d62fa8191032e2ab22facaa703262dfa256c54f009e12b42fa45e7805603fa2e8c54b1b2603f2273ce1f05c9137627984dc81e30f7c1ee878d01e1057e0c0821c82bb13cc3bc85e709cd03c61ee80cb07be0f641e380f0825b014474140f18f9a1bac11880f08197000c24e84fb044e032c1ee8d5901fa03fc0ae82628197089c001849d09f6032c1ef854b0d6e12741ef812c813f344c04f819302bd102e0108de0825b13ec113854b09ca1744205844c8197089c001849d09f6032c096854b08161ade69282628cd704e40c5440b844e03f407f840b0c6504b60658003025a089c24e81ad029e3642096c78d0259133605e811701b50986029805b1d65074608c80da825b0f641e382271be211bc0968261045a1332096cdf1078e08340e8812d0f91196e00588988cab2f7c52f81791841032e1138003093a13ec065854b09ca11342e8c0fd01fe102c041815d005a013c2e3c2730021139e3648dee85d30ba421a82730899032e1ec83c7093a000c11381af08de139c130822d1be2171c3bc86550bce1b0406587a10f95171e6f884cd8ba203c66f880f11be2171c26644e78f1a139a32ac6c91bde1efa2f3c3850d8a37ba273c00309ce127411381af1be20f1c2e8c6cf1bca1f22273c20d09cd171e6b783e71ce116fe003800f1c39139e24e8003044e06bc0e8cdf1078e03c41e383d903a237c426ece211bcd03c607887be83a337c40e884cd81961c6a0e8c2350e7d033e17c88648007033c113849d09f6000c1ef854b0a660744720804f0bea0f7c113854f095a076c2058cca83a3033c27d849d044e000c1ef854b1996139c1ef80eb08960d9a065ce5d0d9a0f9c32a84cd129d000e06782270006032c1ee80f5093a11bc0e88ce883b736440d441d184c6074426180750662016c0ed41d1849a07440edc059041a0942096c6cf0eed03c63648de681971274237822704a6037427d854b09ca165c2fa844d0cb6013c2a785e71aa603c407d83170166040c2e8807f09ba102409685b50b7616ac2bc80cd019612b40c780410352076c4088957126d12b66898d6681e3196c0278cbb1a0d000e0678227093a13ec6d480f107ba3564225859702be000c05c842b097e351c398848d095903c60678227093a13ec07880f50a96165c26ec0b90f1a1b0a078c46f019e089c078804104c613746a2820d1d32094226ec05b03a20cc471f40f1893a03c2001cda9004e089c129849d09f6152c29986b70b2e057c2df802309ba054c0c78e410a9e013c25681b31a7209b431f80fb1aa6341c0ed80790006171a26ec22701f6102e007800b0a66036c68380591bda013a078c0271731033e06783df0da21274050836701e213ac22640f1804e13ec07880cf07be1b441b384e70676068c675842709560122078c0cf0da203c426e840b09de19f226ec3df093a13ec469844c8817))) (q (q (ReplayFast.packedGroup 6 0x17dc31a8d370c220bfc15c832108be113c4ab857f14e207344a38a770222299c0b781f514e9117e15c8dbd08be29f41f58403150509fe186827e95f707c453a4a6182f2269a201c2f1080618d469b8a610545100e0dc807305e212bc2a68a61054634dc2fd83210812100c534810314d529861348e7888bf06e403982f119bd116622f8458949f0b2c6b8496f8452010407f477b86c6214c47b457380ba1b442b988568eb31d6452782b918d11d6615882b514c104c6098896e8e531ca411787588eab1d54117877a8e6708c411a87328e6f08c439445598e6e156257cc06902512bde1ec8ed0863b0bc418e475f884e0e72235c3130ebe11ac00782ac95b302dc40d458d85e2163256ac07b1a652a26544899895a700940534723805213ec27e8722942300bc14d483f805a029a391c27305351c4e036883e86ef13e427e872306ee0dfc389472389f21c8c5084acf86260ab2566c4f9042a206a391c37b0e452b2e6c6831c958f13ec27e8292958b01b401b86ed11d12b0604780d2925703244954abf87a61eb24afc3dd1d29149e2938cc7190107a64af81e887170e2c6694a9787ba2a322bcc579199d09de1e8827692db25b455f4a95952a2c640718acc92d30bdc4b44a8f81c62a5a0b3ca8f02cd2ade1ea83c2954303840954a9b801e00340f24a998a0a1c967298724951b14c42a54a8b84623a4c60c4a8985722612516c06b0065289e036806b1289287627c84fd0f19177e2ef85828d531c7c0a686a8916f05e445b4a1189fa1c42236c46d02b1281668b843c94030b04161897893ff070c0da895093fb01b437649f9865e10aa195c541065610aa111c18104451156288845490c313f4114886093cf05346b149e3839a324a13fc27f076a0baa4f0ca0b05762e7a32fc0070cbd07ae0b281ea93bf01ac037807313f12726085810313912776036806916a9276e03581b3094d26d627e853307ae152a4cbc50507ca330243fc5450a9206b23b8cab7070e394a10ec02d06c104ce11a81df043904c63b8813102651df61ef83668ee30394099476381ca037c544473589c21d8a394c77d046a1cd20e5c1cb03191b9e28881650ee1190618282aa8b771b042b345799a36265a2a7c4f707a618b2223c44701c6037c54d4447951a0394590416782ce29ea0adc15b14dd07a65408acb01c22b620c2cac501c22b4a0b3cad501c22b1a0adcac101c22b3a099ca9901be2a2a098c0e31639027e0a68728807b1b9c0a6869e806f0064019401f806a21fc00f804f0a9e349404f401f806e0f6c4f084fd195e018c0ad8b83088e094c20481310b6e16d46a6887f13b626d44ee835d084a16cc2c28db3003e1904031803d007200544ff8a00806f27841ed84fd195e152c031815b1706111c1298409026216dc2da8d4d136a27741ae84250b0a36cc01680c304ba07a200fc01f006e063c0b389e30b7615e44ef8a2d1456061403f826f026628422ddc195031e052c01a85bb030a17d415d8be693c3277443f89e11705278e58689cf05762c2a4f0c3db06ba10942a3842b060e098c09083571b660f0c5c5840693bb2e0c1ae835710a526d64da83db17060d746c5842a93b7056c4da8b8301421a2a4dacb8306ba0f6c6694893994e224a43fcb8306ba0f6c5c0842a8b7f01fc06641e980c606146d385bf10fe07a44fe8b7716ea0aec5cc41e982f228144e581e913b521fe5828b85165207a45b845bf80c6059c2dd8a2713be273c0f48a108b772e640bb8d2905762ee2223c3db17060d7421580b317020f6c1ae8425023e0d5c22383c31712099a223c26507b60d74212811f088e08e44124579803e059c50e8036888f109408f842b060e01746fc823d095503f611380fc862f051c0c3415b97060f6c5b6844701ba03840ad835d084a36cc18b825d126e27840708aa105762cfa18bc3db01ba13f45b680e1062e1f9a0adc26507b6056c309453988ba13c20adc447055e2db407280e101ba0f6c20f815b06c6362c43f8ac7136a0aec565415b81ba36cc204825301ba03842238b6d083e098c112815b0a722db422382af01c215e22cac10715ed15e6225828d0ff6277229cc063053e112c0598539020a04bc2dd85790b7e0aec4ef89db13c6065c2ca45bf93ce2cec0bd8b2c82b700b418b82af09fa0a5c007800d04e2056c10980b3041a14e459789dd0906119c1b785be93bb2794595817b167114e64e38afb05762be218bcddb062d111e4ee854716da0f6c5c1835d084a0d5c016826304ce2eac16a812109fa2f7c2af8539041a2cbc2234bdf860e101c24e8e5107852eae4ee85471706098c1ed835d084a048406e88f6967b0b1c6c549dd87b6018c0708b8306ba109406e84fd1b660c5c2a58b6d04a610244ee8b990b0e16e40978101020e04145d58b3d07b60d7421280dd1b660c1c1ab84fd0186209411e81f903fe101c14084f0954303745504bab84ba02cc57b49dd87b6018c0708b8306ba109406e84fd1b660c5c657854b005a094c2048bab020e04bc2dd857917be277c0c9819713ba369c4ed4be384de0bdc1514bdf84a616544ef4bab93c609744f04b99802a00ca5c5c327065e1b041314b8387b60e3c0628425017a0d8c106811f18292e061818e5e96ff0b741de4b6d87b631aa599c0051665056e0178011051a056a59bc1fd03ea0992222c44502b5) (ReplayFast.packedGroup 6 0x3602473c1df0b8123360aa8159093e36aa333c105025512de2318aa6875f146c1fa84b70ac5087e67186670b9e183c1d7821e9117034c06c811b0779216642f82a4909b07344164849832e064c5b7483d823a0734123483b858223b46ab8c128fdf0be4493424d844a09323e0c08301a91926012864886b70d6c1ca87c88ddb217c154435b8d360f6c1eb87c1078e0d6c1ac87bb06ea0e4c3c583fd0a0a0f9419c89970a461914321864d0c1e182430b8d9706e6233406f82b115d9195e2d387ee87e70fcc57b46378c6e195c4f781771691195e0bd817513d518de5a389e902f22d122f4c49f133515f611480fa8adf0f6c215451f85a211a4473446782363a1a22fc4e109de081222ec759057e2962201c6c313f20172156c4a108990a8e114824d893e26d210dc1210809011603a8044838f020c4c9416b80de0ab20b4c22704c50246038884c811b085429680bc8027004c0468a6f036a29ca046c01302d62d5453b4013811a004c03b809114fa071c0b4409185f602420e3c2ff01230244542408d811a2ee4537816b95f6269c67c8b76811b29cc04689a702f605e40b58a6d026e29ba0b5c01300a6269c0bc816b14dd023653b81e7038e299c088801300be18646a085b31a7a071c5338111134e02344248a6b14e61d2412a86ec838f023442480b11772251a0dec2af0e7105a653d82cf0e71004e539801308cd04fe2b0824c802729cc5ef89a7027e06c40e781c7039a2a145388a7702d229fc17a801314f60ae40bd8a6d026e117c0de844f095e154c2468a8314fa24642018bf514f106f615189a68027004c09f81c714e2073c542846911ce147a009ca73027e06c40b48a7f037a29ec22e8012837b11a432b81bd1505004e53c89a714e629d409f81c714e2073453b817b14da05a453f829f04d60b6c10d80131b8d086e4d3844f0c6e02dc69b821b14cd05a60b485ef14f511764d3817b14da04dc48c4169934e05a4151ca730546371c5ba42a3934e04fc0e38a71039a29dc009c01314d505a609f81cf150a073453b81b114e605a422e8a7d170229e413582a288bb2a1413782a3889e0bfc5ef89a702f629b453a891914f20ad42f482a3150234dc05b8d410222299a09fca7317be269c424883d107604fc53f867114fa15bc53d82f704de05ec25f8a6d14ea2a142bf8d390afa07d40f781f70372113c22e8a7714ce13c40888d411a6e0a8c1b882af05760ad45418a8114f22c8429689b68adf04fc53f8849060a017209fca73134e212409f8a7b05e221642278463150a06e40bd8a6d14ea117c69c857d03ea12bc53b8a670aa60444541856f14fa0c3402e485994e6308c4d3413f88d204fa32bc2cb14f2269c5948c2a8b8f05040b642ad8372350209fc13f175506f618881bd0559086e5f681cd039e29dc5428111184106f6007827914fa255c75b8a71091a2a12009ca73037a2ce4034808d109205ec53a8a6d167604dc176821b002600cc42c8a79005e171a009c2ed011a004c00d8a790b8f171c32b8a7d05ee29ea10dc2550435216615782b5161a29ec54184691019086e04688490b0e16e410d86ed95f2222c534453984e2293a17ec109128502464d38a7302f2309c537408d801a1bb453d853914d2023417682fd05ee0244541408d811a316a048cb9f14f902365308a830122071c53881cf150a21645398bdf011a299c0e68a77022231ac30c85b300b62124535825502222cb41ff4c6b8a7229a41dc851f891a29f2048c53914d202440068005001620f441d816b02da117428f4c5d861a2e7e1dc82ea94c31bb453d808d06e2299a29cca7308ce2e7c5308c6b001614e462e4c81860e107c1ff4c6b8dda29ec17f8a85184e269a530c00b14c2073457d816a98d315842554a61973e29dc2318a610dda29ec54282ff18bb0234533810b00f221646994a6183ce2c5410d8a708ddb316c234800d055a0c1453f8bed011a299c17683111506044c42c86190b0200341b682a915020b2453c86ed134d14e60f3816e88cf2984537408d94e62984537800b0116023441e883b14ea07d40b784670a712e7e5cf8a6a98b729bc5dcca6114e5216662d81b1001605ac62d8859150a07145dc485998b606c4005885898b729bc0dd8a7103623166005818c98570bcc5f68d410b0a1bb209fc00f15ce2b3c53e8a8518b229bc09f8c2a8b4304242d04c59934e05dc5368139185712345384c2794e6073c2318c238afe2dd2610c2f5038a3502516c2ef063517a600d826b05fe0acc22782a30bd216245168a72982701a40194bf5856234ea5f9c5890ba618e23fac2710fe92fb60388a6a909321244d34b0d85fa29ec18082f9150a29f413c8d70909321245868a6e97d7051c0c64be9859a19025efc06f14d52ee657d8a76975711a40b64b9f80de29ca424c84914d52e261ed8366970b0b3439c4849934e21245bbca6d02f629ca424c9a700d2015c09b8cf50afe29ec2278463150a0bfc424891914f12dd60bd8a6c96e304740584b55836e29ca59dc2550c3216cc0f381f50436299c5348d3315f201e44454b39820a041c53381fd14ed2cb6204812e9653042453545a185e61682590c2b9057629fc20f8a80963b041c0db861896330b3c3fd4b0d82f229ca4a3ca7503ea29ba488c275122118d64368db08bdb01cc190445f94c229bc09b80730bda)) (q (ReplayFast.packedGroup 6 0x325c5714b358286120a596c5051b0105f60a6849b03b205f2589c3f1155a2c4c1e0499d9b7e130a1f9c22707b20fc454883f3151a0cbc19386c113392ca61e9868a87e70fc426c84d507e622c2265c607099639524fcc23d13f12c860c681cb039215920cccd630332188a58fc21119391e7e3c78e390f3d2c3e1f88562961b0fc42124b07856a2f4257fc22508a52bf618c8cc095bf0cd44734add82ea203a2bdc9f1147e104451d42378af608da4decadf137a05dc56e4af989fa0f6c5464af7856a2d9257ac29d00912bce07c88c31399231e1eb88c695e305dc583486189422182571c0fb0ada03da56bc38f11f12b0e5878c1f06de3092518ca291ad228c21c5c3db07152aee0e4835a953f0f7c1b44a8789fa3a9c1ab8a7492db2a1c4b640e3953e038c0708ad6953f004c06f8a9e952b12346044a87952a039406f8a86833317140cc42518ac60942557caaf183e06fc5f34aaf836606e45ff47e188221f8254ccafb06c92a2e1a1834100212a062b28406940b1a3c34c8a9311510bd617a8320810f021c59349d9964e20fc2264989842214644c449c9804e05624e3c32f098522ee15081668217040c0858b008fdb1fb4081810b15f91fb66af8af48b2b27244ec8105138d0436086810b020a044458f410d8b2a040c0868afe8b2b165457947e9861e0b923f0c2ef00e20bf46fe47d782322b023e4c3ed0fd91ac60a686b08f772aac5da819317610fbe1ea83ef07811d5607b8d0515011d460d98d408e8b08a434c47338ace185c1f18418843f08c410f471d9af63542331c957034d18560068009014d182e6e381d2843f03241e6821e8b8732ec41f403b80c600ea2e0c127183116b627682048a172b0466280d28a03049c54544e98a92151c140844c891f1c7c33f81270ddd0ef656183bc875b08c433143738e661d521adc4e309b613a42778bea8673022c5b8423591160f0a04bc29f06ea0e3c1c98739054a35c418888b3012e07841ad83ad091e141411a87450ea20dcc2e188ba846b07741ba838f07261ce415283111166025c0f08d7105520d6c1d6848f0a0a13cc1a382350fc20ce429186450b8210c423787d6846b0dd41c783930e720a9418888b31ae20d6c1d68505053e22ec321860906e608d43dd866286e70ce41f68372891f0dd439c82a5062222cc14f85050ad6148c32186e5190e1c7411a8d14875b138c2b1435b87261ce46b882a9054a0c4404b814503c20d6c14f8375072a11bc2478e0b03ba1cfc28983ac891f0e5454c435b871e0e543df4097812e0e3c1c98395054a2c34247850506ea13cc188805b1ae21fec0ee829f06b60eb471f818686b7025c1c78393072a2bec586848f067214141ba84f3055207742778347053e14041ad8367050a11bc3eb849708622812247c7bf05520dd4285846f1c16123a285c50b0f91123e1f2833903ba0a7c1b9860b0b8210c43e143ad86720f941b9860b0c1e17041d6848b091e30022b5c50506720f942d6450187da140419c85ac812f2c341c982a50e720c441c7809711661eca04bc39507261ce415482a5062222cc57d856b0fd20dd454c8c8907261ce4152831111660e543fd8d7115f615ac15487e91532016402a805b1166141457d837509de0d1c0c68abb123a2bdc57886df0c2a2abc04b810d0cc51856571802900860d9c1e3861501be1a42578c8b31576247457b84ef068e09445788097155e38fc5714af1821a040c5ae4ae390de19f40254abb95c612345784aaf957612345574af7966a12345a14a9991661ee23f4c7e906ea13bc1ad8367050a2a6423787e28ad70e4c1528739062222cc6b8838f09c62bdc2b587bb96421eea2d3c5a70fd12bde57d83930e720a9418888b3072a0e3c1ba84ef161a2be457b836706b62c861f487b295ef0a141488af695f3016402d86df04a12bde57c8af6961b0e4c1528311157a0aa257dc09b0146004257cc3e90fc62a643f44af78fba2a6432b4a73820629ca1adc3df06b5032e08180ca9077006c41d458d80e216320ccc4990331034600580d095db089c2ea4a7b80ae29ea536c2f71c0520f626b8a6c83fb07f441e4aa1833e33422d4cd250b51111609e844493bb01ac4ee4a8580c22e62195c397065523d606f88f493a308344e84a83893e29e2459c3d711652a0608b8d0c94ff01d444a48a989ee22a253ec49f035d1bc617686f081a3001406840f187ba03c253dc23f1d0129e611281ae94ef05540ac813910fd168e16387f2812f336c2d1809688cf0ee42334a7580563352539c0631541213e0c9884e94e300a41398296949b0464491475989c237122a9c1150aa6370a22ec45d0eb20aec15b82b31499117622e8a7105820af452b4a7198c20b0c525445d88ba318a537cd4b186929b626f84ed09ca1bb2535c1cd02e129a61388d2a8a23127c430442f8a260a84217816508ad07ae28881ea94cf084c6a2485787f2215a530c8c31c75097e11e825e949f010403b49f9844e35ca4f7c6f501610e361ed838d0dea3054412836293d7089c13349e9871e214a4dbc4f31bdd269e217845488a713ec698442d8a0a10b426f8e7708a5266e24f8cae8c270f6c3094997848632924c9ce211ca9117622e8c748357390c0d54947844a097a438c8710781081e54d885e840b081410381cd0b8d250e0e68172869b13dc1a649278a0e) (ReplayFast.packedGroup 6 0x195c1f285a6948f127422649d7850e1ea21c5c38b131926a6225848282b7056c4d4492b93ae24ac15a82bf18a1275e6258a43057231224e2cae915d60ad457749c1857e0ae460849bb938227124dcc9b902ea26ea4b6c49d086e11320adc96d02ee056a495ca450562291a31ec63d162d1e5e495879693a72c4c50947d793a61f5c4eb89d4942b285c1598a14962f30dc6218a3c96272f0415c8bc494a329446d18a5a941b34746908d6114192c3e5068ba705722e82583c29308b92a561f28cdc94df08fc2b9438b94de05e41c54a6f97ca2a546074a1994de286415b8a1694df0aec1618bd6943729bc50d4a2594362f6415c8be0943f301c60282b5144907060dd81c303822fda502ca05143d2a5e232885894fb22240bc8a6f97a60ad45ec4a0b9412282c1588a06943f286450a82b1142d281650282bf05722f3a502cb0717ad27ee00b80150025260e5d68983176d249e51482b11455239e034812e8faf0afc15a8b168f230dd416082bb111205ec5cd460794de181c6178a3a8c7b18f451d82b7146d18f615d8d78850713b41414621901a24bc7164601829a06622ffc5ff0c01181e6a182b11469133e02d8d54887b13dc31e8621050e10f426786068ee3381c4fd47618a660f6422940a585220294463475d8eba37d43b3472599521a3a187cb430a3a0f541f88b0f10e20c3c1728b13001a034a38fc51d161d1c46668804714f9073e0e78564846708cc37146e78a0a149222ac433094a115236bc4fb152e19f64af80028bab175402e46058a6a2812293c4e303962aec2b244d18a92151c3b0441387021e421c5ca391482123450f42338dd608cc28385250c86172c3738e1284b70dec1bf8710846708cc12d870907a6338a12dc70904b608cc4af85070ee21bda12dc7090466141c24b82498e763602119c6eb046609241c585070a4a193c2ed84d10dae126412d892708261c7a268c507092e10c4647837f0d51092612480f11a0a1c22124c2330dd613441248507092e32345e8892689a3239c124c5270d5508ce119838b0a4208541198ce906ea028406242338a420854119838f07b603c467c892709a209245a387b489a3141c29286450c3a190c27981df09a108ce38486eb19ea141c2928643190e2ffc6678bff0142141c2928643190e1c943eb82851cb619f44638707066639a4119860519820ac4380438b8716341e1c086f69a0b0e3c28384970e4a249c142871717e933e624b870899d333a467ace4519c533a61bf87bc99c7125c49348e78a0e149432284f308621c94142867d0666239a3ebc5070e4a0cdc14288c689a71f5c27844d1886210f426884d299b7001405848af86763b244574cd5954e130a04ec0a5013a22d2669c171154e0982657c3df08fa32ba601c1791805334624f805306b606a2667c72b04661c7a666c3d11cc9330e0a686a08d6b126435a4bff8a6214422b5c2a10ad50f261e48690906f018441b4b1d844a3a8a17ac07305e915ae1bf856a909f018442747d789c61f5a068c00d01a10ce60fc8338906f008441b477b80de2c72048c1090121026604c877a8ee31dc43814bf58cee0f343824aad97ea0b9402c88f717fd1f5e27787d7155915e61c085788afb02841ef857c9637030c58d8b708f6b1ed434a46d786fe1b5a502ca93140a32a61e687a687930f243494abf957e1a5a1e9c67707a61c0a610c3070612094258dc0c50102030a3eec3e90fb92a3e08f811d0acd1d4e28385030ea51cde112849f184203e2394c7370e511d8e1fd88b282b7056c3b18a8f16351f3e66687aa8ecb32a43e7474d8ac2098a3a1c74d070a1d0a39ec49d09f6330a39dce7d0e0d0f3e39e83cf0e751a6e34d83d30f611a1e3b283d30d0d33361e986948aa70c042a94ccb8e760f4c3424cc7824e096a1dec3d50779331661081a8877b137c1de4caf8e62000a63acbf511951afe24c86be8faf0fc43eb856698d701d40d647b5879a1ed2614c3d50469092612483731851149e0c0852698c7090c28e83db16860e3c20143bd89d60fc41de8b0e98c308a42294c5b959e20542b14c3592ae06a2101c51d041a080a2f3c0270bcd30ae0fa80bc984f047c1054243848612d46524c2587ba330a5bfce2307c62dfa611c0531129097612e854a84770a3c72d40af841a08ec05782009843194c0d6441987d2106260cc43715f52d0e28e82451685223e20c888f199930261ea854a82af003c00481569803151474a445f88be171a3eec7c90fb92ffe457830d17eb0cec1eb8bed846a020c1e14bdf80a239ea5e8cdaf07a21aa25dcc24504860c925d5c4fd0a660cec2784b9f817a07cc0624325864a0cb402e40f7804e03da5ccc24300b92e061388d7096ef101408d83c2939306a44e481ac843b08741b14b758d9618b20d5c33b03552ca6090805c87db0fb46a84b0d934a0c546e6478387aa2c320d5c4fd0a6606aa3c0c23b00b903a63c1868a81cf2ca43c0401f81ce007c074479186f61e022bcc37b0f210f9e1f3857896df0fec4688119115d1dfe27e877e96cb0fdc21244938302124a5aec23d16ab08341324b498c3618942494b4787b62c323c1c3cd0f051e1634583d10f092d160908e61048d2d0e1fb856696770fd41fb8b39847e3a8254fc285153d2b8e597829693d32a6c42c40f187be03c44f480a1071e2a7c21584250052))))) (q (q (q (ReplayFast.packedGroup 6 0xc41d683e3084e11f453f85c30cc61b8406943c59c9a0f143438abf0d36129475843c5850a148c32286031a5d03fe01884a1186a03fc1d084a1089a137c27684a1003e06a4461876b141903fe01884a1035e291444a40d3917e19e4063815a806311f401885210f1a388470d8e64806300c400f830f078a03fc28280d2878b148430283879c423992018c47d0061034e3928d8080630f3c1f7801f093a1134290878d107a39341ce843509d6034c1c3845d1b7e04b47088869078a23dc0188ebd11690fbe72680650a420fbc302838701fe36021c3c5210c0a13741c343ef893a13ec22943cf87de0a1403285210f1a14a432785db1c420f3a1f7c49d050a019427d8e4d08260fbc229c22b15d10fbe29186450c061b1a1e7ce1b0c62132c34e438580b6339a1a5c2a103f334a43138a08813b13ac04e877c83b713ac27285ac80cb11f403240ad841a251a032c01f16ba019204dcc7511961c5c1398aac80cb1484001801f03f2019400f80ad03b60dd41a5809b1c5231d45c689b686970dfc1c0879c8137026c36441db841a076a056c01f015a089c69340ad8a4201943c6801f00ca0dd41068d270a8e1524215842501860c1c44080ad17320a044ec80c485bf148400142ad9d4e2762130c35f0189092655b8ab1077d0306739896c80cb11bc29080c1055a007c03281f9841a35120edc9d107b60e3c3098b6d060e076c5cc8ab10e2d019600f8b5d0182007c124826700ca14f40fc826504c2081629e84fb148e134427584ed016a0812130c4fb06ba0d3c05d8441103107e6060801f0492019426f8a4706ba3b1413241c9880a21a46f44065803e03041248e2904ce15244e881db093a07243fc825318ea02641fe806483b70e3c3098b6d18ea3752032ceaf181a2ad45f88c3d1682311403281b305f2043c2e441c98312324413040d38d7e1e12060c521003e0304124822704be000a060c01f0182128411281a9041a0e8446189468183148400f824903920e745ae80c109f6291c27584e509da137c10281f904c90306290801f049207241ce89d11976034c2e182851c36393429180c10c8a180c0fc81db0d8d07e66768a0c83b70b7c32b8333069639520e4c521039212740fc844d086e0e1411281da870b13ec00f81f9089a13b426f84e509d6092410280ad03f2113427284df09f613ac00f84ed0492081421b843516aa2cdc11e87f9070a02d45064385806200420fcc52103f2072611381c883f3127473981f9044a1dbc0d441f9803e2d742e1849d003e29141c28e41095a083465d84fb04ca02ec0fc81ff08821eda1c2c5c3093a007c1068cbb13a2099405d80d3047221146ff83ee8493083400fc521003e092411982ad844e32ba124c385003e08cc11384fb0a4212741d08aeb04920ab407c4249849211bc1c283cf0d661d0a124c01f0a4209241148caf046609241d08af28493007c1198249044e114a273ca7b0311114e2908cae84930e142838e210491077e28385250c8a173c0ef86a2871314843694385803e14840e4822704650ab63698a7b0319072624e86d6803f007c38181c9003e0e841198af31c41072600f837b07a63992064c3851999007e23e86e3003e29e411980c9039211bc12686f70e1615ac38241c9803e03242508233044a1bec23780f90e422c540b28a0d0c7e23741ac844d054220f469640c9803e0324710846f0dfa140c7228d808193007c71085290c8a3914051c4f30c59026e1c486be803f11f41ed823309f6007c11284a108a62ba427282e9055a013c0d48cfd039222542ba401f8466184c1c78b6d1b7e0c1c2738c751706024c051809b116a291c2828bf51a0e08cc29185f50c8a19b435385b10192007a5cacb95147a05ec6064b99884a344413246fd8dfa0e243904b8d870203a25b0c3e319b91ece3d9862c94f30dfc53c4a938a9206ba53cc3810df51e163c28e64933b046c02e47d3835220a4029818c8edf29e4611818c8da711f4001469d8ede1b4c34e8cc70fa51fe60258bcd13391b1e54986c589321b146d086c6869714d41a586c4870f1a6c3678e5481ff1afc1c386c481f71fe45c6404981f603fc0138048969312fc22e4b4789e205246414b45848a2e6258bc65110fd270665b85729287151c26183290905189e6948d6b142d153e2a78626924f12fc03b86d084472d246b141df83be088a2eac49f0ba91d0e3a18e6490ab12c423b8eb28fb714c40a38b208f73215459044b9847e12e23a1c7431b011d5e24f8053039233121e6c699079a1ee2192c23f04820c9471f45138a26143c3ab45f5941a2c542fa47d98fb6270449346738ce60f4436c47a585421e923cfcbed05ca39e402c88f7077d1e3e3ec82a10f1d111e143879e839f151c45a844c830b38b45a28cc88027111c0c2801282e705cc4a181ce962719242154af79c1a109a08ccc911a26159206bc0d70232046c2b34a939caa1c9654987248f6f09d462347ad96861b421e5c7ad07961eda3a1c5030a0e1d0a524ce5118e929165e689c693e727cc5b082bf15ed290e5218a451491290e6248a4305763132577c6db1bf1291616082b31489012607f804900a2036a141c4ef05052bae2998d0e8fab01646fc428795d61f5414387c295d70a1c3d74ae98a6630223d9c3cd07a21eca524ca49056a314a3f1cd950fc5195e73583be8b4f) (q (ReplayFast.packedGroup 6 0x13ae00d803313fa01a45a744e99cfe329a272c7dd0fc5117e22f84e509d205d46b6862689d328241b789ca89cb34a40bd81791605134e42f8c5a88bf117c1b78b0515e2273a268ca2317fa0ad45fc44cb9992213471644c98f22117c1598a28897732dc75c44ad80a620ca248c45d0a561bb2244cab91742065c60d4487856e28ba22fc627170d114e5358aa7199110de28c852e886b20344978562817f02fc5c740e38c8224bc26140138026059c15880e3164a038c2b88ac8885b298c52882b9057e319220cc4a1086e053c2264147994e051a201c33b0a6613f47218e5687e705b473f85c6879f04dc1e7425f844a097a100c51909f2117c10043ef938a26ea1f6cb0d07fe269219ac33516c1051e0a381a887a71e943f8414183c214740a080d0879f3adc26143cb87be02844b743c980ae016425d40c7818e26121d1c00f1c010e1e47e81690f062cea192c3a30a4210ec1c380a5077a05a411f82410792146c2ae832509050f2624f85731c7604e45904387814a052c38783871af90f1621d83bd82aa02921d7c5dd1bf90e8e3718507071f03240a58525070f191430e8d628193007c064870886f71f4c0d740c9870e0dec064838f092e1c3c298870f0a3a0e8c5fa8b2c86f7032424b83af136d03261bd86770e061c1c24b80c886f70e3c29083bd078a0dec34d43c58e06125c45443bd87a6125c4db43af878a2fd21d1c4fd06760ef4269438f814a08ca1c4c4f31c5613244b34317828a149a133c3d7115d0816298877e8407376c28541fd96ca100a0efccf7062d07161ea842a826707142a940ff80e21682068c23d0405031e15a897a814b04cc06889f9003e04cc0688521014a127c5768169048208fc3688573064a146c24140a5803e034405282270d9614143718d810e76077c0638740814b04cc06889f9003e04cc0688521014a089c3a68388814b089c1ee83f30a6207f4120823f071e146c1d78abd04ce03fc44e8205114e130c05286f70526247464b853f10b2278c0ee438f840a120a1c4c22717162a420fec14303f90b7e11e89cc81a304cc0688521003e0b7c3848387892e0d8e7228b2c85bf089416f84b10e9a21ec24142df893e38fc4e3832706521b0459a40d18a0a0342102c3291802130a0fec94304c503460688e370d4507763ec8a0502f205d450541cf86ea2a7a0bfc831129205ec47841338e1e073c1128d2701f205fc6be86450b9e04cc37141cf8e1e03443518d7d0c8a18744f340d38a42120a068c01f0e1102fe50182b5172102960508b82813b275c3de4065953631f2018c2290ec1007e237847d003e077401880650a6214441d08229093a147459081a880cb1274018820500ca02742264065840a0a440698031003e077428e8521195e0294121818900ca127427d80d106ea214c27584ef017d0346102803101a6007c0ee851d0a4232bc0528e21066e399205fc0a1048614742988b4709e20d3c3b689c11c1e07f40f880be814b034405288b5039e2eac14686de840b034c29081e98f1a1cec1c341dd85be00c2069c0d312be00c2069c0d301e200c207fc3dd1162227421540d380621274069801f0a3a0e8412183dd01fe11340b68af709da1474361824316860174201876b0cca271a07fc03101a60f7427d849d003e14745a180ff0d86090c2988c6109e60a1465d80db0ba221740ee805d08060dd429486450c061b1431681e90a060f2a0f4c5290c8a180c362862f1b020f2c2198dcf03d2128c4e341e989220e8c19a87a681ff0fc445840d3871200c61b183cf003e00c407f849d03d21474069809b136a0ba44d5820483d307a41b1c47d079e29e20f4c3cf01fe007c12180310a52193c2ed864d0c2e125428e806509320e3c0f482e912da11340c6843515f613440d442e985220a341a782e883d3125401881e907910ba628e853109f61b7c22084f083d3007c01880ff08fa0f3c04d851d092a090c03285290c9a185c32785db09320e3c1f68549051a0a4432186090a621b7c1b1833303d21a443498697152a1a2a0f4c01f00ca1474294864d0c2e193c2ed8499071e026c298849504860fb42a4828d05221b7c1b1835709d6035c17481e9187a257424481a117e107a600f851d01ae13ec28e853103d206846158b4686c713ec2788c1906c50fb629884fb0e6206a41a98bea871f1ad41c7866e879f03fc0188c63003d034e27985291cca034c322438f911e1b2207fc47d01fe0e3c53c43c9889a25b4275843515310e3e07f847d071e0e043c5438f806211f472683db01fe0dd403283c91af903fe3878e4d0a46193430b864b0c5611f4032838f01fe1d721c7ce4d00620f6c23e8065071e148c1e4c643190e192c315871d0eb90f161c7809a875b2bec46340d38f660f22018c70301a6007c29080311c320dee187860480630dec01880d3094214a432286430c06182419a8d2f050a11f422686f70e162d8421640d381a6096c726806501a6149432686170dd61c3c07fc707083219da069ce4d00ca034c2928643190e03fc1d687a70e2a0fb41e243ad86ea0f541d6871d078b11f430643ad88fa15e207fc37b01a7393406980650dd6148c3218c870e0a0fb438740d381fe393403280d309d2031c1e985230c8a173c72a86eb0e1e08c445f848719e1034e03283c501fe152472685230c8a173c03286eb0f62) (ReplayFast.packedGroup 6 0x177409d8019178a014404780d51bbe03fa086c08b177e0ecc09e8a1309d616042ee813b169600645e2805101c204345988bc3011e03541cf8db0827704ec59880dd01162efc00c8b4b01620ecc09e805f142613ac00d85810b0e1e8410b85b900ff04ac5d9840904aa32dc5de839f0672033403f8b08827703740458bbf00322d2c05884e309de0ecc09e8bc500be014c47f8a1309d621042c28aa902d601045d981df18822ebc5e182ef0ea1022e0458a128163041c0828bbd06722c22045c08b0162030a086c0e50be102c65a58dd71782088c014801912a604ec48a408b969600641d9813d178a017c19c8bbd01162b8406280171bae00cc5e0858105e21dec5d9408b8032014404580b103c20ce45de8b4b027a2f1405a8c6f178e2f0c177813d178a04345d940ff873e36c45e1401988c22efc1458bc7142617cc5548b4b027a2f1420a8bb301fe0ecc02f805111fe240432b8bc105e207145e581b905ea0dbc38985f71612005c00c877b0c3237045708b73177a040c04081ff166209d453a83b7038d071609e8bc50cae2f04178828b178e284c5a58bb301fe01540868bbd0ac231a40e2821a821b1dec086465788c22efc02a87f488c30a2c5e38a13169604f45e28415176603fc1d9816b09d616242e982f50a0e2f2c5e1827908c220522f9cb4b142600541458bc701fe0ecc09e8bc5082a304c2c185891a9a174c1d9813d178a017c028813500720c6c57082ef0be517c61348ae0875f2f0c1cf82ef075e36c22f6c0e1073e1f0459842239552284c00a813d178a0bc41d9805f0446163c2f885fb0636102465b839f00be014409a803914da195a145c0ff051605ac5df83b305ae1bda13fc44b12a505ae5098bc10766017c00d80330b0216242c285d3027a2f145a58bb305e20ecc02f88ff1202297c1908bc30812119c59881030ef605ac3a88bbd179609fc5d7438987121622145c0ff00aa23fc480828a8bc3297c5e1428b85a22a5c40640ff81fe2f2409e8bc508222d2a07fcbc901fe09bc55442238766088a137ca1316960ecc09e8bc50c7217ec111c585150903fe2f68bc117920ecc09e8bc517662d2c3498223179606e407f4223978609bc5a58bb3142604f45e28bc90766128c111869d177d088e00d85070bf61f840bd85e10366088c145469d96962ecc09e8bc507661a7433c8bae8d3b00a44a9819f1b6d1a4e09e8bc505e60ecc02f8321169604f45e28091176601540dc81b317962ebc172800f039517b65e485ed0d262f0c13c8bb303721fa45e54693827a2f1417986930bf6178434e8bb28d4f1114554469d837206cc5098bcb076614e45df801b04da0a2c0bd82228d270ecc09e8bc500be0c6a2f6c13d178a2f241798bb30bda2d2c09e8bc5012302442fb45ed876604f42f68bc4876704f45e28055055e0ecc5e382bd056e2efc6c48bc08caf2b842f9c26917850ece1d980550be6225c5df45f3827a2f1422cc2bf14250ece09e89d284ff2aec13f84590cc904f609e84bf179509a606e80e11662020c6cf415786e202d4584413d942601d4554801500be04f4134898f006609a45e082ff0cae2f245d981b91696017c2c081570c32040c598426987662f1c32b8bc9083e2ecc0dc805500a20b3440682a519021ce45ef844f04d20e7c5e1854d05f60b8468185f28caf2d2c084807515520c045d981b9027a2efc6508585088a263c4a98b190496063c4d14445950a284a1d9c13d177e2ecc0dc8a1300ea2aa400a8b4b00be0b04609858107662f2418081090c310ece03a8aa9169604f45df8a13002a0b0460981571662038441b41578b0635342c08bb30372284c03a8aa9002a2d2c02f81570ef618645de81051612022401c80dd1265055e17f82fb178231045e1413d976606e45098075155200545a5805f11fe240459e8bc105fe055c5e382bb182616043bd8619177a0424081810517922cc45848953018a02240288dc1067207fc4888275027a329c54383b71cfd055e59e8bc105fe2ecc0dc807515522d2c02f82d30766326c6a68953005e112c14b8157031e1c6c570835d0cad0ece5a5805111fe24040848107020604145e48bbd16622c24640890d07660edc40c80b5110225bc22289528bb31454716882d0ac904362fb8db88217042c3f6810d165634e459f45cf9346196c1a2449b8bb2126a0afc5cf02bd1a461e3853516fe1552345c3791a911a1e4918dd9150116a62d4804e898b13142a54679836603fa337c0690cb119b639e84828cc72c1c37b450389e611f423785030d7e35fa32bc44b052518fe13687ef1d1e00e2313c3071651181650c8a248c0716d42d5807f019a17d61cf83fc8ba3179c0a9409f813e1aba2e1c46f179915d62ba89468b632c3c4f082c3056e28222d6c9ad136205d44d745038a4a35f428145a192561f6412a89f2843f1be438086e9043e19d2281c5030f4515d64e682148ae305440a7801089db01ec6c744cb9cea1eba25bc2f71a810e262e984ec8547330c37741cf896e132a0a6c0a101e2053415180f101420cdc24b81ce829b10ec365814d06ea232c19b81ce829b10ec365814d12d5073e1c481cf1cc905360a686a28ad70c9411945538fca05943a3454794fe106229ec9e90549149e2838dfb1b61144632f8918848f014c02882468a171184497450785de18ea276c2b10639))) (q (ReplayFast.packedGroup 6 0x107c5e48157178103b61cb800080730004204812e805b240447f8001005a2aa400c802515e900b600080dd00722efc5098b4b005a2f1407f80f2805b00b459880ed1696284c01c8bbf00020f74480810d178e0d7416980f4821b018406e840900322cf45e082bb150a160c2c38d4d0b7204ac476810717922ef41838a4d175e213c5d9402d9696284c01c8bbf005a00042048a730b6e161454282af01fe04345e382bb178210042378a68821b00041ae841f0dba2f2405a827116120dc45e040ff87ba10ac5488dd713a503d646e829281172f2c0dc8bb2807300e40318b4a8073000401c8b09004203742048b4b020a20740458bb2807303fc01c8a1301df2cc4000840905822a142c385b901d729cc5a5403981ba00e45e082b3004200dc50940399696008406e80010812006401c85910b7204ac084810717922ef41888c41149a20444c64037950a01844014001806e037407782af00022aa45098bb30116366a000c03701d6000201bc0191052284c5548001006e03bc1578019150a01842c282d9059e2f1c5e0836b1792130425f8bb3179606e417f8d41020219c40e482431bf100de07a803701ff02d45e340eb804a24843ca88ff12021e6201bc0f5142600dc5df8bc304da000407782af059e2f0417b80eb15522a142c0836b0bba2f241708307023e21b2075cbc301de00041678bc105ee00dc5df801901ea284c00d82af01fe03740758b4b166201a4609883b020616045e48619060e047c0d8805c81ff009407f894b01eb00040778b0905b20b3c5e3836f178100de00082d501dd00065e280f5178e04f45e28b4b00e2088c5e480f501de0abc509800103fe2aa454280f30186162408f85d304d228b45e1400194262f145a5807101ea2f1c07782af01ba03cc55480eb1662040c3fb85b90b0e00dc5b98001018503ce0388a850b0635344944001810203745098223179204345df80f5178e2f1407782af01fe006447f890101d603cc1048b3102061fdc2db85b50b0a16ac6098001019a0e7c655844b1542055427489c884472d2c5e280f5178e103407782af03c3284c048c639021217f404885b911ce075e0eb8bb2821b03d45e38bc5021a2f2420682f3142604be4fe85890ba618ea086cb4b050a03d45e38bc501de23fc4808415025e2c2408f8a1305b627f465a85810b0e0e7c2ee88250b72149c0868bc3166209e457383b514e632b455480250dbd04be5e280f5178e105403880ef055e04bc0f08b310106046c6ef83af01a9078609781e1178a03d45e3841514e62aa40ffc019105107865e280ef01ea2f1c20a8071055e0c8c2de412f820a2f1407a8bc701fe03743fb85b70b6a34f42d58d4d06de102c5e08aa9062203ac59886030e9216fc64e839f07fe04845de8da5045e36b207ac0ef01ea0b445e0410d8622119c08d8635178503d607782d716962f14509807101de0abc5df89fd0b12174c18e40ef969603bc00c812f01fe185405a8b0901ea1fec5e083711d722f2207aca13021a2efc5e28459177e2f144fe85890ba601a418e8bc10e721782077ca1303c204345df80dd01de2f1407a8841155103d600c890101e603ac07a40ef83c200644808a1300d203bc0ff80f301eb03d42f4865c83ff04345df8a130036037400c8aa90072163c2c28a850fe6263a077c8ff120203bc07687e683c304bc07f839c825f2f1c07f878d021a2efc64e812f03fe2f141fe839f142627f42c085dd1b622f0c18686db080904be5e48bc706d611d45e082ab0a5e016428c8df8821b04bc5e081e1178e04340f080ff178e1e3421b8aee83ff327436d886883c303fc1ce81df88f60a4a0e3c27f0905071615d8a12825f03fc016866081ff04bc07f80c2833f0db44028bc882d727f42c485d30a0e04ea07fc12f178e03fc5e2816b030f0b0c509416b825e2f1c07f8bc502d6061c5e081c5179210340508739033d071640487171969067e5e18bc911661e4c70489be830f04bc5e380ff178a0adc0b58b4b082a1bea0b5c12f178e03fc5e2816b177e1c5c16d8a1313fa16242e9813d0a0e32e45e1416b855e04bc5e380ff178a00641ab82cb14262f040b58aa90f9620a20b5ca850b12174c0a2c58d169504f620a8b4a82771ce45e1412f87260d745df80ff178a0d1c0978bc10e72284c5e182bf003627f413685de825f0d745df80ff178a0d1c158826b1426006c2ef89fc81ff006407f87f31d722f045e4815717922f041b58bc681ff04bc5df80ff178609b41a38019055e02844148aa900420a242f18589088903fe00c830306621e6c181812f06ea1c5c65c8bc106de03fc584412f85aa00642d18bc106ba2f1c75c810d86d62f2207fc36b19662f22058cb3d1781022e0c78193032e2ebc3358b7280ff019c56580388033022c5548bb300a22f245a5813d178a0ecc33c8baf0032067c4a940198032014c03f408b80a209bc5e4407f828a061a028c019076604f402f8b4b0162022c5df8a1309d6006c2c08587042e16e40288b3101fe01fc3d040ff81162efc1d9813d142613ac2c485d30b0e16e400c8b4b01622f1402f8bb301fe32dc20482f5025e2f2c12a8c69177903fe0868aa91696014459880df15c20064042808b177e05ac1d9813d142613ac2c085dd02762f141cf8db1178609e456980970e2d01460458bbf076604f450984eb0b02) (q (ReplayFast.packedGroup 6 0x296c17c8a548153300c51940978462322c25284970e1611bc38440958d621caa048c09f11c5022e6d780838d52049c1514081824e22b4294822d0e66193203fc02f052e0e44508406d85421a32031ca4102f2303a01cc7771481008e1658cee803b05c428d8c9280332b3c54d8e84802f059439f400180022d2a00ac315027d000600a8017178a1044038803917860be4084859900462efc00c801d00022e040454001802e274c2c28017178a01c40008ae11d56284a00ec017002a2f14208807100722f0c2fd8c9e8033005400b8bc5082200e45e1801901022efa00cc2af002e00745548015178a1044084800115c20064509807f012d008e01c8bc3002a005c5e284110101005e00a810900722f0c0008ae1002e2efc011808300da018c15782cd14262f0403480330b0a12da031c083002a00e45e1800115c202445548063026a0bf42c54091802e02445e0898f010600045708017177e008c00a810900722f0c04a84b70b0a00cc5094091803223fc48087fb001224843f980470ada3562036c0391786005c5df801505f20424041806d178d020e25f808a802f000405d80171426020c5988069012200e45e1801505f2042459e8bc1054202a43378d7707d2184425f84af179502a608b801903620174184808a8107284c034800115c2024401c8bc3002a0be408483a911ea16bc10b84a70b66075c094401781062cc40548117142600e45e1801500022b8400c801700d200cc2c085e505fa06c402e8309060a2f2c5e084a917c502a600a8b0906e202c2041c01500722f0c0008ae10752020a04bc0171826355c6f1409180022b8406e80e514fe2aa203fc0dd112901b650982c100d2342c075401580fe2f2400a809113a62f24036801911a502460488bc8803b000457080e5003902560348a12812301b437b4081805a284a036c2d705b22efc00a8bc1178a01c4509803b871227f200ac039178600646eb8bbf00762f140388015055e284c4fe85890ba6297a00ac019000200ec6eb8311054a09ec0368b89002901b6406847500d901f65bb83fc80db0c44152827b00120064000803b1bae0e74463877d07fe011c08d8aa90262007201dc311083e34fa01ccb4b00da2efc01d8bc500720c2c1868bc117920ac420881e08073020401d8bc516960004570807d00722f0465c8c41073e2cc4041c0cb142500e6509803b178a01f40408b4b00022b8401c840908ce0254598403980762f140368bbf13fa161c2dc82f101022d2c038800115c2006401c805d0362020c59883b905cd020e08180df0cdd02065a5803b178a01b45df8bc90822284c15f809080fb01b45df82af05621ce45e0403b969601fc5c2803a80db00045708081155201b400e80e5169501b603f807d00d9020603f82d700520064023886f04e6240414a886114e100361dc811b18ba003406d407f80020312033c331006f0f6c149401d806e2f1c5e2800115c200740338bc305de061c03f406780ce06f45e28b4b01e6284a033c037178e2f140008ae1003a2f0415b82f100fd00de0008ae1003a284c033803680fb0b2439c4067978a284c4208bbf00ce23fc48082af13a606f413886f11252164c2e9831f081233bc232845b08ea09c41ce834f012e13c2036cb4b0077284c01d8bc100022b84034806d0b0e16e403e80dd01ca2aa445c83b917920dc44408b0880fb0c0c00c807d05b20cc203ec409083e04ac0848bc880db01a40008ae1002e00cc4c7827305c60eec43c8952807700045708b3100fa037c0818a13002e01a403685b70b6a16142d58033019a00ec4c7406d942601a40008ae11662040c06f837506060c6416e80190256102419882af0aae032a01dc39f05c500565e2801504e20b2c39c8bc319de284c0368409193e17e46a6803b155200a46b2403b80022b8409a8b4a80730004570811f02362c245a58b3101be199a016c9fd02c6141a00acbbf178a102450989fd02d616242e98507178611dc5734001800200b400a80a91612020401c8bc50ade284c01d80ec8073020c5e0830501860a940418bc100720054016800104f623e430a40c386520002054c0a9002a030a076cad3155103ae00d8c12810700545e38039177e0acc016801910522aa40418bc301d62c245098837150a16041b585dd179229b45a5811f0bd903ae00a836f178d020e00c802d10522aa400a8bc701d600545e38039177e00b4509836b17922384077406181062c9a01cc015178e00b4000840900722f040308bc514fe2aa40768a13150a161c1b5836f0b722f24584811f169629cc47b8b3081db00e45e08015038a2f1a075c36f1611018601c8bc1002a2f1c0168019056e01842fd858510521a9a030c039178200540a28bc68073284c01c8b3d178900e607f8aa9007200ee00a8bc705862a142c485d30b0e16e4030802d0002102418d82f305de2f245e18ddf01d62cc201cc271059602045848015033e2f1a00ac0f501da00543ff8bbe802b000450980ff155200540308039178a107c5a58bc9021204345e182f904da04bc598813b0432164c01d859e8277020c5e1802d05c20e7c06c403b807607545d9412f81c218fa086c0f501da1ce201cc0ed01ea284c01c82ef027503fe00c802d105103d65098bc101ea2f144e982f100722efc036802d0002102400c8895155220e454240f58002) (ReplayFast.packedGroup 6 0xf540198233061e013c212837501be3884726846f09e6148c322864b0c56018434d862c80c336046fa8abe809f000c0198233061e11bc01684f307c6393429286450c86321c027862d09321b3c43a8646809f1a6c2aa8abe806711f4237802d000600cc1f183f11c9a104c291804f0c861a6c55f8c870aa900ce00183d5003e196c4d1803318521384016846f084a21c457b83751c9a2744291864b0c56018426e870e80c31a6c6658455157d013e38786311912126443a403380060f5473c8e11084d00b6001833b15ae006e225801e8007000c237804f0dee0a8438540038006006c027846f093a1904261401b809e142a001c00300360bb41738033097e219406782ef18ed006e23d846f00361f14075804f0006018425f802d08521e2403787d9010e10b43038a05011202dc05c8179036a05944ea8ad51385021e237857707423ada037c44b1ce63adc0fc4061893a130c23d846f00361f1402780031b9600b4030806f182e307460f87890112021c4ab8bb51a5205940e1844b180e350444480b71a7a02e458584ed15c9021e60f848d17cd01be0308dcb08de01bc5b18b6b02f22d344ab848d16a101be030801b08de11ec001806f02f605e45d18bdb187233cc6e3820d18aa09543b4406f80c2372c075847b003611bc204808900de021c0bc8bd4810f255c5fd89db0b72239c0bd8255173a33cc627406f8f8a10240bd817900de2e945ee8c3b19e6371c10680e70ed101be0dc866f0a1e122c24284570a9e1eba030c02d1b9603ac2378003081227d452d8a5d14aa28ac04481b9091a28844ab81f908960184525402d810e27d40378a2a8037000c0588e41005a12fc019801b010f01ac0348b52806700cc17c830118e500ce63882fb18f5006e00f80b108de000c204801b010e2da45ed8c1d19e6315408382550ef616cc473401b803e390401680b10812000c22584bf01ea006c01980891ab500ce0bc80330386307a044c109021e04540898b2316b62c0404481d0806718640bc85810b662d4c01988e7180e222412980b9016e08cc5728b0b03ce2b52043c4090006007c22580b11c8200b425f80f50886052c35e80eb08de11ec24e84fb01ee255c2bf8dc719e62abc02b824316aa1b4c32880cd03ea07bc0fb84f1010e321405e816702161084115866f031e2a741258b5281ef2f545a68bb517ba04240dc889b0cde16cc06e88e70ca207641258aaa81eb317c6328c1116be319c03781090372226c2d988e704aa31246168d391ae900b672080b1003e112c001849d081203d42618577005a35d4608402d93ba033c0168d8513fa0afc41c402d97aa00b45eb40f598ca31c40168c768163127471a80030162295400f8a5b13ea12742048a2b00de03d452b84c30aee0c7c50b85f7036a0bf207ac01f14aa27d403780030162296c084844b149603ac20484bf14ba06e4030c06101ba1962030c1090ca226cc0108821025e270c03089e481d7000c30940cd956630cc5ac8c3917de301c61682f902122492028c5310ace0ce427840178f8a005c000404f90f6000e24e846f00a20fdc1e48003083e130a001c47b00a20fdc3698ddd0242013c06689cd08de0f2408f805708fa203400183e3093a13ec261841d193203ac00f82330c8e112c2bf86bb187e0d842bc40eb879a1f143a287691586039c1e982a10f2d039e5b5825518ad0146028849d01e90146237847d08f6033424e80e7098612d4368855b0ac2273402880eb0a9210ac5b68531101a377427d83f30ed6078c07b801f02071f1407fc34b0f1103de22582830ae103ae27d849d019a11f423784c30ab614c414e880d151a2be420d86f70a62127407587b9035903ae23e84fb007e2d24225871110b901461198215154e014400b87c481cf033423d853109f6107c20e80e7133603aa07ac8d91baa130a066c47b0e1a033423780f508de03341e3800307c608cc32380f71c9a1b3c6c040f7803e03341ee8e25083a0fd41fb824300ee0172066cddd0a4203dc36984ab009616a446e80cd045503de066823308de007c24e84fb0a620fd41fb8a8d01ce090c28e842b00ba15fc07b8665098503de4d1865b01b61dac11584ef0dbe29d407b40cd88de007c24e84fb0cd6033429883f507ee309471280ff065e01da07fc6d10d8201746e6860a819b11bc06683c911b103d624e8549083a098c00a84c28007128c6ee849d0986271c2378327083a000c0818aff01de007c33580ff019b127423e801f0896130c20e8ddd064e040c57f846f019a11ec336841f021a015c2bf81170f1603d4396411797ea38844db410d893a3a5c26141038a62344402740ff87ee039c360860b113903be23d870c81db1294397400389461274261841f08f6000c075c21515dd033606689a310b5000e251849d08f6130c20e841f064e11bc23e8ddd07c613ec073800301da101c02b8121023e131432080eb01de30fc3b68649034e112c1b0870d043e290c07f860d046215e207fc655091a134207ac38101e70a8453e8a5881df15fc0b68547034d03ae3208d83033a03aa076c4a3093a130c0738327074a128c24e89c708f611f426180e70006107419384fb0c4e08ac26240eb88be2832073c3f70486227206fc6d308fa039c2818788819b216c200827d089903166078b9702f62902061c0130d3101b603681f88163)))) (q (q (ReplayFast.packedGroup 6 0x1f6450280b7042a277c0da89f30fae30fc0f3810515aa0054067842c80db15340a98633004e2d241f786070fb2281405b8215036a249c3eb81e70202091403d80ab1256168411b4045866e0112026c49d08de038c714804b01b211ec00b8003003e25b41d680b10f12130c75b81dc809738a424e846f01c611ec00b8003052226a400f87c5009601b44c88ceb10de3ad402684c30ee632dc55380450276159a036c46f093a038c4d4801f00061e243e286cd0e0e0a841be8488809b007c07f404b8a62005c27d834f08f611bc4d4801905d208544a78952808b1afc5968788802f006428d851d0a2a127423e80e3042a08cc0228dc7002d01163e2878905422e4451b801d82f6301a00cc019051e0a44001853109f611bc23d84411352007427084ef067608bc2738b4702e227441f6401d808a11bc23d8019051e26a400f849d040a0a4402680030a6213ec025822f003a171c06b87c519de26a4102815b00d90076025801908f60a3c23789a9003e000c117853109f6147400e8cef08de11ec081404b808a0064220828f08de11ec4d4801f19de12741028291009a0a340018267009601e424e8e1480f32d741eb87c5046a22cc3b1800b00f2156c1fc855f0362062c0d7805d00da017c08b81f90c6e03942d689fb011e2a8c0bd8982811f1f1404b81c111060584092896880970a3413383d71756215c0478e5f1115011624e8205003211ec220828f08de26a427d835f051a0d5c3cf800309ce08bc2988afb008a12fc6e6801d0292138c2b2825d038d011624e8205003211ec147846f1352007c27d828d00060d7c1ab879f045e0d7467789a90a622bec0a0801d028a1bfa00cc49d040a00641eb833b118e2fb470f8aac804300ac12a4019804212fc01084b3093a012c120847d0a62011423784fb047a006410280d719aa11ec057846f0006030c00f81dd0dfd030e07b867b1c4a092406186fe81b30cf42cd40af8a6e249a025c021097e11f40108003093a08bc25980450ace0ffc08f846f027a24bc65b8205009619ec06b847b04ca098c2a480af06ce0da461f837501ee264c0ce87c4815f0084237892f000608bc09e849d040a19ec05c80af08ba03dc12486fe808b12741028003004211bc26f84ff0aba156c28a847d148e24bc32d80d91c4a19ec12486ff097e2d2430380b70246249a010c003045e11bc09e8dcd093a187c102847b047603dc128847d148e196c4d180d90552130c022825f0cf6390401082498036264a010cdcd0f8a1bfc150824b0042083c5f34021854225041248a4b136627d452d8a5500422792124c2a1049205e43dd86d884bf000c25d42558a62395a11dc23b04a3137c2b185650482000c117849d138108ee6e6800908f612741028003045e11bc09e861f08fa2eec15480f70cf608ec12084c309760944270836506ea264c3e286ff0542092c12487be8497154c36a81811761092615083e51aba296a11dc003093a11f42b484bb098508e623e839c845f015c02d823f096a25ca111c1550191087e1c1843c843313ec1564217862a158410d420f83021b32106c1a319d508261fa868683ff106446141f7885e17fc65e41ef872a04aa0f5c12b0a5a09920f1c52d0c0d07861fb852d0851075e15781d7025a0fdc0ed41d7855e075c25d81db897e38b20ebc5150a6213e4361839912ea339414e832f0dea12fc6648e2d124610740eb81a71626011c66d808c83af37245938b710179075637281eb0e3107161988eb91c0906f6052819785be05520cac1bd032a065c48f41bd91b6064c46f41b18a3a146c0b7826300161de20d7c88b001605bc0c581d282cb1fac0b2874a833f0c1c4ce419d8d3222ec3c4418788de3aea0bac00307c105ae3b386970b821f1a0b3c2390f01055e120849f14dd05162d8860502ea05dc506848703f104fe6d581ae802f085400b413d82da15fc4b6413b83e218f2098c131100904d627c85310a2a134a098c479102904be53b81ae821f1124087412b8426335c58d82648253286c50a82c105762f3a04dc09b18f231b415a8a648137026c63382bb14a5026e15982c114b9006e00d8b2d0136125c001870881e3125c596409b86fe1c1a00dc01b013603c44af841281e3006c078809b813603a6282838e8137026c1c080e908fa1ed204dc3750136006c09480030f9d04a600d804f0a6a032434d814b086237aa00dc01b0cf6006c1ba809b0e75006e39d83c706ea04a40508369050a1414496801b07021e1a094c37f0e7608ec72d8505050a24b43de41278da2130a08bc9bd137205ec0bc8ada80430084097411582ea281a089c6210c0d043e24f8154821b2224518410b9cda0b9207ac49b0fa1037e26f80f480b3016406f40f78a0a144a07ac4d703b503ae1ea824881cf08a42ea40df80b63082066c3990dea2bbc21240b1897e12ec2b140978e9e05943e240899b8e31fc07c4087841e097a037c4fb1a69013e1ea804f0d6d01865978e4e809f0fc421283f1157a0ca41cc80338906000e23d80030e1900b623d86d2800713ec24e800315d200b4113823300661adc38f832f0f5900ce01685210cf900b600f84fb093a000c574802d08de11f4019814f02a20894119830f009e1bac04b870e809f39340278d7d136e19143218abf0c5e321c5458690809f1a6c2bc8e54806711bc01685210006) (q (ReplayFast.packedGroup 6 0x5e448b40918122025c405817911ad025e0bd8adc8123205c46f817711f501e627d85430a7e04dc03c408f832a212c4218191108d020640b82c1127901e64e4815480df0e8c152406d805e13ec27e846c80a313ec27c805080b313ec27c804912a901462d3856b09c9012e27d84f902aa0242024c5590ad60dca020c10719bd005e00b8041005a0122020c0410e7603c4384404989e6010439d86e70c8a00845ba40418092005c37386450096090c5a180430d86000c1ee822901ce01742f380411199012e001804f0d9613340514049800603240a586e70c8a18746b18708808b0e5c16d40438a2a14743868017802e08ca00fc25b099500662778ac115363b2200bc04300a2010c0018043002e01b400c846f009619ec71087428033006402140178086012c021801f088601b4021801f002e13ec29880490efe196c022404980da010c00f865b044e005c27d85310a8a01242e880a109d1011629884e90b9e25fa00bc043000613fc00d85230c8a010c00b873b1caa005c28e851b0089010e0218241139a0ef2021c0430779015665f85288087015418c8043037a01bc036808f02d208b40e8857d00b21cec27f851b0036148c38386431982172c03c405980de01540b480a5037a01642a2808080b308fc02c8d1f1c761b02040c06f011e01b406d80a5044e03f458e81a514de098a02ac9cd010201543688e3e811f3724052408180de293c360404380de089c03683bd0102010c54883f51672098a021c06f037a0ef4040838700da107c74f80430ace01642dd404380de0ef4040806d15a2010c1ee853109aa08340524081848205a2037c08100de01b4382808f064a1d4c00d85230e0e191430787cd0cfd02060408329074e21ec1de85490e9a38fa047c19701910206069806f828612c425c851b01920ef468f8225093e38fc635815680db01b4037808f0102093404b855b0356032204bc01b009e1c1c0368dcd064a023c0278e4700de1414291864d0c2e0f8c20b83190986125472a408180de0f8c036804f0e76020416f83250a0a1d9438385230c9a273430b85610fbd023e037801b00da14141fc83e3009e05a436083bd00820f2c39d870715fa01da040c06d077901be4d283250e1201b600d804f00de1cec036846f0042141473285230c8a011628284f3008a1264219869f15be1a92037c3d700de0062018c9e501c226ca016c00300a203bc11986e70e0e190c304802d0036147423e846f010200c4385808f17fe020637580810ced023e37b87031cce1a2a016c00300a211ec016846f011e1f1404b872e811f392c32785db011e1c1a04bc5090e0e1a0c37980ed0a01023e0b5870f0dd6129474d40898a16130a03dc51d011d017e1fd8e0e80a3017c044805102ce02b2028c4a100f6130c02885c28113128403d84c300a200b41128055008f33140e58007008e04fa03dc47d00a200b411280030942025c20c84ad00f601540c68cc480f711f4112800309420cc44e680751a45017e0448e3f012e106403d800308fa017a04bc051005a112c53f8a8281132734028846f00f6133c1d5407b80a2089425080f9035a00b43298cfb139901b623e8031094213ec11285330a9601440368737012e061a036c225049a00c44e6875700f5017e256818c80a3012c028847b0ae90146028806d094202ac23784fb113211f423d89cd0482012c04480af098624bc00a86d11c821e2402f80c108960d640a240c188de1284261892f00960224001870704a6063c21687d9140a033c1f581b50b9102be055800309f6226425085310efe273411780971a3e2a0c53f81fe815702ac06080af02d10306001822f09420304261847d096605a4360807b1c7503060b48003045e11f403d846f00960224320800301f211ec225878d073a1f140798788815f014403640ab89f605d444c4051847e11f427d8899049a00c4028807b012f2c5c07c405189f600c4126823f08fa11bc29880030942130c23d855d002a0e7403d80f902a2053c2218a8b0432014405e407b9186347c060406d88de012c29089cd045a000c38380f708fa29e429186430b96193430b86450c1e13ec44c83c7094201e420b8319098624bc23789cd0942130c00a800308fa1c1c00f814f089601b421686750f9a1c1203cc3e503a901b61208a610da1011635684990a422cb400187070e760f4434080450da501365ff804480970b7c010c47b00f6090c28e8045093a14c427d846f00420134049804b088615fc32d89a309e203441a2805500d9013623e851d000611bc21a804b089613ec27780450f1a14c412185c704ae07b4652804d00f1012e24e80210096024e121851d0ae5008628e800308fa11bc022878d048614c427d82451c1e0fec08f83f3187e2834010876c811f09146138e0e80f7000c022823880db11bc022849d000611f423d8435073a1e340368331024e0fec2b38245023a085419f8b1080db011423e800308f60e74237843509f6014c025844b009a01e42b2806d048d01e65a486fe80db3974452878d073a10d45cf809300420ccc036820f17f901b63c6873b069a1e3a026c04508fa000c23d81e88097014c022847d000611ec23783a102da1e341ce8a0c808b11f423d801700321274001853109f611bc0718e290096013420180b109860f3c022806d194e11741a883ef0c0e) (ReplayFast.packedGroup 6 0xc1c006854109f613542a184f909fa14fc26c812104362ee4537892307fe005c1e18e11001e08544e4804a802b003400f85410a7e13642618015078600cc2b0812111b100ce2a084d9001a00541e1801f0a7e130c18a801b00a2136c2a184f904c63a541ff807d00f601a200ac01b006614fc261801f0ac20c5400a83fb096a0174028803b09aa136c2a184f900ee098c39182db0ed62b3410a893502f20a2a019c53f0986006c00f8033042e0cac40840338066007c29f805109aa136c2a184f90392098c08f820b042a0162019c015003600ec00684d901d6011200ac01f0a7e130c18a805109f600cc175400d803e003402880910036005400f811b09aa0104183832d065212fc526856510d101066d4801f0a7e130c03b8dd8802b007c00d803b00a211dc1578055002a01ac40b8827101e20ac40f81b505ee12fc41780730082201a035c06b00da0144048406b803600ec0288477003e015400a82af00d6289c16d806f02f22424487890305e206dc66f8001022202dc43b406f803600ec16d805108ee007c02a8015055e251449f8939123e23ec17881bb19be24d408880b710f901ae00f811b0036015419683290da221a202ac01f0236006c02884f90a7e130c196819f03a601544cb823f00d32b3410a80ab1269015600d853f09860ca4434801e80a3006c02880691c22003c23b805502dd01a6034801b00a20ca400f83070a82136403e406980360144194832d003e0c1c29f885500aa13f400b8069102e13542a184f90a7e05cc63f8137102606a440581910d9901a627e801b00a20ca4196801f060e13542a184f90a7e0154034801710aa05cc63f8007026e06a4675808f0d9901a602a805100af006c194801f060e0abc2a1886907fa086c08d839f04c6012446288a306ee032c4b8886301720162024c4fb09f2012202ac01b00a20ca4196801f09aa14fc02a847700d6015c090856500d101ae049886880d3006c0288329003e0c1c2a084d902da003c708807c80ab12fc028c03b00360abc00f83e309f6150c27e853f098611dc2bb84a31d6e33544ab81a9000e003c028880b11de237c475893b11b6238c17881f503e221cc47281110ea2161414d8ac480a313ec27c84fd013e005c028403b80360b3c01d40518c8e025201dc53f098613ec056846b00670e8c048401b803e1bdc019801b058200ec02889370bde02040bc8906807700cc37b801b058200ea028c53f098614e4500401b80661bdc27d84f909fa2b1c411801b050d00ce0288831003e13f427c8069104e1bdc5638823056200cc4174051803e014402a8069101225ea034c01f0a7e366420f808880ab014400f84f909fa01a402a803312910156028805500d314fc044405589fa13ec27c86f7050e005c00f805100d20c442a084d90e72107c03e40518dee007c1f184fb09f213f4149805100760afc15a82871302107c39d8055013900ee37b84fb09fa0a4c028801f09f20294019c41f0739007e27d84fd012e007c37b803300760a4c028c0c705820aec4bb403b80661504212803b00a200cc00f8097143a01a62f7817912250146019801f0dee13ec27e894905260202019c01f09f613f4149803b015e007c028809700d601e401986f7117a0ad446484fb09f2120c23488b6806712fc37b82b509f613e427e828700660424193832f081201a44c581b9060202e40bd866f10ce23ac06e80e50ca62142034c4fb09f21bdc27e828700d20c0417c89950a3e05e448d406982f201a40dc81b31236028c49840698212102427d866f01ba01bc0644033821201a4204837509f224fc25f8951060202cc25385b9014200cc670844f026502ce4a889ff037e23ec48f80a388d2255a03cc01f1b3101ae27c84fd073a01ac193893d09f605ec03788e880d725dc05b83711109014600f8097129a13ec27c81790906245c23480a3130d007e01d82d900760ca427c84fd003e00ec25f899f0166261402889711292025c03589a108ee04cc228891312ae01e40bf405189aa02cc01d8329015e12fc2b18377133e26140288371112101462a084d903e624341df805081670b3c01d40af807602bc19482d909fa258c27c801e815f24d404b803b09f613f437b829312b20ad44ad85ef015705e400040a389f613f437b82b5052625f204bc03b0a8213e427e80971062028c212878c814713e427e8329003d025e41a8097100200ec05182cd0155028e40080a301570dc441340a389fa13e427d82931046111c37b837506320a7c37385eb0589025e40d88350076150427c84fd016e02cc4188807084a1ff420787a906d60d243c68827058e208a01dc097014602ac0578a270182223444882d105ae221c01d8884818302bc05582af01820b5c05b895912ca25844608bf313f903060578a2701560abc051899912c6267c17980b3119e21ac19081631d5502be04b80a310022b6441840ab814614fc261854109f213f428580ab0ebe20c2055c6f70a8213e427e875f151102964bb89790572208a04bc53f098613ec05283a3015a15dc0558835012e2532055c371015502b618988a0815724fc413817912110296051853f0986128c27d854309f213f4048846312ae11ac0d480a5013e005c04a8c8906e224fc0bd8826814b23cc1b888ea80e7289c0398816814715041ba842306ed028608488e6812f))) (q (q (ReplayFast.packedGroup 6 0x8f40f58482801b003429880170102004c11540178a62002402880130042000c652800d1b9a08ac01d86cb008a08b40208017054636bc01f8083098e0964355815f0bad005e0aa86f70a3a26241088293172610d400b8b8e808300240098021000632946e6803b00821b2c11684f5007e10fa020c73b0cf60e54524403f8d520a8c13b8dae8007004c0108051001212040278003009a01046528dcd087e08b402480f5007d0106009800d0a6202045ae822a801b004c01083c700821204006800280831514009802104861474028853100860554241852d008232942b1824500aa0ec403c895280ab002465b8092808312fc009851d008601440108483086a1bdc4c480408087014400980210a3a336424140138086001401d802d00a2002424086f7086a26241088c9d0526004c05881e2802712044c4802d0526084464e8051086a1bdc009805500ea078a02ac481131200b4149821100a210d437b824300aa12fc02c8e1100ba15fc68f838a80bb287c0d380bf1b06346202cc00f07462c840d34055890226240168293042232740f186f6803f2d642968b668027147442b8243003d0036026843e800b00ec28a8009002600340c2853100a211ec02c800509021bdc31084bf00ba14c402a4059807622ac01d839500761454006800900be3a24547805109021884009847b00c214c402c40618012018202fc03b0a2a011c02884810c420034004805f00c302c4019405f80761454009848108f614c45998b7100b301840464013807604ac1ca801280ab015414c4013807611ec00c82930dee014428a812b001a002429680b10225003601d8481007611ec02880090c42004c0068b6f025a198a006c03b00260144310847b001a332425f80590cc61d6c52440598076004c0068cc9097e11ec028862100bd003601d8013025611ec028800d0c42002412381c5024e151402c805f8676198a02cc3c30132198a009c013007611ec0aa805108a614b44a94047872a00ea020c29303c5003628a8531001a042a009c0130033120401d40138032002424f801300760714256807510fe010425f85d88033006401d851500a214c471f848100be011a00cc03b0a2a11ec0288bff06760f5c5b7805905020efc00c8baa80bf022467f4047807611ec14986f703c600ca009c03b0a2a215c23d8051001214c40398119062e2c841a183410676127c09a80070272060c39d8047199223441fd83b1192e039c32e80a703420a6c25f84810dee004c34786950d0a07dc34b405d83c62d22023c03b0a2a01cc00481191642060c53385d9042e242c123849f0682042c1e0854907b2011a029cb7d154a064c5c3405188ea00ea004c0090075000e00187c2809f000c3e2404d8006027a024c0030ce500fe00186888077000c386403780061da200bc2b11721000e0018017005a3882001c5210006005c01b8b2d009a1cea01bc3630007000c00b401f968a017c02e40178e12005c0a680e8802f005c37386450c3a052c6b14017802e125c01b4017802e0324114801e802f0f1401f803b029a005a01dc6eb0e1e08c401d403f8876088a01dcd7d0c9e176c3e886a2806f133459640318076056200fc49f00d900261cc8009163e007c298851500a9007e0048481006212fc2408009003e077a018c47b006d007e23d80091c9e38b41fb838d01790026240801f001212fc66440098012145423a8434801300240ed801e8013007c28a841d03fa1bdc00481cd0145007e37a85150a6210a401983f500f500263ba853100120e640958c9d007e00c400f8048806301447168cc9024200241cc8c9d08f637244f783a30262013c01f8d390a621534651805309021bdc0868031005602f2018c6f70252026c6e4840902b204e403580d502f225040e1859500ca01dc6bb86590c22353c018407785f60bfc52a406593da12344fb405385aa37da028c4bf007f00fc0048051074604c40568e2c80a311c423f8620807f00241cc80330896028415785108067117416d86f68013145400481a7012e00cc01f8399084900fe02783f7041100ce197807700130e6464e812b001215142a481a9003e078401f803307ea10a201fc39902563274004801f03c215142a481a900a600fc62c89ee807f00241ee83db073211d40958c9d003e00fc05e8429193a078428a853115a6185437a8085102a019437b805100f900ce02e89231d15007e1ee851500ea192420e85671c5a0c242d28b45011900261cc853100d602940504005800e0014004801f03ca0d1401940a5814a29fc21540a58dea1454157842507ea14c403d812b039e028e0948a0d03f213243c882b30229028624086f6812f15145494037806e10aa032c47f02560b6c2ce89ef107e0232026c04d0da50036006806481230034571408f801a051a044c00d040d018600680608103003425e407d801a124203dc00d0a7901e600685c680e700343ed406f801a1bb2036c00d15d501ae006829c80d3003453a4059801a080a02bc00d112501560068b2e80a3003442e404b801a3a9a024c00d0345011600687e680830034658403b801a329a019c00d09e1007e00380090871006e30386f6802b0af437b400d89aa0054006801b097e159200dc4db0a86003400d80150652007c02884d510d2047c131820b0092015c40f400d803e006c00a8329065a) (ReplayFast.packedGroup 5 0x8740ac895280170144019804b04ae371c5ca400980120084011800b186d002601a8015001228d201acc31006a28f2010c043007e28f2009c013146e00846164013802600dc51a4007800e0e1201dc0cd0075017603f803a80b3080401d4057800e123a02ac0070e51014e0038ec0809f084401d404b8a3200ea024c0070dd500f6003824e806714bc01d402b873600ea008c03b026e00ac6e380110a32012a017c02f000228ec0bc8c0a805f00ec0178475021e0f3a017cb93181605ec51d401f80760dd4296801f0ee201045ab402d873200ea003c03b0426001a012cb8f050a280c016803517d22e4a003c03b000627ac23d84751a8a05541328953044233b405d8025000d00b65c88b8f0082280a014c2a7003500960f7803a801b077c01d40058076120401d8005001a14bc27082610051003601d898908f6001429d852b001a00940488028801b00ec23a898907b614ec277835500de012460a80bc800b003401d802d000a0f6c00185f507be04ac4c4854508ea11ec071815507ca00f45d18ba9006e283a016c03b000a0f6c00185f51312151423a847b19a605940aa86a90f922de2006c03b0256262423a800c80530d841b28d01004a00a402686490a9215140974029807600a4240803b0a5e146428b802e805300ec014836506c214ec295802d00ad00a601d80190052145c28c852b005f00cc3ea82aa80530d941b08d010a92151429d808f06f5009610e8029004a0d92014c21d005200bc04b40258056009404b404d88f600ea024c353025a00ca022ca3d1862010461b403d85461aa404a803d01160f9a005c009146d001e003800b014d010e15b86f680830ad437b403f85721bda01bc2bb0ded00d615f86f680430b0437b401385661bda004c2c30ded00161eb87048007004c71080050076120437b847b00060144004849f04522ffc44f82930422075c0894009801200ec23d802113121eaa010c009007600844c486a4804300840ec8600801300ec24086f7006a002423d83470e76087c3844035801200ec23d8481000600d424f8229113e1c141a386f7013a0de40ae40358076120437b8009004211ec1a3873b0e0e0e0c10f84f700a21aac3938473192a1824116833511a100860108037000627e4002402180421bac04380048043120423d8051000a090c5ae8021007e0a8c0aa81890d721bbc482861b0c4618942e286a10302124c0cc8b7b033607c401a88490c421144029403f800a2d7423d86ef000a2d7423d86b9194a128c01082a3120a186c31284930d4100860288766802f00ec23d8708801b1bac38586e302fa1a8a001c005002601440108003001a)) (q (ReplayFast.packedGroup 4 0x269c385400580a212943854001809e000c002802d00a20134002802b008e00340058001000a00ac012800712a6255c5f48009001e0cc403a8bdf034e28fc04a83e90d51003e002802b000212fc5f4800b008e0c0c006802512a603144ab85cd000e00242468a388013010400e4007946a05ec60240018012001401585970016012c0178007001e0aac011850b00de203402d82ed004a0ce40fd800106b6070407d817713e215ec03881070b31003e002802b0036011c0064007800a00ac2cb8047000e0aac006801a800f002402d800700b1002e0268013000a0e8c015804711aa0aa400d800b016a007c008800f00ad004600280090056012c2cb80310aa2004439a4013800a011c0a5873b087d004602980070661003e013815504521d52005c3a30b2e372405d800901be012c03480110eb10026028800500560024026800f000a004c0aa83a3093e0174005801b19fe130a005c003001212b4096885b097e00f40054013801201344a9800f82e205bc02d84ad001e197c0144009805a001600c8005002a00240288641009a0c9c197801300ce109200ac009083a00ea004c051005e0064004400b800202a400580548027004c022400b8002018c01c84511a110016005804d00a200cc00484e1009600bc26086410026334c006865f000a) (ReplayFast.packedGroup 0 0xb80030e1e0004002804900a21b8c28686690c52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24446 : (runProg 6 (evenMask 217) (s24446,get4 s24446 0) p24446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5329 u26 26) u38 38) u90 90) u93 93) u102 102)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s24446 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5962 u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1388,(R (R Z6795 u68 68) u88 88),Z1388,Z1388⟩,⟨(R Z2450 u107 107),Z7686,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3707⟩,⟨⟨(R u65 Z415 65),(R Z6196 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),Z6897,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z705,(R Z6412 u28 28),Z705,Z705⟩,⟨(R u7 Z1997 7),(R Z7195 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6634,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u43 Z2250 43),Z7511,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3351,(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5996 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z6822 u68 68),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2491,(R Z7719 u88 88),Z2491,Z2491⟩,Z3780⟩,⟨⟨(R u76 Z479 76),(R Z6256 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u43 Z1773 43),(R Z6942 u80 80),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u126 Z2816 126),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z6452 u88 88),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2055 u56 56),(R Z7299 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3071,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z1110,Z6698,Z1110,Z1110⟩,⟨Z2297,Z7548,Z2297,Z2297⟩,Z3413,Z5700⟩⟩,⟨⟨⟨Z287,(R Z6044 u80 80),Z287,Z287⟩,⟨Z1589,(R (R Z6847 u28 28) u68 68),Z1589,Z1589⟩,⟨(R u116 Z2589 116),(R Z7758 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3854⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z6310 u28 28) u80 80),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1833,Z7055,Z1833,Z1833⟩,(R u120 (R u116 Z2916 116) 120),Z5256⟩,⟨⟨(R u65 Z851 65),(R Z6508 u88 88),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2126 121),(R Z7358 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3205 126),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R Z6740 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2345,(R Z7590 u28 28),Z2345,Z2345⟩,Z3503,(R (R Z5737 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6128 u88 88),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6874 u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2645 116),Z7798,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3879⟩,⟨⟨Z654,(R Z6360 u88 88),Z654,Z654⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z7097 u28 28),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u121 Z2956 121),Z5312⟩,⟨⟨(R u20 Z921 20),(R Z6550 u28 28),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2183,(R Z7463 u80 80),Z2183,Z2183⟩,Z3257,Z5591⟩,⟨⟨(R u121 Z1276 121),(R (R Z6769 u28 28) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2396 u102 102),Z7623,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3635,Z5822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5972 u68 68) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1392,(R Z6799 u68 68),Z1392,Z1392⟩,⟨Z2454,(R (R Z7691 u28 28) u88 88),Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u65 Z424 65),Z6208,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u38 38),Z6919,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u53 Z2729 53),Z4989⟩,⟨⟨(R u7 Z714 7),Z6422,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2013 71),(R Z7217 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3029 57),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6644,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2259,(R Z7517 u88 88),Z2259,Z2259⟩,Z3359,(R (R Z5661 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6004 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1546 126),(R (R Z6831 u68 68) u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7737 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3787⟩,⟨⟨Z493,Z6268,Z493,Z493⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6961 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u53 Z2838 53),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z779 u12 12),Z6468,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u120 Z2073 120),(R Z7309 u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R Z1124 u88 88),(R Z6715 u68 68),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2310,Z7561,Z2310,Z2310⟩,Z3441,(R (R Z5710 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6056,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1601 u93 93),(R Z6852 u68 68),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2599 116),Z7769,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3861⟩,⟨⟨(R u29 Z609 29),(R Z6322 u80 80),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1846,Z7063,Z1846,Z1846⟩,(R u57 Z2939 57),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨Z859,(R Z6518 u88 88),Z859,Z859⟩,⟨Z2151,(R (R Z7412 u80 80) u88 88),Z2151,Z2151⟩,(R u126 Z3209 126),Z5487⟩,⟨⟨(R u71 Z1169 71),(R (R Z6749 u68 68) u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2351 62),(R Z7594 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3550,(R (R Z5752 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6148,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,Z6885,Z1659,Z1659⟩,⟨(R u116 Z2649 116),Z7808,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3883⟩,⟨⟨(R Z677 u30 30),Z6370,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z7145,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u121 Z2960 121),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨Z956,(R Z6568 u28 28),Z956,Z956⟩,⟨Z2188,(R Z7471 u80 80),Z2188,Z2188⟩,(R Z3261 u128 128),(R (R Z5606 u38 38) u102 102)⟩,⟨⟨Z1358,(R (R Z6779 u68 68) u80 80),Z1358,Z1358⟩,⟨(R u43 Z2407 43),(R Z7639 u88 88),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3651,Z5837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5980 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u76 Z1430 76),(R (R Z6807 u68 68) u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2463,(R Z7705 u88 88),Z2463,Z2463⟩,Z3756⟩,⟨⟨(R u65 Z431 65),Z6218,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1758,Z6927,Z1758,Z1758⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),Z6432,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2021 71),(R Z7253 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨Z1077,Z6660,Z1077,Z1077⟩,⟨Z2282,(R Z7524 u28 28),Z2282,Z2282⟩,Z3376,Z5671⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6014 u68 68),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u29 Z1557 29),(R (R Z6835 u68 68) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7744 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3805⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6284,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1819,(R Z6988 u88 88),Z1819,Z1819⟩,(R u120 Z2856 120),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R Z784 u12 12),Z6490,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z2078 u102 102),(R Z7322 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u126 (R u121 Z3151 121) 126),Z5435⟩,⟨⟨Z1129,(R (R Z6720 u68 68) u88 88),Z1129,Z1129⟩,⟨Z2322,Z7571,Z2322,Z2322⟩,Z3452,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6074,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1605 u93 93),(R Z6860 u68 68),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2632,Z7777,Z2632,Z2632⟩,Z3866⟩,⟨⟨Z632,(R Z6338 u80 80),Z632,Z632⟩,⟨(R u116 Z1852 116),(R (R Z7072 u28 28) u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u57 Z2947 57),Z5275⟩,⟨⟨Z909,(R Z6530 u88 88),Z909,Z909⟩,⟨Z2166,(R Z7427 u80 80),Z2166,Z2166⟩,Z3230,Z5493⟩,⟨⟨(R u71 Z1175 71),(R Z6755 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2364 62),Z7607,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3609,Z5772⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6176 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),Z6889,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z7820,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4929⟩,⟨⟨Z686,Z6386,Z686,Z686⟩,⟨(R u7 Z1984 7),Z7160,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2964 121),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6586,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u43 Z2207 43),(R Z7490 u88 88),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3319,Z5625⟩,⟨⟨Z1372,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1372,Z1372⟩,⟨Z2430,(R Z7648 u28 28),Z2430,Z2430⟩,Z3665,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5988 u68 68) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1459 29),(R Z6813 u68 68),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R Z2477 u64 64),(R Z7713 u88 88),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3763⟩,⟨⟨(R u76 Z467 76),Z6240,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1762,(R (R Z6936 u28 28) u80 80),Z1762,Z1762⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),Z6440,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2030,(R Z7293 u80 80),Z2030,Z2030⟩,(R u121 Z3048 121),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R Z1098 u30 30),Z6674,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u76 Z2287 76),Z7535,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3385,Z5686⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6028 u68 68),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1584,(R (R Z6842 u28 28) u68 68),Z1584,Z1584⟩,⟨(R Z2556 u117 117),(R Z7751 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3824⟩,⟨⟨(R u76 Z588 76),(R Z6300 u80 80),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1825,Z7018,Z1825,Z1825⟩,Z2869,Z5241⟩,⟨⟨(R u65 Z843 65),(R Z6498 u88 88),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7346 u88 88),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 Z3197 126),Z5442⟩,⟨⟨(R u7 Z1139 7),(R Z6734 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2336,(R Z7584 u88 88),Z2336,Z2336⟩,Z3472,(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6112 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6865 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z7783,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3875⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6352,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u116 Z1861 116),(R Z7078 u80 80),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u121 Z2952 121),Z5296⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6538 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2173,(R (R Z7446 u28 28) u80 80),Z2173,Z2173⟩,(R (R Z3234 u61 61) u64 64),Z5502⟩,⟨⟨(R u20 Z1193 20),(R (R Z6764 u68 68) u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u126 Z2384 126),Z7614,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3616,Z5781⟩⟩,⟨⟨⟨Z387,Z6184,Z387,Z387⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2700 116),Z7829,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z700 u80 80),Z6404,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u7 Z1992 7),Z7181,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨(R u20 Z976 20),Z6610,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u43 Z2244 43),Z7498,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3326,Z5636⟩,⟨⟨Z1379,(R (R Z6788 u68 68) u80 80),Z1379,Z1379⟩,⟨Z2441,Z7663,Z2441,Z2441⟩,Z3690,Z5950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5964 u68 68),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1389,(R (R Z6796 u28 28) u68 68),Z1389,Z1389⟩,⟨Z2451,(R (R Z7688 u28 28) u88 88),Z2451,Z2451⟩,Z3708⟩,⟨⟨(R u65 Z418 65),Z6200,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,Z6898,Z1706,Z1706⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),Z6414,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2007 71),Z7202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1050,Z6636,Z1050,Z1050⟩,⟨Z2253,(R (R Z7512 u28 28) u88 88),Z2253,Z2253⟩,Z3352,(R (R Z5655 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5998 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z6825 u68 68),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2501 u128 128),(R Z7727 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3783⟩,⟨⟨(R u76 Z481 76),Z6258,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1788 u3 3),Z6946,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2825,(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z754 u80 80),(R Z6456 u28 28),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z7300 u80 80),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z1119,Z6700,Z1119,Z1119⟩,⟨Z2300,Z7549,Z2300,Z2300⟩,Z3415,Z5701⟩⟩,⟨⟨⟨Z290,Z6046,Z290,Z290⟩,⟨Z1597,(R Z6848 u68 68),Z1597,Z1597⟩,⟨(R u116 Z2590 116),(R Z7759 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3858⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z6312 u28 28) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1836,(R Z7058 u28 28),Z1836,Z1836⟩,(R (R u120 (R Z2928 u88 88) 120) u128 128),Z5257⟩,⟨⟨(R u65 Z853 65),(R Z6512 u88 88),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2128 121),Z7385,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3206 126),Z5468⟩,⟨⟨(R u7 Z1148 7),(R Z6741 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2346,(R Z7591 u28 28),Z2346,Z2346⟩,Z3515,(R (R Z5741 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6134,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6875 u68 68),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2646 116),Z7799,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3880⟩,⟨⟨Z657,(R Z6362 u28 28),Z657,Z657⟩,⟨(R (R Z1919 u69 69) u102 102),Z7115,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u121 Z2957 121),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z922 20),(R Z6554 u28 28),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2185,(R Z7468 u80 80),Z2185,Z2185⟩,(R Z3258 u128 128),Z5596⟩,⟨⟨(R u121 Z1277 121),(R Z6770 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z7629,Z2401,Z2401⟩,Z3641,Z5827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5974 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1393,(R Z6801 u68 68),Z1393,Z1393⟩,⟨Z2458,(R (R Z7692 u28 28) u88 88),Z2458,Z2458⟩,Z3718⟩,⟨⟨(R u65 Z427 65),Z6212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1735 u38 38),(R Z6922 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2731 53),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u7 Z716 7),Z6424,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),(R Z7241 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6650,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2279,(R Z7518 u88 88),Z2279,Z2279⟩,Z3372,(R (R Z5662 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6006 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z6832 u68 68) u88 88),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7740 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3789⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6272,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6964,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u53 Z2839 53),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z780 u12 12),Z6472,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2074,Z7313,Z2074,Z2074⟩,(R u116 Z3106 116),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R Z1125 u88 88),(R (R Z6716 u68 68) u80 80),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2313,Z7563,Z2313,Z2313⟩,Z3443,(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6058 u88 88),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1602 u93 93),(R Z6856 u68 68),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2602 116),Z7771,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3862⟩,⟨⟨(R u29 Z618 29),(R Z6328 u80 80),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u116 Z1847 116),Z7064,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2940 57),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z864,(R Z6520 u88 88),Z864,Z864⟩,⟨Z2157,(R (R Z7413 u28 28) u80 80),Z2157,Z2157⟩,(R (R u126 Z3210 126) u128 128),Z5488⟩,⟨⟨(R u71 Z1171 71),(R Z6750 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2354 62),(R Z7596 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572,Z5766⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6154,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z6886 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z7809,Z2658,Z2658⟩,Z3886⟩,⟨⟨Z683,Z6374,Z683,Z683⟩,⟨(R (R Z1923 u69 69) u117 117),Z7147,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2961 121),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6576,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u43 Z2194 43),(R Z7473 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3263,Z5610⟩,⟨⟨(R Z1363 u28 28),(R (R Z6780 u68 68) u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2408 43),(R Z7643 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3658,Z5838⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5982 u68 68),Z35,Z35⟩,⟨(R u76 Z1439 76),(R (R Z6808 u28 28) u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2467,(R Z7707 u88 88),Z2467,Z2467⟩,Z3759⟩,⟨⟨Z440,Z6224,Z440,Z440⟩,⟨(R Z1759 u102 102),Z6928,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u7 Z723 7),Z6434,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2022 71),Z7265,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z1079,Z6664,Z1079,Z1079⟩,⟨(R u76 Z2283 76),(R Z7526 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3380,Z5680⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6016 u68 68),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1560,(R (R Z6839 u28 28) u68 68),Z1560,Z1560⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7748 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3818⟩,⟨⟨(R u76 Z575 76),Z6292,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1820,(R Z6994 u28 28),Z1820,Z1820⟩,(R u120 Z2859 120),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),Z6492,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2083,Z7328,Z2083,Z2083⟩,(R u126 (R u121 Z3156 121) 126),Z5437⟩,⟨⟨(R u7 Z1132 7),(R Z6724 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2325,(R (R Z7578 u28 28) u88 88),Z2325,Z2325⟩,Z3469,(R (R Z5725 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6080,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1606,(R Z6862 u68 68),Z1606,Z1606⟩,⟨(R Z2634 u52 52),Z7778,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6340 u80 80),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1855,(R Z7074 u80 80),Z1855,Z1855⟩,(R (R u57 Z2948 57) u61 61),Z5276⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6532 u88 88),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2167,(R (R Z7437 u80 80) u88 88),Z2167,Z2167⟩,Z3231,Z5494⟩,⟨⟨(R Z1177 u88 88),(R Z6756 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u62 Z2367 62),Z7608,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3613,Z5773⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6178,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),(R Z6890 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2695 116),Z7822,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4935⟩,⟨⟨Z695,Z6390,Z695,Z695⟩,⟨(R u7 Z1986 7),(R Z7173 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),Z6592,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u43 Z2210 43),(R Z7491 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3320,Z5630⟩,⟨⟨Z1373,(R (R Z6785 u68 68) u80 80),Z1373,Z1373⟩,⟨Z2431,(R Z7649 u28 28),Z2431,Z2431⟩,Z3668,(R Z5874 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5990 u28 28) u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1461 29),(R Z6814 u68 68),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2481,(R Z7714 u88 88),Z2481,Z2481⟩,Z3775⟩,⟨⟨(R u76 Z470 76),Z6244,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1763 u102 102),(R Z6938 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u62 Z2790 62),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),Z6446,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2052 u38 38),(R Z7294 u80 80),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z3055 121),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),Z6680,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u76 Z2288 76),Z7539,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3386,Z5691⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6030,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1585,(R (R Z6843 u28 28) u68 68),Z1585,Z1585⟩,⟨Z2560,(R Z7753 u28 28),Z2560,Z2560⟩,Z3830⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z6304 u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1827,Z7024,Z1827,Z1827⟩,(R Z2877 u117 117),Z5242⟩,⟨⟨(R u65 Z845 65),(R Z6500 u88 88),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),(R Z7349 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3198 126),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z6735 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2339,(R Z7587 u88 88),Z2339,Z2339⟩,Z3473,(R (R Z5731 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6866 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),Z7791,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3876⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6354,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1866 u68 68),Z7082,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u121 Z2953 121),Z5297⟩,⟨⟨(R Z915 u90 90),(R Z6542 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2175,(R Z7454 u80 80),Z2175,Z2175⟩,Z3254,Z5508⟩,⟨⟨(R Z1206 u56 56),(R Z6765 u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2386 126),Z7615,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619,Z5788⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6188,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),Z6894,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7831,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R Z701 u80 80),(R Z6406 u88 88),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u7 Z1993 7),Z7184,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u20 Z982 20),Z6614,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u43 Z2245 43),(R Z7502 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3328,Z5642⟩,⟨⟨Z1381,(R (R Z6789 u68 68) u80 80),Z1381,Z1381⟩,⟨Z2443,Z7667,Z2443,Z2443⟩,Z3691,(R Z5956 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5968 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1390,(R Z6797 u68 68),Z1390,Z1390⟩,⟨(R Z2452 u107 107),(R (R Z7689 u28 28) u88 88),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3710⟩,⟨⟨(R u65 Z421 65),Z6202,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,(R u53 Z2722 53),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),Z6416,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2010 71),(R Z7204 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6638,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2254,(R Z7513 u88 88),Z2254,Z2254⟩,Z3353,(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6000 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z6829 u28 28) u68 68) u88 88),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7729 u88 88),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3784⟩,⟨⟨Z484,Z6260,Z484,Z484⟩,⟨(R (R Z1813 u67 67) u107 107),Z6952,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u53 Z2836 53),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z762,Z6460,Z762,Z762⟩,⟨(R u120 Z2062 120),(R Z7302 u80 80),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z1121,Z6708,Z1121,Z1121⟩,⟨Z2304,Z7551,Z2304,Z2304⟩,Z3425,Z5707⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6052,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1598,(R Z6849 u68 68),Z1598,Z1598⟩,⟨Z2596,(R Z7763 u28 28),Z2596,Z2596⟩,Z3859⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z6314 u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R Z1843 u52 52),Z7060,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u57 Z2933 57),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z6514 u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2131 u107 107),(R Z7398 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3207 126),Z5481⟩,⟨⟨(R u7 Z1149 7),(R Z6743 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2347,(R Z7592 u28 28),Z2347,Z2347⟩,Z3534,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6136,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6880 u68 68),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2647 116),Z7800,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3881⟩,⟨⟨Z663,Z6366,Z663,Z663⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z7121 u88 88),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R u121 Z2958 121),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z6558 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2186,(R Z7469 u80 80),Z2186,Z2186⟩,(R Z3259 u128 128),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6772 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u43 Z2402 43),(R (R Z7633 u28 28) u88 88),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3642,Z5830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5976 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z1426 76),(R Z6802 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2459,(R (R Z7693 u28 28) u88 88),Z2459,Z2459⟩,Z3722⟩,⟨⟨(R u65 Z428 65),Z6214,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,Z6924,Z1746,Z1746⟩,(R u53 Z2735 53),Z5000⟩,⟨⟨(R u7 Z719 7),Z6428,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2018 71),(R Z7244 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3031 57),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6652,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2280,(R Z7522 u28 28),Z2280,Z2280⟩,Z3373,Z5665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6008 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R (R Z6833 u68 68) u88 88),Z1553,Z1553⟩,⟨Z2507,(R Z7741 u28 28),Z2507,Z2507⟩,Z3801⟩,⟨⟨(R u76 Z522 76),Z6276,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6978,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2842,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z782,Z6476,Z782,Z782⟩,⟨(R u120 Z2075 120),Z7316,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u116 Z3117 116),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R Z1126 u88 88),(R Z6717 u68 68),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2316 u61 61),(R Z7567 u88 88),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3445,(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6060 u88 88),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1603 u93 93),(R Z6858 u68 68),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2611,Z7772,Z2611,Z2611⟩,Z3863⟩,⟨⟨(R Z621 u5 5),(R Z6332 u80 80),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1849,(R Z7068 u80 80),Z1849,Z1849⟩,(R u57 Z2941 57),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z6522 u88 88),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2159,(R Z7416 u80 80),Z2159,Z2159⟩,Z3211,Z5489⟩,⟨⟨(R u71 Z1172 71),(R Z6751 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2358 62),Z7601,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3589,Z5767⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6168,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),Z6887,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7814,Z2665,Z2665⟩,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z684,Z6380,Z684,Z684⟩,⟨Z1977,Z7149,Z1977,Z1977⟩,(R u121 Z2962 121),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6580,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u43 Z2196 43),(R Z7483 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3317,Z5615⟩,⟨⟨Z1368,(R (R Z6781 u68 68) u80 80),Z1368,Z1368⟩,⟨(R u43 Z2413 43),(R Z7644 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3661,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5984 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6810 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2472,(R Z7708 u88 88),Z2472,Z2472⟩,Z3760⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6232,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1760 u102 102),(R Z6932 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2772,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u7 Z725 7),Z6436,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2023 71),Z7267,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3045 121),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z1082,Z6670,Z1082,Z1082⟩,⟨(R u76 Z2284 76),(R Z7527 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3382,Z5681⟩⟩,⟨⟨⟨Z247,(R Z6018 u68 68),Z247,Z247⟩,⟨(R u29 Z1566 29),(R (R Z6840 u28 28) u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2541 121),(R Z7749 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩,⟨⟨(R u76 Z576 76),(R Z6296 u80 80),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1822,(R Z6997 u28 28),Z1822,Z1822⟩,(R u120 Z2860 120),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),(R (R Z6494 u28 28) u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7340,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u62 Z3191 62),Z5438⟩,⟨⟨(R u7 Z1135 7),(R Z6732 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,(R Z7581 u88 88),Z2332,Z2332⟩,Z3470,(R (R Z5726 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6100,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1614,(R Z6863 u68 68),Z1614,Z1614⟩,⟨(R Z2635 u52 52),Z7779,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3873⟩,⟨⟨(R Z647 u69 69),(R Z6348 u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u116 Z1856 116),(R Z7075 u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2949 121),Z5290⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6534 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2169,(R (R Z7439 u80 80) u88 88),Z2169,Z2169⟩,(R (R Z3232 u61 61) u64 64),Z5498⟩,⟨⟨(R u20 Z1183 20),(R Z6757 u68 68),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u126 Z2377 126),Z7612,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614,Z5777⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6180,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),(R Z6891 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7823,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z696,Z6392,Z696,Z696⟩,⟨(R u7 Z1987 7),Z7175,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),Z6600,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2242,Z7494,Z2242,Z2242⟩,Z3322,Z5631⟩,⟨⟨Z1375,(R (R Z6786 u68 68) u80 80),Z1375,Z1375⟩,⟨Z2435,Z7656,Z2435,Z2435⟩,Z3670,Z5906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5992 u28 28) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z6818 u68 68) u88 88),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2482,(R Z7715 u88 88),Z2482,Z2482⟩,Z3776⟩,⟨⟨Z473,Z6248,Z473,Z473⟩,⟨(R Z1764 u102 102),(R Z6939 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u126 (R u120 Z2809 120) 126),Z5020⟩,⟨⟨(R u71 Z748 71),Z6448,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z7297 u28 28) u80 80),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z3057 121),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨Z1107,Z6688,Z1107,Z1107⟩,⟨(R Z2289 u107 107),Z7546,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3388,Z5692⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z6032,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1586,(R (R Z6844 u28 28) u68 68),Z1586,Z1586⟩,⟨(R Z2581 u52 52),(R Z7755 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3833⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R Z6306 u80 80) u88 88),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1829,Z7026,Z1829,Z1829⟩,(R u120 (R u116 Z2905 116) 120),Z5246⟩,⟨⟨(R u65 Z847 65),(R Z6502 u88 88),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),(R Z7353 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3199 126),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6737 u68 68) u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2342,(R Z7588 u28 28),Z2342,Z2342⟩,Z3475,(R (R Z5732 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6120,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1633,(R Z6868 u68 68),Z1633,Z1633⟩,⟨(R u116 Z2643 116),Z7793,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3877⟩,⟨⟨Z652,Z6356,Z652,Z652⟩,⟨Z1871,(R Z7084 u88 88),Z1871,Z1871⟩,(R u121 Z2954 121),Z5305⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6544 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2177,(R Z7458 u80 80),Z2177,Z2177⟩,Z3255,(R (R Z5587 u38 38) u102 102)⟩,⟨⟨Z1235,(R Z6767 u68 68),Z1235,Z1235⟩,⟨(R u126 Z2390 126),Z7617,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3620,Z5817⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6190 u88 88),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),Z6895,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7834,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z6408 u88 88),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1995 7),(R Z7189 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6618,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u43 Z2247 43),Z7505,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3333,Z5646⟩,⟨⟨Z1384,(R Z6793 u68 68),Z1384,Z1384⟩,⟨(R Z2448 u107 107),Z7669,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3692,(R Z5958 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5970 u68 68) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1391,(R Z6798 u68 68),Z1391,Z1391⟩,⟨(R Z2453 u107 107),(R (R Z7690 u28 28) u88 88),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3713⟩,⟨⟨(R u65 Z422 65),Z6206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,Z6918,Z1726,Z1726⟩,(R u53 Z2723 53),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),Z6418,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2012 71),(R Z7216 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6642,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2256,(R Z7515 u88 88),Z2256,Z2256⟩,Z3355,(R (R Z5657 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6002 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1542 126),(R (R Z6830 u68 68) u88 88),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7735 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3786⟩,⟨⟨(R Z491 u90 90),Z6264,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1814 u67 67),Z6955,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2837 53),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z774,Z6464,Z774,Z774⟩,⟨(R u120 Z2064 120),(R Z7303 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R Z1123 u88 88),(R Z6713 u68 68),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2306,Z7557,Z2306,Z2306⟩,Z3427,(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6054,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1600 u93 93),(R Z6851 u68 68),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2598 116),(R Z7767 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3860⟩,⟨⟨Z599,(R Z6316 u80 80),Z599,Z599⟩,⟨Z1845,Z7061,Z1845,Z1845⟩,(R u57 Z2937 57),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z6516 u88 88),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2136,(R (R Z7400 u80 80) u88 88),Z2136,Z2136⟩,(R u126 Z3208 126),Z5486⟩,⟨⟨(R u71 Z1167 71),(R Z6748 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2348,(R Z7593 u28 28),Z2348,Z2348⟩,Z3546,(R (R Z5746 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6142,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6884,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2648 116),Z7802,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3882⟩,⟨⟨(R Z675 u30 30),Z6368,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z7133 u28 28),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u121 Z2959 121),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),(R Z6560 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2187,(R Z7470 u80 80),Z2187,Z2187⟩,(R Z3260 u128 128),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨Z1341,(R Z6775 u68 68),Z1341,Z1341⟩,⟨Z2404,(R Z7636 u88 88),Z2404,Z2404⟩,Z3645,Z5831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5978 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1427,(R Z6803 u68 68),Z1427,Z1427⟩,⟨Z2461,(R (R Z7696 u28 28) u88 88),Z2461,Z2461⟩,Z3735⟩,⟨⟨(R u65 Z430 65),Z6216,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1752,Z6925,Z1752,Z1752⟩,(R u53 Z2738 53),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u7 Z720 7),Z6430,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2019 71),(R Z7247 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 (R u43 Z3032 43) 57),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1076,Z6656,Z1076,Z1076⟩,⟨(R u76 Z2281 76),(R Z7523 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3375,Z5670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6010 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1554 29),(R (R Z6834 u68 68) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u57 Z2509 57),(R Z7743 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩,⟨⟨(R u76 Z525 76),Z6280,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1818,Z6979,Z1818,Z1818⟩,(R Z2850 u56 56),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z783 u12 12),Z6484,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u120 Z2076 120),Z7319,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z3120 u128 128),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R Z1128 u88 88),(R Z6718 u68 68),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2318 u61 61),(R Z7568 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3446,(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6068,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1604,(R Z6859 u68 68),Z1604,Z1604⟩,⟨Z2613,Z7776,Z2613,Z2613⟩,Z3864⟩,⟨⟨Z629,(R Z6334 u80 80),Z629,Z629⟩,⟨(R u116 Z1850 116),(R Z7069 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2945 57),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨Z897,(R Z6524 u88 88),Z897,Z897⟩,⟨Z2164,(R Z7418 u80 80),Z2164,Z2164⟩,Z3229,Z5492⟩,⟨⟨(R u71 Z1174 71),(R (R Z6753 u68 68) u88 88),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2360 62),Z7605,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3591,Z5768⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6172,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),Z6888,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7818,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨Z685,Z6382,Z685,Z685⟩,⟨(R u7 Z1981 7),Z7153,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6584,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u43 Z2198 43),Z7489,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3318,Z5616⟩,⟨⟨Z1369,(R (R (R Z6782 u68 68) u80 80) u88 88),Z1369,Z1369⟩,⟨Z2429,(R Z7645 u28 28),Z2429,Z2429⟩,Z3663,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5986 u68 68) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1458 29),(R Z6811 u68 68),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R Z2475 u64 64),(R Z7712 u88 88),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3762⟩,⟨⟨(R Z462 u12 12),(R Z6236 u80 80),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1761 u102 102),(R Z6933 u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),Z6438,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2024,Z7273,Z2024,Z2024⟩,(R u121 Z3046 121),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z1088,Z6672,Z1088,Z1088⟩,⟨(R u76 Z2286 76),(R Z7530 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3384,Z5685⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6020 u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1578,(R (R Z6841 u28 28) u68 68),Z1578,Z1578⟩,⟨(R u121 Z2542 121),(R Z7750 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨(R u76 Z582 76),(R Z6298 u80 80),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1823,Z7016,Z1823,Z1823⟩,Z2868,Z5239⟩,⟨⟨(R u65 Z840 65),(R (R Z6496 u28 28) u88 88),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2089 57),(R (R Z7343 u28 28) u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z5441⟩,⟨⟨(R u7 Z1137 7),(R (R Z6733 u68 68) u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2334,(R Z7582 u88 88),Z2334,Z2334⟩,Z3471,(R (R Z5727 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6108,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6864 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z7781,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3874⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6350,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u116 Z1858 116),(R Z7077 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2951 121),Z5292⟩,⟨⟨(R Z913 u84 84),(R Z6536 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2171,(R (R Z7445 u28 28) u80 80),Z2171,Z2171⟩,(R (R Z3233 u61 61) u64 64),Z5501⟩,⟨⟨(R u20 Z1187 20),(R Z6759 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u126 Z2380 126),Z7613,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615,Z5778⟩⟩,⟨⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z6182,(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7824,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z699 u80 80),Z6400,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u7 Z1990 7),Z7179,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z973 20),Z6602,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u43 Z2243 43),Z7497,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3324,Z5633⟩,⟨⟨Z1376,(R (R Z6787 u68 68) u80 80),Z1376,Z1376⟩,⟨Z2437,Z7659,Z2437,Z2437⟩,Z3689,(R Z5910 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5994 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z6819 u28 28) u68 68),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2485,(R Z7717 u88 88),Z2485,Z2485⟩,Z3778⟩,⟨⟨(R u76 Z477 76),(R Z6252 u88 88),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1765,(R Z6941 u80 80),Z1765,Z1765⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z6450 u88 88),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7298 u80 80),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u121 Z3059 121),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z1108,Z6690,Z1108,Z1108⟩,⟨Z2295,Z7547,Z2295,Z2295⟩,Z3390,Z5696⟩⟩,⟨⟨⟨Z285,Z6040,Z285,Z285⟩,⟨Z1588,(R (R Z6845 u28 28) u68 68),Z1588,Z1588⟩,⟨(R Z2582 u52 52),(R Z7756 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3835⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z6308 u80 80) u88 88),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1831,Z7054,Z1831,Z1831⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z6506 u88 88),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),(R Z7355 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3204 126),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R Z6739 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2344,(R Z7589 u28 28),Z2344,Z2344⟩,Z3501,(R (R Z5736 u38 38) u102 102)⟩⟩,⟨⟨⟨Z334,Z6124,Z334,Z334⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6870 u68 68),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2644 116),Z7797,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3878⟩,⟨⟨Z653,(R Z6358 u88 88),Z653,Z653⟩,⟨(R u53 Z1885 53),(R Z7096 u88 88),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2955 121),Z5306⟩,⟨⟨Z917,(R Z6548 u28 28),Z917,Z917⟩,⟨Z2180,(R Z7461 u80 80),Z2180,Z2180⟩,Z3256,Z5588⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R (R Z6768 u68 68) u88 88),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u126 Z2393 126),Z7619,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633,Z5821⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6192 u88 88),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1703 65),Z6896,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2706 116),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z704 u80 80),(R Z6410 u28 28),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u7 Z1996 7),(R Z7193 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,(R (R Z5361 u26 26) u90 90)⟩,⟨⟨Z1023,Z6632,Z1023,Z1023⟩,⟨(R u43 Z2248 43),Z7508,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3341,Z5652⟩,⟨⟨Z1386,(R Z6794 u68 68),Z1386,Z1386⟩,⟨(R Z2449 u107 107),Z7672,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3696,(R Z5960 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24446 ok24446)
