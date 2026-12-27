import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026926274868150283) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 100061598629942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 1130512368456482842) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329837244) (lf 7305604288900155785236) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1400971) (lf 900805692213329948) (lf 1400971) (lf 1400971)) (node (lf 30239992635415) (lf 1053947873035206720) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810589) (lf 1130512369932877872) (lf 1810589) (lf 1810589)) (node (lf 3309873) (lf 91264834125856) (lf 3309873) (lf 3309873))) (node (node (lf 10182981059645083369476) (lf 8486322023603420708908) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 46734143692867) (lf 137998776573974) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 6272523563778688778248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457387) (lf 1071975470918910040) (lf 3457387) (lf 3457387))) (node (node (lf 1302559) (lf 1035933474257109044) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 1130534357749841932) (lf 128107668906183) (lf 128107668906183)) (node (lf 1900720) (lf 828759097586614280) (lf 1900720) (lf 1900720)) (lf 123156846141484))) (node (node (node (lf 1204359) (lf 123159530496084) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 1026926274868150330) (lf 7315234829) (lf 7315234829)) (node (lf 52232775721031) (lf 134703462531104) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7453376399873705295892) (lf 3514795) (lf 3514795))) (node (node (lf 1187979) (lf 1026906483658801180) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 1008922878185996360) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 134704671424600) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 7969786164642314584102) (lf 3178821) (lf 3178821))) (node (node (lf 12282159251) (lf 8633941012189639344172) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 137997836353544) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835916005) (lf 7231790284410349322248) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424633) (lf 8560289168072744091736) (lf 3424633) (lf 3424633))) (node (node (lf 1297054836638056464) (lf 15033090100) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12175328513094792527882) (lf 1103490770289606676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056403) (lf 882780299124572168) (lf 2056403) (lf 2056403)) (lf 15032811531))) (node (node (node (lf 4630618117) (lf 136347495645195) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 128649974693946) (lf 7449468971) (lf 7449468971)) (node (lf 1549287205854937160) (lf 134702523793446) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 8633977032190565351452) (lf 1140957193) (lf 1140957193)) (node (lf 532527) (lf 123159530094676) (lf 532527) (lf 532527)) (node (lf 7315693667) (lf 1103500669249847366) (lf 7315693667) (lf 7315693667)) (node (lf 3178833) (lf 8191327237512327004198) (lf 3178833) (lf 3178833))) (node (node (lf 118759605059720) (lf 1026915279752085548) (lf 118759605059720) (lf 118759605059720)) (node (lf 127007486189767) (lf 134699301863432) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 7453160220494521352200) (lf 61030076604459) (lf 61030076604459)) (lf 3408255)) (node (node (lf 827427) (lf 1117019159478976564) (lf 827427) (lf 827427)) (node (lf 5436465223) (lf 1103473178237517846) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 8560262102494514708488) (lf 8121147479) (lf 8121147479)) (lf 123157517230134))) (node (node (node (lf 1237127) (lf 774704901304713244) (lf 1237127) (lf 1237127)) (node (lf 11879686289) (lf 1117021358502264890) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905995) (lf 1130511270018580522) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522845) (lf 828753601236353050) (lf 3522845) (lf 3522845))) (node (node (lf 5570207763) (lf 819749693805723692) (lf 5570207763) (lf 5570207763)) (node (lf 4765294659) (lf 1053967664244621398) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 138003608223824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 1044942878038360132) (lf 3277145) (lf 3277145))) (node (node (lf 18143888236565) (lf 1035927976698888244) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259986953) (lf 134699569905676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960551) (lf 882780298318970888) (lf 7449960551) (lf 7449960551)) (lf 1026906483658555399)) (node (node (lf 1035927981061849222) (lf 1008911881861595190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184723389923400) (lf 1130525562327777302) (lf 184723389923400) (lf 184723389923400)) (node (lf 1693419988130267224) (lf 765688905285763084) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 125351036928011)))) (node (node (node (node (lf 155659) (lf 1053947873035026443) (lf 155659) (lf 155659)) (node (lf 96218878664867) (lf 1026920777310224438) (lf 96218878664867) (lf 96218878664867)) (node (lf 102762974708232082422267924) (lf 1130522264061280282) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640652382) (lf 891794094777696276) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 80999653353768227677749252) (lf 1026906483658752028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957911) (lf 1053947873035239488) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913148743045081579550) (lf 1103500667773452336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506485) (lf 108857020432416) (lf 3506485) (lf 3506485))) (node (node (lf 10537312389) (lf 954857684640153644) (lf 10537312389) (lf 10537312389)) (node (lf 55531042021381) (lf 138002266234954) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 7305541231908302716936) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244399) (lf 1044942872669454404) (lf 3244399) (lf 3244399))) (node (node (lf 6375612447) (lf 109956934729780) (lf 6375612447) (lf 6375612447)) (node (lf 119310502109321) (lf 1130488178797658132) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 7969786148149640167432) (lf 679987) (lf 679987)) (lf 1116987273641295883))) (node (node (node (lf 1335435) (lf 15033491542) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 109956934729786) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 16844980256) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 8781541973183208931348) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 864776896133988380) (lf 1695889) (lf 1695889)) (node (lf 3959840811) (lf 123158724788296) (lf 3959840811) (lf 3959840811)) (node (lf 6913024067) (lf 134706147819630) (lf 6913024067) (lf 6913024067)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))) (node (node (lf 12416376981) (lf 1008916279237083180) (lf 12416376981) (lf 12416376981)) (node (lf 125908377182341) (lf 1130496974085505032) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 7969660047360073564168) (lf 136904835915977) (lf 136904835915977)) (lf 3539321)) (node (node (lf 352291) (lf 15033122868) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 134700107169812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1728691) (lf 8781532959386884407304) (lf 1728691) (lf 1728691)) (lf 126452897726516))) (node (node (node (lf 9463472261) (lf 126458870415371) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 126450683035706) (lf 11879702699) (lf 11879702699)) (node (lf 15101272277) (lf 1103490771497566246) (lf 15101272277) (lf 15101272277)) (node (lf 3326229) (lf 101165136740374) (lf 3326229) (lf 3326229))) (node (node (lf 2214731785) (lf 1026906483659030556) (lf 2214731785) (lf 2214731785)) (node (lf 450607) (lf 1117009263874228308) (lf 450607) (lf 450607)) (node (lf 128108474425541) (lf 1130531063107223622) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342673) (lf 891813893100847152) (lf 3342673) (lf 3342673))) (node (node (lf 50031738724379) (lf 8486529189186280128556) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035941177416278150) (lf 1103503963624030216) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355929156955920744490) (lf 8559964864919107715080) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 15033491467)) (node (node (lf 827437) (lf 954863182198292534) (lf 827437) (lf 827437)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 6272559594774731063308) (lf 974903) (lf 974903)) (lf 1053942377691824182))) (node (node (node (lf 4899086345) (lf 7379472334386467536924) (lf 4899086345) (lf 4899086345)) (node (lf 3959857203) (lf 1008916280579260480) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287955625000986) (lf 134701583564842) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277089) (lf 8560054946807259938842) (lf 3277089) (lf 3277089))) (node (node (lf 5570256915) (lf 954857684640104492) (lf 5570256915) (lf 5570256915)) (node (lf 5033746499) (lf 126458870415450) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 138004682096720) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 972886383511928902) (lf 3490139) (lf 3490139))) (node (node (lf 10478164982626875818004) (lf 116553870164020) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57730333745221) (lf 1130496974353940492) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943847) (lf 999873890375434248) (lf 16040943847) (lf 16040943847)) (lf 1116978477548142603)) (node (node (lf 319497) (lf 9150449851752004452406) (lf 319497) (lf 319497)) (node (lf 1513254010252492816) (lf 1130534358420930582) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933496) (lf 7305658327697637818380) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 126453166161978)))) (node (node (node (node (lf 548899) (lf 123158725189704) (lf 548899) (lf 548899)) (node (lf 1053937981860438154) (lf 8634103147273783115830) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510599237829) (lf 134701314785312) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 747678907372978196) (lf 3227907) (lf 3227907))) (node (node (lf 10537246853) (lf 819740900128636956) (lf 10537246853) (lf 10537246853)) (node (lf 135801968320663) (lf 1053965470992777280) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269275294) (lf 1130534360165761072) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 828755801064947750) (lf 3440955) (lf 3440955))) (node (node (lf 954848892909928580) (lf 1053936877918699564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13490495683) (lf 1130480481410842632) (lf 13490495683) (lf 13490495683)) (node (lf 8121032807) (lf 8559919828922833928200) (lf 8121032807) (lf 8121032807)) (node (lf 3482023) (lf 1044943972181082182) (lf 3482023) (lf 3482023))) (node (node (lf 253975) (lf 1035937872303685684) (lf 253975) (lf 253975)) (node (lf 972888033719779464) (lf 1130494775867523092) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007267) (lf 909828288926007304) (lf 2007267) (lf 2007267)) (lf 105562176487476))) (node (node (node (lf 1597603) (lf 126450683002891) (lf 1597603) (lf 1597603)) (node (lf 103365704237196) (lf 1053952271081603130) (lf 103365704237196) (lf 103365704237196)) (node (lf 103367511432038939215151174) (lf 134705744511008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 693636808134836246) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 8486367050803601473564) (lf 1302663) (lf 1302663)) (node (lf 12953559213) (lf 123158724821064) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 138001863278660) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 1044936279760633894) (lf 3260743) (lf 3260743))) (node (node (lf 14564139159) (lf 1008922876306948140) (lf 14564139159) (lf 14564139159)) (node (lf 47834058006599) (lf 138001058430984) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 5682272789415183171592) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869)) (node (node (lf 6644097059) (lf 125359358771252) (lf 6644097059) (lf 6644097059)) (node (lf 14832672909) (lf 1103509461987557396) (lf 14832672909) (lf 14832672909)) (node (lf 958549) (lf 8191246156226359771144) (lf 958549) (lf 958549)) (lf 136347495333899))) (node (node (node (lf 13221601413) (lf 136354475368568) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 126458870415418) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930377) (lf 137999850012710) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 1026943870812586012) (lf 5436088337) (lf 5436088337)) (node (lf 175926222913568) (lf 9150611997831264501844) (lf 175926222913568) (lf 175926222913568)) (node (lf 134155989721284) (lf 138002265931850) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473749) (lf 8191246178216592326704) (lf 3473749) (lf 3473749))) (node (node (lf 85232590957989897477251082) (lf 100059450884148) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964805) (lf 1103512759717183496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498763946) (lf 828747002958528520) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 819740897712504839)) (node (node (lf 3691372583) (lf 1026920777309962294) (lf 3691372583) (lf 3691372583)) (node (lf 7449862223) (lf 1103490770423824406) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7305586270103599759372) (lf 16712130791) (lf 16712130791)) (lf 116553870163979))) (node (node (node (lf 900799099506311300) (lf 1008900885000323100) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959840803) (lf 1008922877649125440) (lf 3959840803) (lf 3959840803)) (node (lf 6241869909) (lf 1130525563669954602) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 101165405175834) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 1026915279751774252) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 1053968763756265562) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 1130531064717836382) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 111063023091786) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 128649974464564) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852041) (lf 1103490769752735756) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023)) (lf 819749699509993516)) (node (node (lf 7046750217) (lf 8412616117599299239990) (lf 7046750217) (lf 7046750217)) (node (lf 6107603027) (lf 1103475377529241626) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 101164465651724) (lf 2056427) (lf 2056427)) (lf 136347495383051)))) (node (node (node (node (lf 1204357) (lf 1035937874786959432) (lf 1204357) (lf 1204357)) (node (lf 3288703019) (lf 954868679756480570) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834406036) (lf 138000520839200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 101165002522644) (lf 3293443) (lf 3293443))) (node (node (lf 647185) (lf 8633895967397272535068) (lf 647185) (lf 647185)) (node (lf 9076626847213796245654) (lf 9150611986836148224064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958095064) (lf 134703731900490) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277119) (lf 8781415882289246978086) (lf 3277119) (lf 3277119))) (node (node (lf 10256777044238822162438) (lf 864785692227010604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182403) (lf 1130485978969063432) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258185) (lf 666607513789169672) (lf 7047258185) (lf 7047258185)) (node (lf 3506547) (lf 999910174259544138) (lf 3506547) (lf 3506547))) (node (node (lf 14966579355) (lf 123159530078260) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 134702523645972) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 1044936277747367944) (lf 2023651) (lf 2023651)) (lf 9060401204))) (node (node (node (lf 73733) (lf 15033524314) (lf 73733) (lf 73733)) (node (lf 401455) (lf 1053958868151468090) (lf 401455) (lf 401455)) (node (lf 48934106603593) (lf 1130496976098770982) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 82468741054486) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 900805693153017884) (lf 1695903) (lf 1695903)) (node (lf 4362559543) (lf 1117015866312949832) (lf 4362559543) (lf 4362559543)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7969885243834116915238) (lf 3195211) (lf 3195211))) (node (node (lf 14564139145) (lf 9150539918246993887276) (lf 14564139145) (lf 14564139145)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930565173323) (lf 6493929528659879837704) (lf 59930565173323) (lf 59930565173323)) (lf 3506557)) (node (node (lf 12013887651) (lf 1035953265466703924) (lf 12013887651) (lf 12013887651)) (node (lf 120959836651660) (lf 1103466581167652886) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007253) (lf 972852292208951304) (lf 2007253) (lf 2007253)) (lf 864791188308672523))) (node (node (node (lf 188423) (lf 1117019159478976519) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1053967664244621370) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454554312) (lf 1130531060959739942) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195163) (lf 747682203089240090) (lf 3195163) (lf 3195163))) (node (node (lf 11879456905) (lf 8486529180390187106332) (lf 11879456905) (lf 11879456905)) (node (lf 12953551024) (lf 126458870415446) (lf 12953551024) (lf 12953551024)) (node (lf 57731273252903) (lf 1130534361910591562) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 909834889216999492) (lf 3408215) (lf 3408215))) (node (node (lf 86871888846986) (lf 100061329932340) (lf 86871888846986) (lf 86871888846986)) (node (lf 57729796874311) (lf 1103464381473275916) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 747672307484590088) (lf 7315742765) (lf 7315742765)) (lf 85770967367708)) (node (node (lf 88859811120685952352403462) (lf 7379562420672666271798) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 137998776270870) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 6493947545257412608012) (lf 2039929) (lf 2039929)) (lf 15032860679))) (node (node (node (lf 352267) (lf 9150359765465805717532) (lf 352267) (lf 352267)) (node (lf 3557187605) (lf 9150539929242110165056) (lf 3557187605) (lf 3557187605)) (node (lf 1843421) (lf 1130534359763107882) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 891797393983979546) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 7822239236948668891180) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 1053967672163516516) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 5534653800828964536328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 122058139484240) (lf 3457383) (lf 3457383))) (node (node (lf 990895282651873428) (lf 105558888153140) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 99135754527523827993837576) (lf 137998105182220) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1949928) (lf 747672310303211528) (lf 1949928) (lf 1949928)) (lf 864785690750451723)) (node (node (lf 7046832137) (lf 1008922876978036790) (lf 7046832137) (lf 7046832137)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 7305586274501646270484) (lf 2056381) (lf 2056381)) (lf 123158187737095))))) (node (node (node (node (node (lf 155653) (lf 1026926277485690944) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 123157516828726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 1130514567479771162) (lf 51132995510293) (lf 51132995510293)) (node (lf 974959) (lf 693635711844433940) (lf 974959) (lf 974959))) (node (node (lf 1663115) (lf 954848888547082268) (lf 1663115) (lf 1663115)) (node (lf 3691307031) (lf 123158187950144) (lf 3691307031) (lf 3691307031)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 108863999754272) (lf 3375413) (lf 3375413))) (node (node (lf 10537312403) (lf 8633895976193365557292) (lf 10537312403) (lf 10537312403)) (node (lf 55530236715075) (lf 137999045009434) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266164902) (lf 6493884492663606050824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309933) (lf 891820483728162884) (lf 3309933) (lf 3309933))) (node (node (lf 2214846491) (lf 1053947873035026484) (lf 2214846491) (lf 2214846491)) (node (lf 119310502125705) (lf 1103464382010146836) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 7231916385199915925512) (lf 974947) (lf 974947)) (lf 123156846174252))) (node (node (node (lf 1335431) (lf 1035944471588290644) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 1035933474257109050) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232775720983) (lf 138001997414432) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 891794095449096212) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 1053928081825677340) (lf 1187975) (lf 1187975)) (node (lf 16711622839) (lf 8412670170690432434248) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 134705074077790) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 8560081975002093977638) (lf 3195205) (lf 3195205))) (node (node (lf 12282224791) (lf 9150449846254446313516) (lf 12282224791) (lf 12282224791)) (node (lf 15369674949) (lf 1103473177297993736) (lf 15369674949) (lf 15369674949)) (node (lf 128108608659657) (lf 7305577260705321746440) (lf 128108608659657) (lf 128108608659657)) (lf 3449251)) (node (node (lf 1297071879269629968) (lf 125351037157428) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 99740291233317385788735498) (lf 1130512368053829652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 7969876220142187741192) (lf 2056371) (lf 2056371)) (lf 15033524276))) (node (node (node (lf 172037) (lf 136348770959450) (lf 172037) (lf 172037)) (node (lf 385063) (lf 136347495612474) (lf 385063) (lf 385063)) (node (lf 1549304248486510664) (lf 138001058676774) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195157) (lf 7305676347593705472022) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 1008922875233206300) (lf 2214731789) (lf 2214731789)) (node (lf 3959873583) (lf 1026937269984608340) (lf 3959873583) (lf 3959873583)) (node (lf 7047258181) (lf 1103503967784779846) (lf 7047258181) (lf 7047258181)) (node (lf 3211601) (lf 8781623047872106397734) (lf 3211601) (lf 3211601))) (node (node (lf 118759605043336) (lf 1116987273641672748) (lf 118759605043336) (lf 118759605043336)) (node (lf 927851487757353094) (lf 137997836746760) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 58830516477995) (lf 675614716265152520) (lf 58830516477995) (lf 58830516477995)) (lf 3441023)) (node (node (lf 6778429475) (lf 1117021358502264884) (lf 6778429475) (lf 6778429475)) (node (lf 6376005711) (lf 1130494776001740822) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 8781623031379431981064) (lf 8121147447) (lf 8121147447)) (lf 123157517262902))) (node (node (node (lf 1368199) (lf 6715389547731715719196) (lf 1368199) (lf 1368199)) (node (lf 12953460881) (lf 7822320312737077985344) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 1103490771766001706) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 7305658335394219212826) (lf 3178785) (lf 3178785))) (node (node (lf 1812127763) (lf 94561892728876) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 1117018059967332438) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 134705744511056) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 1071964475802632260) (lf 3359067) (lf 3359067))) (node (node (lf 18143888236557) (lf 1053942375476805684) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852101) (lf 137998104789004) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960527) (lf 891787497707929608) (lf 7449960527) (lf 7449960527)) (lf 1035913685262712860)) (node (node (lf 1035927981531652230) (lf 8412580088802280210486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513254010252492816) (lf 1103509462121775126) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 891789696731185164) (lf 136905775325369) (lf 136905775325369)) (lf 125353654517818)))) (node (node (node (node (lf 548875) (lf 1116998270033264704) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 1035927976699183158) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726246480931749908) (lf 1130525562596212762) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 81369229426708) (lf 3162371) (lf 3162371))) (node (node (lf 9887580933094851559428) (lf 1116978477548339228) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 1116998268757950528) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212558) (lf 1130522265537675312) (lf 15034212558) (lf 15034212558)) (node (lf 3522869) (lf 972886377069330464) (lf 3522869) (lf 3522869))) (node (node (lf 14295474325) (lf 94564040261676) (lf 14295474325) (lf 14295474325)) (node (lf 11953868501719538221060) (lf 16845283408) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273498697) (lf 630578719991365640) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 8560262135479863541828) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 109957203165236) (lf 2080595991) (lf 2080595991)) (node (lf 128106595131529) (lf 134700106776596) (lf 128106595131529) (lf 128106595131529)) (node (lf 13651122103079349665842) (lf 8560081958509419560968) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116987274916986924))) (node (node (node (lf 1597579) (lf 15033090059) (lf 1597579) (lf 1597579)) (node (lf 103365905588394) (lf 109957203165242) (lf 103365905588394) (lf 103365905588394)) (node (lf 52232641372183) (lf 134704670638112) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 972858889278717972) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 864776896402423836) (lf 1302667) (lf 1302667)) (node (lf 3959840795) (lf 1026930672914841672) (lf 3959840795) (lf 3959840795)) (node (lf 6913024035) (lf 1103490773510832196) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 101166210482214) (lf 3162439) (lf 3162439))) (node (node (lf 14563860629) (lf 8412616112101741101100) (lf 14563860629) (lf 14563860629)) (node (lf 8412670170696942895236) (lf 1103478674856214536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 8191020976244990836744) (lf 16712016101) (lf 16712016101)) (lf 3187075)) (node (node (lf 417827) (lf 125351037190196) (lf 417827) (lf 417827)) (node (lf 14832722117) (lf 137998642053140) (lf 14832722117) (lf 14832722117)) (node (lf 9224480056518695862450) (lf 7453376393276635529224) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126450682724363))) (node (node (node (lf 10000343173) (lf 128657893703691) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 128649974726714) (lf 11879702695) (lf 11879702695)) (node (lf 136903762026697) (lf 1130512369261789222) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391))) (node (node (lf 3288473609) (lf 1116978477548617756) (lf 3288473609) (lf 3288473609)) (node (lf 11732417493144888000542) (lf 1026943874570682452) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1099005867797004484) (lf 1103512763877933126) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375445) (lf 101166881570864) (lf 3375445) (lf 3375445))) (node (node (lf 50031738707987) (lf 9150611975841031946284) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035941177349128326) (lf 1130525561388253192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164155175485482) (lf 693629111553441800) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 774704907143184412)) (node (node (lf 434181) (lf 100061329965110) (lf 434181) (lf 434181)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7305577262904345001996) (lf 7986798679) (lf 7986798679)) (lf 105557411708939))) (node (node (node (lf 9740205138888510980100) (lf 7822194192156302082076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187603) (lf 8412616123096857378880) (lf 3557187603) (lf 3557187603)) (node (lf 12765561280206010400794) (lf 138000118448170) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326241) (lf 7305703371390492999706) (lf 3326241) (lf 3326241))) (node (node (lf 10134659219) (lf 94563771777068) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 128657893703770) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 1103503968992739416) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539291) (lf 999907981276201030) (lf 3539291) (lf 3539291))) (node (node (lf 10478164980977407000588) (lf 6040272948) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933166948361) (lf 1130500272888872972) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 1044909887320227848) (lf 16040943823) (lf 16040943823)) (lf 1116978478823964700)) (node (node (lf 860199) (lf 7822320307239519846454) (lf 860199) (lf 860199)) (node (lf 184723389874192) (lf 134700509429786) (lf 184723389874192) (lf 184723389874192)) (node (lf 1121531563521802424) (lf 747674509326467084) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 128649974464519)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930675263766600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 8634112154473037873206) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311307415701) (lf 137999849668640) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 7305703368091958116372) (lf 3252619) (lf 3252619))) (node (node (lf 11610988677) (lf 1008906382558543900) (lf 11610988677) (lf 11610988677)) (node (lf 828762948696850582) (lf 1117015865776078912) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123160269275294) (lf 134703329247300) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 7453250308979743342630) (lf 3506491) (lf 3506491))) (node (node (lf 1237015) (lf 1116987273641410604) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 1103463281693196296) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274569) (lf 8781280757807751200776) (lf 7047274569) (lf 7047274569)) (node (lf 3359091) (lf 8191327255104513048646) (lf 3359091) (lf 3359091))) (node (node (lf 6375596055) (lf 1053952271081603124) (lf 6375596055) (lf 6375596055)) (node (lf 1044945627757707400) (lf 1103475377126588436) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007251) (lf 101164197216264) (lf 2007251) (lf 2007251)) (lf 105557411659787))) (node (node (node (lf 7158066364012550996100) (lf 136347495612427) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365905588364) (lf 116554273030202) (lf 103365905588364) (lf 103365905588364)) (node (lf 103367511432038939215151126) (lf 138004279394336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 828747003898052630) (lf 3260685) (lf 3260685))) (node (node (lf 1433735) (lf 8633941003393546321948) (lf 1433735) (lf 1433735)) (node (lf 12953559197) (lf 1026943873765376072) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 1071957877524906022) (lf 3342663) (lf 3342663))) (node (node (lf 12416360585) (lf 8412670155297269645356) (lf 12416360585) (lf 12416360585)) (node (lf 56630687899719) (lf 1103489669972656136) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 675614713043927048) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 11476983971) (lf 126458870415412) (lf 11476983971) (lf 11476983971)) (node (lf 14765605060) (lf 1130531059751780372) (lf 14765605060) (lf 14765605060)) (node (lf 958517) (lf 8560181037701221892104) (lf 958517) (lf 958517)) (lf 136348770959412))) (node (node (node (lf 13221666949) (lf 1035953265466703883) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 128657893703738) (lf 16040452263) (lf 16040452263)) (node (lf 15101272265) (lf 1103500667102363686) (lf 15101272265) (lf 15101272265)) (node (lf 3293463) (lf 909809593470238742) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 1035951070067343388) (lf 5436219409) (lf 5436219409)) (node (lf 106115557171377) (lf 9150621005030519259220) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 1130522267282505802) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 972874282441506864) (lf 3490133) (lf 3490133))) (node (node (lf 85232590957989897410068490) (lf 864791188308672564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259987013) (lf 1130534357481406472) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498567338) (lf 7305604282303086018568) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 819740903416971292)) (node (node (lf 6912598055) (lf 1035927976698921014) (lf 6912598055) (lf 6912598055)) (node (lf 13893198023) (lf 1130512368188047382) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 675616915288408076) (lf 16712130743) (lf 16712130743)) (lf 9060433978))) (node (node (node (lf 1138699) (lf 8412490002516081475612) (lf 1138699) (lf 1138699)) (node (lf 3959840787) (lf 8412670166292385923136) (lf 3959840787) (lf 3959840787)) (node (lf 6241869853) (lf 1103509463463952426) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 972878684917268506) (lf 3457321) (lf 3457321))) (node (node (lf 10403111059) (lf 1035922479140732972) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 1117019159478976602) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 972888582535184458) (lf 3391845) (lf 3391845))) (node (node (lf 103914386137229) (lf 136347495383092) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874249) (lf 1130512367516958732) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411994831) (lf 7231871349203642138632) (lf 131407411994831) (lf 131407411994831)) (lf 94561892663303)) (node (node (lf 401417) (lf 8486403093894271664182) (lf 401417) (lf 401417)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 7969885229540465754124) (lf 893021) (lf 893021)) (lf 900825487650652224)))) (node (node (node (node (lf 1335429) (lf 1117002667811340360) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 105558888153146) (lf 26941055131661) (lf 26941055131661)) (node (lf 9002984002601856041108) (lf 16443179040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 972878684514615316) (lf 3318163) (lf 3318163))) (node (node (lf 647179) (lf 864776894657544220) (lf 647179) (lf 647179)) (node (lf 1107986675685179542) (lf 9150620994035402981440) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101313244) (lf 138002266783818) (lf 15101313244) (lf 15101313244)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 864785692495446060) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14295834821) (lf 1103466580228128776) (lf 14295834821) (lf 14295834821)) (node (lf 8121032777) (lf 6124985639985762959368) (lf 8121032777) (lf 8121032777)) (node (lf 3252619) (lf 999917870841004112) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 1026937269984591924) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 138001058529300) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 1071957875511640072) (lf 2023635) (lf 2023635)) (lf 6040223755))) (node (node (node (lf 4630585349) (lf 125351037190155) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 6040502330) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1103478676869480486) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 6272640665065582018582) (lf 3244303) (lf 3244303))) (node (node (lf 1695919) (lf 1008916278163341340) (lf 1695919) (lf 1695919)) (node (lf 532539) (lf 8486529204579442917448) (lf 532539) (lf 532539)) (node (lf 15772442819) (lf 1130514570432561222) (lf 15772442819) (lf 15772442819)) (node (lf 3260747) (lf 8560181054193896308774) (lf 3260747) (lf 3260747))) (node (node (lf 101165137297544) (lf 123156845740076) (lf 101165137297544) (lf 101165137297544)) (node (lf 98531217821735768226848774) (lf 1130512367248523272) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 828744803935240200) (lf 59930564976683) (lf 59930564976683)) (lf 3539325)) (node (node (lf 15235113123) (lf 1053967664244621364) (lf 15235113123) (lf 15235113123)) (node (lf 14765555852) (lf 1130488178931875862) (lf 14765555852) (lf 14765555852)) (node (lf 2023543) (lf 1044909887320621064) (lf 2023543) (lf 2023543)) (lf 900819990092513334))) (node (node (node (lf 319495) (lf 1117019160485757030) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 1117018059967332410) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189259) (lf 1130534359494672422) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277083) (lf 765696601867157530) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 8634103132980131954716) (lf 1204243) (lf 1204243)) (node (lf 12953518256) (lf 128657893703766) (lf 12953518256) (lf 12953518256)) (node (lf 61029808365639) (lf 134704670638160) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473751) (lf 107764488208452) (lf 3473751) (lf 3473751))) (node (node (lf 85772310036618) (lf 100061598367796) (lf 85772310036618) (lf 85772310036618)) (node (lf 44535120453641) (lf 1130485979237498892) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 765686706262507528) (lf 7315693613) (lf 7315693613)) (lf 85770967400476)) (node (node (lf 127005875298467) (lf 7822284278442500816950) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1103500666028621846) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164312) (lf 828747003226963980) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 15033491514))) (node (node (node (lf 614411) (lf 819740897712701468) (lf 614411) (lf 614411)) (node (lf 1387172460461703188) (lf 105559156768832) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101304989) (lf 134702523875376) (lf 15101304989) (lf 15101304989)) (node (lf 3260715) (lf 765703198936973344) (lf 3260715) (lf 3260715))) (node (node (lf 46732801122323) (lf 819749695953223724) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235375299) (lf 1117018066946818148) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 5682227753418909384712) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3228009) (lf 127555697705040) (lf 3228009) (lf 3228009))) (node (node (lf 990895282651873420) (lf 105559156588596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 119310502125765) (lf 1103500665357533196) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973810352) (lf 7969741112153366380552) (lf 15973810352) (lf 15973810352)) (lf 900814492534374444)) (node (node (lf 1333122667527847944) (lf 8412670160794827784246) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 116562394103954) (lf 1103489671180615706) (lf 116562394103954) (lf 116562394103954)) (node (lf 2007261) (lf 675621313334919188) (lf 2007261) (lf 2007261)) (lf 123158188318784))))) (node (node (node (node (node (lf 548869) (lf 1035933476740448320) (lf 548869) (lf 548869)) (node (lf 90068884532267570048622602) (lf 1026920777310191670) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 137999044706330) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974943) (lf 747678904554356756) (lf 974943) (lf 974943))) (node (node (lf 1155085) (lf 85767947190300) (lf 1155085) (lf 1155085)) (node (lf 7986405399) (lf 1026926274868363328) (lf 7986405399) (lf 7986405399)) (node (lf 6376087639) (lf 134701986218032) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 12348686368) (lf 3391797) (lf 3391797))) (node (node (lf 14295408787) (lf 864785690750566444) (lf 14295408787) (lf 14295408787)) (node (lf 55531042021443) (lf 138000118751274) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 828739306377019400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342701) (lf 7969885260326791331908) (lf 3342701) (lf 3342701))) (node (node (lf 2214846487) (lf 1116998268757737524) (lf 2214846487) (lf 2214846487)) (node (lf 128106595147913) (lf 1130485979774369812) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 7305703361494888349704) (lf 974931) (lf 974931)) (lf 1026915282369413164))) (node (node (node (lf 1597575) (lf 1035944469373550603) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 1053947873035026490) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 138002265882656) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7969885233938512265236) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 7379562406379015110684) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 8486457146985404858440) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 138003608961118) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 882806693175001126) (lf 3227973) (lf 3227973))) (node (node (lf 819742003734659206) (lf 7822320301741961707564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14295801989) (lf 1130494775062216712) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 7453151213295266594824) (lf 16712016103) (lf 16712016103)) (lf 3473785)) (node (node (lf 1335331) (lf 126450683002932) (lf 1335331) (lf 1335331)) (node (lf 15772278987) (lf 1103492969312894996) (lf 15772278987) (lf 15772278987)) (node (lf 1859795) (lf 8191237149027105013768) (lf 1859795) (lf 1859795)) (lf 125351036878859))) (node (node (node (lf 4630683653) (lf 125359359058020) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 15033122874) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493385) (lf 1103489671985922086) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227925) (lf 7305703369191469744150) (lf 3227925) (lf 3227925))) (node (node (lf 3288473613) (lf 8412670146501176623132) (lf 3288473613) (lf 3288473613)) (node (lf 483383) (lf 123159530127444) (lf 483383) (lf 483383)) (node (lf 7315693637) (lf 1130525565549002822) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 972878685991010346) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 1026943871886327852) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 1103500665089097736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164705535475786) (lf 7969669054559328321544) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 9328607239)) (node (node (lf 434221) (lf 864791188308705334) (lf 434221) (lf 434221)) (node (lf 7449747535) (lf 1103475377260806166) (lf 7449747535) (lf 7449747535)) (node (lf 974951) (lf 8560289124092278980616) (lf 974951) (lf 974951)) (lf 1026920779927552054))) (node (node (node (lf 1630343) (lf 774704901707366428) (lf 1630343) (lf 1630343)) (node (lf 864788446912544912) (lf 900825484362317888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 1130512369530224682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 6494019610548032061466) (lf 3211553) (lf 3211553))) (node (node (lf 3422740499) (lf 864785690750517292) (lf 3422740499) (lf 3422740499)) (node (lf 5570601027) (lf 1117019159478976598) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643271) (lf 138004279394384) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 909835988728627270) (lf 3391835) (lf 3391835))) (node (node (lf 15944730714125) (lf 105557411708980) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874309) (lf 1103473177566429196) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927759) (lf 74772159660040) (lf 7449927759) (lf 7449927759)) (lf 1053928084040663068)) (node (node (lf 8486322024707295297670) (lf 8486367065097252634678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513254010252492816) (lf 1130531059885998102) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136904835801273) (lf 6272640659568023879692) (lf 136904835801273) (lf 136904835801273)) (lf 126452897726522)))) (node (node (node (node (lf 286739) (lf 954873081225707592) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 1026943872557416502) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726248130400518164) (lf 1130531060154433562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))) (node (node (lf 9887652990688889487364) (lf 819740897981153308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802102669479) (lf 1026943873228505152) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269275294) (lf 1130525564072607792) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 118753162035232) (lf 3359031) (lf 3359031))) (node (node (lf 14295408773) (lf 123156845510700) (lf 14295408773) (lf 14295408773)) (node (lf 11953940559313576148996) (lf 138004682154094) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274597) (lf 7969624018563054534664) (lf 7047274597) (lf 7047274597)) (node (lf 3309935) (lf 972886377069412422) (lf 3309935) (lf 3309935))) (node (node (lf 253979) (lf 123158724673588) (lf 253979) (lf 253979)) (node (lf 128107668906121) (lf 137998641659924) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023669) (lf 882806691161735176) (lf 2023669) (lf 2023669)) (lf 3892740107))) (node (node (node (lf 1335443) (lf 15033524310) (lf 1335443) (lf 1335443)) (node (lf 96768634470540) (lf 123158724673594) (lf 96768634470540) (lf 96768634470540)) (node (lf 65427317907479) (lf 138003205521440) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178765) (lf 1044916484390387732) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 1008911880116764700) (lf 1433739) (lf 1433739)) (node (lf 3959775259) (lf 1035937872303800392) (lf 3959775259) (lf 3959775259)) (node (lf 15504023779) (lf 1130512371275055172) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 972878685722574886) (lf 3211591) (lf 3211591))) (node (node (lf 12416376969) (lf 954857684774584364) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 1130500272620437512) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 8559955857719852957704) (lf 15638241481) (lf 15638241481)) (lf 3219847)) (node (node (lf 2886000675) (lf 128649974726708) (lf 2886000675) (lf 2886000675)) (node (lf 13624713357) (lf 1103500665894404116) (lf 13624713357) (lf 13624713357)) (node (lf 991349) (lf 891787498379329544) (lf 991349) (lf 991349)) (lf 128649974415367))) (node (node (node (lf 13221568645) (lf 136354475335800) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 136347495645242) (lf 16040468655) (lf 16040468655)) (node (lf 14564368585) (lf 1130514568285077542) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543))) (node (node (lf 5435957257) (lf 123155772031004) (lf 5435957257) (lf 5435957257)) (node (lf 1581121) (lf 1117015867118256212) (lf 1581121) (lf 1581121)) (node (lf 134155989721314) (lf 1130534361642156102) (lf 134155989721314) (lf 134155989721314)) (node (lf 3391829) (lf 972878686393663536) (lf 3391829) (lf 3391829))) (node (node (lf 85231410240267290920763402) (lf 9150620983040286703660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 1103509461182251016) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 6125012661583527231496) (lf 131407411765419) (lf 131407411765419)) (lf 85765396856843)) (node (node (lf 827445) (lf 100061598400566) (lf 827445) (lf 827445)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 666609716033650700) (lf 7986798647) (lf 7986798647)) (lf 105562444922938))) (node (node (node (lf 13490004101) (lf 774704903586414620) (lf 13490004101) (lf 13490004101)) (node (lf 3959873587) (lf 954868679890862144) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 1103500667370799146) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 882806692369694746) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 94564040212524) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 136354475212890) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 1103509466550960216) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277151) (lf 1044943977549987910) (lf 3277151) (lf 3277151))) (node (node (lf 86322065875085) (lf 15032860724) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 134702523580428) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 6272640657369000624136) (lf 16040943791) (lf 16040943791)) (lf 94561490010123)) (node (node (lf 3288653833) (lf 900819986804178998) (lf 3288653833) (lf 3288653833)) (node (lf 1728595) (lf 137999044313114) (lf 1728595) (lf 1728595)) (node (lf 9187586568371679461560) (lf 828759097855049740) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 128649974464523)))) (node (node (node (node (lf 1106053) (lf 1035937874518523976) (lf 1106053) (lf 1106053)) (node (lf 1053937981793255562) (lf 9150620988537844842550) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510330671253) (lf 134701583253536) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 792714903646765076) (lf 3260675) (lf 3260675))) (node (node (lf 11611119757) (lf 8412535038512355262492) (lf 11611119757) (lf 11611119757)) (node (lf 1107986675685277862) (lf 8486529200181396406336) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14966964382) (lf 134703463465030) (lf 14966964382) (lf 14966964382)) (node (lf 3522875) (lf 765703201487142950) (lf 3522875) (lf 3522875))) (node (node (lf 10256632915856606773254) (lf 7379562415175108132908) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14295802051) (lf 1130484879457419272) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738633) (lf 5534689829625983565832) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391859) (lf 8560262136579375169606) (lf 3391859) (lf 3391859))) (node (node (lf 778271) (lf 1117002666804314164) (lf 778271) (lf 778271)) (node (lf 1044953874296258696) (lf 1130496974890811412) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007219) (lf 972878683709308936) (lf 2007219) (lf 2007219)) (lf 109960223064116))) (node (node (node (lf 872488965) (lf 15033491546) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 123159530078266) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 134706147213344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326221) (lf 693636811356061718) (lf 3326221) (lf 3326221))) (node (node (lf 1695879) (lf 9150449837458353291292) (lf 1695879) (lf 1695879)) (node (lf 12684992669) (lf 1035951073020133448) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 1130525565414785092) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 882796791798988838) (lf 3457353) (lf 3457353))) (node (node (lf 14563844233) (lf 8486457131592242069548) (lf 14563844233) (lf 14563844233)) (node (lf 56630687883331) (lf 1130511267736879112) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084363) (lf 6124994647185017716744) (lf 61030211084363) (lf 61030211084363)) (lf 3441021)) (node (node (lf 12013854883) (lf 128657893703732) (lf 12013854883) (lf 12013854883)) (node (lf 13557596300) (lf 1103512760522489876) (lf 13557596300) (lf 13557596300)) (node (lf 2040053) (lf 909801896888844296) (lf 2040053) (lf 2040053)) (lf 100059450884107))) (node (node (node (lf 1105927) (lf 1053967664244621323) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 136354475212858) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1130522264866586662) (lf 16711950553) (lf 16711950553)) (node (lf 3326231) (lf 972859988790345750) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 1053965468576858140) (lf 9731940489) (lf 9731940489)) (node (lf 106115490054320) (lf 15033122902) (lf 106115490054320) (lf 106115490054320)) (node (lf 61029942616135) (lf 1130525565817438282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 8191327243009885143088) (lf 3539285) (lf 3539285))) (node (node (lf 87421711769747) (lf 900819985864507444) (lf 87421711769747) (lf 87421711769747)) (node (lf 40136939708425) (lf 1103463281961631756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126029114627145898) (lf 7453178234893030866952) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 900805696441352220)) (node (node (lf 6912663591) (lf 1053942375476838454) (lf 6912663591) (lf 6912663591)) (node (lf 14966972619) (lf 1130514567211335702) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943)) (lf 6040272907))) (node (node (node (lf 106507) (lf 8486276978811053899804) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 8486457142587358347328) (lf 12282388643) (lf 12282388643)) (node (lf 6241820701) (lf 1130531061228175402) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 999900282681540634) (lf 3162411) (lf 3162411))) (node (node (lf 14161207443) (lf 1116987273641361452) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 1117021358502264922) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 1130534363923857512) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 1071967774337515594) (lf 3424613) (lf 3424613))) (node (node (lf 846763051944411276) (lf 900825483422728244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745161) (lf 1130514566540247052) (lf 57730333745161) (lf 57730333745161)) (node (lf 1076488969238724782) (lf 7305658325498614562824) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 94561892663307)) (node (node (lf 860209) (lf 954863182332723254) (lf 860209) (lf 860209)) (node (lf 5839151171) (lf 1130500273828397082) (lf 5839151171) (lf 5839151171)) (node (lf 208914994790492) (lf 972854491232206860) (lf 208914994790492) (lf 208914994790492)) (lf 105562176667712)))) (node (node (node (node (lf 1597573) (lf 1117002668079775816) (lf 1597573) (lf 1597573)) (node (lf 3020251149) (lf 105559156588602) (lf 3020251149) (lf 3020251149)) (node (lf 9003002017000365523092) (lf 16845832224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211))) (node (node (lf 647215) (lf 85767947239452) (lf 647215) (lf 647215)) (node (lf 1107986125593821334) (lf 9150639008433912496192) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101313240) (lf 16443179088) (lf 15101313240) (lf 15101313240)) (node (lf 3440961) (lf 7305703377987562766374) (lf 3440961) (lf 3440961))) (node (node (lf 84023517546408279781031942) (lf 1008911881190506540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369576645) (lf 1130488177992351752) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757368004680) (lf 6493920521460625080328) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375481) (lf 1044953867785797712) (lf 3375481) (lf 3375481))) (node (node (lf 122056462254230) (lf 1053958868151468084) (lf 122056462254230) (lf 122056462254230)) (node (lf 58829979607107) (lf 1103489670777962516) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7305793433487435923464) (lf 2023603) (lf 2023603)) (lf 9328869428))) (node (node (node (lf 1409392645) (lf 126452897726554) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 15033090106) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 1130500274633703462) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 7600842271574581133446) (lf 8412616103305648078876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362526767) (lf 9150611991234194735176) (lf 4362526767) (lf 4362526767)) (node (lf 15772442787) (lf 134703462613062) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 972868784883367974) (lf 3293515) (lf 3293515))) (node (node (lf 118757323341960) (lf 1026915279752052780) (lf 118757323341960) (lf 118757323341960)) (node (lf 98531217821735768159698950) (lf 1103492968507588616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 7231799291609604079624) (lf 61030076801099) (lf 61030076801099)) (lf 3359103)) (node (node (lf 1017911383730471075) (lf 1117018059967332404) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1695823) (lf 134700240994326) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 1071931485487497224) (lf 991351) (lf 991351)) (lf 100064618528822))) (node (node (node (lf 581639) (lf 1117019159478976523) (lf 581639) (lf 581639)) (node (lf 12953460911) (lf 1053968763756265530) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189211) (lf 1130500274902138922) (lf 52233044189211) (lf 52233044189211)) (node (lf 3440925) (lf 891797393312579610) (lf 3440925) (lf 3440925))) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 106115490054320) (lf 136354475212886) (lf 106115490054320) (lf 106115490054320)) (node (lf 61029808136231) (lf 138003205521488) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 972885284000301124) (lf 3490135) (lf 3490135))) (node (node (lf 86871821664394) (lf 123157516566580) (lf 86871821664394) (lf 86871821664394)) (node (lf 57730333745223) (lf 1103466580496564236) (lf 57730333745223) (lf 57730333745223)) (node (lf 1639370194860933164) (lf 792708304429383688) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 123155771523079)) (node (node (lf 819750800901554310) (lf 864791189785149494) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 1130522263792844822) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 7305604284502109274124) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15033524282))) (node (node (node (lf 1155211) (lf 85765799706652) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 123158187917376) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 138001058758704) (lf 1810645) (lf 1810645)) (node (lf 3309867) (lf 101166210138144) (lf 3309867) (lf 3309867))) (node (node (lf 46732801187861) (lf 1008906383632285740) (lf 46732801187861) (lf 46732801187861)) (node (lf 8338874188302428700867) (lf 1117019166458445926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 630578716770140168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391851) (lf 999917876880851032) (lf 3391851) (lf 3391851))) (node (node (lf 8117414155484147122316) (lf 123158187737140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595147973) (lf 1130525561656688652) (lf 128106595147973) (lf 128106595147973)) (node (lf 1949872) (lf 8560036922513145774088) (lf 1949872) (lf 1949872)) (lf 954857688331354156)) (node (node (lf 1400875) (lf 8486457137089800208438) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1130511268944838682) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 6125012668180596998164) (lf 2007229) (lf 2007229)) (lf 123158187737099))))) (node (node (node (node (node (lf 155655) (lf 1053947873035026439) (lf 155655) (lf 155655)) (node (lf 90068884532267569981440010) (lf 123157516861494) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 1103500666297057306) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 909407) (lf 765693303332274196) (lf 909407) (lf 909407))) (node (node (lf 24740957921293) (lf 123155771719708) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512780695877238806) (lf 1035933474257322048) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087631) (lf 138000521101360) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 118759604551712) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670547) (lf 900814488306401324) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042054213) (lf 138000521404464) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 7231754255613330292744) (lf 1908841) (lf 1908841)) (node (lf 3211631) (lf 972885277557784644) (lf 3211631) (lf 3211631))) (node (node (lf 270367) (lf 954873077803057204) (lf 270367) (lf 270367)) (node (lf 128107668906181) (lf 1103466581033435156) (lf 128107668906181) (lf 128107668906181)) (node (lf 974899) (lf 792708306576998408) (lf 974899) (lf 974899)) (lf 1116987273641295879))) (node (node (node (lf 1204363) (lf 1117009263874179083) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 1116998268757737530) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470487) (lf 16442327072) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 8560181044298291658772) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 7822284264148849655836) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 8634031099575349706824) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 134705745166440) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 891813892429758502) (lf 3260741) (lf 3260741))) (node (node (lf 10134659209) (lf 900814489246040108) (lf 10134659209) (lf 10134659209)) (node (lf 15369543813) (lf 1103475376321282056) (lf 15369543813) (lf 15369543813)) (node (lf 15638257865) (lf 666607517010395144) (lf 15638257865) (lf 15638257865)) (lf 3506553)) (node (node (lf 319523) (lf 128649974693940) (lf 319523) (lf 319523)) (node (lf 15772246211) (lf 1130514567077117972) (lf 15772246211) (lf 15772246211)) (node (lf 1859763) (lf 8560172030501967134728) (lf 1859763) (lf 1859763)) (lf 125353654517812))) (node (node (node (lf 565253) (lf 126458870685798) (lf 565253) (lf 565253)) (node (lf 909359) (lf 125351037190202) (lf 909359) (lf 909359)) (node (lf 136904298930389) (lf 1130511269750145062) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277077) (lf 8191147084731138834454) (lf 3277077) (lf 3277077))) (node (node (lf 5435957261) (lf 123155771998236) (lf 5435957261) (lf 5435957261)) (node (lf 483375) (lf 1026937269984641108) (lf 483375) (lf 483375)) (node (lf 107598678076773038304280644) (lf 1103509465343000646) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260753) (lf 8560181056392919564330) (lf 3260753) (lf 3260753))) (node (node (lf 50029725442067) (lf 1117015864433901612) (lf 50029725442067) (lf 50029725442067)) (node (lf 1035937878814244998) (lf 1130522262853320712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535475754) (lf 8191029983444245594120) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 9060401163)) (node (node (lf 368645) (lf 900819985864540214) (lf 368645) (lf 368645)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 6124985642184786214924) (lf 974935) (lf 974935)) (lf 1035927979182309430))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 900825484630753344) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287955625001034) (lf 1130514568553513002) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244321) (lf 828755800259641370) (lf 3244321) (lf 3244321))) (node (node (lf 3422773267) (lf 900814488306352172) (lf 3422773267) (lf 3422773267)) (node (lf 6644342851) (lf 125359358771290) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643239) (lf 134706147213392) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 108863999836230) (lf 3440987) (lf 3440987))) (node (node (lf 18143888187405) (lf 109955995090996) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 972852292208558088) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116978478555529244)) (node (node (lf 401447) (lf 8633941017687197483062) (lf 401447) (lf 401447)) (node (lf 184723389923344) (lf 1103512760656707606) (lf 184723389923344) (lf 184723389923344)) (node (lf 1121531563521933528) (lf 828753600296828940) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 126450682773515)))) (node (node (node (node (lf 548883) (lf 109960223178824) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 1053965470321688630) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 1130534358689366042) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7305658332095684329492) (lf 3195139) (lf 3195139))) (node (node (lf 10537279629) (lf 819740899860201500) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669463) (lf 1035951072483262528) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034212510) (lf 1130531061630828592) (lf 15034212510) (lf 15034212510)) (node (lf 3391803) (lf 6494019617145101828134) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670533) (lf 1026915279751823404) (lf 117108525670533) (lf 117108525670533)) (node (lf 11953940565910847266820) (lf 1103458883646619656) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500755017) (lf 8190984947447971807240) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342703) (lf 999907975236288582) (lf 3342703) (lf 3342703))) (node (node (lf 6375596059) (lf 1026930672914726964) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874296258756) (lf 1103473178103300116) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2056437) (lf 891813890416492552) (lf 2056437) (lf 2056437)) (lf 9328607284))) (node (node (node (lf 1597587) (lf 126452897726550) (lf 1597587) (lf 1597587)) (node (lf 846773498580123788) (lf 1026930672914726970) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65426780905495) (lf 138003608223776) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 1071938082557263892) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 8412580074508629049372) (lf 1695883) (lf 1695883)) (node (lf 1414162721943142426) (lf 1117002666804428872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 134703328395332) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 999900283486847014) (lf 3227975) (lf 3227975))) (node (node (lf 14563860617) (lf 954857685043019820) (lf 14563860617) (lf 14563860617)) (node (lf 47833655337027) (lf 134702523547656) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712016073) (lf 8781316786604770230280) (lf 16712016073) (lf 16712016073)) (lf 3375485)) (node (node (lf 3422871587) (lf 136347495645236) (lf 3422871587) (lf 3422871587)) (node (lf 14832722061) (lf 1130525562193559572) (lf 14832722061) (lf 14832722061)) (node (lf 958565) (lf 7969885227341442498568) (lf 958565) (lf 958565)) (lf 128649974415371))) (node (node (node (lf 10000375941) (lf 136354475212811) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 125359358771258) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 134701315129382) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 882787995705966614) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 1026906483659063324) (lf 3288604689) (lf 3288604689)) (node (lf 4362477601) (lf 8634103163766457532500) (lf 4362477601) (lf 4362477601)) (node (lf 134155788370116) (lf 134703731048522) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424597) (lf 7969885249331675054128) (lf 3424597) (lf 3424597))) (node (node (lf 85232590831888008332066826) (lf 9150638997438796218412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 1130531058946473992) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498763978) (lf 6272586614173472079880) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 85771235524636)) (node (node (lf 6778429485) (lf 123157516599350) (lf 6778429485) (lf 6778429485)) (node (lf 7449731143) (lf 1103489670912180246) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 5682272791614206427148) (lf 7986667575) (lf 7986667575)) (lf 109960223064122))) (node (node (node (lf 13490069641) (lf 774704903854850076) (lf 13490069641) (lf 13490069641)) (node (lf 3691405347) (lf 954868680159297600) (lf 3691405347) (lf 3691405347)) (node (lf 1810525) (lf 1130522265135022122) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 891813891624452122) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 123156845461548) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 1117018059967332442) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1103512765085892696) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 125351036928052) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333810761) (lf 1130511268005314572) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 6494001586253917896712) (lf 16040911055) (lf 16040911055)) (lf 94567328546860)) (node (node (lf 7046832167) (lf 1008916279908171830) (lf 7046832167) (lf 7046832167)) (node (lf 5839167571) (lf 1130494776270176282) (lf 5839167571) (lf 5839167571)) (node (lf 1121530463204868280) (lf 891813890684928012) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 128652189450298)))) (node (node (node (node (lf 1138821) (lf 1035937872303685643) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 900825483422728250) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 138000118136864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 891813891221798932) (lf 3285391) (lf 3285391))) (node (node (lf 6346382602072256233604) (lf 8486322014807327686684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107986675685277846) (lf 8634103152771341254720) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709958095064) (lf 138001998348358) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244351) (lf 8560054953404329705510) (lf 3244351) (lf 3244351))) (node (node (lf 10256777031044682629126) (lf 7822284272944942678060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15369543875) (lf 1103464381204840456) (lf 15369543875) (lf 15369543875)) (node (lf 8121032805) (lf 5682263782215928414216) (lf 8121032805) (lf 8121032805)) (node (lf 3473779) (lf 8560289158177139441734) (lf 3473779) (lf 3473779))) (node (node (lf 10671579287) (lf 116554273030196) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874296242312) (lf 1130500273425743892) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056439) (lf 999900281473581064) (lf 2056439) (lf 2056439)) (lf 116553870114827))) (node (node (node (lf 1409359877) (lf 15033122827) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 1026937269984591930) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 138004682096672) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 8191048005539336503318) (lf 3162383) (lf 3162383))) (node (node (lf 1433759) (lf 7822320292945868685340) (lf 1433759) (lf 1433759)) (node (lf 105565801250972) (lf 1053965471529648200) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007363) (lf 1103509465208782916) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 891803991053746214) (lf 3490121) (lf 3490121))) (node (node (lf 14564139157) (lf 8634031084182186917932) (lf 14564139157) (lf 14564139157)) (node (lf 98530627489893313900199942) (lf 891787500862357512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 6272568599774962565128) (lf 61030211084331) (lf 61030211084331)) (lf 3473789)) (node (node (lf 15235080355) (lf 136354475212852) (lf 15235080355) (lf 15235080355)) (node (lf 14765605004) (lf 1130534358286712852) (lf 14765605004) (lf 14765605004)) (node (lf 2007269) (lf 8191264170624869285896) (lf 2007269) (lf 2007269)) (lf 100064886734902))) (node (node (node (lf 73735) (lf 1117018061242564708) (lf 73735) (lf 73735)) (node (lf 4362477615) (lf 1035953265466703930) (lf 4362477615) (lf 4362477615)) (node (lf 16711885001) (lf 1130525563401519142) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 8560289131788860375062) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 1117015863360159772) (lf 11879456909) (lf 11879456909)) (node (lf 12953551032) (lf 125359358771286) (lf 12953551032) (lf 12953551032)) (node (lf 61029942616103) (lf 1130531063375659082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 891820490707484740) (lf 3359063) (lf 3359063))) (node (node (lf 711654513434574986) (lf 954863182198259764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933703852103) (lf 1130484879725854732) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742821) (lf 693629114774667272) (lf 7315742821) (lf 7315742821)) (lf 954848891969896476)) (node (node (lf 30239724199971) (lf 1116992771199549494) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 134700241387542) (lf 16040714443) (lf 16040714443)) (node (lf 136356019617974) (lf 6272586616372495335436) (lf 136356019617974) (lf 136356019617974)) (lf 9328869434))) (node (node (node (lf 221195) (lf 8633850931400998748188) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 8634031095177303195712) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 1103512761998884906) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 7305793443383040573466) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 7379517379178834346028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235342531) (lf 1035953273654001764) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 5460866824533992112136) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408231) (lf 118759604551760) (lf 3408231) (lf 3408231))) (node (node (lf 990878240020267148) (lf 954868679756480564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99135754527527676485877828) (lf 134699570298892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927409) (lf 7453232278088559411208) (lf 16040927409) (lf 16040927409)) (lf 94567328596012)) (node (node (lf 860169) (lf 954863182601158710) (lf 860169) (lf 860169)) (node (lf 14295916739) (lf 134702523695130) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 5682272796012252938260) (lf 2056413) (lf 2056413)) (lf 105558888153099)))) (node (node (node (node (lf 1138823) (lf 116557292945492) (lf 1138823) (lf 1138823)) (node (lf 3288702989) (lf 123158187737146) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834291348) (lf 138001863180320) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 882786896194338836) (lf 3350935) (lf 3350935))) (node (node (lf 81605370723245044590002182) (lf 123155771768860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953526455) (lf 954873077937373256) (lf 12953526455) (lf 12953526455)) (node (lf 15101296856) (lf 16845832272) (lf 15101296856) (lf 15101296856)) (node (lf 3547567) (lf 792724799251415078) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 8412580083304722071596) (lf 10671546515) (lf 10671546515)) (node (lf 125908377215173) (lf 134699301470216) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257893) (lf 828743704423596040) (lf 15638257893) (lf 15638257893)) (node (lf 3408249) (lf 1071975465952673872) (lf 3408249) (lf 3408249))) (node (node (lf 10625612834976808796176) (lf 1117009263874179124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175256455500754599946) (lf 1130511268542185492) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056419) (lf 7453367386077380771848) (lf 2056419) (lf 2056419)) (lf 15032811527))) (node (node (node (lf 106501) (lf 128652189450330) (lf 106501) (lf 106501)) (node (lf 385067) (lf 125351037157434) (lf 385067) (lf 385067)) (node (lf 66526426865737) (lf 101166210785318) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 747680006884605974) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 8486403079600620503068) (lf 1187857) (lf 1187857)) (node (lf 532535) (lf 9150620998433449492552) (lf 532535) (lf 532535)) (node (lf 1876069) (lf 138001997496390) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 1044926379995037734) (lf 3342667) (lf 3342667))) (node (node (lf 118759605059732) (lf 123156845772844) (lf 118759605059732) (lf 118759605059732)) (node (lf 127007083520195) (lf 1130514566271811592) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076801067) (lf 7305586267904576503816) (lf 61030076801067) (lf 61030076801067)) (lf 3383707)) (node (node (lf 434211) (lf 1053968763756265524) (lf 434211) (lf 434211)) (node (lf 5436465227) (lf 137998775877654) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495)) (lf 100064886997046))) (node (node (node (lf 1122439) (lf 1117019160754192486) (lf 1122439) (lf 1122439)) (node (lf 12953460909) (lf 1117019159478976570) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 134702523826218) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 6272640667264605274138) (lf 3490077) (lf 3490077))) (node (node (lf 1812111379) (lf 9150620974244193681436) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 1035953265466703958) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 134705073340496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178841) (lf 999906881764573252) (lf 3178841) (lf 3178841))) (node (node (lf 1286173) (lf 1026920777309929524) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 1130488178260787212) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 101164196823048) (lf 1957999) (lf 1957999)) (lf 123155772399644)) (node (node (lf 1035923583015338118) (lf 864791190053584950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 1103503964563554326) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988264583256) (lf 747674506507845644) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125351036928007))) (node (node (node (lf 1269899) (lf 864776894657495068) (lf 1269899) (lf 1269899)) (node (lf 3691405335) (lf 1026926274868330560) (lf 3691405335) (lf 3691405335)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 891803990382395424) (lf 3326251) (lf 3326251))) (node (node (lf 10182981046450943836164) (lf 8412535047308448284716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6124949611188743929864) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441003) (lf 1044953873154637912) (lf 3441003) (lf 3441003))) (node (node (lf 990895282651824268) (lf 1026926274868150324) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 110514274869385) (lf 1103509461450686476) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973810352) (lf 8191120055436793167880) (lf 15973810352) (lf 15973810352)) (lf 94567328825388)) (node (node (lf 58827831877675) (lf 8634031089679745056822) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995625029) (lf 1103490770692259866) (lf 51132995625029) (lf 51132995625029)) (node (lf 1810621) (lf 6272586620770541846548) (lf 1810621) (lf 1810621)) (lf 1026926277217255488))))))
set_option maxRecDepth 524288 in
private def p30478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a4385867aa07717245fc829f17de40ec0f49051825a2c7233dc67b0405413e2f888b30576228a826c5f90bee03e40bc8bed0b922fe414f85f1209a0b3c459504d97da17dc07c85c917f20a7c2c785f10b42413c20c82cf209a260a827cbf9027207cc58e504d81fa29da81ec1b3049e08524b1cbef03da2fd22e4c5c9058a17c42fc89e7207a0b644b181c504be240a81fc60717d13eb612581dc96031774520c5f50e3e1ccc39846738e2219ca3f7c09f0dcb3eb4035468d803201240bf815a8bbf17e409982d68b93279c81e86e50b922eec2ef85f902520b5a2efc5c91712177c605848b0be217dc2c785a10d1a28e422484188d1b17e42fb85f102f2228c07e89708bbf17c48268a4a8b9317c42fb85c901da3e6c0cc849b14a517268278faf0dca17c42fb85c9207e177c21b90508bbf2f7409c81e9163117262f88a391f5e25c43728b010be227542e489e7207a099c143903f0d1a0a9439f8a610e3a29042ef46e58be227542e48a4b13ce40f43f79053054a25c453085b3209e28e41f884711482177c38f87330dca4134234504f8be217dc2c785a1209d414e2fc82d68fdf17c44f3903d0bf21fbc53082a505ad1fbe2f889d504fe17243f785ad20aa290451c810b020a414c0ad868b17f21a7c0998729163a07dc8254a418be210ec52050558b5a177c38f87330d0a414e07c85f104f625c2310c6210da5414624f8a52a09f10642248a52a09b1214520504b8b7a1772824c4230906126456d50478e661b92822c203022a3f8c33c50438e461c82820c63f013d40fe5e68faf17f11b3639986cca07316cc134827a93cf0b342f889e7207140f62f889e7144940ee5f785a30b2e17c45dd829d050627544f3c2c50be20aec4f35039857e275281bc07f0be2084c108802d016e3e6a7d7c1971f5d40d603f80ed02da056a819cbf30a82300a247c48f163940c61ee8490a0270f341e49012a05f03547fe502d814a02ac7d34b57a05a40bc5ab816116bd40be0b38163171140b65c68bed02ca2d8a815cc25030a2f52337c181182e060c0c28bf31f5e2f1a30bc6170cdd40a608a80e301ba2e22337c05b0c7a19bc04f856503b1409e0678c28a04b027c7e186768ceb1cac33a50238be2319c7b58c64a04306b426e81d8a03f1c6c336501d822a2f1a80dc71b0c4d40660678c12a02f150462646138c263f9a80ac5f107960f3c809cc4d1ed6312a808c059013e3f8408e500f8856125462b500d8be23dac65f500b819e032c5905009989a137465d50078e5a18ba397c58b0bea1cbc3895005997e3e6467050038e5a19da800c18302c6027c0458fff8c6e1cac3164ffd80fa012404b4ffb824e05e27fcc3cb079e32ea30fc6b3013e187c3204ff78c76027a7fac09f067218ec7f9c71b0d5d3fc602d805d18953fbe174842b06793fb601682149fd7320c7b58c809fd33dac6624fe78c9e04527f2cfe1013d3f7e7ef809e9fc71c6c3274fe18c9e1c6c31d4fdf8c2e18f2340c09f0c7e096430dc61b0d013f762a08bd49fb701dc03c8bf29fb31cac3254fd7813e3eb67d686228cb71c2c32d4c7d98fa07cc5984fd58be206cc10a4fd3839a2b5a7d5cfab186d185e30b865102293f460c581149f9f0a7c16e460d8c1a192a7e6c72d0cb13f2e2fc8232997317c47b583ad199a32e4674834f1f8e33cc7e4c3d509291aae39586aa9f8f0f0402e818f1f8b027c7c586369f871cb431c4fc1833e027c7dfcfad0cc53ef603f81589f533ea40b1807d17013eee05282649f73027c31b860d8c1a198c0d04fb78c961cac3114fb58cca190e39686429ea3020c7a84fb38c3619c237ec7330df93ec6338809f0c3618fa7d7c07f01e605727d6c72b0c6d3eae0688ce89f53057c0b08163176e2e047d3c04f012d3e962f883cd07923e8e6668f6b19b13e86241849a9f3f3cb42ed4f9d80ca0bac1a34f9b80fe05727ccc3d909293e5e28385789f2b16e418d847d082d06de0da81b70b553e4e22785b5054a17aa310c6210e4d3e4615985b90c013e3e38f8f8d8e661a127c5c60d0d820f927c4c5cb066610c27c3c5d30b6a0a8c2f54f858ba616d415085ea9ef716d47bd4f838e7e1a327c0c4571ef13dfe2d685de8d9f1c8c3674f7d8d961b8e39f86e29ef714942f34f798b6a14bc2f346d78e7e1b5a32ec65d0d0f1c8c3434f7784c6097405e4f758aee179a79cc59f0b223ce27b9c2b30c013dc6127820e8d430c2c00986a10e56182a7b7c5b709953db62d8843907de10127b5c08307a60bcc1d44f699ed236e41ac8dae9ed33d846dd835d1b593d9e05280a909193d961ec819b09193d8e15886009ec30dbc1ab8db29ebf01941a14001800a000c00083c106ae109419b8f5d822e3d6e35884ed8e161942272c4e509da16aa7acc0af016a00ca7abc5f50dea1c8c39a4f5580ca0f4c1a14f53810617c45a58f5187aa0ea27a7c5790b0209341ee80bc9e9b11e41db4f4b877e0f9a7a4c479077517be2da85ee9e8f017c06c80709e8b017c7a1c38b00e13d061f18f3f8d561cac360448f967e118c5a5448b891e02e42454f3d89023cee15a86009e730acc79bc4810c011cbe39f872e9e6b09441084f3383660832798c71f0de71ccc3794f2f88f21802796c71d1e571cfc39e4f298b5a170c2ef4f2787ee0fe40194f2587e6119a791ca7d087a29a22edc5ad0bb5) (ReplayFast.packedGroup 6 0x30f4132905b042e311c5b34fe7817202dc2d1859f0b2e17c480a8c5b0aea0a7483b82cf13ce0e6c61e8c4d20ba3dac2804fa589a615d2623c163011130263858669034118be0c080b9016e02ac2f8819903d240fc83f862f2052315c6099081188e30e481b8215042e00b4018815b0752057c626807b18120b3c61e907320be1c2c5b38633011130268409029033e2a043348c090e162e44319903501122d9a317d03f033202e405b85f11306423c7f38fa50c5d3f9e2fb807900f6408c215849b105518be847898320fe40fc0cc818100ae18bc60b80c92126027c31d90670e36000c7f35093930602e405b85f70be2091c63c857509f2126c632842b058e28f2833d03f1306305c064907f0302029405b80ab00ae18dc31d872b0e3618b4331864f022a419c06d82cd059e056c62e815f04ca424c10b80888c5f41bc83f903f0302015c3178003212918be837907f207e060405580570c5e056c06d9095822a1944385863d212118be0af818100ae18bc8379091212741fc81f818100ae18dc31d872b0e36198c327811501ba06845b19035171918be0af821d0182060402b80890c5e1cb431c9091847e027a847c98320fe40fc0cc8181014a02dc0558057185e31c40648079047e423c04f86370c761cac38d862d0cc6193c8338115059a0b3c06d800301ba32340ad8baf04ca057c81a821701122df2847c1990be2423466a8f6b198a0f04670508d817202dc2f883c707963314679908b89f215d283fd07f033209f40f48c57130631c40a281bf017202dc05880ab0be207dc0ee8cf1006241e41d48cf32107150466a507f83d2060405c80b70156015c2f8907f2052304c8099081188e30e481b8215042e00b4018815b0752057c626807b21061cb4317808916ce422682f908783e630f2841c6390cca027c15e819e988f07a48409013207e40a40a281bf030202e405b80570be201e411f809f0c6e18ec395871b0c461abc6238c4d0a82316c2ba84d31fde312c2748c5900d60dcc6285081806a00dc5b390351721311e0f49013207e02e405580570be23dac1d48c4b05be0bb4215833706aa311a809c5f1202541fe05c80b70be241fc7d2c3d107860f347d2857509f232fa83fd07f0d5e1c6c31d89830302015c8418c17019207dc8408c7500f641e404f9085848e31e2841d07f0d5e1c6c31d818100ae01e411f906f013d41fe83f9081930609f40c080b9016e02c405580570be20774016803102b60ea40af8c2518ce032403c823f013e18dc3958663057e067a83fc98304fa40fc0a281bf016e02c402b907f0a8207dc0f18c7509a613bc7f78c64a0ff09f481f80b70162015c0f184d31fde41f466684ef03ee33d283ec4f920f207dc664507b89a6077a81fcfaf03322f840f48bc303ee2f9481f9079817202dc2f884eb0ae941b61e88fa4986741b461950778576273283acc251ed6308a839c6690ca206040558057022a036c0ad815f034141c63038c78a0df03240668c28a0db15dc61b5067830202ac02b8115033e036c8334fbf813e3efc0d1506b859a41a610b8264a0cf057c0ad50658792027a7e1c013013e3f0c307467d8dde19f2831c24d0ae9418660782ad18f11a9638d86a48d671a6c359505b846a417c61c824120b5417e03e85f1044a084282ed01520b715dc62d50599ffe027a827c72d209718e404f5045849a15e2814c0c91825302606f80dd17de3ebc5e14bf9a052045403f80db02b528c61568c5c9307020481e497181ae0992404c15f033d1cf6156814c8e4322bc34ec2bb11411a3e80d86308d0b038c08a4565855a08021bbc09504610b4603c8200858316b4825415980fe17e42fb824b04ca029406b815904f33e6c076817e837f09e433d85c90be206fc5fc829f12e20aec4c142798b9219ec5fc82a3053e17c454e82bb14c106fe0e681c5037e07dc0f985c90cf62fe414f85b300ae3ebc03f85f90b46165c2f885bd20960ddc38e872104d209e439f8723144a244452c873d0d3a0b44064818705820a7481e8565046240d45ca437783ee16cc2e4867b00ce2fe482587210e461a7438e873f0e7a1c9438886b50e3e1ccc34786850b7a07340e281bf03e60a7c02b8faf00fe09f42c785a30b3e165c2f8827b01f204f421b8c09019220240c382c105760a7452587ed14b2133426782ff070e28c42b28377013e18ec38d864f207a2f1c06e901ca07b17c481e4377890e18241e283cf06ed15962cf858f099a17c43f68a4b040619dc39686390a3e027c52e84870aca1822404c5f110122894157823f0406061c7eac6770e5a19940d14c098cf63ebc2e4827d0be22efc16880dd101228941578191047e41125fccfaf0b46165c14b4b898e661a3a540c057019206140cf81151fc6199a33dc5c90cf62e246048bed17ea17c45fc829f026e04a45dd904f059e2a02604c67b17123f5409a812718122eec8248c0b20af17dc82650498bee17c48244fd59faa2c7282ac6af067140ee364869b0c693f567ea867b171204dc5fc4fd598123f540fb8c0d00ae00e481d806b0c4e1c6c3628577180a303c829c3c507d1413e60485f70846302c826c49f091540ee0668c049fab0dc4602467b97da061c8268bf50bf217dc07c817917f2172414f904f16ae035c03e827d20760a2c1258bbb1faa099402c902917e63f6c10b8651047e)) (q (ReplayFast.packedGroup 6 0x2e405b85f120fa15d2102cb91099633744c18b0b0c5e3f6c0c080570be20ab411f809f040a18dc31c872b0e5a1b0432c8677173e05340068207196233146798f6b210532c62658cb099bb02e405b85f1175e41b4662908d21612ebe8458cc5078632fa102c15f1722260c2658b0b047e0ab43178fdb0302015c2f8809f0c6e18e4395872d0d8219dc5cf8cb1198a33cc6178f6b02c2058c66a8baf16fa15048168217040932c62318607183f17c47d14b9f89962e4405c80b720f2422c66490af197d2c2e811846318e1132e65884cb0c5e2e444c18fdb0302015c842809f16162e7a5fed0b318f12e7e65884cb172218bc05c80b7016202ac2f890d30752432c1768bfc9617307c585862f1722260c7ed8cb10302015c2659085013e18e439686770cb20ab40a6800f001a038c100821721b20d7c1ad8cdd17b204ac06f8baa96df425c6354b0b8c5e2e444c18fdb1962060402b84cb210a027c31c872d0cee196480980a5016e02c4055815f16162dbc5ab9015055a41ac0a9800d01be08045cf821700a2025a80acc1702c22e525b7cb0b02be18bc5c889831fb632c40c080570996421404f86390e5a19dc32c80a50156307c15681532126003c0068b6f0402085c04b90d906b62de260fc62f1722260c7ed8cb10302015c2659085013e18dc395862318d60d6c80a4b0b807218bc5c889831fb632c40c080570996421404f86370e56188c2fb8c1f0936066c86e8b0b18520d6c0354b0b88e6051c3178b9113063f6c658818100ae132c842809f0c761c6c327816121be2e141f98b0aa1bb17dc60f849b03362e444c1862f1fb6132c8428cb10302015c04f86390e5a19dc0a4863b0e36424c239814702be193c31b872b0d822d6c86e84291616425c6144b0b8c5e2e444c18fdb1962060402b84cb210a027c31d871b0c9e18dc39586630c461a1403581a304fa0d6c4f38ce918d62c2c29b853f0509307e2458c1ea1bf058486d8b84a1bb18bc5c889831fb6060486d8b5b978e2d6c840d02d0352420286dc057022d424e0b18c17035208741004c1f899632c43178b9113063f6c0c08057210a027c0a4814702be18e439686770c1e02e405880ab0bee163c2f885a1033a307c0b08163212603ac5b7812b21b6105c18a83a900660edc0d2902d0026085c174820118cd436e0758110a1272edc3038bae96df2e444c184cb210a32c4809862f1fb6060405280b70162014c0278b6920d62dba60fcb911306132c8428cb1202618bc7ed81810172029405b80b1015617c461b8c17185e41ac8498c1f05da0ea286cc62f1722260c7ed8cb10302015c2659085013e18f438586990c761c6c3579013014a02dc058833921af134c86ac1e304ca09f416682caa0d7015c04f863d0e161a6431d871b0d5e18e4396867706aa0b8419c84d303be078c0d2827d040241ac16550d39722260c31790d1837e433e8198c0e874715041d150cd8c5e2e444c18bf30302015c0cd8bc70d0a40fc15c819ea10b08fc84250cb8c761c6c35782df0062015c1aa907b0671432613e81dc9963132c1e783c119d1132e1968b91130618bc05c80ab00ce163c2cf85f120f243241e383c118d630146728cd106c20ea417682ad0726132c65884c3145d432605c85f1016e15d42698b9120f218bc4c18fdb030202ac02b81f719ca0d6c863d0c307c943161f48ce0a18717c436286c90e361a6c35786410672027c16f82e9047e43061d48c66a17f3f6c5f98c05217b08fc7e24f419e820cea85dcf41067142e680d86c4a16f15041d0508b8be2422a85ac23f055a003c0088153073a081a142c28504fe1cba859c60718e142c67b58cd4a14710ac8085013a02615f27fccff9199a0f1c66c5013a0262e4284ec637013d241616782ad1209404e83c8580972318bc0c080b70156015c2fc85f70be22e4485181e917de304c62b901300ee032484e82d9187a0b3c3408217042230e424d82ad143d42760f48c13019218bc5f780772146060402b8b9118ae404c04f86370e561b0484e857718b23144857c37307d142b61e48cd0a15715dc6724c8f991e13a464050a997ea429e2bb8c0ca14b0ab452250a38486427411c8c3d0aee07dc62c50a1848e090c62d509da13a427e0f48c5aa13b2e44303909b83d2315a7f4cfe919a942660f48beea12f0d6c1f150938be2424a84ac5411495424e61282ad0a82118c5254b919722066c0f48bc2a11f2fa42cf85970be2081c52e86770a0a1cb47b5863917aa0f2c04f50758be20f2c1e79074a1131ccc38ac7150b152e460f48b90a103085c1004b919722304a83fc2bf139541ce15f9076a0cf277c1628a1ca0bb121450d505b8c961cac33181a2972307a45c84c4784be0b625c8cb910c5e311c0c080b700ae2fbc342905b0c9e2d9c38d8697211230e411f8fd5855a0b2a5c8c62f188e03240c080b705062fbc03b905b16ce41740af8161172240b410b9089187208fc15681a91faa080282ed05b16ce18bc5f780c9030202dc81f82ad211230e282dc62f17de01dc62380c9030202dc05585f102c6067c81f8669055a1c2c61c86330422085c01a8088a07f038c03b8fe7029940a602b9015807201aa7f3c6590e5a19940d04c47857e0b3406481130c5e060405280b700ae07a45f780770d0a192c328872b0e1618b431e8fe7013e00e40fb81f318b2) (ReplayFast.packedGroup 6 0x2e446568b81031e01dc3038cdca1970bb406b83ba99bb3374809c0cd19d1337611f906d00ae027c31b872b0d8217c47b58ccd20da425c6744b81970208d480989831616337463550139702404c1248b910c0e316c0f68c90a0272e448384b819722404c5c089831616260c635835b20da01dc0c78057210a3f12809c0cb018203346358c8720be2de25c0cb91214232b4836818f00ee015c04f86370e5618b43038b80997300d40464b81810601dc10285f118f2084410b8cb9007202345c04cad9722118c6564f3f849615f2656c60719b12e462f88b91195a020c7b583d70752331416f82ed196a0d546709013078203342f8857509a60f9479f9092995b2e446569013849a094c8664cad97223384656901318e2432c0c18c2ea19b32340f68c56a1972e4484d8cd4a1070efc02b82e92105426e2f8857509a60efc066807700ae08fc04f86390c761cb438d86590cee1abc85a9093198a422c2748c5703e233c2849c05721070d6c19c50139722404a656cb9119aa33845c883db198a0d6c05783bf019a01dc02b818d1f8e42f46384b919722094c1268235017602b423185f119623dac1d482ed195a41f66288f8b83da321a656c18f00ee015c06683c319ba027c656863706ce3e2a658cc8303da31325c8c2050bee17c4658823f1722020c7b583d7075215d401282ed213602f25c8ccb1047e420c231818f172201dc02b85f1161a334407180cd0786027c31b86390c761cac396871b0d82196433b86af0cda053483e857509a6424c65d908b189a0a0c0d681d8a0fb33441e180af016a02a41ed8cbb06b641ec83e82009963118c2f88b9f1962020c1eb8025075143065ba822f120b086c482508380c22e4410285f70be232c411f908301063dac1eb83a9017a15d4176909b8776035c2c084eb213642de62590af83da320284dccdd03d23142841c463031e01dc02b85f119a203341e1809f0c6e1cac36090830aea424c65d908b09d231340f88cd6a1270f0c0669096a10701dc2318cd1019a063c02b83c3013e18ec38d86af0c721cb433b86590c6e1cac3118061015e02a41ed8cbb06b641ec100907d029a4206001806aa0f7015c0d28011035a0ce483d8c4ca0fb057c2fb8217207e025c02883b2a07f17dc1db4fa782be02a4057816102c62e9c7d38b749963118c5cf900d1962408a5c8d03f08c617c41568b910046007c01280b3016a0854860503f855a31c4809c0811f8f40f484d4b9188c60ab47e38b0b010240f45c8900d810217c4128821500620f5c1d44fc7855a32c623182050bee17c45cf808307ae0ea401882ed077632c466e8c6b04a2085266ec077019a0d6c7e34cb18be208d411c80bd042a035c62e4b9f98ce020481e8b9183d231324f3d08b197d1cf6679842b17d118be67486278c0e3382265cb8519b108168378b910c5e02e405b85f1099608146008f6b2116434a29fcbd320fa3192102c205099618bc5c889831fb6060405c80b700ae17c45cf819b16b632c44f386271ed614fc39e86590e5a18e404f8fdd055a292c81f8563186d1cf615681508a7f02dc05c8b9109962d6c31789831fb6060402b853f0e7a027a4f3ccb1040a132c2f88cdd201a0ab4525856313cd403666e8cb1016e02e45c884cb173e2d6c0cd82050c5e260c7ed8181014a015c2f8809f0c721cb432c86770d7240347d18f6b202641f607182ad02a541d6002806aa0272f5485a83a29f470ab48094cdd996202dc05c8b9109962e7c5ad819b130614fc7d14b9f97222e7c05b80b909962d6a5cfcb9f1722132c66e82050c5e260c7ed818100ae027c31c872d0cee19647ed818120ea05440a7800f055a18e439686b920f30e7c8115075830202945fe900d0be20ab48098a4b1ed641ae3039082a01b30dc7d482ad042e3f9e0a9800d04012e7e5c884cb19ba18bc4c18fdb030202e405b8057173e1b2434d8b5b0c83190404f4b858c0e3352586cbe108c62f52584ccf308c6307a142cccd0c0e3312102c4cb1722060405c80b70be208140cd828516b62c345c286271ed6422c1568fdd207e2c227eecbe907962f52313c19b099618bc5c889831fb606046118fe70c4d2e164c18c65211614fa5adc23f130631948459084961b0a14102819b099618bc5c889831fb6060405c80b700ae17c404f86390e5a196433b86271ed6422c39e8b0d029a003407182071fba2fa2586c205050a0ab439ec63b0e36193c31b872b0cc62e444c190cd182d189e5e98c6501c61cf2142c2851962189c584d075186d189e5c88983099614fc04e81470292057c3178fdb017202c402b816102c6279c1e283cb201a2e9c5ba8cbb205a085c01c81a9040219e438d86110c4e004c03582df069a0d0a4f3cc1f0d0b0efc674453fa0460f2c63c42859722260c6589085040a066c6588149099618bc5c889831fb6060402b85f1013e18dc31c863b0e561cb438d86630cb219dc35c864f1f46404c7b58285186e309429bd0b5216d0a160a384730292057c0cd84cb0c5e2e444c18fdb0302015c0b0816316b6436c34283f304fa068c58689e70a6e14fc2a08b0905092c3613e8b0d183e279c2a1853b05092d6e5ad8b84a027057c611816102c62e8c8408b729f4718bc5c889831fb6060402b809f0c761c6c32784cb016e02c46328bc70d0a09f40fb81e309de31d2658c4cb1722))) (q (q (ReplayFast.packedGroup 6 0x42aa7d3c4d92155053e356872d0d7100160028205029e0ef41e083c5077e1f9460f414f800a08140a784948687020412480bc829f0634002807700ae0f641ee90a1013e18dc39586c103d2425c6254005829e0014008c5f107860efc7f440058022053c00290a1050a17c47b58077031a015c04f86390e5a1ae40a38fa7068641e488d9112a0f318e439686b9028e01dc88b4343869a019416f83429f4f18e439686590c6e1cac311818d028e01dc02b8fa720f20ab4840d08102a541e603286390e5a1ae40a38077040a424483c4fa78c6e1cac3118fa6a123092488e4005831a01dc10280570be243b412680651ed615dc88e80052122316461c8373217942460c6814700ee015c121809f0c721cb435c86e506e60e7c66b46e580ae3f12002c18d00ee015c00281e918b20dcc61c86e5212144762f8808104222dce13080bc8dcb015c3724011877a053c0a3807700ae17c40c68b732142027c31c872d0d720a147b591150022445c88dc3a31709445e2fb839f14ce408a008c14f00ae051c5b983bd00ee0634850809f050a18e439686592232445c1a6863b0e3619b405a82df001e00440a9834709a60b140ec51158c721cb433b8659031a01dc60f903d216a445288ccc570c0e316a88bc6370e561b041de83e4a22b18e439686b9077a051c03b839f183d2dce0c683bd017602bc03b85f107ae0f6c65d8c4b0486027c31b86390e561cb431686590cee1ae41cf8005216a319482f821116e6085c046414f865a053c87690a1078201dc02b818d21992d9e61c905f16cd444e2fb849b028e429481e51118e5a1ae41cf414f86b60f0403b8057031a053c850809f0c6e1cac3119028a20f015c883414f87ae06341e0807700ae17dc0a7809f047e090c61c8a67a0be0eda0a7c3d7016a0d6c1e0832d028e081402b80670b46165c31c863b0e5a1c6c32c86af221a0cdc8498577221e053c80a8125072a0a5414f8a2b0576299a887d10f09b2315c2158bc2a21f33c42158be4a02b02d42d18597029e04940988294829f063405d80af00ee17c401680db01d608540a9814f055a4052886c18d028e01dc00782e902a60ab45cf510b813e3f8408b510983da312a883c06b000a0cda882c2df05d2440c6684f41878217c42ba84d31e81440e2f8910181060ea287fc085076d43f614190fb8a82275287cc483200943de1ec8cbea1eb018c12580bca1bf3344674854121bd43c65bc905f18d543b62cf85970be243b20a3d06f028d14de32c86770d7214da86fc32d0b3e165c2f890df18a13f2612990f097030f5410287e520f9051e5c082051f92051a879c36707c543a604185f107520bb4012824b017a035c7a44147970208140a383bd0929422e129908aa15f0b3c51247e58b3e165c2f8824d0aea3e648744147828e08fc0c68b8100ee081402b809f0c721cb432c86770d721f948798537215d43ce3f28b81040a43be83a8494a1af17c4129857521de427e12589e7211615dc1f483731991323e0f681f1191d41ee2bb81f119c941d61ec83dd19991f965c08205092a051c11f8077031a015c04f86390e5a196433b86b9213e14dc3f280630abe18ec38d86af055a02ec668835b20f6080410b857d06b602a405d806300ee063402b809f0c7a1c2c34c863b0e361abc31b872b0c463e9c86b90929f4f015c83a47e5a13e157c1968147047e01dc0c68057013e18ec38d866d0d5e18e439686b90cee196415682050b3e165c2828537189a40240d681d90fca1fa410081ed057e085c6418a231eee334461290931f4e003c0a64537831a01dc29b50f18aea43be2758580a1db09342ba90e98aee140284fc147047e01dc0c68057013e18dc39586c11702425c1028495210f0f7467441479702051c1028fc8828f2e041028fc7213e43a4123818d170201dc1028057013e18dc39586c1028e260c8768b6f93062dba7c5c2050929051e8748247031a2e0487581471f16421a857cf991975421e5c09087040a3e646255087840a3e648574f8b848e06346588077210e015c04f863b0e361abc26e90831f15051e040807700ae027c5c082050be2092482f8211042a085c0d281471f3218dc395862d00ee32e45b9414780ee015c04f86390e5a183c31b872b0c5a00e40f48c4d16ce0ba40a38088a1d7091c03b818d00ae027c31d871b0d5e08146338c3921d643b67cc8c64a1d713748418c6aa1d32e047e3903ca13f3e647fc503d98f2020481e909ea1cb439465d90e7877e32fa872c3c707823342871c239048630f286cc5f104a215d427485809f8f08145c8c3dd09292e065c88b8121b23f1c862d0e300ee06342f88f6b21ca33cc66283cf0482015c04f86370e561b048624fc7970243647e38c70a1cb17c47b590e519893f1e0418fc6a1cb0d6c67050d997024364871c0cd19c1438662b8cf30b3e165c2f88cc521bf141486ec4dd14b9417e124905ea1b32e0466a8b91170233cc1e5807700ae0634123809f0c721cb432c86770d7243644c1853718e143665c88b8119e60f2c03b818d00ae091c04f86390e5a19dc62b90d918e2150415681ad040d43665c08c57172233cc1e58077031a015c123809f21b207b464650d9810218dc395862d170201dc2f8824920be08445be82171971051e0a38012a1a7015c866c09f19bb18dc39586c1212d32b63038ce89703) (ReplayFast.packedGroup 6 0x15c30f8c0319aa3ebc0ae8bd51703036c83d439d828e01e411f800507ba1f4c1de8057013e18e4396860f07b60f5c057839d19ba31445c08cd0873b01e400281bf040a015c6008c4b197605740d6839d01b603b400980371745337600283dd0fa60f5c1de80af040a187c6018cd5189a2e567d7815d17aa036c578c2832145051e1268005040a17e42fb814715e2260c6358bf30d7201fc7de815d01da2e5487a8cbf81ae05fa5cac00517e63ebc5e3807f040a05740768b95006e06fc02b83d707ba0f6c5248c7114560e741ad842b00d60cdc656c6ab0c452bc60a3824d000a08142f88af121da15d4032832d09d244748118c6b187231d403d83bf04860dcc7cc87d30dc92bc60a3824d000a02bc1eb83dd07b62bc45158a490fa6090c5c0c07b077a001402b809f0c761c6c357861f180a42c47d38faf1fde2f62515c005040a17c46008a2b18c92bc600282050be22fbc5158c389493001410285f11806319c515cfed02b91f4e0c8819517c23ebc605461f80f6434a1d1c05700f6187c8414147818203348784005840a051c00280cb018203341d1859f0b2e17c46438ce921e20ab43038a4b19c215042b08cd114923dac1ea8af10a091c567e686ac8747001406680c1019602fc0a38205190e2de4878824d055a01f43e980bd07ba00140a385f700d228ac5228453092d0016002871481cf0b3c50e40058746039c10285f1000a32fc7b58cd107924012002c00507460ef45cf80e7078e0f346688b8119c1307e839906696b717c47f44b079ed6141237bc49517f90e8e073818d00ee015c37b8cad0472027c31c872d0cee196484f814700ee0e8a518d01718b51c56002857c8def039c0028c8681cf039c1e083c5077e00447e38c1e850b0ab414189cc81d317c47f540e7800a15f41428005028e01dc02b80e701d2260c5cf823907ae0f6c0c68cbb19ba3192074c18d050a039c0a3807700ae08e404f86390e5a196433b80e907470ab40a9800d04320802074c005050a039c07483a321b242da074c3db2211039e2af8005028e01dc02b85f119022c1c0c68f6b07b64364641908b18ba28c461e90e31496323c04f8543149218e42c085c50e5a141c26f86590dee054c39980e901ce1c52142c0050afa00145ad8b9f031a0a125cfc5f11f910a161ad807700ae0a1411f809f0c6e18e4395872d0c461964156814700ee015c8404285800a438c5cf8b5b00ee015c2f8809f074640341288fa505092e7e0028c5d201a2e7a5adc0050afa06345ad5093991a10ac5e44b5b86b601dc02b90bd07ae32b44c18005028e01dc02b8c5d18ce08e45ad4cad83e600140f48c3c973f00140a3807700ae438c5cf8b5b813e0ba45ad4b6f98ba0e8e0f68c38800b0814002898304960e8c1de86b916de279c8368147040a43e484a4b6f8d720ef41e383cd15e3338466890e909211ae61de83c1078a0efc0088c1f0922422c8748cba874706341d18af1000a092c4c181470d72279c65690aa8d7343dc35c8b6f0c0e42525b7cce90d730f6c65f43a395e20014125898300ee015c1d186b9210a027c8628077000a260c1258af1074632b435cc0570be215d42bb8c6b09a64414672823f06c23fd21d1caf1000a260c03b8057212642c4842809f0c721cb435c8af1216200144c1814700ee2dbc84d83d5210e0e8c66850b187ba3382849caf1000a260c0a3805721262bc4656509f930631aa849c07707ae334463582e9047e027c5add1110c712bc60c68af1000a092c03b805721262d6c04f86370e561b0484f90d72157260c0a38205092a42562f88cc518e233cc7b582ad212a335284fc07700ae2bc4002824b21262d6c04f86370e561b048588af1213e0012849caf1000a260c03b80572156424c842809f218b18e439686b9000a260c10284952137051c03b8cf318e243141d18cd4a1270d6c19680050496260c2bb8f8b028e019c2f88c7121360ab48498cd4a163120c3039112a1570d6c0a3807700ae42aa856c07d01060eda855c4830c4e3f12849c7d714560ea4188839287470ba41d1507b8856045a81ec5f709362f1c2158ad495e30634002898315e2421403b8057013e40f40a385f1222a181c83c82ad149615042b08a490af213bc66283d5197541e663883d918c940f60c6800513062bc4842807700ae027c31e870b0d3218ec38d86af0c721cb433b86590152092c031814716de0ab40a9800f001a424c10084d3042e43525b7c6370e561b045b74af1800a260c0a3807700ae0f5c1ed818d15e2319465d823f19bb027c31c872d0cb219dc35c90aa8c4f17dc24d862695e300144c1807700ae337404f8577047e07dc63a4627858e2912142c63b0e361abc31c872d0cb244348494005800a081431383bd092a17c4578906d19e60f3c1e590b105092bc61de85f121da3dac8568ce08c4f189c0028f8b028e167c2cb85f1015e02ec1ec83dd07aa421c87b8c5119a2141426e8af11492150415d90eb150e20f612f82108c4f001483d9119000a41e483d90a1107a0cb4313818d00ee015c04f86390e5a1ae433b8659028e40f48558c1e907b00140a382050b3e165c282828519d2137441e8a49055a181c8488c70a0f741ec6285079800a41e431750aba16a0e7a83cc18d000a01dc02b83d707b633446288cbf05d2090c04f863b0e361abc7d3833906c2)) (q (ReplayFast.packedGroup 6 0x6fc163846100fe08140ae8021005e07b40088c81191e0d2a230c00512c5116e230845b0e5d0b1e0df8011173e06fc16387e500221cf430982510dca32c23f2c005040a12543e9473d8192032c60c46e585d20f1c03d90e300fe08140ae80db1f5e015c04f86390c761cb438d860f0c9e2dbc3728bc3201e045a372c07f040a057407680db00ae06b4009803703da2e5a309c07f040a057401085f10aea02f426980bf092a438c00287d319620f1c1d1907c858f06fc0028c03002200145fa8205092a00141e3807b0472032c02b87d3013e18dc39586c1212e30120dfc011000a081402b85f1015e02d405d83bd07ba0f6c83787d3037e3ebc0ae802d01b6085430f82c7190232ec5e9807b013e18ec38d864f03da04548648c4a858f004405d85f1015e08140df815d005a085430f80ed000a0f743e980b5058e077c26984eb0c25187e11f823918b9184e3f78ce503f2321a163c01120fa32c41de801121c600141ee87d320de187a0dfc00507ba1f4c83783db077a2fd46018c05180208e430f4011802208142fb85f10c2606fc4c1824b0dca1f9404183a9219643d20dfc613000a08142f882c7037e020c7b583a9180200bc0ae41bf858e00448508613040a1cf43728495049200143e98a2b037e29263038b5a837f01fc102815d01b63ebc00281bf00ae01ec1e5854118722f1c14181150ca21c2c31e809f0192305a515c0050fa601fc102815d01b63ebc02b8c7919e6337403c906d0ca21c2c31e9013013d1cf6002820518021f940329090858f184c1028495058d0e762a08c6a858f00443098005040a17c41ce8083075200bc7cd82c6873b004419690a10c2600140df82051ff20e74372824917fa01e4835807f040a057406d8faf000a1f4c5f4873d18b60a0c80990108dcb17e42fb86e48fcb001486846138c261f9405d80af000a06fc10285f1210e0f546028cd102ba1504016821518d51f96008862f0c270ef405d80b5015e0044002820500ae17c406687e514561f4c5248983210a2e547d7815d005a036c0ef8f8b07323dac8118bd300f2027c7d6863b04fa184a7c5c3df09de15e2524c0050fca28ac3e9801121422922515c0bb015e00140df820520ea3e641ea8a2b0a8232ea524c0cd077a02ec057820500ae17c45ca8faf02ba00b406d821514920e647b5902318962f4c03c8ba385063f7a524c3bd000a06fc02b8a4900f2027c31d871b0c9e33742a08c4d17462f5266ec05717d22e8c62d4a49877a02ec0578057149230e45e3807b0506027c7f0901c972b03341de80bb015e00140df80570be230046078f6b2066300c82f821100f62d7c10b809f00723ffc04647e5817602d40578011000a06fc10285f10fca3ebc0ae802d01da0854842861703be134c5ca83d519ba1fbe1ad80cd077a02ec0578057074629245d38079006e1fba5cac011172a1f9230bc0bb0be202bc102815d005a085406d8faf000a06fc5ca83d50c2e33760c88be917aa28c62a08bc68c2f421406683bd000a06fc02b8617170201e404f863b0e36193c518805709ba2fa45d1c2830229185e06683bd017602bc02b83a319b23134524861717a92e5605d85f1015e08140ae802d042a42141ad80cd077a001402b87d317fa01e47e2461780f206b41418616970331e426e8c388fcb0d6c06683bd000a06fc02b8c0f048e1f944c18fdb20660f545c047e5800a42621cec005058f303c3038c0a8023093400282050bf217dc16387e5058e28ec1ce8011000a0814031908b21ea3ddc600826102b1004616385770022001410285a30b2e43b40328f77183e0a747d78bef03e230321cec32d07820d6c8768f8b073928ee2fb90ac873b00143e9898300c641bc102805721ea3ddc1308159217d0b1e008906f000a081405783bd07ae0f743e98ba3073a30148588cd11f5e057403d8bd901b610ac51d82c717292e8e00283dd0fa60f6c1de80b5015e41bc126820500ae28ac6008079047e3ebc0ae809f17a6036c31d871b0c9e045466e828318950e7600283dd0fa60f5c1de80af002241bc1268205073a29246018cd500f208fc7d7815d17aa036c2158a3b172b0b14808439d873a260c00283dd0fa60ef405a80af20de09341028057172a3ebc0ae802d01b6077c269908307461ac411f870b18e22f1c328907a972b0e744c1800507ba1f4c1de906f17e608fc30f439d800a0f743e983d7077a02bc837824d040a0e746268a4918063354121807917290e7600283dd0fa60ef4057824d040a17c41ce8faf02ba00b410a8ba3197f08fc1218c3897470ba403d835b20de015c1d1809f0c761c6c2bb86af221e0cda1cec00507ba1f4c1de906f17de090c1d184d9214d0046837824d000a08142fc85f7073a00443f2cc050dcb01fc7de815d004203b465f80bc802341bc1ce8005040a17e42fb8ba30022422c600807f1f7a057487a80ed197d051e03e83b6802317c4837839d21da3dac5d18577028e08fc03c8005040a015c3f287d30022027c31b872b0d823e9c66b83730dc93e9e8378f4a974741bc1ce8147047e01e4002805707820d6c7c58b818fa63f121cec00507ba1f4c1ed83d7077a02d40578147047e01e41028057013e18ec38d864f073a33745d18c0521623ebc0ae8b8117b13376002820500ae30047d7815d17a600b406d811504fa3eb25d1c005040a) (ReplayFast.packedGroup 6 0x18fc1418b19179a04e4826463f835a016c05b80b90be215d426981810bee27544e681d907660e6c33880510dde18fc04f861706fe3d1a376c0a5016200142fb8b290092122c038860388a6127a0cec489033a051a244c1470be202dc2bb8285014a02c405585f90bee163c2d1859f0b2e066c244905f04220854266817b04be006c301812d00e20a54093837f183e2d5c231872119e2130c65a460380ee00145928b1116962c8430b805b04860f243014489828e066c2fb849b050a0cb42448605055a1bb40cd89628c0b17dc24d8b0b140e0b1452244618bee126c00284608913048c0a34465826605e2142c597028e02e4876859f0a0a02dc05585a30be20a146268cd92012119414e8bd50506274c15682bb18ce20f44f2446583362e12142c147017243b485085970b3e14147fc8ff100ee06042d18605053a40fc042905f0fca0a14232848916cd11961418465055a2f1a142c5f1050a0ab487d445b800a2ca4156845a8fcb165c2cf85051ff201dc00285f716a6316c5f48ce9199a30dc830828301c603444e9901109b20ccc67a89c70e5f0e2c1d94605828e02e487690a11ff23fc403b85f90b46165c0cd845f172a2ff4096829505ae307c2318ce1185e417c3028b7c8dcb031c8004605818e180e01f90008a8715e429ec0d90046006c29dc38500e10ea60028b5307962c9402d83a888bf00145a986071695051e0a3905f207d0ea60028b2516862c44121803f018e0aae82c808c828f051c155818d14b90aae0c687d31f3206fa0a3cfdb0752051c52e82ab08be14ec66c86071f32335229dc2ad065a168c2cb829d0be214ec2a1853d14960b1c2a0828318b514f6196853b092a14f22a1c3d916b514f62318b0d0506315a29dc2ad0be227344ea84630a8243bc679445f8b2e051c2cf8505055629742d183a9053a0ab422f8c4d17aa3364804828313a5117e155814714ba168c2cb83a9053a32fc7ed8b9508be1252232c5f105062f4c5f482c721b9117e156845b1ff23fc422f846518b612266288a31182511967f881ad05062f4c5df8bd917d20b1c26e80d1211d117e05480b50b2e167c28285f70be227544e9854118b6333426c83b7076633d40248f4288b700142f88b25163243f45a942ab828e29742d1859707520a746338c39178e31e414182851f3242ca154c3b306fe01c2142cc79160a167c2cb85f118ca14145c089d31416284c155846508be180c29e85350e5d051e2d1859707520a74002824d028e300c58e8bf300be036414283db10710a165f78bbb050619ec2a1853b160606fc6008c0b0856272c50086050552116a0a3c3a909121b9403283db1f3209342fb828501b2051a372ccbf1fb606fc87682ad077a3fc42fb849b148a2c3437280e3189a32ec66a873d15e11b961de8463161a315c61790b101c60a0c0688fde850b168c2cb829d000a2c9458c848f0509122612685a30b2e0a7400285f71652319c61c8bc700be0364141848907b6051e0a380bc89132f1c0df8c6518e210ac2318a00875312241d48a5d0fca1b9465f8f99065a29747ed87ef14920ab47cc832d0be20f2c2a087eb1496118c29b8c2f0e5a18e404f80d120091fbe7cc832d161217dc3f746e5976e336430386e4976f12545cac2ad172a150430390e0972b17dc67984630fdd2976867867a8fcb12241d487e514ba2dbe0968c9a94bb0ea47ed84890fca2d6c7cc8483197e0ab452e90df2009297615685970b3e14147f883bd0be22dbc2a0853714ba1cb431c809f01a2304c26e8c2296df0ef40548c5b186e06b4068809f0c721cb432c86770402085c7d4814d01be049c5db4b5b899617dc24d83bd197e28ac62b8cf3185e338402d8a3181a2413c29b4a2b88c642923f2c0050b3e165c2f88b25167e2d4c15685411496123c7cc850521ba2cea1d4c24d00c232fc00287e5163a30145f680d901a20ea441cca3b01791f9624487e5107243b24b1c005169604b465248398bee3e6424d824d00c2001441c848f01b20ab43ee80bc907317dc7cc87ef893642923f2c489197e0f741d4873d0dee30bc06890b08e7b33440688c248def0ab42fb849b0ddb118c5224617800a2c840688b42891312247ed86f7182e319c63c83cb1872016c65f8617013e191e0688c6a8c2f31e41e58c3900b60014594863b0e361abc303907905d22e04635833906ae04bc637448998d609340028b2901b22fcc6338061197e17dc60b80d107522e4405e849b18e2118c41c43a987b63fc41ee83bd1fb6027c31b872b0d820ea4244861707ce301230bc3bd07b63fc404f86390e5a19dc32c83dd015209341328217055a185a317c35907d1185e100800d035a054c626846318ad12262fb83dd093600142fc82d720a20014156812d08c3123c52243a98c7a1c2c37686390e5a19641de8c6717e6319463884630912108480a8c6e840b1c2c32341bf87ba43b2074c3bf180900461ee8b9e800b00440df80050afa0f5c5cf4005802217c40df8f6b0732001488480e8800b00440df80050be2020c102846102ba00bc1d4861707aa18ba002c005040a0f5c881802f1f36258a372c49519a91a161e586848c270b3c0cf42c794622fa20fccc8318ba150464841bf837e00442be41bf802206fc5cf8011037e0b1c230807f040a0574010802f0c2630f4625834b09d207e462c46138022)))) (q (q (q (ReplayFast.packedGroup 6 0x14f64c190850496018c63c8c6b0796196463285790a7a13bc0ef465981b2017404f86370e561b041f4898300c60d341a78071009a31822b1c18d1306421400285f116a62ca41e58541055a1fac29b872d0c72185c04f446581d215dc10089831fb606342328c6719a21cf465d8cd7047e01741e083591f8911960c680e9049617c40a383dd0aea134c2bb82010abe260c7ed819d01b218bc2328265042e118411f82ad0ac61bb432c8c29184630cc174835906721abc3564659847e085c100862f01b2092c2f8857509a6018c068865913ce012417481a900e215941a6867f0d660ce2376c23f042e18bc0c6809f0c721abe39686770c4f06a42b2456384020f7402c805d0e8a2f4c0cd90f488c318bc4c18c1708c231aa232c0e9040218bc4c18fdb0be2092c0a383dd0aee15d4269818d033a157c2fc858f0b3e0b3416b825f099a14fc15686270ac61194340c6591852031c5b1465981a2030c5bc446581b217e42fb84648c5f0f1c8734563847e063404f85630c7630a46118c330e360ba41ac90548c4f1f7c0e487728ac708fc06c818d00c6027c31b86390c7618f4395872d0e361c2c33186590cee1abc34c90b51faa09f47d6801b005201c487a834d033e0ce47d1453f8402260c60b8c6b21ca118663a8c6501a20d6402e82e9217506760028b290c2e2d0c59d8b4f047e0efc02e82e906b23fd20a3c0e91306051c63382ad19aa17dc24d8a45090a28f20a3c18d01d2260c7ed8147130614fc0ce8c2f01a20efc230453f99c21bdc6354461a10a17c40ce8cf318e20ab42a081a90fd64094103419d8dee41c20a3c18d01d2092c4c18fdb028e036410084610cf6189c0ce8265042e15dc29f8c9f0ac6034460e4563813e18e439686770cb218dc39586c1194a118c3408c650c5e31d229fc24b01b2099410b89830c4e11842fb849b031a158c04f86370c721cac39686c10cb219dc29f8ce118d6118c340c2ad1fcd14fe29f8cf10c5e331229fc18d1306118c60f828b0a7e2914156903c833b260c313867b040211842b1819c8c4f08fc63884630c4d19ee12583bd078e2eba2b1c5f70936260c2b18ce1145631aa2b1c98301a2305c5158c2e88c317dc24d805d18ca0ab43ec420187b6422a0cec0d9031a260c7ed858f0b3e027c31c872d0cee15dc12f84cd033a33846358463040106762cf858f099a027c31e870b0d3218ec38d86af0c721cb433b86590c6e1cac36085f70936260c0ce824b1306018c6388cf1055a42d486a84d309f233141ac8338833b118c0ce8201855a06a410081c9148d067663a83e90a322b9a0a3c00516520ab423040e9833a300c0a390e317ea17e416c8bed01d215f20f7c19b1f3103a65f780e900f6033c0c3805b013e18f43858699059e17c4340821703de2fcc10dc0811e6907be0f78c0d000a2c7402f867b03fe086c1658b5f03aa03543388a2288cb11947fe419d828e06742be42a9800a17c45a98b291642150415690ae833b051c0ce8c4d03ce320a0cec1470be206740408251042a008c00d82a9014a02e42ba86ed0ac61c82376c023003600142b18b2c855317e42f8808104a2084410a82330046001415483dd017a03543908b2c855317e416c85f70dda126c0f38c130552315a390c00503ce2c92376c5f7191a118c24d863f9506181615d8a44833b051c0ce8605189a320c0028b3f0be202e405b8575014a02c42fc82d9184a122433881ef19ad18162f8819d017202dc2ba80a50162051c2fc85a30b2e0b6431f819b053a40fc37682ad0c0a00145928b2d16422c641678283138919c602485428c7f17e40a382d901ce0ea4302c0490ac716042a1c52700e106760a3819d18ce0ab464185f905b230941678b91091f287482e8cd48913319c64185f92181116e31e809e875317e42fb822f02f60ea4156845b0912118c617890516f9122650e890b059e086c5b1445b98322dac646816308c622721d4cc5d16d2305c6388163059e118c45540e7800a2ca45968b21091e0ab4073419d833a30e41568147187a17e416c8c13059e28742318b9118ad06760a3819d21c617e416c903f1722035402d818d00ee0ea415681ad091218e439686590cee080410b8ffd08b6057c0a8814d01c62c32244c45f190e30a467080cf20c9117e1df809f01a6034460c445b81aa17e42fb8ffb1ff90ea62fb849b18ba305c63882a9859e118c541419d800a2ca41568b9108c1051e2f88147015602dc0c0819d18062fbc03d805b04860aa452e8c0f20be08441e58b5f042e00fc15580c317d90aa65f7825503d642a2142c1bd006506761428147016e02ac00285a30b2e17c40ce90a107522cfc626845b053a2f54141845f18ce085429e82a888bf313402d8cd900ee06042f882ad035a27542b1856103b219c4377873d2081116e1d4800516de2cfa1d4c147016e17c4055845b042a084410b905f033a0a1403b81810751116e0a385a30b2e117c14e819d050a116c05280b1207e012429d85788753150c1d4445f828e066c0ce90a1050a0cb40c080b7015617c422f81230912150c10a448980ee17c430282ad0dee33cc6178ce10796150429b80d10e5a18e43f5809e833b15dc0ce8c4d055307ac66b419d8bee299c2d1859709120a740a3828500ee029405880050bee32fc0ce903f0dda0ab431f8b2500920aa231fc0050bee) (ReplayFast.packedGroup 6 0x30f460990190c250aa67d78bbf1792061c154419d983e05142e4839b00f6438c7d783a900fe00145928b2d20162c64590828303220b3c04f86370c761cac38d86630c9e056458a80ed1012056a0acc0dd0229039e073824b1306018c0088faf028a17e42d1859706220b5c14b81590b923eb40f18231033a006c01684d3206a035c0388f9b027e0d3405c81810706326c0a285c9183e01fc03d839b073a016460e8c9f0912325a1cecfaf00fe2f645df8bd301a20fa402e90c286230044073806306223eb40168f9b03323ebc0a285c9033a006c05281390266060405c807f02b6092c0f184d30bee126c1ce8bd519a633542118a03058a28f21cec15f13063ebc1f09085058e01641ce43e180f617e42fb817f1f5e018c038834d02be092c4c1807f040215dc33d846500b2118404a823f07c230bc6628ce10913034486343e180b201ec2fb849b07c212246168423147a07fc49d448981a23ee21f0c05913ce2eac29e842b01ba3d720cec0e7130600440028b3f165206742a08b528623039c4c180111f5e09f4188813307c240ac6338bd5174e08fc02c80dd022a1944385863d1f5e2f5402c898318ce01e4815873d19a2027c1e186b9033233521f0c0e706220364008848f00c601c42fb83e109110e762bc8507073a305c2a08c32873b1a1403d8fb91f5603441ce43e18622004424780e700c6036409c85f7093e0a7c0998071069a09f40a2848b0fa60f840088faf0622039c09c848b0aee0a8c4c1823f178e31d46378c710a7e108c2888adc87c317dc24f8faf0402122c317807b0496056426585370172119404a8059040218bc5fc864b0ca21cac38586c10d620f8429ec0590be215d426982010c5e279c7f78ce088cb2f645df80d108c914de04a8fbc89973ebc2fc85f702fe1a047de80b908ca01647f28bf888cb17dc24f848b17b22f745f08bd300ba10847a0431181ce00440028b3f033a2d4c002898316520f2c11f8faf16320164590818700f6185c04f86390e5a183c0028faf1632016403d807f0c0e2d2c0cc8f9902ba2cec06d80ed05d22c540d48043002506760028b21030e01ec125898300c601fc2f882010aee0674269857503be02e4016815c85fb001459840e9877e0f8a073c0111f5e168c2cb829d01ce123c07490a101b2017c0a285c900fe17e42fb85f100e20d3417e903720be092410a8217005a056c0bf85df02660c4464d42fd80223ebc2d18597053a039c07490a108ca167c2d181bd0af2017c06c848f00e23ebc03f859f0b4214ec1c6838b027e0bf40768032891f012c03f85f90bee1a32232c0e70266119406c805f009201c42fb84898e5e15e2232c5f90bee05fc7de8199030205142e48faf00fe17e42fb868102fe056c06d84cb075201ec1638685013e18ec38d864f022a0a0c61c854118b503a62fb8a6701d10c4603d846481d309340088faf0b46165c14e80e701b2017c2fc85f7197e03a416b8265046240d4024813f059701c40dfc389076503a6073858f0b2e04e40748f75054d03a607381331f5e0ea416680e9189a40ac612873d17aa2e9c14181ad81ba416c08a40e9859a039c2cf85a3037a036412680e900f2017c7d783a9028a17242fb858f207e0124038834d04be15dc1d984cd06fe0c4487681bf0c5e3d643e980db091206b416582831826034462842cb8b3e165c28083a9022a193c38d8697059607fc48088fb11fe443c2868cc889132f0c0f58be488cb1a0460f83a907362f340c8809f035a18dc001872b05561b041f28b788753016402d8bc2835b027c31b863b0e561c6c360864f07ca04541418c5081d33ebc6338c39182e19bc5e38c6b00f6016c14183bf01a2027c31d871b0c9e19b408a805b0be2036c0068f9b03b202e47d240e7828a17247d7807f000a2c9459f8b211632016c121807b030e0a0c0738b5307961504594903720be085c58880c3007e0aaa073c07b00b600142f8824d1686185c1df809f0c761c6c33680e703b206940d682151651039e12680050be2134c2ba857707b62d3c26c8b3a802303a44c18011180629741008c01078e039c4c18fdb17da061c1008c0100ba2fcc11f8bf50553033c04f86370e56198c0f7c2cf0345039e0088c0301d2260c52e820118020f1c5f9823f1fb615dc6028c0d06b22fb402e8187013303447e240118bf2026416c80e91306018c00285f101ce2cfc6418c2518ce122416782ad00920354512848f002233642b08a230a8615ea073c09901ce15f20a3c0a501521252073c0e9013217e416c80e71306018c2fb8b9f01520f741d48049028e1602073c983000a2cb407380110551051e39780708133051c04c81ef000a2cfc074846519b2260c633818d210a3f6c668873d0af20f1404f85370a7907be02c805d17aa07bc65d453d81b2092c31c863d0e5a1c2c33b86990aca19648344537930606a4633409988ca051c07489831fb6158c29e8627013203644c190850496018c2fb85791f56150429b872d0e0e159c26981df003601c41c6904c8c4f260c3238c168a7b03a44c18fdb028e11942b180d9031a4214031853d055a15e431386af07b214ec1c284ef003a0d12357c5f11ff2027c02e87eb0a823332313c0d9049618e431e872d0e1619dc34c865904ca085c3134659855a03640c6824b00c60b3412f8fd521aa09f42a1801b1f59)) (q (ReplayFast.packedGroup 6 0xbd42d5473388f20eca398c22902e640ba397c3c507823bd477284e90e5b0df41a2472b878619da332c1670cc91c8e16986008e4300d41b382068e3701ac38cc62b0e2f18ec1f44713895e3dba388c24d04c9081e14d806a829b08a4797409f855a08fc04f8675029a0034103414d855a06340a6470f84521802386c4b50a7d1c2e17083368e0f15ac05e470581d60492381c02f1ebd19960d0808b200e1992380c3d902b91bee1ec83488df312bc29f46f78c8a18c237ac2eb0de30f647af46ef8c760faa376c2eb1ebd1ba613e82a68dc342e41f546dd8b6a1802369c40101fd1b26175815c8d7f11f430046b985d60d1235bc2e106711ad618e8f391edd1abe218865f0b151aa6175832a85e30224604863285df0bc417785aa8d473edc2b1429b8c4a401c04542938526167414d42ab80ea0aaa1d1c3c70745159603c85648d3f0334879469b87860fa234cc05d20411a5e1e48fee8d2b141c7b44159830a0562338c05f0ce114ee032853a8d1b061486d468b80ea32e2342c3711ec101ae02b806a829b01dc0a6408d80ea0232101c0790405054e03b81528673017419c408980ea02221d0c07b07410cde02e8336867b017419e433b80ba0cea0a8c07702a1076602d81d8823b016408e411780b2045a08cc0590231046e02c811a822b016408a439f80f60e7a045c075011509ee2d9827a881316c4204440d8b621032205c5b10815101e2d88406840f01e410345dd8b5a17722f0c5ad0bc110162d88404898f16bc26346818e461bd230cc7330c31179e38d85e68cf71c6c37d46458e36191233bc72b2139163e395858e8cdf1a7c34a466d8d3e1a2a330c69f0cc119a637886e88cbf1bc436e46598de21b4a32bc6f10d6d1946378865e8c9f1c44380464b8e221be2323c7110d69182e39f860a8abb1a6c2ae463d8d361c3a31dc69b0d9118e634d86a88bdb1bbc2f646378dde1c32317c70b0dc1189e38586688bbf1cb42ef461f8e5a1a8a2fac73b0be9187639c85f48c331cc42fa46158e6e17d2308c7350be9162e38c858a8c1f1c5c2c5460b8e26162a2aec7050ab917b6381855c8027187400945eb8c32004a2f4c6150025179e30880128bbf183c009458f8c16004a2b1c0e300b23f422aac0631f59154e0408f70899b16dc26641dd80c607722a8c5f10aa1079603181e483c3018c0f041df80c6077a0f1c06303c508560408214841b0204106420f8102083a108c0810421153e0408f328427020410945438b6a179a20cc5b9083114fe2f88554868b01941a2412580c2049204bc07d012d13462db84d0899f16dc267441f8b72107a20dc5b90835105e2dc8416883b16e420e453d8be2154a29bc5f10a9d01c602f8070899716d42f4448f8b6a17b2244c5b50bd5055e03f815682b701fc0ad434780ca0d1a1a4c065069111961cc801088c317447bd445f85e63d521f0c00516a50ea60028b4a873b00145a3439b800a2d0a1a5c005167d0c460028b3a8597001459a42c7800a2ca2154c005164909660028b188403001458a41f9800a2c420dfc005163906b625d803282ef0ac4115417582ee17fc0ba419f859e09620cec6c107cd0576032834a81cf1a6c35f409f8e56195a008c09f05fa0044247805f013e3ebc2fb80e7014a01c481f9035037e04fa073c011091e017c04f8faf00fe17e42fb8fbd02ba03b40bf813f01aa0b2a04fc5f901ce0b640088faf000a17dc04f8b3f190630945ea8133019e0b3c09c8cd3033a066466a8499084629f20ceccd31f5e2f545d380dd00b230948158fbd02be067c333871b0c9e045c211905719a9027e073819d1306187c2fc82d90022027c0998139035a01640c881f9016e06641638201171a30b461780dd08460c42100c5f70932064415480cf059e0802163c3c92119080602c807b00fe08040ad815f1f810aa66458c8d084629f415d8a3c84030164031802d01b6077413e82c7022907e600880e70bf2260c30f809f035a064402c807f0bee3ef40ae817f01b6035410081f905520c4608b82c78ca21c2c31e839c855330b42119057185d080603183bd017a094c34241f980223ef40af80e71306187c04f81ad0322016403d81f9019e0b3c7e041f9802217e42fb8fbd02fe035403f815d01b600b403d80e71306187c7d78c8b040207e48249057191908060318253040202f40ee8c8107ba09f48498c8701a240420d6c07b01ce260c30f85f905b200447d78bbf17920b3c0d682a9078e3f741008bd2835b260c2f8805d100e2f4c10082c6813f01ec7d78005165a402c58c8b2100b20644167809f03322d2c1e48fbe813f00147d78b1900b201ec7de815f033e19a4385863d013e0ef41e48495169506760088faf0752039c002819d167e3134641902b184a2f540998283019e0b3c0d68ba6833b00447d785a30b2e0a742fc80e705b2307c87181450b920ea403d839b055206440ce80a5017e0f8404f419d8022039c7d785a30b2e0a742fc82d9183e05142e4839b033a04cc09c848f00be01c41a68faf0752438c03d82a903220e7431b863b0e561c6c360864f07c2066422f815f062203745cb8bab07c6033c5c6445f83223ebc1d4807f02b62fe406d8283022e31542118c5687c33ebc1d4807f1f7a05740af80db06210e7603d845f013e409c6434311832218dc31d872b0e36198c32781150506) (ReplayFast.packedGroup 6 0x1945c2835b06ce38725c2c06500be348c1a78d2097030d6c1b38ed696fb174c15084ca96f3019402f8b791e2e0dcc6d84b7986b60d646e2481596b620525b5c3ef0809205640a806300be2d7e6df81e91d8120567c3806500be2dac5af81f100ca017c40a835706e22dce5ad8db096df14ac195473985c21ce23ffc1cd0ffd2d7e032805f16be2dae297839496cf0194031805f1aea07cc74e4b5f83e220445aec06500c6017c1ab83711ae92d3e031805f1af207cc74f47f5902210e441441f196b607c23dec1e703d236220f8cb4f1e362d3c3de87f516ba0194031806116be3904728835f054607c440ac7bb08c220520f8c06100c639043fa852f03e2395a5b1c7c103aa211a5afc0650f7a109478747f580ca018402f8dbf1a8e10946d847bd96ba0a9415187f5057e1ef25aec05f16b6365c5a78b5b00c201940318efd1dd63934757835f084a203c7bc85d10ba620bc0ea87bc96b702d40588492969f2d3c05880b50926179477c4b4f969e0a9415187c1057e1fea5a7c0b1016a124c5a784cb0ba220a45ab8333108d2d5e22b881096a7211c1998828969f01947754b4b83ce362a5a3c2b5012a08ca518c2b514612d0e36a9038967f2cfc031805f03d607dc6bc4b3f80c6017c6dd8b3583d23afa40ac1d510292cb603280630a260ccc75d4b2980ca018c592c4ad0a012c56032805f03d2363a588c6290d620d6c8834a3b85c20d4419b483f9eb20d12418c3db068918de05480a70ae90e861d085670c6e1af20a9c46302a504760c580e302390bee17d85aa8fbb03d409247c981aa01c23e2c71f0de6131a225c44b1f291f0e18387bf894a131a2c2c5850b0e2cd23c7c47b0935148e25685228eef0ad404a822e8e1b020c040870c838f2c840e387830fb91dc604180810eed148e2918f6e8ea7174426541c7858a071a32cc02903b9071e3e181c70f7e1b943a981490cb21dc23c5c45509111e0e23c90ac8cb301f4040807f1cce08746ed458b8b161964202477f88fe3e423bec481076d1dde2cc853e8edf1864418474f8ad215ea3a5c6190e3e17820e3c2a50f16071c3a78b210ee21ddc856826d0b861d2c23e877c8e971d2c3b7843b0efd1dbe3b780fd0e5309ec33687291efd1dde37287828ecb111420b474f838e2c843bb468f84ce09ea0e3c1c70d1d1b96159807d00fe2cfa347c1c50f1d071e58e8b290d1e1e9c056802903ba020c03e80730102071c0e287650e9e1f1471d8d6d1d26379402c81f703e63a5c74785771d3239ec74a83cb048e1b923e2c07d010207a469b8d011ab60a0c0b187528e9f04cc58a874e8ecb028400b808100fe397c0f581e91cd2353c29680708d1f1a3c58e8b29015a00a40ee8083010207fc3b286f9055a00a405681dd00fa01fc3e481c90f891f2610e8dcf050637523b2c7c90eca20fc51d847d162128ee03e807f16491e762db86008d1f2ca451d868f00fa020403f82d30f3a2cb403e807f043a08646ec479d968e05243ce47a7838a07243d34b1581022c545a1816302ca381a5a1cb1500fa02046e481611bc11a3e300868f168e2d0c3cec1c50f392d1e0e2874e968701f403f814916ba2e1c0b38bea907f20fc3b24b3f88f605ea59dc3f1080d2ca62408b28966b101c598c27b0dab19b436a4b2d9bae087c7324b29856601f403f817a8f171e2c0e287b28f172c843c54b2596320a0c6fb8e3102ce373a590c2b100fa02041184b1d8156009c0924b1980fa01fc72c8dfd02ce375258ac07d010201fc6eb8e5b02ce37fa30ac6150a8d20fe0a4883e961b19b45864b11804e005c088468f804e005c2dc81108d1700d4035868f0d15187630e8404961b1ca42ee4b0b849e06cc0ef4b099f6e04520dcc1b9037616aa2c7c05b034e163a396c2eb0e592c1603d83c90ced2c0e1ed834895e33cc42ee47378e6e0cda533c03501151b4e02286d294bb01648854a49817602a40ef801b00e1214e1e98852948306147f2811a9463120404a817e94573cac3044a2588ee127a42ec477082d20262e9852b09951a463488808909316947b746918d22217422a884890a70bcc1a248258b6a3cea404c8491012127a30ec6590c39202623c88488d23202438f82c10d22145c42947e58aae1f92403c5ad0c3111b6242846c8d23201c34848178be218023f3c09507751a46424869108f2279c21b87e7102e10fc4128323083d1f9e4f3843708f21a4418e841f0fcd20c638f89e6900f202438f47e7904a10ec41847ab8646133a348c0f90f561f9c40386910d0e40e2500c43b1402101a509c4af0a6d20265c48808900f01dc03c8806941712cc0194a018cb21b9e3938f7e8d9f1b9c367840693cf16f47bf49d58e3e3dfa4e2c4b3096200ca404c07700f220224b1c25b16e51f4e23887d2920b03f40b5490188761f7a30ac64f0c29227609b8178907b12bc266483984be15f2404c7e7100f1eac3f7c269055d1fae2258f788fcb01ec03c87d88fbf29047bf47d9894a15223e9c3f108d51dce175837b1ebd183e270864b0c1d1d1688082ed1e9106560c8818d032a38da39fc03d00b2030c04481590e7b3f64316408982ce022239dc4b50a6d1ce601d835506721cde656806a832f065c07981568e6b114c24e44f581b213c60268f44897b06441418114835b12f40d642f7805e03bc078815d09e213d42d542f585ee))) (q (q (ReplayFast.packedGroup 6 0x1994684430381a2017c03280611a7e06140318d7516720c4402a83ad17a636ac6c2807b077e2efa0f8c03d01861bda0e9cf6f0b4a10720d7c05f00ca363c0308d3f03e236bc1a68025002a06bc2f285e3089e0a8c5ad832b16522cb20d7c05f00ca36b40d880611a7e07c46b18b730786109c21680d1030a03740318d75166e213432b82ff008a0d945ad85db0e3a06bc3a480550606211428f884716c609f40e98fde86070c0c1f3863b0025195e28d84158bb6195c1bc41f1884610f40f8884c836310540d8806500be1fd46068d8e8feb06c420a87f496bb019402f8d611aca0d3c6b14b5b80ca017c5ad8d9d1b5a0d946d94b5b96ba369c1a78dba8feb2d6c3fa4bf9869e35e25eccd0b069e341a5e4cd83069e361a5dfc23703392e16030805f1a7a0d3c6a14b5d86b22f623fac05f170a349a3a3c481083910563fa83670e8e10540328ee7026e388a41ac21f01191fd603281b10e8e3b5c20a81371c391d1e1ad81b100ca2f2420a81b106aa0d6c09b8e1e836320d420a813703610806031805f1af203446ac41b18362017c100874716ba0f3441a834d102a018c0308bbf06c238b46fd8e1103261fd46e683b117a607b470a4bd38166028c391870f04c91fd602f8201069a205401a80c117a638543fa872300c6384405980a300aa09942bb82171c5e091415547f580c638440308dfb01620154010848102ae382c3fa8e0297a7018c0f68e10977f017c69341b196ba0d6c1ac8747079a017c69681b100c234540c980551a3203441f386c1160a19dc6928075075a33da5aec74700ca2d74711806500be348c1b98e2717a601846fc81930786033402a8bbf03392f5631d83e697a7018c0328e0f046e091470985771c512efe032807500f6372c1d68e2096bb20d45adc13708292c5631085e08feb03243fa483580be018c41a8bbf1b2520d63a38b15106a120c1ad849b00be01845fc8d3a962b0194773805f00ca2c546c748358e8e019423c83ab16f22d745ad8ee5106a39ba5aec05f16f20eac23c8d911aa220d6231883496b7005420a8411090200841ad81111c3120be2e08f7e8feb038c5ad441598321d1c241882f093a10545ae8bd4882b120c24e834d00be2f4c3fa835f06ae10841a8881f082a36825e9c06317a6304a60fc5dd183b3e3c13d482f80ca20bc60e8e2506e2388a60ec35f06b638aa417c06500be20bc6914c198e8e120c24b8c1917aa304c21088289833018c5ae835f17a70d6c5e94b5d83d22d7260bccbd06ce32aa5a9c35f16a5304e030805f1a8a2fe6215882897ab0194030805f1b5e34fc211882896a70d6c1b08f1c8e8f1d1c5a98bcd88f2127a5e1c1571aa52c36586868e902b009400a85b90b6e0caa3a3c74717862f34031805f17aa04dc6b88d5f04860d3c02f8d8d102a03440308d3b17db06141e08055033b19dc0ce4465816a017c0129103069711941a54bd58e8e2f0c02f8bd4979b2f0c5fc8746967711c459d4bc38e8e018c09b8b15177f07a47554b1580ca018c1ad8b14974f018c0f48eb496a72e9c5a98bbf03e21d1c1a68bc30e8e2e9c5df8bcd00be2fb4606cd8d069e364a5f6cbbf026e1d1a5e6c1f1069a01945f6813717862f325f6c34d004a00545f684131817147c1954bed86b6019409b8bc8977f2e9c5df835b06be2fb25dfc0b50162017c5df84931b7d2ff61ad8f0697eb36bc78283671e192e9e5fe874717ea2e9c032813717022f22602c2b50f012ff63a38bf517f3019402f81371b1d2fd605a80b100ca2efc2468f12974f1d1c032805f17ea104c5ae8bbf174d2fd60f8884d00ca017c410843f17ea2e9c5ae4bf580ca018c09b8b15962a3a9a5f6c06317a5161e2c3827a977f07c45df884c97d31c7c5f2cf8d0d1d2efe21e8828974f07a46d74b5d80ca018c75c8b5d1d6d2e5e5cb837106e63c525cbcf0d06ea3c423a3c74700ca017c691806303d2383a3a3c74706b6018c0f48e1096b7058c5df41b180be018c68d8245046e34bc2bb8d1c835f06c40d7860a90b7182c38e474780be1d1c68c482f9a520d5c693474796b6017c030813d1a4e2e14224834d172e009400a832b01a20d3c1ac83c108aa10dc68a87470666147c417474780be018c68d80611a2a01543a38ba6905f216c411882f085210bc2048be18c42176a5adc05f16b634aa5eec6b11fe613b47fb8009022d2f661a98da0969712b42664727969635f232bc6570e4d2f5609b8d9297a707a475e450389ba3af227fc5030b3213fa5e6cbcd06da0d547764bcd9dae0d847704bc99dce2f1e1aa8eda9787104c22c4bbf80ea00d404586310c5a3f8c33b81d102291bde0b386f697772eec72e81651bc52eee0b381611bb92ede1d8870e975f16f43044bab845209925d3c283048629025b9c05f00ca2dca5c3c1f108b1053e0a7839e96f302c40108f9a96df2d5c68c8cf702c6345a5abcb5719fa05946a54b5782ce058467d46f781161bdc07f481580be01d403d8d05075a36420f8c1f1102a2de42f28b57089e0d34032805f004a00545b78b871b1d2dbe1a6805f004a00541ad834f16dd2e7e5c08d8e972f019402f8d2d06b2348a5cac06500c2017c6a483591a7d2e46032805f1ad60d646b14b2d908e2d8c5964b7983e22d5c5ad8b7896af2d5c40a4b8d8562097c16e4b8786b60d9c295832b1dad2dbe5b78d8c970b) (ReplayFast.packedGroup 6 0x350469982e903063f0a012c0b300c2017c011807900ea34dc67c82270419005603080a300be07bc6a187f50136075c0d88b95069a11e440a806100be0964012801508920cac1008d390e461d62100c05f00c2018c0f38d3483df026c05181ed80c2018c1ad81e91c7d075e0308b8506aa0d6c72741d188e20fc420240b18c123cb47bf40a38362017c0f680b1010a028c23c8b7909022d5c3af40b58c5a0ba42c740a3814643fc058c09b03621fd40f682d3014600441a6881500c6017c05882011aee33fc03d83b1016a2f4c6b740b580be018c6ac8239030a037402a842d03dd02c63fa81ed05a6028c008834d102a017c0588479076e02d45e981e71ab902d61a682d3016206c404d87f503da028c0eb8479076e004440a805f016a074403d80771aaa1ba430041d181a22fb205ac09b03621fd40f682d30146075c02a80b50caa07440ac40b5813603441e08bd4816310440f6809b00be02d4058882908560c0a208c09b03621fd40f682d30146075c3a480d1030a0f0402a824303390cc60d08bd50cd50c0e2498d6883af018c02f8055060635e46b2803d00ea03740c280c303ae06ba181c011069a205402f8d651a160ec41818bd31b0d0c0e0c2805f1b6a0f1c03d80631af2037402a80cf046e2e8a051c34d05a6009405a9103102a07b43fa81b101ba026c031805f00aa0eac1d685e30bd21d6c0518d791aca06140b380c30606075e31890071fc60cc408b809d065e075a051c1b1007a0d34169881503da195c3fa80c701462e440c28664814700f439180b30162028c02f80210bca18041328217056a023415381570c6209f47f1873f08211d6e0f6809b00c6017c02a8d0b19fa33fc1e0835901a206146888577033a091468945e98e4602cc051805f00f201d46808601044609922f1c2d3075a07b4031805f0bc601d467f81e71a05178e16983ad03da026c0d8805f0bc635946ae8cfd0782034c2f4818b16f2352a2f4c03d00be018c6ac823700aa087c15545e385a60eb40f681b101ba026c058806300be015401081850bc6342c67f8d0301a208dc21681a102be055c5ab45e3830a06c425ec03d01861992208c5631a950cc6326833120950b4e04d81ed0822017c1698bc916ba06c406e82cf019e06140d186671fc612f2216c6670cc63f8c33b83318662045a169c1ed0cae1fd404d81b116ba2d6c2f285e908ca017c2fe85ff05a610b418085e317b117a604d805f03da06c45ad85770eb60f3c2088b5d030a119406e85e91b422ccc06886010ec611e43a44763848a01545d145e98136017c0f6841108ca0d3c5a086010bd2017c03a807b1a160ebc6da45e98362026c02a85e88eb736f41a78da88bd303741708045034e17a427684bc8823018c02f8bf91ae507b604d835b06aa06c400286570fea0d343ad81ed08221d8c0f48bd3169d1d8e1b0835b00c61d9c3b18b348ecf0d6c03187668ec717941a6835506b61d6c00281e9169e180416983010bc7085c2f1441186b6018c3b141ed8362026c3fa865703da0d6c03184110ec707a4740441181360d6c32b81b101ba0d343b1841107621e642138b868f3300dc031864d200e06bc3b3c1e91bd51d8e04d836106b60d5432b87f5069a3c242f2847d08b107b623c8449069a0d541ad81ed16521d9c5d3834d06aa0d6c3ad8005004a00541958b3f0eb302cc05186010a3e099415a87990f5203f43ac83330ec51ea640f833310451e663cc83330f511d9e031876696531d6c00280630e461d9e0f48e9e8eb7205465741ed86b609540f68b4e8eaf0fec2d546f7a0860b0232bc1b101f2018402f813c83af00f403a80dd030a06bc06186310c5a3f8c2f3867703ae0452213c1930856045a04dc09b084e019403181e91cfd109e04d84270cae07a4032805f0622018c6248f368caf195c04d81b101f2018402f813d0dee019403181e91d6d1bde21b809b06ce0dcc3af844908aa1d5c3ac876707de17042ed871f0d9a1014238875a8caf06c405880650042057c0b0865702ae39e2373c3b10c01195e0d880b102be008404d836702ae0584032805f0622018c5ff8bbb1cc639bc73b83b117a607b47354427813606c4032805f062217f42ff865702c22de45dd8e6f17a6109a32bc09b0cae17fc24f849b09061b9c15982b50166028c37b46e7886e112422a87570eb21d9c1f7865f8b8210c432f86e68caf1fd432b81b101f20194594817517761d7a594c5ff0bfa026c032805f0622109c391842c8caf026c374865700c601940f48de88feb06c407c806100be04ea32bc1b102ce1ba432b809b006e061406480b301460bc43af821705661bde13284268caf06c403280610cae3742374c0b1004205c40ab465781660194030802302ce1d7c15a820d0f02087472145e38dd21cfa216c0b301462eaa213c1e916cd0c0605980a30e46099204dc05f00ca018469f81b10136358c0c280dd022e3f8c3338dad01a206840af80d100be01940308d3f030a037408b8fe30cce02c40108301034106be0b381ae860700f40d7c0c30115026e0d8805f00ca363c0d7805f00ca358c02f806508f2018469f81851b5a03740318d7500aa0c0c6ce8427034e026a213c0b100ca017c010815f060305845e1409b808a03440d086670cd6191431d80ff07ce0c0404d85e68607034402f806500c234fc0c280430606)) (q (ReplayFast.packedGroup 6 0x33262978cc88a8f12942a34cfd83aa138267bc31b197d0be61eb82f9220133d61cc82ff076533ce37184689993115c664448f8546123a5f0c02d00620fea2f3c5c117c23db2168c1a90bce19e416849018b822402678c2ff09a133a617f8c8699cb144428d8aa499c3170c2df89fc88132c542044cdd936e263421f899899b311c45414cd78eb204ea202c471080930be66c8c2f19ad33665608acd087a2a8266bcab908722b7266ac4b1099d1d2e2d6874a99a709241074cd18b82170c5014ccd81fe3ed40d04cc9854a17ba662c521091d32fe23f810b089a107a2c4c10b02fd09ee1f6858904f532ee2428bae9973140427e8cb587b63d7a13dc27b083932c60a2846a9803170c6004cad809e025a652c8db0ab621da64dc507186f30dc2bc4c97809e035c04b4c91910e11cc4d4472984ce1ca23efc5ad0fbd323e81783ba98c331845734c8d85fe2bc2645cf310bb51dbe2d6876e990f12b428f8f6e990702147a44c8188be13fa63cc43d15ad31662ab855910e52b162ab8c5891872b1423988c295e3155c57887be98eb156c30c4c718bfe0eea633c47518cd31be7ab87be98d707742824c6788e22332632c5610b8a182230ec3f10c392756133908913a931862428ad698bb11c44d44c5b8a5e17ba62cc559123d13ee2c6859109f5315e61c8bf898ab11e424b4c518a5e115c2f74b3196621032287c3330a1e10f46284b7988720fbc5bc4c519efe1c9432584de989b099c2e6860a91e3155c2ac88f092c316fc4b04b57894e15845ab4a0b89a213341938a0a9897141c2c04c3d8a2e2b2a61cd0450b0130de831858098670fbc5bc868e90130a8c4044c2f887610fc554461d8b621872616c5d318530a8c2654c2588762812601c5bf18050bee293857885f30be417d4c238a5615e260ec0bb015230661328b5a982703f45c2c5851709303e21d89a0981b11647564c05895a147c2664c038a1217723e4c7c9081530062d987de97ff0e3c026839497f30f5c2ba4bf38aae18625f7c01510212fb67c785e097d310f456d481b802a206a3f9c0150fe52f66016802f042a02ec8804743816e02e43a14bd5828a1fba5e9c02d1f3509ee07c827a97930c743744bc388762b5a3ecc5570fb12efe07c8a30804b129c2df8024975711e424d4ba7a0723e3c1604ba387ae09443a14b97837613325cac2b11723097c7e74743842a00c488046f78dee1d0a5c3c31d0a452e167bf87e78e3e3e3436687e696f31b542034b738876269a343c71f0bb9161e30c86110e3e1a1c2c385dc96cf17946af45e388722682248c4910bc510161f887d31efa101256cc48515b128061f78a0096bb155c5464b5b87ae15f2306c60d02812d5e19984de96a714ac266454b894e15842a54b4f8576296a59fc3071ed92cde2978580940303f45004b35863a133a500c5c114012cb621d8b1096532fa47944b1184ce03f460e8f28948314b418e8392933f16b42d8899e9307186445ec71f0581218602c8a408f2b00543ca485b827e0e2409d4755802a1d5241ac0151019208e038813a902b116409f47f58366093c10a47e7880e1f262c4827a8f8b09442be47c3854e32821d0c3cb07410bc606182f082030114080442d819a10b2169c0c905a5026e284809a8f53033458847998192068217bc3db05ed0e8e06683a2886b170421a4767807e20d20a9c18f02a51d962ab87c28ec7031c0454089807a0222236c3f308d91c8606387208acb08fc2b2469b81a21a6a34cc2410d311a5e02e86968ebf11dc3b2421f8332087a3adc19902ad02d606b80b4835f00f40d746e989021f9a338c0d50ce1056602c81588a77036429d4005800a3d4a273c0770be201ec6018f6b180201e45f9898317de4034607859f0b2e1ba20adc15b005e17c47de80b9220200420d8c4e703611d6602487c88a9f093c2a7474980ee01e43f7470587ba094405e46e989ba141434846e787b21dca34ac5c10bb51a1612581e282031004080466583c6094c79f46578b4e1402306c705028510d621d83ef086917a623b84188923124434a45e3892236ec3428dc08aa7263c55180fd117912465a98b96885b0dc41f14411818e0f14155430d8b7a3e7c304430389d220c2180c1b30aa50b4e0c5860d0ac50966023836509860c3210fc3d5092107be25d83a70a6d07b60f68861039a21ca0f6c1c5039222220ebc47b1e7506c62cc85910b3e16940db824b03bd02d611280a380a2025a04dc5bf09461f142ee4055904210ec414402590b6177200ac0610136028c00a802506be0d6c72a402580c2017c6a283571a850056030805f0146026c00a8d3306b6018471c4015804a018402f80a304b2026c0d8834d002a00dc1aa835b00aa07b43008b7900c601840eb8e3f1ba638d41d58075035e037c05a8e5283db07b41d881d683db0d341aa805503dd00560d880a300c2017c0f68cf902ce009400a80f90ebe0806240817e83db017c0518061162e009412c809b0dce075a012c0a30136009417f83551709009600a806100be028c04d81ed1a6634f46a1805f014601840318d350fea026c0d883c101a2010c0d382011a7208dc10f802519f1087e0d88167043e30143af42018bfe17f4030805f04b22f4c1808cf9056a059c3af41ef80c2017c12c860080ab018440a8bce804b0094030805f00aa1ba469883ad01be) (q (ReplayFast.packedGroup 6 0x1ea41ad84ed0d1a003c001873698eb16bc63a4d7d81fa40e232ec65d207135e622485e89aef15442a785049ae701f404183b8983b3c8478983611b7d29e62b8857e863312c418c8f6e938f169c2cc829689ef13dc2d545018baa140249cc4b309991e1e3fa878709f9244e5cb82148f0f15a42b88214852311640a04023856a1e72009c0130046120415a85b70e8a0a443004745846208cc267825b096612bc10a461d933207444d4458b846208cc12d82148abb0a3c2d540138aba004c21b8d26849315b4124857c8abb12040118d5b185e004e6028a79138e008c0098f4d183a1d12202c1c51385004e24080231ab6004a0a5c4491e29004e53c80231e9229e424089c7004612fc17f8f4d073235cc2998013038a25cc15d89848027055449c88f5129a244c4a187870f1210142e2826908e218741f8814b0aba162c25584a90396004a6b9cd771ae615f26bbc55f1f4202c26b9cf4d074a2fbc6bb4d5d8ad2154253cca790902008c6adc323077534fe2f8879c94f329e43044405927210144a14bd397a60832303cedf0c0e3b8a69ec6370afd267e041899e84f3062425e417b84f205ea4e6c0bb139929e6240802307760bfc69e89e70e3e1b3415d890d14f207445224249849209342a84d3d938e25f40e2891c99ab0924106474f8a3e1d3a60cc51115692fbe05b8fba8e2318dc3884a138aee284a4e6c0a904c91d8e0208762938f0acc01185b7090218042cf84cf052311940bd817f00fe0a4407680530022267e17680328ef728b421f8a348013045c00486768e83037408b45bb84be08ca011c023090216ea304c947038a26da2ddc2b30b6e18042cf83fb899e0e8e1d68010852300c40168f9b01720a268818010846f10742d284ce82ab16cc4cf408f82aa05e2011c289046e0254011808f09020ecc88080bb18310a3606b89cc8513008c142c4af099d08de66a8023980a008a10cc5d51aa616aa0c6c9d70745008e14882170046160461c897082e30aec4e340b3806e01aa011c291042e1d642db84c90046035c2bb826509020eb41918317016602dc05d824904960d2c300817102e635dc1a280510eb201f422c8c2f031a0a9c09e828902420a12011c3ad004615f42af847b0992141c24d849f09060f7421b830d04321be43bd421988f60a4410b849f086e126c24180110abe0bfc2db828d005a00c419183fb037216ec30487410d9a086411b4023875a0c8c01182a70eb230bc22c8ecd03e63652146c2131ae6284a011c323004508660e282bb12e5008e00880510522085c011831700fa018c6a9854f09920bfc2db8459185e0864146828b0b560fb45f78a5505762a4a5f7c5070eb22fbc20480f902792fbe5f781c512ed2fbe15d8a79838a25a211bca7903a22a2a011c051052211642408317011e132410b875900fa008c11b8bef1aa606f401981031a7d08de6178217042202ec05b82510eb2124c6ad8d5c80471d6403e85b7142615ac2b68d3d1ae620c40b98023046e02f24e6c6370af9086676682191d890a4604a829101ae099412685790eb2025414880d7075a0994125834b049202ec05b80b3062e0c8c24085b70a0e13243008173139a35de24a849a939b014417f875900fa35e401981bd04ea0a9c0a18437139a251a148c2910b0135ce29f856d04190a461d682909aa709d46b94d3d80221802148c2910af91f160cd8140852302543e28d53099216dc24087ab062e0a4424d8a8187ba1dee2ba80b709290a46240875902be35dc05d80110c0205cc3bd802d08b230bc1fd8d7d03c606dc13e8291051a392c70d8d3d1b2a3a1c06e8a809afb11640de8275054e050a3bdc77b00a21d6403e80331af311640a18d3f054d35de02884810ef61d6403e857504a60044300817308b204f40a182a705120a1469fc121027927364e68d3f122d1f166a980950f8a08426adc6071b8607a476140258b5a00926a9c4c90a0e025403e85b70be2284c29f856b0ada1cb4106802309021eac0478601017a05cc585855f0eb208dc24d84831ab508de0c08459185e354c6ca8ef31d9a3ba47568ef700ae032c03d83c7046e43326adc6f712460aec4894a199ab628626b9c2770065358612981de953718242e289e994be0aec54d40b18b7a02c21d1ca27058a27a20c6cef71de63ab47748d951e0239cc12284dd031a0e8a6afcd530285357676a81e71d81356e0f981e71ae135661f984851f11354e1538d4b824604f26a4c0950ef9350e15d907e939b27342f04d3f8bc21c7c36681d120cd34f676682cf1d0d286674d81e91b01276e50c82c513b5275e15f82bb13ad273615f871f05761b344e481d1139934ee23d86dc9a7303bc07885aa9a6b115c2a14d3389020ee2697c26904ce273a695c5b71a5534b628888469a570ad4694c5f11e6d254e4a982c512c91bde37b8bae9a4f11ec24f4d199a323d32692cd25087e10ec4934d25925a10f44924d23860e31ba3bdc0150ef515260fe83990a91151625285449a430fc41f78a7a9a3b40ec1f34d1b88a60e5a68cc3d50e8914a62e884510a52150a68bcad7087a33dc5594d1595f6344e5e18aca9a230c6c1d9493b890a24ea685c315083934261cc84669a0f0e641d94d03a0760f8a680c0d307c927562e189d499ff156c2ab893699e7174429284ca88171b54205420199e61a0a048c0910401) (ReplayFast.packedGroup 6 0x14440064151801a145c0a8415388f6180a0a8c15116421e9c3c2415190060aec3f140e787de10ec20340af888a127a050c31f10921d7a041c47d064635ca015c08300fa0c741da400d8f060034057802b01420572056c23f17b9028600680af010601f42308773076900360fb800c803f0fcc234401781821a2a006c01f0a0e30b400b800d0df20284056885f0052077c07381eb1d4d039e05780ad09aa13642ba8eb2802f028400680ad10be144c40e802903be290403e807f026605d43b5801709b22c646e38161015705946ef40a1980a003200fc00d0a0e039c0e380af015a02ac00f80a10cb22c942e8815081cf003437c80af1935005e5dd8dca801b00340738017038e05464eb880a829f167432b40178142005c28380711f02115c3b88e1f0af1039e00685070f66174c050801700e2115c247400d81ce0034283814f10be1fa45be82bb1009053e07385070a1a215c3f18b7d0576200a073c00d10a2039c056802903ca020403f8d6d1a9a071c15687cd057e1eda08ec083010214fa073c4d90f8e0b143f4408782c60682039c41306550036428805d010601f4039808100fe1ecc6148b1d0a52065408e8d3119f234dc6a38d4108c60f34174839f047e118c15686bd0d76039c33e865b0c82054c0a88087001a159208ec50718522c740c884d300ba020c03e8073010204746db8d0f1afe0f1c11f814f1fe63fdc0618d68829f020c6db82e9078e00ac00b8507067a0ce4212834d06a630746d2844f065504762e884d3010600ac00b83cd085604740a7833d06760b841a68d9f0656150c416414f80fe020c6aa80e30d6213b4213411d89a601f403f86970d5a3f3408e814f19f60ab40718152823b1a5c35884ed0856020403f8d4f01c604741628714829f134c34b8ff3079a064402e807300fe08fc0a78ff7018e355a294c08300fa174401580170a0e35d4294854306560ed26bac0af0156124a0a7c2e9078e118c0a78696985317442838c288f671ecc0e688568e2b020403f8d4f1a6e35fc34b871502a521467108d750f071e0c4284d758a0e174426582a3015a00a40ee8d749c4302b401481df1aeb07ac6ba4e1f815e02b423085749c3b0c7429684d09c3711f419182369917322c3df46f98102020c37c43298652133a575c4b30f55235646a847315d506c658581b10aa138565a68e1519c51cde7018bdb0e6e30aa70ac35b198d384e1ad8cc09c232f5c5e88bcf019a1ce2707c5fb0775032e06680cb1909382e1e083e49c1326c4703c1c911dd380e70184370bf6127c4d04e05839a07144a24e03886e16dc6f48fd29c030b641534a3b8782110451d86ab0dbd08be2fe83850a761d641174dff8b6e16e456581cd133137f61b58371195d37ee80381ae98df03343464acd8aae31ba46bc8d701fa2b326fcc04d0d5137de2db85b90d5137ae21b85fb0b6e145c24f8ad69bd317ec24f4811808a2042560c5b9118e268407e8ac0998710942118cc299fb175414e42af84d207fc15745cd8b9a33f26f2cd390065378e23e8323082d1c9e39381e903e63a8a666c0dd030a33326f0c90f11c70734471428985120bb40084d5d896a35726eec5690e7537562fe85fb02f1288e0b381611ba9279651182c513c9376e0c380d10c81376612882149ba711f420f4dd18b6211d430c4543888e150a6e5cdd31b95371e6e88dc69baf00740384dd39c12058c7004dd19bfa058c7024dcf838a07244de4dcd9b9a257c0e288fe9b9b07340e488e08cb3196405e471781c6045a0dfc7170cd5056e0ad81be9b9310942204dc5806a01aa6e1c5c30b8227b23eec4770892050c24c813d08320a7c0cd87dc9b7b11dc6dac449093d36ce0b1803f011536c631c86349a770ad469d4dab81a206826d4c89303aa234a6c5c4ad0a421332127c1b3049e07726c3c3d305e605726c2c35707c50a1e02c805b050d094e12981e2905f03f423a8b848c43188441749d58b66275258ac3ef08762c542034d83949e34b61628a0c988f11f41dd456b96b615ac29b464f88e618622a3c64f0a8d2d8e1588c46909b10ec6c289e6908f118c73047418326108c3a04845879a28ea414c3c705d20cda0ddc211041a06ec29b481185c20d443fdc40106151cf60d7873d02b11f6e25785508f830054407478181fa1a3a343c2690c1513867c682690c161864237827a85ab35c426e8d8e80ab01544268015102214bc61687c080ab01543fd82bb0fb501563438d83108e005440880550a5a211425185bf1a5a097c15888290abe1774392864b05aa138414f8b628a8f1e042a3482990721a1a3c0c1fd04551a1e00a881100aa14b442281c90f0101566c188470b7e34b402a86869043097c2c0457b84be15ea02ac015102201546c3884480ab20a400a88111b06211c2ec8d8b10420c6c02a4d8b802a2044032805f07252086366801510220bfc04d85f316d60c6c4104d8780ca017c5204d858e3e1b345b54d83802a20442938d830f831f0416287da9b07019403180611b03175428085a70539148e18f852280ab015442641b983720852699c4f91ac1344604a8d328a8b155c2a245478aae151a633c47d1a21230e63388c2974715345d147bf8aae1efa3b3c0c50ecd022606180888f17174c151878a97bb01647ef472f877e1cba3d4c05917b91cde0c287408d1b0d9c01d806a8007)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f45c78bc10e7e304232ccb7109de07a45b24593842e1a2a00bcb77042e005a1f5c04f02210d0e1de8199011d047e029811082330efc38c40f3970602245ac408f8bfa09844b1834300fa08c2010c08f0e4e16e42db8593003200bc19585fb004216d412f80f3026e127c1a682a704fa03ac04780db023e40a433e86230c563f6431d811907d62f5a2c9c08f04be16d407982a704fa008407680eb0e4e047c2c98bfb179e158c27686291bfa40a22c9c25f0b6a03cc153827d004204dc075808f01b617ec08f836b2052188c3158fd90c76127c33e811907a610b60fb8be287a715dc5eb8be7078a10b208fc25f0b6a03cc153827d004204dc07680eb011e301c3708bdb0d4640a2079c02101d6023c016825b01e503de0c58c0881e716342ca829701e500860478039004216542c9811f01ee097c2da808f00ce04ec153827d0332060438a80db0bf616e4393849b08b20d341e9806b16122f5a1e9c08f069a196a010c715011e00b412d8021024204c4079402181b616dc047825b0042009c4b18727077a00bc00c802d0b7200e432c873706560f4c294871a87a70ef42db85b50aee14c43b583d30c4640a40f4868d06b631142778caa87a716d42db85310bf63f643c183d307651e0e2c8858d18d609f40c881148ee32af40e689948ed7134c70884ef03d22f0239bc08f00720ef41a6871a8cb3023c01c80db0e2a096c010802712c61c9c0178019005a09845eb87370c463f643b58771197a109c66f865907aa149c66781df00f60ba42c78c4e8ee30f6c1c085788ed70ef402b85b70b6a16e41958caf03ee338c2bb853119ce134c39c8cbd07a60f642778ccf19be313c0c9824516091cde047802f003216dc2da85b9205207a41a68529189e0cac29884ef195e0d5465e4727819a032461347158a76023c06d825f00721a5c13e812117b6064408a84ed0c521b8403580cd19b51b86047802f003216dc2dc834d065632cc1b38cda8d2f16d43e1453b886e0d662fd81dd893e1aea079c1dd03d23102047c0190042009c01685fb04c2096c12f835900e2023c2bb853b0a4e0e340ef869712c60ef43708339024e03cc3018dd519422e6433e8ac08dc3036c2fd85b5054e04b413e86030d76336c6608bdb19de314c61584dd048a03440c2869117b91aee35d867d8dc216d433e8dfe8dc316dc2da8dff0876073457d46bb8b6e1ace7e989a08d2f16342ca85b5023e0ce419dc29d054d0ce62db8ca919422f2c64a8c41084a13744d281cd15bd023e130801906b201c412f8021004e16d412d85790d2e15bc05e811f0672023c35d82a703d63102047c01900e215e408f8339005a17ec2c685950bfa13e42aa833b1bd20a5c0998659011e1c9c3598bdb175a33ac2158ac08d671acc212842117bd1ace2da8deb15b90cee08f858d0b2a04e414b43398302134c1a680db19c6195c5f1827d022a195435986bb09f2331c1e0833b067210941708ced071232da35dc59519f91a5e12f825b005a16342ca81df0d2e195c090829c8d2f1a5c12d802d03be097c1ac858d0b2a1b8438a86bb024204e414c46bb84be096c01681df0d2e0d6437087150b1a16546f486bb05391c9e5e88cc11986380a38ac5b5054e325426c8c408dc315e401786ce8d2f15e401786970d9f0f6c0ae469784c20d643678de90d2d1b3e00c80710b6e0e2409c812f026a19646498ca317963254261842b15bd1a5e12d802d03be0d6435d869703d6312235dc127024204b40798a3117ee306c6208b9902c236a234bc6970b6a1aec36781eb17811b3e21281eb18a51aee28b8ae48d2f16dc57b435986b22d02329c43b15550d6612f80190d7a048458b827d0b6e036c01785b50b722c7c34b834d06b20cac2988577030a045459984d316a2194c1a78fb3167213bc5918245034e076234bcb1f04be1af413e80db0d2e03ac0768b171636062c08a86550c761aea35ec5b5054e2cba35dc0d107d51a5e58f80d104be098434b86590aee2d441e286bb0d860f9235dcb51162600bc2c882172006401c0448b0f044a154459382410352080c2a08f5116791a5e5898b1f01a217ec24d8b490d361b143638fe30c4e062406d80190342058434b8bf7165e03cc0388bcb027e109c1c18c948d2f16d4153827d0242056458b8dff027203f439b8bdb0cfb10ec4db465b80720334370806a8cb3008401385950b263d3c0cd819901ed16761e090bc8a5309841a683590b3a14a46718caf197a0d840b28b408a5316741ac834d0bf617f42bc8caf0a8608c429483b68b3b0d642ce836d19c516761ac859d1681195e2da82a7194d16761ac834d04c201c40268caf06b2338c1b48cdb027232721acc35906ca0d8c1b38ced169a123e09c8ca686b30d34247875906b2150c65b83731665150e0288df686b338541ac83731671123e2bc834d0bf616dc2fe85b904b6123c1db82310a9a0bb4195801b042914a62a685910b1a0bac6fb883100361e1a247ccb706e60dbc5998cb30272324a233ca5d0f520e7e007833686a70d4c75881e91b310d4e0f581f71ae10cf61f886cf08cd0ab615d82bf139d05c615f817083cb1c9c0fa81f703d635ba0e3c5f10b6a071c30084790915071e0a885ff20990656151829282eb03640b2c04d00e1054622a848a8057006c018832a801b003428d816502a23014015881882cb) (ReplayFast.packedGroup 6 0xb1450f401789020eca000c0170002008458f40438a6215e2010c001004204e41ac8c2a8043306c000c017004216d42dc826104be000413e82a70d7a010c025812700e204445e5834d02be061464e80d11b561bbc335404384be16d4000827d054e2e6410b804316da005c35e85fb011e2f2c09781dd0d2d023e0b3803d030a0bc2021c25f0b6a000413e82a71732005c35e85fb044a1d6462f860300f206a435d80430d2e04bc1c183891796327464a8c9300b2061406e80d107820b8411f8fc28003005c10b800100c606cc0d28b41162e03440c280f316261cfc06e8159161e19341129003164e06a40568565077a0f0c58d808f03322d22079c58d0b2a06cc12f8017034a1af40798137052d06960798135000203cc09c81b30bfa08f4127855517962e641188c5f034a016406e815900861d6403c864d07060e242ef8c9505c2324a11ec0f3027206cc2c68595052d07de02683ba837b126c22c41b381e6005c09781ea81e717ec24f80f3002e17ec2db81b3168a127c33e86b2836704cc0d98359175906ce09985b504be0004153828b00c6085c1ac8bdb03ee061406e8159044a1d64326865518da0d34801863b035215946038cdb01a21a6c056834319d505761ed8d3309f200c40ae4001802e16342ca85b504be00045918c41054e04b414e4001802e00040d981bd03d704c459741bd802e0d645a241b3800204bc6f4812d01e71aec6504001842e06cc11e800101e604e45e5873f026a04e45cc40f382722db2000c23d037a06cc010825f042e0a6400081eb01e62dc45e8873f174103ce068822f0d8a1b0c7f1900701e60614212811a800316e4099804b0222057c5b68bcb192a32740c2800105e10a662c685950d2e07dc0998298847b06f40d980170b1a165412f82170d7a2c5c59c8b0f05320614061873f162604dc5a284250236195431d8b41045f0f046c241bd836616342ca85b504be0cec0de4203848a10420fbcb7b17b61cfc5d641eb96ee2ea439f8bd6837b005c2fd858d0b2a098412f821705321af45b68bcb0e7e2e64025807106fe0eea0d9c1b303ee16542c88225037a005c010820303d62d32101c06500fa17ec024875906fe00cc17983b283ef06cc112801704be07dc0f58b4d18e62f8c6718cc7026601e411e818501a20f0416f8bb083ef16342ca829903d6195a0d9c1b30aee089400b858d0b2a097c14c86bd0eb219c41c6822f067106ce0fb82250aee06cc00b82d309ea08bc10142d38bf62c5c5938b4107a601e406883c5026e218432d8b44845f01241174203836617ec2db85910b1a16d428285310c06080c1e9838d0d760b4a1e9cb17164e2d04589818500f203441e282df81ba2f72169c05b18da330466d8bdb00f21a641e080d1030a3ec2101c133026e0e420fbc577002e17ec5a88759071a180c35d8cee836708f41228c76802f005c0d981f7186106ce0d985b504be0b4c0988017177a04dc5c580dd03220f4c153827d0aee309c3938c35078a02b200bc3d300f206cc1698131002e00e402b80c90406061c11f82df0aee2f5c5f383c51fee406c035868d069a0d6c5e7854317a10b7e0d982d3026210b4101c0c907a606a40d982d3026e005c10b818505be08fc10181f71761080e03c80570aee2ea45da83c520963fdc801901b04061a342a08b9d075a2e9216fc18501920f4c0d480790b2a163412f85b503660a9c1698131053a018c13e801700fa00e402b80210b6e03740ac864d09da177c31482df00d60d3429485310aee076c277803300a219646738cbd079e02b232cc68d06b632aa1e9c5950b1a097c2da81b3054e0b4c098829d026e09f400b8225007216dc5e28b93182a056406484ed0c5201ac1a685290a6213bc634835b18c50b4e12f85b503660a9c13e8017044a019c01085b90d1619d409e83eb02be05b41e98bf1178a0b4c60a43d3802e019c2da825f03660a9c3458675027a16e401083eb02da09f410b81a90cb203241e94659977a19645f543d38b6a097c0d982a70d1619d40d4801700ce16d412f81b3027a16e401083eb02da0a9c13e821707a62f6c60386598cb2158a1e9c1a9002e019c09e85b900420fac0b68039042e1a8c5dc85650cf219fc80d863b00d60f4c29446a3830e005c03385b504be06cc09e85b900420fac0af82a704fa17ec3cc86671fc6196c08d467582520a2c33a468b84be16d40d982a700ce17ec07c813d051607740f48c52815b01e4056467583d22e3a32cc64d200615922c9ce1319b506ce60d80c9002e089462f81a900ae07dc0f48ca7188215dc0318c9d19520f142c9862320521a341a6835b0366324a2c9c24100f2085c33a8677040606040c48541011e328c1ea8c988367150c64a40178072097c0d98017019a01ac3118fd90b262db42da82a70cb209f45aa868b02622d840ac8b588d1717ec0ee8b7a8cb7127c33e46598b6a0a9c13e85fb026e04a45bd8b59093e19645b04593802e03340d985928cb319f40c2811a802f005c0d9c5fd046200842fd85b70b6a0d3429485310cb22ddc0f48c4f00c613bc0d9824f197a09f41aa8caf076e267c0298ba9193a0a2c5eb873d184d19662da85b7069a14a429885fd0462097c10b837106b619642da85b70a6207a432d84ef049e330464a827d051604dc5e88ba10e7a308232dc5b51882314c15381370262)) (q (ReplayFast.packedGroup 6 0x1f7600a8a0a8f9f00544b147c1802a3dda05ec015017900ce00a80328f770054793479588ea22ea3aac455093d119621b8bcc835b0ad404a8d1102fa0e646584065812e00747a84063896a35da030c5ab002a06b202ac3150e7500560328015054a0054030805480bf0b8418540158f9e206c02a805f0f9e203441a801500ca11943ca882f0eaa0acc23d879d0fe5017e3e787c10f9e170402a847700ca16e4232806300be26543ee829f01f200543ca87bb04ce307c283899c934f079c591499d8e460792030c45500c12656224806180c2017c0a0481f89063c92409c3c1066d019603287cf8ace0152032c01500ca0aec3e747f3839a204a310c43b0c4211d43f9480f88ea039a406c80d087e10f440f480d901e10ec40647ff8ba212223f9c43b16d51e460f98d7a815f11dc05740658fe61e4402a84530fe6017c032852d0ffd264e4c98aff0a322afa4c9c5130a1a2af24c8c5071041074e191847d03a50de6251851906f112861349089094213324c1c481077525460258070920b38147044901919a121446343d38eb2117c1e983b490af215c4d440c5818a37c40698dec818b03140638eca85bb17f416e43d1878a0f441e58f18915b2d2c19543d3809a0dfc03882eb06fe0f4a046c3e720760232446c42508463b4242fc3f314dd191e08f84ce86f3191c325837903d2138a382c76f06de0642040c0810e09215e24289a08d7f16e435f4851887e24a2424c05f00963792422c3dd0af920b67ad84dc903b11e42c083b701ae202a40cc19907aa3e6c017910290170edc05183b2900b17fc30148039bc616943d547eb889a15723f4c5af1599196e2ff865a844f089c26783ad0a7d1f8e45d84731561161e2d685868f9b19c42be47c78a22146c4c847c38b7e14442ee47b79d9a079c756465987ae19623d9c5ff093d1ebe0ef8b0b049608b23d6c02f003a04423d4c5170a3629aa1cac5bd183d05a60a480fd02d108060a482012071019603283950fe51e9e4a8888d01fa2722155c0c305551e6615f82bb12a119765388475115905a632e81688f0f2d74548478580d2228c07e8a388e5f28dc3c088a0847f090c11f8e9088630fcc24284308e2f04140868032810f060c043400b81a2002a117c0d1045d0cf6238833c8e13030c6d946db88ea24120ecc44d03b1112e2c8844a85a70f0416946d988fa342a365c5f11a751a660608dc482ef097c0bb469588a637a2345c421108919ce14f82da8c9b17c45254641975e2a6a31ec5b11201143e2e0850e8b770ef439745a7856216ea2b3c4790c05142e22f83b6810f030c04344dd83161c5a0b7c19901da05bc0ab41a589ba06941af835706a2368226ecbf509ba0dac1b18dac89bb3c0c1b88d9c89b72e7c773444b8b32169c2cf868a80d301a44da44478896166c3f54433863a3dbc2cc8d34883714ac5be43359272077a190c51f0af1095629282a50ea507ee159869883b30434190841a83830c4c20b41ab88be0eca0c8c5ad1305039625185cc80d32eac22389c300d203945b9899c81cb01a421b8a2480d31b2c22389c30a1615e428386950e3a1b5c39286730e3e15f412a85ad090626b44d383f30b7a10c421983cf0322141c3d687af00d226fc26d84dd066a42240fd80e504fe00e40d585df0c9a0452034c191048e141c3d687af09a6149c28f8567132626ec384863d203e190403481fb03820a0c0ec46cb888e270c28585790a0e120c186450b888e270c241855f08f2127c21b80b088a30e6439944478906269c5e6844708a226744c9850b0a4a15e42af86d90db61b2c59f8f6d19d226ea36dc5c714551b665e68447133a11c44d6450b934e2f34223899d07de11444c98437090626fc2e583331f121b6436d86f30d9a192c2858c230af226ec28384a3060e2cfc2f984c68a1726fc22889930abe142c3c289ba8a17128c28584de8f0b14ac61183dd186d1a5634a89a682d303f423a816889c3026c17f8c030e3e138438e47838aae156c490476b9bb208b239ec4af166a004a39dc47d082d01ce02980728e6f170c395c5ad16011c9e13690888e2b01041858db1011513b67bb84ec8e0f00c465c40038782000a377c18503411b862ab8d2284a713ac12946bd863a134235bc3d50cb10bd617a8f5e8d6700b40188a0b06551a8e2958b968d330a7c16b46979b563ed4369468d81da055a345c2f5068d08366a189dc83df00c4106821304a207ba14ecf6b053a357233fc47d0db919e64d58675839223b22b6c56d0e0d0bee2b482fa8ce308b411985ff17460eda32dc3bb076e196617691008caf17fc16b46458b3616a414b459585660b5a2b2c47501fa2d0c206455d8636374a2a0c64501fd14a60e2899889fb2e1c00944f79ee60992276c2b305b1119e068872a885b0e9439d4339869a117a0dbc1b703bd002e1e0818506ae109419c800b08cd0ce61ab8185084a0ce2208c3c1069e1ada0d4c2eb03510f4e0548f5e86b313cc27b4343878a091c7fb40f584ee03d42ae433b819201aa19cc7a9066d0c0e1c1845e85e318ac31d869a85a70d3c385429d896a153427e42998e3240a2004c6c50d823f8c004423d830e08e433b41dd8d821a6a0d9c37f02c906a61be8302834b06945fe8da2834b0d3c1aa8db882b303cc4f182c5144103ce15f80ad85762742047c9e5057e0aec4e9402193c2) (ReplayFast.packedGroup 6 0x9ec3df44c790a224c21ffc5ad094a2bc41ff860a883322bc2398a8487af2194239890a868329b46e888a88423217c53641d38b5a184439586810b0617042e184c7140906b617f81ac81cf03f407341c1984a27ea0ddc44d083211340e087168023084400880a501520d02008c50703a61af432d80b90422141c410856f0376312c0c0857907ae004232dcc9b0adf074c5c3856f13220842055cdc7144602ac72c44f38b862582206cad915d10846108827784ee074a108c21103a6054c20681808423141c206821109e5185e4fe8dd1112d13ce20681d30a0e1af40c0440d89e6074c0a9840c89db029405484ec89e7074c5c384f2883b10744fc459d8b3a23fc2ab89028b3b15642ad8a108b131e0c5628a968adf01b428b81588a7b316465244f380da145c6c144b799fe24cc2ac8ace881b074c5c381d3081a12dc28b887308ea24cc0578944896f074c28b84b7038a222423a899b088a26c225bc50706222f344ec8aca881b074c20684ff038a12dc2e1851710e613cc21b8729182603e43f5893289e72f344a2440d881a12dc2e181d30a0e1f7c21b8bcd06221cea25bc06d0a2e23fa206c76f086e2f3428b81c513610c4618d831118cd074e25b81d3081912de27984b70ade14f4672456f896e1f1a29ec5110a3614f425b88bf08ca20ba29ec51b096e3062279c5d90026103225bcc050819107623a8892881f10f421f8ac2881b01b428d817085af04dc16b43598646134219fc5c10b7e269218ac93108e224fa165cb0b05950c4e1918f6e86233dac1c742cb83be092c11542c7895e2cd20a6c5b70af21604602801107ae20f461b40119e9a00440a6406d80da141c2bc8bcd0abe10dc505429592da0aec4be4219853e048c149406d843209dc036429194fa10ec53842778a0e1af2131c6cf0af1086613b800d00da098c18b83270bb2074c22c82190026141c3ee883d02420a4409e807101b234f2148c5d9185e279c38f86cd1f3a0bfc22c850701f204cc2488795081a14445524277801a01b41318317064e1fcc0068507099a1f742cc8121052d098e036850709a1074e006850706320c8c0e98f6f09661c5a10ccc0500d908462bc8c57103906ee00685070af216042b680010e2101b6036814f0ace06ea0eccb0b045506ee03681818a2e06020dbc2b30b1106d632281b68303144457b414f8a2e146c4cf406f837614f2036c50700da285c410829f0b0207ec131814f05ae17fc2bc849b07ba01bc32d414f8baa01b414f8507029e1604131825d03f6176400681810f5202f409182d7138e0a5c14985f90bfa06d40ec87ad10920a420ecc1230bb220520c0c06d029e1ea414f800d0a0e16043e08f9702460a4c27c85d5052e09d413b82d70bfa17e44e381fb03021eb408f884907250606283806d0f520a7c00685810f82048c16b85ff104207ec42d8c8f0275053e283806d142e208414f8181016e0294091821105ae3e5c1498645138e17e42ff84f903b2043410c8071029d0866226821883b304ec09f841d089a05920c0c00d00da141c2bc85810ade1f020a7c5070af215bc2c08263029e0604410800d08fa07641dd83b3205a05b43bf8f6b07360b2c18882c709ce185c1b2805d0b39076623e85b90baa014c207831505121fcc39183590529053e00685070f8229e405e406f80ca2072036c4b700da113400685071f2e15bc037812303b22ffc1c78d8106260a240ed84f3029d01be25b806d1f2e15bc2b8844d001a141c05e806f06360e5a0ecc33f02ba33f42d481d90fe5140618d838e8683003428387cf0b0108662dc800d0a0e0e3c5ff83130431053e2dc87bb043101b603681db0a02120c25b8f970abe15bc2b4815d092a2a44283880508a6127c1c783b10b02162c5f7406d8a0e12dc1a08501090600342bc855f092a066c67e8277029e0cfc3f9806d14ba2a4639d80b094bb114c0a98d1b023e04f2500c2bb15191ea62b78f968a0312dc3d487351f2e157c2808a010161285e2b485789403121431f47a98e6a1cee61e85171785140628082bb0a2e28fa280c51714fd12de7cb855f1402140450b85a91f2e1ea425b873b14430bac65a4a179f2e15bc2af8a010f52175451084b70a0310dc50b80b0896f1ea40068507096e14040ed8a4588fa290420c8417062a1c5a520c47d07ee29043dd44b7801a11f425b4a418e2e0c9420f44b7897212da510c5b908be004417a44b78b4a12dc38b8418940336f43d4ca010f51285e28d89d294033e5c2af8a011417270c0584a018a36145c32947a98f520aec28b8a4e91e311c452244ff91e201a21a0c56f068213fa100c4730401279623a8a0093c311d423888ce93bb076c28049d988ea23424ebc98708e2262a205c47107e2102c81c49b58e3e145c16047958f2a2a8245dc2b1102d194e3298aa282e305c44da82c5145e2d8c45d49b5936a27c24e9cab1090a2aa24e2c1cd1319270e2418baa937f093c64049bb81fa307a4dac1cd12a906b624081ac82e305c44ec8171058a285a4d6c2630af9138625185bf0b5a13824cfc511157526760ff87d8932b07140e4898e92c72efc347427b85fe09ec4ea48bb920e20d60e7896686ef0ad41bb408188fe36d200ac01501011c5e00a87168d67005435944ed802a13b22b6c0150ad9086600a8218903700544e2480d802a267a3f9c0151aa5))) (q (q (ReplayFast.packedGroup 6 0xc86190888508e2220a190c47508e6265a168c6f30dfa1efc67a854484d7278456384731189074e68c8c548383234c2398ae8804b00940e081d304d622640348465105e36f44ff426b8bb2074c14881d3004a07040348583012a2eac7a486b71a91074e0128a0f038309ac0e081d3083a009416885f3002216f42ee871f0e3a3cac5d584830dee31942af83210c2d0b462de8011004a107413581910ab20b4443188f911c2279447d42d1804a107413580110bba1c7c3668f8d0382074c2ec82a7029a14b428f82d107fe25644478d7d13950ffe29684790b6e10ec5b582ff1e921d6417e8601045215f41298a1885a327d44fe89eb094e1584287426b83a61c440e0c1c1004a02b605689e2838300946e685bd0ade070401280110bd2085c23785dd15e21c7c38e82ff008e3e3437e880508ea100c18283ff10f61d4481c826b1a0e0b422f4c5bd0f2915be2de801103a6112457882ff10ba0fdc62a8f510e6507060088025083a15bc0c8855712be22544fd81c1182515be008802503a610742b7895f140a27ec0e08b850c7a03e4518859c8adf155c39581530b8216b46e186e113e910766de81d383a600942b78237083a25740e288fc883b10742ec876e8adf009450681cd12b9074e2b781d3004a17644fc895d1406279414388928adf074c11bc083064611f411b8105021a206c3d541d3804a0044506855719a21caa012c02503a601a42b781c51241074e2f480250b860044034826703a619743298c1f05721e12329c02500d217a40e9865d04ce170c00886531165197613385c300221acc60f41d3804a01a413385e90b86004432e8c1f03a61b6407e87828db3236c350c1cd00d1074e2e180110bba1c7c0348267183e03e42d686a10db211246bc8dd307da0bfc844871703a6130415c8a588e2f11cc15c8a4a8db30ae452946a1839a236a32ec069039a2a5a329c9bb14ed074e00881d28c171d6411945e9804a170c00885dd0e3e3e344b180688b9b054c271c0951e9228c45e68d4905da01ca0d6cb3b03a203e40d644a18eb235c2207c4a70ac217321facacb08e22b9a168c7e50a8a1f6412082d086832b9c23988d08523054c00942879c3a004a140c75909ea08ca087c5c3021e177213dcc0f133109b62078652804b0afc01240e1821628c2012c0e1004a182c00885c30bba1c7c7c685d9054e09b413d8281052225e2140c5c30bba09b413d871d0dae1c94325871f0b5a0fbc21d82870e2e11d443f82811136147c250428788a614b477f427b8e4a192c2e18a6d180a387413d426d8892200a108cd870721070e690821081c309b430580110b86177438f86f31f1a070c07081cd0f0e25da0e1c97f115e1e0453940e1869a170c2ee871f0aae2bc427180e112f225dc21d84030fbd03862e18af10bba1c7c02386fd0fca12942ab871d1f0616b413381c30e6e0a1c844834107fe03841fa86a089c71b345f2887f12f2203c4bb426d804a182c008826d0b86177438f904708ee112427180f90bd2107c1f682ff15e229fc4bf8a6b150a106421e8c0113aa14e440f8c5489c7170c2ee871f1f1a16b43d4868f0aae21fc30c847312f509b600887eb0b86177438f8f8d01f21ea4136875e84f7138c5314025804a182c0088f2304f61b6432e87178b86176c38e86d70e4a192c38f86cd0e4e25e44ba89770e2e3db2393c5c30bb61c7436b87250c961c7c7c68c0505021e045318a6d09c7138c53a4281914a22a4453828111611b6613d80110b863c8c2ed87250c961b644bc89750646321c27189808db300442e18f230bb6043e087871e84f700442e18f230bb61c7c36c897d00223c8c23e827b1519009670e802485231e0445440258c16170c00880250522176c38f86d98cba2a342d68bf2804b00442268f9506220fb4293826d004a2a3a305c60b0e221b6238bc2ff0502321c4c0471182a61c4236cc7270e2e03e436c47878eca25d236cc5c3002216b42ee871f1f1a1b6434787c712fe0fbc252826d21111b662e18f8d0dfa1a3c4bf897908761b62393c0110e4e1c5e51887168e4f170c07c810b161a25da305c60b0e4e1c462ec80128c171c9c00885c30e220a442ed871d14e229f41f78b87151e129c305897c8e4f1c4400885c30522176c38f85ad14e229f454683ef094a1c9c50f47118e2233dc79147118e7600442e185db0e3e1bf43798a8d0f0e12943df82ff0a921c42402c1cd12ad1f76463847315a91f1e4bc8919039e29fa3d4c68f12fd028629680a08f2b177438f86fd0d9f155c25286cf15e109b6133826c8ebf177438f85ad094a2bc484482ff0ebd15be0e2856e8f070734567476f9792004a3afc3ed0ebd138e25381d50666138a087cf8d0d661a3a083c10f020e206a39dce1b0f56043c083808310351c5e38b8729923e07144bf4717839a0724472426d84da2592388c97d039e247236cc5570db10a061f785c305011b662528c8b0d9f0bfc2a4443581a23332140c4a7004a0ccc271828108691af61f780248d6703e470d468786663bb22d9c5b30d0d053e0a789928863171c218461180521842001c0c900051a0623d87548cb70fdc36c400980b2002219ac24b0669184600d86b2847b033c11e44678312119a305c5b31899131e26389468b0728440e789028a930ddc2a48d108adf0ae4488427b8bc21c7c7c686f3094a) (ReplayFast.packedGroup 6 0x2b4c05084d70b4e1d640ad41699106237c4348a150eca1e0434486510d061b8c07e8879042e21640a4816907e2102c3e9846902d606241e482c30555221600981078a5a041a441cafd05221ac243dc2b107ed1d963b2894c90d321a44e0487988e62bca434c1c5172a25323b2c1c513811ac64e081cd15fd0aae02082aa8d171a843b28790888710841a8868b0d6218bc221486390c621a46b283571acd21a61ad835f1d19218e7448d6306e23a2a42fc85d1b9e073447a485d9b9e252a42dc75900e202a414448518ba2331225dc6cd1f1a374423a84ba8837262420d81c5124d106e514885b155e106c0e68aab10a22ab43e1871f1f1a144445c8ba71afa03e470d8a9e90b7216c53281cd155614ac410441b839a2aac42d8a650026106c4f682c51451216e15d8a2890a3262460281cd155502ae0558879038a222a424c4cf09ea15f2422c0d107d120c631d8426903f24cc0e2899a903b16f464648158302009217cc2f9160d1b962ea86e4901f36446cb84631aa11fce00881908fcf20c42bc47df85f6147c32e47db88be3e741d947d98aee0d4a2d7c4790b0215f428385ae8f8313a458146d9877e1a7a213c34f1c150e7e7ec86ab08560f341cf84268653115c66b431f9daa223472384211c89006600c86d884bb174c2444219868e3ba2083c31f020e3dba0d8c5a506521eea073c47501cd01be2bb806e802f361c7ce801680df09740d8806f04321f023e3c93d0ab22b822a7c4a70c2914fe25a854f0a7d05ee240817a8f8b0c5c19387f28f3320341db4795a05e08423c8c1cd0392239a1d4c48b07511b460e688f286f30ccc59f83790da119d60e68674836b174c2da81b505250426159810880df0e94037478599b229c2372c7851bb907de3ac81f700e119e605b80b90ae9145e0c0851701ca009430bc5f1168e000479e45178a2e060430b80e509da16f40408bcd086e176c0e687948c2f13b40a980e481230cac2b780908a2b185c00b42d198ba26620c0c2d10a2a12fc0c0856702e1060616880110a2a12fc0b882fb030101863dd8060832719e40c98e328cf3062c0c78e4c85a32d8c16845f7870e1ba2084c109012115b60e6827a85a30b44276c4bf12090b465b181cd01ca2f3421b85bd0bb61c7c3798bab0dca120415984ed00d2165416887bf113a157c17f81990afa1e4439944ed979a3ce45d5848104921b9415984ed0b2a22740cc8bd30ad908360e78908837711f42268a410375039628b80e5041a0082260c0fd120108362fb80af0cf203943cc80e5004a1ef42de85dd0e3a3cac2ec84bf0982010c2af8cbb04191386199843d086113062de85dd0e3a1c7c7c680e50f8a0afc5438a1d098213823e2d07713bd1e663cc89528bef16f42b385f68f7b17c42b48d5d0afa00041118f2e8bef03942ee87950e3e1b3425f81710f7a14342fb47bd8bba1c7c7c680e520e629bc4ef878111551e5638f86cd0f2a1ef42868955057e25d23dec977057e255a3cac95b057e25ea2d9c55f0b65039628b80e48b5f157c168454784be151a072cb6301ca1e54160871f0b5e12fc3de87c50c9e0b142ce47c5839a0b144ad47bd85821c7c3de847318ea06442ab89108f7b072448545b393861bda072c0e50ad220e42d940e58b661ef40e682c10e4a192c4ae80e5136516ce3de82c10e3e16bc2d98619039a32423dec6790f7a15a441c47bd8cf212fc23c85d904be1ea62c0849f08a614c233cc2c10e3e16bc2d98619097e1e5423986788f2b12fc0f645b38ab616cc25f82c51bc11e461ea87c08cf3073433c45b3839a2382286c3070e2d039641c855f01c9130681c80f9098216cc1f68d78897703f426287c881cb143407243f78b7212ea02ac3f700a905e623d8178844f12bc1134787887e16122a3c8390abe151a3c2c45f00c5179e21f85e68e8f2fa455b447f87de16ca083c5a5020e1d1a0dbc47f036d1e0e69c86468edf2114249475f89163bf47748ef71b2a0d6c4e94757870e127a2c2c0fd0b0a1f9c2ed475397da1e02046c0c701191d464d0843d13191cde43488f70f02239a393cb0b14311c5e21f81d080c317c4030457f8a4e15fa2e3c1e10b8e24e2177c2ef099d1c4600d809685df0bbc3ab456d8ada1542370c5c10b7e2b7a156c2ad08ea11cc497421184220eca156c86b08e221ba010c2ad004118f618d8c46897711f440b436f86de34321d3c7c50c1907be25d81ef074d083610682c51a86286a2fbc9db05760afc4e44345868a20c442980bb00dd14fe27585508327064c73a43a7874e14fa144c5f705120eea1bace4905063aaa1b7c63d1be902ae0558b6e86db1b841b6837506d20dbc6d046e186da1b841b583631b751b866d383711e111b66017832a8aab3624769835b1d9d0db62aa836d06ca0d9c6e0436d9b720db478e45198a32252a32ec5691bba26fc6ae40638ad2018a329c4b3099d02ae0f480aa8c7b0dc41ad8df28b8f093c12987da89b3171c6b844d788ee3d8a26ac4d509ae136477744d59d4e1354759461788be136a2f4cd5d0fb614c22e3cea706b63aaa2aacf0b1e0e0dcc6d142d98aaa0b622c1c7bd0f223a822b7c053065513e627c8b028a1f2b8c2428aee89b7136c2878bc71b2515162e38b568a4314843a9450f97020d3c6c6441d9ad62d9c6b34403894e1584632842109bd0ffe48584711211)) (q (ReplayFast.packedGroup 6 0x62c01a8de702c6102c08b86550c76064c0b28d7083273aac0278ead019a0dc402f416386fe0df41a9403581da3984175819306fe0df46b88eb11d5600d40b18e7c832703ac71e80ed1cc2062c06d804f1d5a102c08b8fe30cce021a027c003038e013c0c984790a15013e0018479038e013c22284130355013e0018479038e013c1d9807f88a6117a027c041009e071c175837b023e3e7403f88ac838f04d46b88ea71d5613641e080cd0531064e2298002808301046f3800302e631046218f2e81ab06cc6b8405f875a0352020c00302be010475281931ae239f4755805f08f6127c3c786e709b100d601a83730065064e73e8eab000601047528193026a3ab40af849d03523a9c1ab83c105520614377842502de198a0d4c37f0de901060208193818639f2043c0871cf9010673e804102be022c3198627030e06820a8c27b136d00ce34c80c10535002607583ea8007002475280031d5a3aac019834d1cfa05441bf81271d4e38f421283c1030a05bc360822e82df1aac7ec8337001e045a0a8ceab1cfa054475780091d4a000c019834d1ae205b46f3805f0282066c161416d81a20eb475483bf0531017e068805e82a339f4755800300123a9401981511c7a0d340a0837f1d4e0e7c0ee41519d5600cc1a681271ae21a6c08dc0d102071b1480d90288013000c7568eab00660d342458eaf078639f40048e3d024e35c404ecc6f0c5618ec34f4009831203441e1842307c61b140048fe30592046a001ceab00660d3421b8135025639f46b88e3d00063a9c1bd83811d4a3ac40a88eaf02060274730415198de18ac31d83c30d3d040e1ec81990919027663786250c3e188c7ec8057187e01dc26e85630b9e0274233827f04b20b9417386ae813b31bc315863b013a2112001c1350066000c07bc38706a5038e8298eb2800704ac71e8e7d1d5604d46b8800308563abc1e0832d01a200cc61f8ea5072600ec63782e10e72141c311862520363f640718e6102de087c1d940e3800610a4217818500ae034403b80e30ac6177c13784ab0686183a05dc82d05a5017e01a8206806739f402f81351ae200cc7528eab07ea3a947558c6f0c5618ec0648e0b1d4e117c06a405f9d5a017c617848b1d5e176475680331d4a02fc22184611d4e0d1c1a48489003a02e42e980710c1900ce05f805300663a9c07b8ead02063abc21080ba820703dc02f8ead185e00cc7538eab06ae106c168825d074d03de02f8e7d025638f409a8d7108b200cc7538eab000610ac0a88eae81df14ac61181c707ba148461b40bb88360d7c1f0403380a6017c6208c430d5200cc08f8f9d095a34e42e88c2f181901fe07880ef05d6310462183a28067017c02982eb0d5200cc0148027001a20fc28f8eb08067040c02f80530d520bac05f803300fe01c4240817b01ee184475680bf1882310c27b80bb0e5a214426381c519b903de6b881f31d3501fe02f80530d5205ec0af807f1cc21b9c09a812b032635c471e8e7d019203dc31980c900ae120403b80bf1882310c308870903e606a46f38e9b1d660eb427b83d1046a116a03fc05f00a61aa403f80ed1036191c240816d0a15017e02f8391053a0502205c4230de23aba1fdcc6f0c5618ec36c83fa853b0a7405f8950881302fc1b183711d4a35c402980708723017c7568eab07220dc40938d7087230a741c88ea71eca042c22f8ea91d5e2ac40cb88468723017c7568eab06ae0a7420d842109163aba14ec05f1d5a3aac14e831b1d4a102c753839105a21022205c3851ae231bc315863b0db23aa46c384e91d660f1434f440980be0c6c752829d069a3ab475583fd08163a9c1c28d7118de1024314440b86363a941a6805f1d5a3aac1fe8a3a881318bc220429d80be140402f831b081211f47ca859b053a0eca204cd8718cd017e2268eab08263a941fa83fd026a35c401d8c6f0c4a187c02f830b1d4e0b8c1fdc45f1d510fd61b381351ae10f860388d7087370e6c31243a587820c560638314874713941a3439b8c3e017a18acd03011502fe0a380be85a31094154c1271c7903a6418862a81ab03a475440bf817e379c06a80d7143102fe7578eab07860b4405f86310c6a406c31d83151d36036415440bf9d5e02fc6b880d90ece3a6a05fceab07860b4405f871905a21a6218ac2d11a023aaa168ceab01520d341688ead06c60d5c75286ed1d4d0b4675580a9062a0b44758836507350b4618a834d0f820c540548eb305a20e6e3b98ea485a33aac1e280bf06ce35c406a8de71cfa3474168431589b20c54753434b825e38f218ac0d51bce3aac73e82d10c6a18ec1e080bf07cd0b460d781351c190b0e0af81630d1a3982155c75b1cc10aa634c8d7085032ecc5d88600831f14b4009416985a207140c788c3062a05a414083f48513025412f8fca82fb05f40fe8bd4850307341684203839a25b20fcc0f90811063e0c788f11469063e15d878482b70e941db40058b3e13342f882890fea05ec2fc859f042e133c18e83170502056c154805b074607e41a5803f174600141cd83e1031e080a144c59f0bf20fec118417b8b6e0ad404a8f3d02f602e4144416982d214ac14342518e863e6a0b5c0950b4d05a60b4825f0eed05a6695891304a215ea050c0a113d1008e23d80230b99028652f89c115e6220c3b286b111be16dc0a4816915fa) (q (ReplayFast.packedGroup 6 0x1ec0018e0d080200ec6b8806700b2001c71e81f11bce01fc043c0091d520b8c0018e0d008a0c2c353820501fe057c0b081971cc1019e0048ea900f600347568187048e00ec6b880031c1a019c03f8de7018637ec825407f869a1d62033c00d1d5a019c035c0d11d55019e0048ea900f6061c12382e30006383420080451fee1a94185403b80ae0dac0648fd70075003e756834d06c60d5c75286f51d4d0036757800d001e019c02984d90eb2379a033ceaf1d56003475380031c1a019c6b88037019201ac315863b00123aa41e383e480cf019c00780bf02c9019e033848a801f00f4007803d00cf0024399403d871203da007cea5001a3a9c75580d1001e0e346b8803381d231ba007cea51d5603447538eb1001e39840cc84270d8a3fcc208903109a9003e75580d10006383421381610306034460486c6801b002475486e71d4a3aac068800d069a0e0c6b8811918dd00361ec8f5f00061b9c00483b50cb6003422c8f65065100260018e0d1cfa00240078de680133aac73e803d1d5e0f0c0198ea701a20024033845f07c60e0c08d8d70807b00cc7538e7d1d56034401e40339cfa3aac0198ea500fe398403b8183010e022c05f8235048e08fc11c8eb31d3615341128711041d022e73e807f1cc2060c03b8eab00663a943748087048e08fc759854d0435021e1a783c100ba026203fc08700fe066424a407f9d5600cc752834f078239f40688eaf07c61b1408d8ff300fe35c2043ceab00663a941a783c11cfa03440018e0d07aa3abc043818903420f8c0af81610d8239841cf808a810f00cc75280090cce406c6378d71010e0c0c753408780663a94333901b18de35c47f98eaf00ff0104169406780663a941a6834f08be3a9a019c0031c1a0eb40338de68013000c706807f1bce3ab41d68eab1d4a00cc6b88c6f0c4a187c40880091d4d00ce03f8de7075a3a947558ead000638340198ea710221a9436280c0806701fc6f38087012a000c7068ead075a3a9420080451d560d8c6e980331cc2037c04e86d3116e19241c286391d62130c187409d800638340b08e7c810f000c03f8de7075a3a9405f8e0d0066398406f8eab013a025c0af80871cf902760018e0d1d5a10040228363009235c463786250c3e190c18781cd0201021e0018e0d1d5a00cc73080df03061a5c755403380663abc0cc808702be3ef2043ceab1d5a01fc6f383ad1d4a000c7068401008a3ebc71e84351cf900ce7558ead010e39f40c480d1034219ac31d80330d35021e03f8de71d563ab41e180031c1a057c1d68ea506c6021c1f186c51fc61d04045c1971c79021e75580d11cf901fe0018e0d00cf003c73e405380063834007c167001d00f61ec82f3220214cc0018e0d08be0d3424a804b0332198c3358e611cfa18ec0b0809f1d563a445d180e280670d5c19c8ea6801f3aac06380031c1a00f40298ead00663a941b184010ec61c54318800f0a8100ce75580c70006383401e807f00ce0ce405f80d50006383401e803280cf014c7568eab0006383401e8ea706ae0e92029c0531d56031c0018e0d007a019c753838308be01fe75483bf1a3a022a033ceab0006383401e83c100ce3a941a7831480cf014c05f838902c9014e0018e0d007a35c40198eab1ae21c8475280c709b20dcc19c82eb1d6216ec68e8a66809f033c3094041884210ac1a58eac801b02fc02081b300820bac75580031c1a35c401b80cd001a3d7c1de804f1d620dcc38d404f9d560104175800d08be3aa47ce8d71019a3d2c3619007009e379c0288c0a809f000c70681af1cf900367558d71019a000c7068037017e0d341be837b00d63ac4314862b001a189c31d804f07d20ef41e286c9017a15c4759404f893a012e0018e0d0336066471e8e7d1cc205843774041979a3a9475580411ae200d403f8ea880830e0c22f8732806b31bc85c86d880133a947558d7118de0fec31583970c761b6475485271b0d000e0018041009e002471e80eb1d5628940938d71010e014a004ceab00ce35c402580091d4e00d47528c41188602741e282f71d65019e025806701da3984001804f006a00bc0048ea71d4a3ab46208c431cfa3aac24e80d101760e1475882f70e023acc26990530d8a011c2618fe30d4a19ec18784dd0876147205dc0091d4e000c027849d07b21c0a033c0351d4a013c75683631d55012e08980410006019c6b8804b1b7a0442033c04f00ce0502029c3eb1bcd00ee01d833a801300d4752804f1d5a0104001835100120ff423b841701e2014c71e84251b921b7c7ec839f09ba0aac7574053801200d402783fd1d4a3ab41a88e7d024e35c401d80c9073601aa004c04100a6379c05d80091c7902ee0208003009e3ab401a8ea506a2109420d8eab01763984076875b0e69014e0018c83006b3aac01a8ea7009e3ab41e0835701b61b14360901b00a63aa41d68de70d3235c40938e3d1cfa10940c2816e81b700d4753804f1d5a03061178e7c80a7013c75683571fe6406c41482d11ae21a6473e816d1bcd00d60278ead05d600d46b8837f024e38f42058eab0812106a01aceab00a6379c01a8087809e3ab41b886990c5618ec3148627018201041f183c31d5e1d6c0438e6080a7013c7568eab00a635c406683710206064a029c053017e0dfc038403585d6013c75680bf01b603ac0768e3d1cc2) (ReplayFast.packedGroup 6 0x1644db8057052a012c04b8181001e26c204bc057172a0a52025c059136e015c14a825f012e1604296804a812f01644db829500ae025c002804b809626c204bc98d136601644db8057052a0ac435f801519ba26a41f889a10666215c32f4059852a015c1588097131a026c4d985c5104214ac4d880591f26165c33f409b84aa0a5204bc057052a097c59b408b8292011201ec6cd208e00f2043c2bb0089016600a830702d226842f1837880af015c4db80590a56382202cc059107a241202cc0591366381c60289b080b3134c02b89b700d223bc02c898d0a263824295804503fe021c18c87e713420ccc76386a30425021e03484a711de15640b480150b62158430a40599c3a241202bc087136616fc477808b00ae26c4284855b19221caa02bc08b00ae0a1402c408b8bb2022c04b89b10133063c35a8012812f021c025c04b0301022e47785d9012e1e8c045806d032205a44428904812f156c2ac89b10e7a01a2045c97d057e2572043c90500ae321a02cc8ef1922019c034405785fe0c74191898d02d2005402c89a0809717644d98057094601142df806d0b5a1e7c3d082c10e3e1c9438e86cd0c963cac043855b0aae23bc03482b107ee26a400a83f10a1a0c14184908904e209cc2ef88390d5a157c37b8cbb0096137a043c5ad010e221c32789a8810f05ac2764057936e01b42df80870ab6177402b88ef0e3e0ac436683f702a21872043c09b136d011603780450406293c04385230029021e022808714aa080c5278c8705fe0ff40b480aa810f01146c58086808b022c528804512da025c03781cd0866293a045c04512da01bc2978527012e2942022c06f0116011452a408b92da022c52781cf013a027c486408b811602640b48015190e0bfc055c84d1479022e036809902d225b4055890d039e293c0458190815701b452885bf0bba027e38f896d013205a400a806f1c3a293c04f84bb113d027e3668f8d14621ba407c82ff0f91027603682c0811701bc2ac82c714a501be4b6806f011605ec043406f92da026400a8a2d00de10e451e406f913e027452a806f010e28b46c5851314a101be44f809d14aa021c6c58099002a227c07e809d14aa021c295808719e202640b4801500de2cc41518d2e813b02640b48015010e1dec13b858512d9026611b8086812f025c52a89cf03aa134c1538025000607342e38a4e812f2d8c045c1c51219021e1018a4e80df29445168ee1147a3e7434340678ab21fca032cbab00de01942958c2318720f746c5857480cb0a445d5847900de16dc60280650c02167c00284cf0d6e019a032c06f1756301423c808b00ce021c1468064811701bc6028087175608a4540857c810f2eac0378d1880ff00143ce406f810e12bc12485b708f2205c2f8806f0452035c27b84cf064e025a037c087095e09242db84790df217c403f809904ca1c8c602808b03c601bc19a40998b6e11e440b84af029a088c2bb855081172eac23c815b0df212bc124807f017a066c7a48323010e2cd40ba85f10b6e03bc149873d0fbe175c3c1813a810f15f404384790ce212bc26785810a56063c2af8bab179a1d3c283856b090616dc40b8147092a13c40cc8437056e0b6c33981370b8e0c3405540878b6e11e440b84af044e1604295818f099e0eb4405807f828e2eaa035c4551799019e1db828d1015017e23a858480b309dc2f3405780d2014e0088af08097121c385404985f61972022c5d31f0101062428a84807b0fc40d6403b971200de24082b5012a05f41bb403585aa366a00ac00d13f20b1451a400d801a29c415d8a34801f147c410400d8a522e54498400986fa3e72003c1c911d5000e73e80531bce005400180570941000e0038eab01a2002475483c9031201ec0ce80531bce00d47528015000e3aac06880091d520f240c480371c7a00ec0018a211d6608ec1208e9b1d2202d40af833080073aac753800309b20d5c006400380123aa4174901b1fe63aac06880031c1a204c00780b31ae100ee75580d100123aa43628f4a806f000c70680dd000e3aac06880091d520f240c483e70d8a1b1c7f18627022a0af40d14035802a014c6f38eab00123aa401a84a0802b001c75580d100123aa41e480031c1a0d3400a8ea7006e3a9402282e3006a0f8c6b886c507061a943fd8eac806f00540b18ea6802b0d340298de7000e3aac06880091d520ba401b8ea5007a3ab421088131fe6005201bc0091d520ba40038eab01a20f2401a83e31ae21b140078ff310250056362805e801f0104003400d825e3ab2003c0091d52001c1df8eaa800f0034757800f00763acc0c38eaf00123aa403d80031c1a02fc0038d71006e032419d80670c5208fc313804b0029001e01d8eb3001a3abc00180bf00d6001c024823f002a066c09f4007801a3ab475780031c1a0164003805d1c7a3a9c0d48ea50802021a024ceaf00763acc1ee818700123aa403d80031c1a02fc820861b00a6379c03e804900fe057c0b080971cc2085c0cc80bd049a067c74d407f830e0024754807b0cee198c6d58eaa807700ec0298de680cf015c033403b801a3abc01d800f801e3aaa01dc247030e0024754807b0006383401d8d7100ae00dc06480679fae0cea01dc03b1d4a091c75781a91d4e017475580091d5201ec0688ddb0c76017a01dc247030e003475680091d52))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc018851f068e14ac03e823700ca067c329807f01ea2d8c2bb84b3005a00a40bd8217000a08c42ff83b70c8e042c05c813d0286030c14581248217357c3e740058a5a03bc018851f068e14ac03e823700ca067c329807f01ea15dc12d84b3005a00a40bd80050b6e088c3ce83ab022e122c2eb83df0f9e191c6a540f5846608b42ff82090afa2fe41db40ef80fa03bc638874481df14ac03e82370a5a01940cf851f0f5e085c26483171f3a01fc2c5819d0bfe21241db80c3985e44047a883bd16be274c206885706de042c0e5808c80ff14b4295807f1a7e1f342bb82230bd101fe2ff83ab142608ca03ec52d0a3e01f4267844b046e01f4329852d0eb214ac28f806500fe17fc1658459034a274c617848b16bd01fe329852d0eb20014295851f00ca030c0cf8c2f00fd030e2db870e80ff160c6b0857c80fb14b40d581a90eb201f4002852b0a3e141c5b1806505fe1f14264832300fe08a42be819f1f3a30bc33c876f01de1d7c2db828f01ea030a077cc2f01de155443182cf027a056c0e181f9152503be20d89d3063e07cc077407f876201fa0d5c0050b6e0a141d882270c0106a629581a396c600940c6419f846e11620cec5770ed5066e0328056833329cc0e4891682b725dc00a8065039a29ca027c1870472013c313815a832721dc02f8936831f0274403871e8317241c21f830707fa17042ed871f0d9a0ffc5b5417d82fa241a0c1c20d12d105f641a809e82e316dc3c1404980920b7a0b7c049047905b60248fc282cf01240ce41638092163a0b0c04910c1056e024845a82a301242f5414d9aba20f40a7414180ca14c209fc3250f75046622780f6822f06e45f0821480f31e0407e8b7880ef24bc43780fd072901d63748d490cb215e201bc0f9006d012603a80490e3e1f0c348807905f604fa024c04900ee2e2403c81cd02a201ee19182848093012415d878c80f301e403a8011028201ec3f2407980f22154032884a80f301d4008807900f71bfc821814c80f301e43488c0500920aec3f0407980f601e42a54049823201d408b82c10a0e004402485110d2104fe03a85bd013a01d42ee87c30a0e004432e86908233045c04e8074822f046409f871f0dfa2e2403a807702a21f940ad8117030105463d287490fc101de8238b8900ee01ec0b081670e92058a08bc5f10efe0fdc03a806d17120ac40a881cf0ab6045c0c84167a08e2e243e8874902c104fe09f80650e3e2e243a4800e82c71f4c3ea416180ee01ec3cb87d30f35056e03487490fd905463ba87490ed9053602985e082331e4c3fe8065039a200208bc79b08e61d3203ac075022e053203ac06500ea20ec0e6879a80eb045c03b807b00ea04643fb86930cd211b203ac075022e1e2c15f81508283212c03286a110a904fe0328044823701940074119822e050203ac84f108204643b4807700ea056c37586611b7a04fc413411982361fc408c86930cd2210408d815b80ee01ec23688328237045c08d814c82a31ee415d87b4829b021c3fe41418f961d243c9411b88f6046c365882500f601d403c84e7012a2da40a08b748237045c08d876d00ca07243d2411b838a1de415d8774822f045c035811a82832f64128413f8db61ec208dc7b116c607143c441198e921ec208bc07700f6213c41b80f710560fcc02c844f02d211ac375866f0e92011208ac88502d1044e19783a08223073c00740e381c6003a081cec9059e3a0a01ac1e9006904065cc8b9b0c0103de15280f68183030400389a28183073406040ff89223e741b640f7820217bc29581cd01fe040c7c280f71419042e78685031e3d040e2f7852b0202073407f87ff15ed040602c80ff8cae1d5207bc7ff1f0a0754001868505b503c64af80fd112903be6a28dbf085636ba076c5310ad217a2029c46500a603b468985d9185e10dc18e8b87166a14b41c784b104c503b62b6805380a603bc21b80f080a703bc07c8053086e00443a387510b0e155c07640f19f2a168418d805508fa319c35f83110c7a440429382110e622d6a077c053086e00442ae8dd31c361d1c17f87e901d503060e2893c80a7119402980c081db200c075cc79013d014e0298cf702d1038e81c804480a703040b4846f086e1d1c085841f0b7a0bfc02981690646345a060c0c1086e1f7421e87e300221bdc46a81690ac203aa060c169086e004407188d50fba16f421e85dd13a61c9438e864b1e560304075c3110a4e0702071c0e302d211bc008817b012a03b468b83bb103a2b6a071c011117a038c075804502d22e240768ad515b61174157800e81db10f467b89d281d705a423784370fba10f44e9831b01d30c4431e85270f29038e49d893e81bf07a46c940db943217940f24027805a009c522801881ab14ac41e40cf8aae1fca01dc2c1174e1c7c07c803a819b12bc189404f830e013a064c4b913b9031e2b9842c818716dc17740c18b8a100a05fc065013d02f615d8a628177027c03289ee813f28bc04f898e81570a942ca409f815602ec04f89f081771e2c559409f813e0ae4535409f8156027c05d825f0b4e05dc3ac824f054a286205dcb7d054214940e2892b016b097c2d381770eb21c9a055cabd02e201b45d380ab0aa636f455940ab857629ac0b5809f932a24aa010cb630041026e265859916a5025e21f8014809705a43c38014801f) (ReplayFast.packedGroup 6 0x29f2042c085194e02343e08c94811b3274037808d069e324a046c0330bf616dc2dc804d06560bb43ac83b6810b01742da806f0b72021464a835d0119021602e85b500de16e40428c9306d2023622c8ca0810b00cc2db85b91bf1017601980010bf616046f4838d00ba325427486fb093501760008c7b193a034c02e83c118360f9c0b786c080730d8c03740338066122c34a8038810700042be40518002160201cc051007216dc2da814f0a622d3201cc05100022cac01c81f5169a13ac2be405180a2020c00081f318fd020e037835b000207cc6424033810a020c0008581011a024406580a317ae2f6c1c0838717a200cc5e740a3812200042c0808d069a028c1c381311926328c64e8c1b05e231ba051c0010122032c046834d0106336c6508ceb078604a45d683e9217202ca048c08501062c5c0f58b44811b020c000857d0b0217ec2da85b90f8202340de8b44811b01bc2fd85b50b7206f42c94085810600042be855f0b0216dc2fe85b5010a00e42758b0b02ba08ac42f80b1085631fc0f98b38810b00042be8581010a13ac01c4085800217f401c8b0b045616dc06040838bf610dc24b86ba80b703c44fd40478876380a01cc03903e6269a01cc001165607a461d40018072011c04180bf00de16dc2da814f000215a400885188073011c2bb80bf008e021427c803900b5021601c80bf0b221634042808d19722d3400e8f46811b15dc0234085808e00e405f85b70b6a2c0c298805b998e2d343ac8142808f00e405f806f0b6e16d40238531029e2d3406c817500e232dc00e8347198e0d442478cec808f02342838039010602fc03785b70b2216342da85b900020244282832d08be02145a88b4116462cf41e5885f00b609140d38d25168a2cbc2de8131026e105458b8b1f16260b8c02380dd01a206140b64085817e0212048c0bf011a13bc0428039017e01bc5a88b4116720f3c02e8357168a2cbc0988b17163e03440c280a2811b00e405f85b70b2216d427d845f0a6e0f4c5a6801101b500e605f803900a3117c2fd81410a1500e604180bf00de014465e8373198e00042bb8ccb01220f1401c808c80a302fc03785fb0b6e16e41ad836106aa338c657800100a202441db82ed0ade2ea461381870979020e05f8083010b03640674083842e021404880830aee2c3c5a08b51078a05dc59c805d163e03440c380a3848e059a048c083017e01bc2fd805116ee0d6c2858b7080a302fc2db85b50aee14c42fd8051029a035c05f806f0b6e16442c685fd0b7232f42828355049632bc4b880a303f6024401882d880a3035c05f806f0b6e16442c685fd0b720d6c0bb8c170a0a028c028824b065625c401881fb05b105de05f85fb029b117c0a0c5430765020e05f806f0282338c5bf87591c2a2d342a18082828302fc2db85b502ee0534008885e810b05f410b8141010a02fc2db85b50aee14c42fd85910b1a142c282853f060105f610b814102ee02fc03785fb0bfa16e404f8ce30442329c3828169093e30c409b8187097a0a020bbc0bf0b6e16442c685b50a0e053c50b8cd306021c1a0a1c06f0bf616dc2dc8ce3169a0d3c65b80190c2201343cc41418bf602fc04281430a160504037817502ee0d6c10e8c6882ef08745934143810a383a0a0c21d18c504f67c680e2817f17ec3018001017d01265ed8c2b19b6314c6608bad0506034412183c10091036e000885e819f17ec0fb40bf8b6e241205ec90f038a25ba04fc5b70b6a217a041c367196d01d604a85f100ea17dc0e9406f80de01ac037809f0546020c55a8cf300dd027e037809f04aa29a415f89ee813f2ad4041c06f0042027c2698083017a07344ba806f01ee0ac412f81770c162c2c06d40bd80de008404f81cd00de0b3405e89550f160a5205ec2c512cd020e0418791013d020e010806f827a05040378083017e02f42d684bf102a027438f81cf0c32155c0c588c1097636f455340bd80d2033c05f4083827a050403780110be6020c04f8815013a1c7c37986fd017a01a42de8dbd130e374444086cf0d1502f60a1808380ca01be4e2809f00de05a40418aeb0362067c6f140bb8e7605a2037c13d028201bc4e285ad0176027438f8619156e156449440bb827a050404f8011002602ec2e1872b0bba1c7c7c680bd0ab2071403440bd91ce1cdc34786b3124901be4e2809f0282068c0028b6302f60d64007813d013a1c7c7c6806f02fa35f405e417d857622920a0c19d013e04f428b819d027a06940d481ab028205f448a41418f7a06bc0a08578835f04f404e871d1e56157c4e18640835b36f40ad41ab810e29a20bec2bb02f906a60ce809f053e2e343c8418b813e020403684e3083624940c582bb03f624520d2c09d0e3e01b404f85ad0222156c0e78191034a02044eb41a59102193c4c5419d833a019449480051079067603281c5001d04f609e87708287073404f413d80ca2ae208bc00f00962342085c72f0f4d03d61568321039e09aa077c5c30b7e3384279889713e6035621f805e807b05a4573803d0029030e43981c51111026e00884ff0b3a14f43a984b680ff228c2ac886480fb09a40e28053032621b443586bd10e90086010852b054a026a010c07d004227342958d8b01aa30da03ec52b0b0100a62e5847e804301944048020800b147c03e80ef0ca601fc07a84f50a5a)) (q (ReplayFast.packedGroup 6 0x12c0374061839a29fa000c00100c102360008bb68117000417a408580023d8a03bc0011e5d015e000860080ab00042d5404b888e33dc02a844d0c7a01dc81782fb0095015602b80af08fa0c6c6b981bb0ca633dc02a808b031a145c042408b800222ea02ac31b08fa0ecc31e844d082e015488085a10d7e08a45ad408580162832041c09d027a1c7a03cc001102d015e000831b08fa113465f87eb020a105c086859b0b4a16a402b811d00c218f41d980790a9a082c8178c970afe084203cc0570fd60c6c23e844d082e166c2d48d5d042204cc093829680ef0c6c65f844d08fa03a202bc44d063611f420b87eb00ae084409981270c89015e000831b089a11f46b98a45082e16a42d285a10b36076c17c8c6680970c6c23e8210802701bc02e806500ee01e400885d90346004c02b804b038a21c203cc05d050a017403b806f00ca025c2ec80130106141c28f80ef0bb60bfc03c4083907a017203cc0330e3e1b340e8801480ef017403d805d00ee1764009807908fa386c6568d5a80f3009402e80790a3e18dc4d6407986b2017203bc05d0bb2068c00280cc80bb145c024c04902b1016e15d8a3680930174024806f00ee016c04b804e80b701740c0807716c601242de826d00f2016c7bf871f1f1a0b14085407988f200cc0c08bab0906051c4058399067a2ca44fd40779b7a060402e8b630b7a283463080eb068200cc7bf871f208e01dc00f808b018501de1628a3e80bb017404081b703021d6415986bf18c20ea202ec001090204241598b630092060403788170c02004442d803305fa207c6e683f108e210fc16089d50e960e7438f889d208e051423585390b91013e0c08a0d11a22c4400a40498302011e4af82c512dd00ee000804e806700cc024803b008e1a04541405989b601ba024c0330156011a01dc2bf006600ec4ad878b0c0900ee0e6803300420aec52340338092016401d8033004a011c39e8a09057e2a1202cc0490a2e00ce03b8033039e25ac02480770066044402e809d0e3e1bcc03687bf05fe1bf4228899c8067017403b8049008e00cc02c80650175016602c803b05762a1202cc05d00ee15640248047031e01643eb8115148d01de0238079010601dc0bd8a4680ef011c03c8049013a1c7c7c68077010601e4023817b1355020e023807900ba012404e871f0dfa01b42de86ce80f324fc03286751281017601d805d00f2246c15d890a80f3017402380850e7a020c01d81cf00f1021601d8a890576292a041c941038a26aa02ec001008e017432681d70089017602e80470092027438f8f8d00ef2efc81c405d80760aec4bd403b8002011c1598d2900ba012401d8181013a1c7c37e806d0b7a011c36786a080bb19d401dc03b0132011a01dca47135600ec0e28940807700ec0008047009f0acc694403b8092011c008803a8093210c0238a4d00922bbc39e8065002605ec08384fd15ea250c5648169014215640ff85610b62153a024c001008e120402782b30c0201241448942809f293415d8a8a808f0174032804f01062bbc3c58077008d020e02e8047009e07344d7878b057e256a033c00100cd011e02e804712f601940e68a8480ef0afc50440678f663cba027c077009e020c042808d0576019c523809d0e3e12ec519408d80ce020c0e688ce810b027438f86cd010601dc02388ab02b6039c53d404f80ba01940274083808e01e64bd82bb12d501de6de805c80cf019402ec0470c7d01460028358809f011c00580e51411011e0278047127e0714028405980ca291a027c051008e01940e2804e80a3011c476800f00ca07244d5404f839a2502023cb95008d01260e789ae808f013c024804700b22bbc0238b6300a1016602c804f009203944678ac713c203f45c28437179a2b9a02cc04f00b203946de8ae680b3013c0248047039a2bba028c1cf1285013e027804700ca2bb2027c04916c601940278011140e099c0878050809f2d8c70e84af0f5601bc0328097107a141c027826700a3071403b404f912220bc4fb4049808e26bc072811b1355011e07b8455023205a4664806f00b22334503801500f22b52019c53300cd002e13e80e5057e2a3413e82bf01ca22bc53f897f165a06b2000c08300ba00cc000800b071a1602005c00b010a380a005c051008e013c07c805d001600cc00085b70bfa16d4676838510be04b46158bdb030a012427581d8810b01742fd86030cf901462838050809f002c29d80330272013a02ec033000217f4305809f008f011c2af84830dee002c00085fd0b6a01b47004047801600cc02e804702720232027c1331759011e02780330bf617f407c817f0eb2002c0198139069a013c0af805d0002011c0488c89185633ac66d80d303120f0c0df81a0809f002c01981390016021402e85b90002011c0468091191230ac6758cdb01a60f0c00a800f01fa1d7402740918b72100400a408d812216e42db85b5175a003c0e68d14808f16e40468047002902460998032811b00cc0008cb307161602042c05d0b72002c2db806f012e02346758085196600540078019023e13045d6408d827200ca042c5b9012e16dc66d8365002a0c1c08b405d801600cc2fd81390931002e000805d010a1604019838b19260e346508385192a32740008c7b0bf617f42dc8c1b05ba00542008101024e2f2c005842504ae) (ReplayFast.packedGroup 6 0x442ec873d0022000424080a1018100060088001095e2cd40008023000a0004032806f0a36004400080cd05821c7c366871305fe009400a40018046002c00885f1013e002c0068001000e007c2ec8d15009d0036009800180160004008887b0045000604e80070016004438e806d00021b8400f8023042e17c429980430e5600343b088d9118a23244508029162a072c25484ab01f617b40a8400d813a1c7c3668f8d0be200dc04f800c806f001c0738d7d147d002e0058041013a1c7c366801f000e00dc01e88a101ce28fa01ec09d006e1c7c7c6801f000e35f401e88ae8083002c03680070002011c54a8a7f00822a32023c06d000e000415d8a57147e0114020c47700021764025806f0a621f6c21e8333029500f6003869c8017001c00580ac803f001c08d803d1112001c4d18033013a1c7c823800708e6121400f814912dd00f601180110be2046c003895f00f2002a011c007004600f4023803d0082159c4824041800e00f401189a3013a1c7436b8001137201bc21e8d59006500f6011819a804b1c5c0194023838a00940118001000e252443989330a22017c21d893c804b00440118001000e1764025806f029e14c40e2894903de0d1449e843d06663c542248944804707140328011095e2cd403d85d9098e0054417887080030004602800700220bec02440018046000413a8025002100de003805b02b500963de8d5d0ad233542be4023980a027438f8f8d171200446ae81fd0066008c003800f008a1fbc01b814911a1008e60289048003004417d8011018e17c42ea808b00c600443de80110e1a12d42ea85f100aa0fb404e871f208e301400385d9018e008c1fc804b08fa022c01980e106820094000813f007a024c68483b8807b30140038c60804b082c07680c88047027438f80071a2600f404e871f1f1a001c00a800f11a203f40714011804a004402080231c3603e404140118022009604080228023014c0e28053004600945b1809d0e3e3e3402081690022176402e8e1d00de131c0c98061180a01a46be807c80d301bc04e87250c9624d42a2892c80c316b4034861880bb176404c40538082003a012c041052a008c029805d004a00141ac8041008a008c029805d004a001426882ff0be60aec0ad884d00c10096012809d1c3a01bc11b8069038a02ec38f8f8d1afa0aec0ad4069802201fc06a89090ab228e202ec0230bb20a1a029c025031e008c0208025013a1c7c7c681691c3603e4071404180ca008a009c04b0025008e011804103da0104034806f00ba00cc04e847300a6004400381910f8e1c74795871f208e0214055406980960104011801100a601d4034853d096e017c27f4069813a1c7c0298007002201a403b805f038a21ca03bc007038a24ca03ac0530082008c03a81690022026c0c84075800e01da034c8891ba2266a020c00700822be4003804100ea2b3c01188db00220b0438f8f8d14b235f4034407580460104048800711b6004403480d51b7a2b3a020c01105821c7479587250c96001c0208049004a208441c85270066157c05782c519762812020c0750082004405885b30af902c61148d19175501065c8803300220b0438e8f2b0e3e411c011800701620aec457841902920184020801e8163001c82385ad114211cc3278a3f010b12147928535197501d6003802300220b0438f804500ea0214037811708fa0aec54685a70562097c02b8759053e31f2042c00711a23e3402580151afa003a03ac0071a59008e01180b10b9a0212011c02303f602f2011c0b1017e008c03a80b28183021405fc2bb000e1ca205ec0b1000e054c02440b380ba027438f8b891f1a001c01b82bb12fd02c64828045000e02542d38a00815f27442078a56810b001c05e40819c3a004a03bc5670091010e237808480770ad402b4007839a020414a803b0be2001c25f85d908f21ef403b804304521ea2021c5d9097e001c01d851708f21ef419f809d1e9202bc02187570af102be2af89c314561c72040c03b0be2001c03cc09f001d00ee28b809d0e4a001c034803b0a8e145c04e871f0de61bf40348557000e129403687bf05fe1524058403b8a2e01b404e871f0de601a43df82ff000e0ac414a8f49045216ba003c08100f2060425f80070ab604440e78069007636f4057400781021a840e68079030202cc474804b0dca01e40c080b311d200cc025806f013a1c7436b86d109c2001a059c079097e060401d81ed013a1c7c6e884c50c4223aa040c03300f2060404e871f0aae12fc2d6864f03da241403c818100da027438f86f30f7e0bfc24082b300ae1e3c3998d2710320b5c0bc407980f202040e68294810302044da80b302a601bc36684bf0066143415d81988167145c03688e30ab60644040818308e200ca03cc4ed056e11e405985570ab612fc03c858905762442059c0e5013a1c7c05981cf0b5a186401983d70c9e02ee15d886681670394058c09d0e3e16b401980b10c9e21fa058c09d0e3e16b4019864f057621f2055c71d0dae3cac38f90471976121412380aa815f03d40c740ab87e610c47c481131e49028e0558b4f014502ae0558dbd15f502ae4de88dd14b62b4407e803307e2143c10040a3953205ac42e40a1856601e204fc4790109025e76f8ed908c639b2030c979012e018201bc0372071025e0328a7c8123))) (q (q (ReplayFast.packedGroup 5 0x1460da8000806f00dc0ac404d806e023a025c1950001012601b89cc808f17bc000404585460002021c457000100fe22a80008063174c000402b806e1fe2013c03713c5008624480008027000462880010042000401384550026241200cc983009a0064015880d0ef9004e013821700263b2c0188df1045a07cc6c9812f026a392470c8e850e7e09f412781e7000500c63ac81f31b25004e0098df10eb2000404a8229004e115464f8cf30dba023401983af00b2122c1a48347009602e401781568027000410b8027007e33cc130825b002604bc09a817500e2392470c8e851db6006c00e80dd0112077c1a3862d00063b9c170816280270004013844f01be000c0ef80310056004a013c00108c23bdc01380450086364a022c001004e17bc00583470152375a013cef71dce01846c9875900023bdc02d8efb00c2364c02a8edb09ea3b2c06280210912009c27885d3014e02940548e85179a078c24981251df239241ba8239079a108c0b0404380ba3e7476d404198b6000201ec44f0001005600a8037057e056a00ac001002a008440289fa802b00043c58014806f00041528001004200046648037000201ac4824029839a00a201bc01f016900b6264817080530004035800e804b347c0318e16803f33cc0004013868e0162006c1e303c202dc0168124801700042928348800f1184000400580420006002804300a20002002c007008500060008005001d0006002800116c6071400f400580ca010a000c005008a0aec00040058002001401240018002019402481cd005100060aa800102d217d4336803d0052056c6be9039038a003407c8a310025001e0328046800b01940e680488003010c0328001010e00da000c001000a15645b18065003d0006032801500ca1cf400582c7185e12bc0008041000e159417f84ce8003002c2f983ef0002101c36a80e280f3025c02f880e80ef10746b280691ac501d6025880f00c63bac73784631dc901be0298d8e80973bc477c84631ce1010e02481cd0096010a036c34f00dd01a61ab806e80c70d6c037406186be01ba02fc36700dd01761b5806e80b70d74037405586a201ba029c37100dd013e28a806e80972d8c025402585760092005c04b16c6002c2ad811b0091012e01282bb0051008e74185e51d15004607f806e800b004400282bb0045000600088d680930004051404780021822021c00110bd01060008a42807b0004513403780022a4a014c0011309009600089728047000454e401f8002251a009c001124500460008a60801b000445a400b800223d2003c001119500165b18001080a253a000c001000a185c00840058002) (ReplayFast.packedGroup 4 0xf417e813b00461df4176800500e500360018007025e271c02187590062012c14b8a491616168c13a80511ac2029c0b28071003a154488083b48017004c37d845f002e00cc0cb80788007001c021801f0006001c006812f0016003c50c401180ea00ca005c347069200bc05c81248007007c00380430006120400582fd0076199450c804900b6003e3ec802c8017001c01e8003008600143ac80188007001c01e80050016000c0b48007086e005400781cd0021000e010801f001603e400d8003002a003c07e8da88037078c0f080a70036208a010c043000d00465068c3315ad002e01f8007800e01040098011004200ac030817500150086010859700cd00b60018035009900ae029875900c2001c0238021002603140188069001613c400480a71ece3bac016810303c60f0c0c48003048600ac0b3400b80d200e40238ed700ba002a029c00700be011a008c053002101860038047004200c4030857d04a61eda030c0470082004c02980d902ea01c476e801d00da086202fc0530025016e42986b90765014e029805b001201bc774405380be00e40298d8c80bf3b7402f8d9480bb01a476b83db07b2181a02dc06900c63652016ce8700d23a0a000c50700b6014c031800080471eb4016856e8003008c000405b80ee000202acc2d0001)) (q (ReplayFast.packedGroup 2 0x1c007812b0086004c001800d004a0164090812300020eb400840018006001c02180550026000400a80631b2e09e468240159dd609e46f740119f360042007c0070086003401e800f00b2013c1a387ad0275003e00180070086003402a82fd007a00c409d80230902015c0b98003000e010c00680550062) (q (ReplayFast.packedGroup 1 0x60008029000d00060028029000203ca003c0050002009a001c27d006d00060228007007e007c00180070086003402a800f0002002400540018916) (ReplayFast.packedGroup 0 0x1400080290005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30478 : (runProg 6 (evenMask 217) (s30478,get4 s30478 0) p30478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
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
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h31 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h109 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4447,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,(R (R Z5473 u107 107) u109 109),Z1044,Z1044⟩,⟨Z2151,Z6268,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7061,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,(R Z5621 u107 107),Z1355,Z1355⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6508,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3550,(R (R Z7418 u80 80) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z464 u12 12),Z5217,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1714,Z5886,Z1714,Z1714⟩,⟨Z2663,Z6719,Z2663,Z2663⟩,⟨Z3806,(R Z7765 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z705,(R Z5347 u90 90),Z705,Z705⟩,⟨Z1852,Z6100,Z1852,Z1852⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6829 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,(R Z4226 u48 48)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4562 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1095 18),(R Z5515 u93 93),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2194,(R Z6322 u80 80),Z2194,Z2194⟩,⟨Z3337,Z7152,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z318 71),(R Z4973 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,(R Z5665 u48 48),Z1427,Z1427⟩,⟨Z2507,(R Z6554 u28 28),Z2507,Z2507⟩,⟨Z3632,Z7584,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z522 76),Z5243,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1753,(R Z5972 u80 80),Z1753,Z1753⟩,⟨Z2694,Z6740,Z2694,Z2694⟩,⟨Z3860,Z7849,Z3860,Z3860⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1894 u38 38),Z6142,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2959 121),(R Z6858 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4287 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4643 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R (R Z5555 u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6410 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),Z4998,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5754 u48 48) u107 107),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u18 Z2567 18),Z6638,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3689,Z7627,Z3689,Z3689⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5286 u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1797,(R Z6010 u104 104),Z1797,Z1797⟩,⟨Z2735,Z6758,Z2735,Z2735⟩,Z3882⟩,⟨⟨(R u20 (R u18 Z868 18) 20),(R Z5410 u90 90),(R u20 (R u18 Z868 18) 20),(R u20 (R u18 Z868 18) 20)⟩,⟨(R u7 Z1984 7),Z6182,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6879,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5582 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2306,Z6464,Z2306,Z2306⟩,⟨Z3458,(R Z7322 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z396 1),(R Z5193 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1663 1),(R Z5803 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6680 u104 104),Z2635,Z2635⟩,⟨Z3729,(R Z7746 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z653,(R Z5322 u90 90),Z653,Z653⟩,⟨Z1828,(R Z6042 u80 80),Z1828,Z1828⟩,⟨(R u63 Z2836 63),(R Z6785 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4097⟩,⟨⟨(R Z967 u84 84),(R Z5436 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),Z6224,(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6934 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4455,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1050,(R Z5482 u109 109),Z1050,Z1050⟩,⟨Z2160,Z6280,Z2160,Z2160⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7075 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z268,(R Z4946 u90 90),Z268,Z268⟩,⟨Z1370,(R Z5628 u109 109),Z1370,Z1370⟩,⟨(R Z2423 u48 48),Z6518,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3569,(R (R Z7469 u80 80) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z477 76),(R Z5225 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1732,Z5930,Z1732,Z1732⟩,⟨Z2668,Z6724,Z2668,Z2668⟩,⟨Z3821,(R Z7810 u104 104),Z3821,Z3821⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5354 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1859,Z6108,Z1859,Z1859⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4594 u48 48) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R (R Z5523 u93 93) u107 107),Z1116,Z1116⟩,⟨Z2204,(R (R Z6332 u80 80) u104 104),Z2204,Z2204⟩,⟨Z3355,Z7157,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R Z4982 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 Z1458 31),(R (R Z5673 u48 48) u107 107),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u57 Z2521 57),(R Z6566 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u76 Z575 76),(R Z5251 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1758,Z5984,Z1758,Z1758⟩,⟨Z2700,Z6744,Z2700,Z2700⟩,Z3864⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R (R Z5390 u48 48) u90 90) u109 109),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R Z1923 u109 109),(R Z6150 u104 104),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2963 121),Z6862,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4655 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R Z5561 u93 93) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2281 76),Z6422,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3420,(R (R Z7252 u28 28) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z339 7),(R Z5023 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5766 u109 109),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2589,Z6648,Z2589,Z2589⟩,⟨Z3696,(R Z7690 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z609,Z5298,Z609,Z609⟩,⟨(R Z1816 u107 107),Z6018,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2744 u61 61),Z6762,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z3947 u48 48)⟩,⟨⟨(R u20 (R u18 Z877 18) 20),(R Z5421 u93 93),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6889,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4356⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4925,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 Z1242 57),(R Z5591 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u61 61),(R Z6474 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3472,Z7341,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z405 1),(R Z5198 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1672 1),(R (R Z5818 u48 48) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z6688 u104 104),Z2645,Z2645⟩,⟨Z3739,(R Z7750 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5330 u90 90) u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1832,Z6056,Z1832,Z1832⟩,⟨(R u120 Z2852 120),(R Z6790 u80 80),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4115⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z5441,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6232,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3119 u128 128),Z6964,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4486 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u93 93),Z5495,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2173,(R Z6298 u80 80),Z2173,Z2173⟩,⟨Z3321,(R Z7102 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u102 Z291 102),(R Z4958 u109 109),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1387,(R Z5634 u48 48),Z1387,Z1387⟩,⟨(R (R Z2451 u109 109) u127 127),Z6532,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3593,(R Z7568 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z491 u90 90),(R Z5231 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u102 Z1739 102),Z5956,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u20 Z2675 20),Z6729,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3830,(R Z7825 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5358 u90 90),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1866 u104 104),Z6120,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6842 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4603 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5528 u93 93),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2210,(R Z6342 u80 80),Z2210,Z2210⟩,⟨Z3375,(R Z7173 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),Z4986,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1541 126),(R (R Z5680 u48 48) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z6612 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7595 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z582 76),(R Z5270 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1770,(R Z5992 u28 28),Z1770,Z1770⟩,⟨(R Z2716 u84 84),Z6748,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3874⟩,⟨⟨(R u1 Z827 1),(R (R Z5397 u48 48) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1968 102),Z6162,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6866,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4668 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5567 u48 48) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2285,(R Z6432 u104 104),Z2285,Z2285⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z343 7),(R Z5036 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5777,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z6656 u104 104),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,⟨Z3712,Z7715,Z3712,Z3712⟩⟩,⟨⟨Z623,(R (R Z5313 u90 90) u93 93),Z623,Z623⟩,⟨Z1820,Z6026,Z1820,Z1820⟩,⟨(R Z2767 u118 118),(R Z6769 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z4061⟩,⟨⟨(R u20 Z922 20),(R Z5425 u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1997 7),Z6206,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6910,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4930 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1253 57),(R Z5610 u48 48),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 Z2354 62),Z6484,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R (R Z7357 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),(R Z5202 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),(R Z5828 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6704,Z2651,Z2651⟩,⟨Z3763,(R (R Z7754 u28 28) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z686,(R (R Z5336 u90 90) u93 93),Z686,Z686⟩,⟨Z1836,Z6074,Z1836,Z1836⟩,⟨(R u120 Z2858 120),(R Z6808 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4196⟩,⟨⟨(R u20 Z980 20),Z5448,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2089 57),Z6246,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6996 u28 28) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1077 18),(R Z5511 u93 93),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2185,(R Z6308 u80 80),Z2185,Z2185⟩,⟨Z3325,(R (R Z7132 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z306 7),Z4962,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1391,Z5641,Z1391,Z1391⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6546 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3610,Z7577,Z3610,Z3610⟩⟩,⟨⟨(R Z517 u12 12),(R Z5238 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1746,Z5964,Z1746,Z1746⟩,⟨(R u20 Z2682 20),(R Z6733 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3840,(R Z7834 u104 104),Z3840,Z3840⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5375 u48 48) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6130 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6846 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4624 u48 48) u109 109),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5547 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2244,Z6404,Z2244,Z2244⟩,⟨Z3384,(R (R Z7197 u80 80) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R Z4993 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u31 Z1554 31),(R Z5691 u48 48),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7614,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z592 76),Z5275,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨Z2725,Z6753,Z2725,Z2725⟩,Z3878⟩,⟨⟨(R u65 Z854 65),(R Z5403 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6170,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4701,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5573 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2289 u107 107),Z6444,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3443,(R Z7294 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z366 71),Z5042,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z5797 u48 48) u107 107),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2623,Z6672,Z2623,Z2623⟩,⟨Z3718,(R Z7742 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5318 u90 90) u107 107),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1824,Z6034,Z1824,Z1824⟩,⟨(R u62 Z2781 62),(R Z6780 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4086 u107 107)⟩,⟨⟨Z943,Z5431,Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z6216 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6921,Z3071,Z3071⟩,(R (R Z4393 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u18 Z1296 18),Z5615,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6492,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3521,(R Z7378 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z440,Z5212,Z440,Z440⟩,⟨(R u65 Z1703 65),(R Z5839 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6714,Z2658,Z2658⟩,⟨Z3789,(R (R Z7760 u28 28) u104 104),Z3789,Z3789⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5343 u90 90) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1842,(R Z6084 u104 104),Z1842,Z1842⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6813 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z4203⟩,⟨⟨(R u20 Z989 20),(R Z5466 u48 48),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z7046,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4441 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4448,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R (R Z5474 u48 48) u107 107),Z1046,Z1046⟩,⟨Z2154,Z6272,Z2154,Z2154⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7063 u104 104),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 Z1358 31),(R (R Z5625 u48 48) u109 109),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3563,(R (R Z7446 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z467 76),Z5218,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1715,Z5890,Z1715,Z1715⟩,⟨Z2664,Z6720,Z2664,Z2664⟩,⟨Z3816,(R Z7798 u104 104),Z3816,Z3816⟩⟩,⟨⟨(R u7 Z707 7),(R Z5348 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1853,Z6102,Z1853,Z1853⟩,⟨(R u57 Z2939 57),Z6831,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z5516 u93 93),Z1104,Z1104⟩,⟨Z2196,(R Z6324 u80 80),Z2196,Z2196⟩,⟨Z3351,(R Z7153 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4975 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u76 Z1430 76),Z5666,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2509 57),(R Z6558 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7586,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z525 76),Z5245,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u102 Z1755 102),Z5978,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2695,Z6741,Z2695,Z2695⟩,Z3861⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5384 u90 90) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1897,Z6144,Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6859,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4288 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4644 u109 109),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5557 u93 93) u107 107),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6412 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3413,Z7231,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z336 7),(R Z5014 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 Z1564 31),(R Z5755 u107 107),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u18 Z2576 18),Z6642,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3690,Z7629,Z3690,Z3690⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5290 u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1813 u107 107),(R Z6012 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2738,(R Z6759 u104 104),Z2738,Z2738⟩,Z3883⟩,⟨⟨(R u18 Z873 18),(R Z5413 u90 90),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u7 Z1986 7),Z6184,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6880,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1228 120),Z5588,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,Z6466,Z2310,Z2310⟩,⟨Z3469,Z7325,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5194 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z5805 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,(R Z6682 u104 104),Z2637,Z2637⟩,⟨Z3733,(R Z7747 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z654,(R Z5323 u90 90),Z654,Z654⟩,⟨Z1829,(R Z6044 u80 80),Z1829,Z1829⟩,⟨(R u63 Z2839 63),(R Z6786 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4102⟩,⟨⟨(R Z968 u84 84),Z5437,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6226,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3107,(R Z6939 u80 80),Z3107,Z3107⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,(R Z5483 u109 109),Z1056,Z1056⟩,⟨Z2161,Z6284,Z2161,Z2161⟩,⟨Z3317,(R (R Z7077 u80 80) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z269 u38 38),(R Z4950 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1375,(R Z5630 u109 109),Z1375,Z1375⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6520,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3570,(R Z7470 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5227 u93 93) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1734 u38 38),(R Z5934 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2669,(R Z6726 u104 104),Z2669,Z2669⟩,⟨Z3823,Z7813,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5355 u90 90) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1860,(R Z6110 u80 80),Z1860,Z1860⟩,⟨(R (R u57 Z2948 57) u61 61),Z6837,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4595 u48 48) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1124 u82 82) u118 118),(R (R Z5524 u93 93) u109 109),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2207,(R Z6334 u80 80),Z2207,Z2207⟩,⟨Z3359,(R Z7163 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),(R Z4983 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 Z1459 31),(R Z5674 u107 107),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u57 Z2522 57),Z6602,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,(R (R Z7592 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z576 76),Z5252,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1762,Z5986,Z1762,Z1762⟩,⟨(R u120 Z2703 120),Z6745,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3866⟩,⟨⟨(R u18 (R u1 Z819 1) 18),(R (R Z5391 u90 90) u109 109),(R u18 (R u1 Z819 1) 18),(R u18 (R u1 Z819 1) 18)⟩,⟨(R u102 Z1955 102),(R Z6152 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2964 121),Z6863,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4659 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R (R Z5562 u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2282,Z6424,Z2282,Z2282⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z340 7),(R Z5027 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 Z1574 31),(R Z5768 u48 48),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2607 u118 118),Z6650,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3707,(R (R Z7692 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z618,Z5301,Z618,Z618⟩,⟨(R Z1817 u107 107),Z6020,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2745 u61 61),(R Z6764 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4056⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R (R Z5422 u93 93) u107 107),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6894,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4927,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1245 57),Z5592,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2320 u61 61),(R Z6476 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3475,Z7346,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5199 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),(R (R Z5819 u48 48) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6690,Z2646,Z2646⟩,⟨Z3741,(R Z7751 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5332 u90 90) u93 93) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1833,Z6060,Z1833,Z1833⟩,⟨(R u120 Z2854 120),(R Z6791 u80 80),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4116⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z5444,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z6234 u80 80),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R Z3120 u128 128),(R Z6966 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4490,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u93 93),Z5499,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2177,(R Z6300 u80 80),Z2177,Z2177⟩,⟨Z3322,Z7121,Z3322,Z3322⟩⟩,⟨⟨(R u102 Z292 102),(R Z4959 u48 48),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1388 u95 95),(R Z5636 u48 48),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6538 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3595,Z7572,Z3595,Z3595⟩⟩,⟨⟨Z493,(R Z5233 u93 93),Z493,Z493⟩,⟨Z1740,Z5958,Z1740,Z1740⟩,⟨(R u20 Z2676 20),Z6730,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3833,Z7827,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z723 7),(R Z5359 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1867 u104 104),Z6122,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4615 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1128 u82 82) u118 118),(R (R Z5543 u93 93) u109 109),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2212,(R Z6344 u80 80),Z2212,Z2212⟩,⟨Z3376,(R Z7178 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z328 71),Z4987,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 Z1542 126),(R Z5687 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7596 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z586 76),Z5271,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1773,Z5998,Z1773,Z1773⟩,⟨Z2719,(R Z6749 u80 80),Z2719,Z2719⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R Z5398 u48 48) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6164,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6867,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5568 u48 48) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2286 76),Z6434,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3428,(R Z7278 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),(R Z5037 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1643,Z5781,Z1643,Z1643⟩,⟨Z2613,Z6660,Z2613,Z2613⟩,⟨Z3713,(R Z7723 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z625,(R Z5314 u90 90),Z625,Z625⟩,⟨Z1821,Z6028,Z1821,Z1821⟩,⟨(R Z2769 u118 118),Z6772,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4064⟩,⟨⟨(R u20 Z924 20),(R Z5426 u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2016 71),Z6208,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z6912 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨Z194,Z4931,Z194,Z194⟩,⟨(R u57 Z1254 57),Z5611,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2358 62),Z6486,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3512,(R Z7358 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z424 65),(R Z5203 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R Z5830 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,⟨Z3776,(R Z7755 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z695,(R (R Z5338 u90 90) u93 93),Z695,Z695⟩,⟨Z1837,Z6076,Z1837,Z1837⟩,⟨Z2863,Z6810,Z2863,Z2863⟩,(R Z4197 u93 93)⟩,⟨⟨(R u20 (R u18 Z982 18) 20),Z5449,(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),Z7018,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5512 u93 93) u107 107),Z1079,Z1079⟩,⟨Z2186,(R (R Z6310 u28 28) u80 80),Z2186,Z2186⟩,⟨Z3326,(R Z7133 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z310 7),(R Z4966 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1392 u95 95),Z5645,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6548 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3613,(R Z7578 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z518 u12 12),(R Z5239 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u102 Z1749 102),Z5966,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u20 Z2686 20),Z6735,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3854,(R Z7843 u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z749 71),(R Z5376 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,(R Z6132 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z6847 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4627 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6406,Z2245,Z2245⟩,⟨Z3385,Z7215,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z332 71),(R Z4995 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5693,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2550 121),Z6632,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3666,Z7616,Z3666,Z3666⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5278 u48 48) u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1790,Z6004,Z1790,Z1790⟩,⟨Z2729,(R Z6754 u28 28),Z2729,Z2729⟩,Z3879⟩,⟨⟨(R u65 Z856 65),(R Z5404 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6172,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z3018,(R Z6876 u104 104),Z3018,Z3018⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4702,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5575 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2297,Z6448,Z2297,Z2297⟩,⟨Z3446,(R Z7295 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z387,Z5043,Z387,Z387⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z5798 u48 48) u107 107),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2625,(R Z6674 u104 104),Z2625,Z2625⟩,⟨Z3721,(R (R Z7743 u28 28) u104 104),Z3721,Z3721⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5319 u90 90) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1825,Z6036,Z1825,Z1825⟩,⟨(R u62 Z2790 62),(R Z6781 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4090 u109 109)⟩,⟨⟨Z958,Z5433,Z958,Z958⟩,⟨(R u71 Z2022 71),Z6218,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3092 u64 64),(R Z6922 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4394 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5617 u107 107) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z6494 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3522,(R Z7411 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z450,(R Z5213 u107 107),Z450,Z450⟩,⟨(R u65 Z1704 65),(R Z5841 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6715,Z2660,Z2660⟩,⟨Z3795,(R (R Z7761 u28 28) u104 104),Z3795,Z3795⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5344 u90 90) u109 109),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1846,Z6086,Z1846,Z1846⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6814,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4206⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5467,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6262,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3205 126),(R Z7048 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4442 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1047,(R Z5475 u107 107),Z1047,Z1047⟩,⟨Z2157,(R Z6276 u104 104),Z2157,Z2157⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7069 u80 80),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z247,(R (R Z4944 u90 90) u109 109),Z247,Z247⟩,⟨(R u31 Z1360 31),(R Z5626 u109 109),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u63 Z2413 63),(R Z6514 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3564,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z470 76),(R Z5222 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1720,Z5906,Z1720,Z1720⟩,⟨Z2665,(R Z6721 u28 28),Z2665,Z2665⟩,⟨Z3817,Z7799,Z3817,Z3817⟩⟩,⟨⟨(R u7 Z710 7),(R Z5350 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1854,Z6104,Z1854,Z1854⟩,⟨(R u57 Z2940 57),Z6832,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4571,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z5517 u93 93),Z1105,Z1105⟩,⟨Z2198,(R Z6328 u80 80),Z2198,Z2198⟩,⟨Z3352,Z7154,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),Z4979,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u76 Z1439 76),Z5667,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2512 57),(R Z6560 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z7589 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z545 u107 107),Z5248,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u102 Z1756 102),Z5980,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2697 120),Z6742,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3862⟩,⟨⟨Z811,(R (R Z5385 u90 90) u107 107),Z811,Z811⟩,⟨(R u102 Z1900 102),Z6146,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2961 121),Z6860,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4650 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5559 u48 48) u93 93) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2279,Z6418,Z2279,Z2279⟩,⟨Z3415,Z7241,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z337 7),Z5015,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5761 u48 48) u109 109),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u18 Z2579 18),Z6644,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3691,(R Z7648 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z599,(R Z5292 u48 48),Z599,Z599⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨(R Z2740 u61 61),Z6760,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z5418 u93 93),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u7 Z1987 7),Z6186,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6881,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5589 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,Z6468,Z2313,Z2313⟩,⟨Z3470,Z7332,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z401 1),(R Z5195 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1668 1),(R Z5809 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2642,(R Z6684 u104 104),Z2642,Z2642⟩,⟨Z3735,(R Z7748 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z657,(R (R Z5327 u90 90) u93 93),Z657,Z657⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨(R u63 Z2842 63),(R (R Z6788 u80 80) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4108⟩,⟨⟨Z969,Z5438,Z969,Z969⟩,⟨(R (R Z2053 u38 38) u56 56),Z6228,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3117,Z6959,Z3117,Z3117⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4474,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),(R Z5488 u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2162,Z6288,Z2162,Z2162⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z270 u38 38),(R Z4952 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1376,(R Z5632 u48 48),Z1376,Z1376⟩,⟨(R (R Z2449 u107 107) u109 109),Z6524,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3572,(R (R Z7479 u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5228 u48 48) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1735 u38 38),Z5950,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2670 20),Z6727,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3824,(R Z7823 u104 104),Z3824,Z3824⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5356 u48 48) u90 90),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1864,(R Z6112 u80 80),Z1864,Z1864⟩,⟨(R u121 Z2949 121),(R Z6840 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4596 u48 48) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5525 u48 48) u93 93),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2208,(R Z6336 u80 80),Z2208,Z2208⟩,⟨Z3372,(R Z7165 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R Z4984 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 Z1461 31),(R Z5675 u107 107),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2535 121),Z6604,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7593 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z580 76),(R Z5268 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1765,Z5988,Z1765,Z1765⟩,⟨(R u120 Z2704 120),Z6746,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R (R Z5393 u90 90) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1957 102),Z6154,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6864 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4666 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R (R Z5564 u93 93) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2283 76),Z6428,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5029 u48 48) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1606,(R Z5772 u48 48),Z1606,Z1606⟩,⟨(R (R Z2608 u82 82) u118 118),Z6652,(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,⟨Z3708,(R Z7693 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z620,Z5305,Z620,Z620⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨Z2761,Z6766,Z2761,Z2761⟩,(R Z4059 u90 90)⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R (R Z5423 u93 93) u109 109),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z6896 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4928 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u57 Z1248 57),(R Z5608 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),Z6478,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,(R Z7354 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5200 u90 90) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R (R Z5821 u48 48) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6694,Z2647,Z2647⟩,⟨Z3754,(R Z7752 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z683,(R (R (R Z5333 u48 48) u90 90) u93 93),Z683,Z683⟩,⟨Z1834,(R Z6062 u28 28),Z1834,Z1834⟩,⟨(R u120 Z2855 120),Z6806,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u20 Z976 20),(R Z5445 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2083,(R Z6236 u80 80),Z2083,Z2083⟩,⟨Z3121,(R Z6982 u28 28),Z3121,Z3121⟩,(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4494,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1075 u93 93),Z5501,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2180,(R Z6302 u80 80),Z2180,Z2180⟩,⟨Z3323,(R Z7123 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u102 Z293 102),Z4960,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1389 u95 95),Z5638,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6542 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3596,(R Z7573 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z514 u12 12),Z5235,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u102 Z1743 102),Z5960,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2680,Z6731,Z2680,Z2680⟩,⟨Z3835,Z7828,Z3835,Z3835⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5361 u90 90),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1869 u104 104),Z6124,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6844 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4622 u48 48) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5544 u48 48) u93 93),Z1129,Z1129⟩,⟨Z2213,(R Z6346 u80 80),Z2213,Z2213⟩,⟨Z3380,(R Z7183 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z329 71),Z4989,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1546 126),(R Z5688 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),Z6620,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,(R Z7607 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z587 76),Z5272,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1779,Z6000,Z1779,Z1779⟩,⟨Z2722,Z6751,Z2722,Z2722⟩,Z3876⟩,⟨⟨(R u65 Z851 65),(R (R Z5399 u48 48) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6166,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z88,Z4679,Z88,Z88⟩,⟨Z1182,(R (R Z5570 u48 48) u93 93),Z1182,Z1182⟩,⟨(R u76 Z2287 76),Z6436,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3430,(R Z7283 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R Z5038 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R (R Z5789 u48 48) u107 107) u109 109),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2619,Z6664,Z2619,Z2619⟩,⟨Z3715,Z7727,Z3715,Z3715⟩⟩,⟨⟨Z626,(R Z5315 u90 90),Z626,Z626⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R Z2770 u118 118),Z6773,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4074⟩,⟨⟨(R u20 Z926 20),(R Z5427 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2018 71),Z6212,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4932,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),Z5612,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2367 62),Z6488,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3517,(R Z7359 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z428 65),(R Z5206 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z5833 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6712,Z2656,Z2656⟩,⟨Z3778,(R Z7758 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z699 u80 80),(R Z5340 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1838,Z6080,Z1838,Z1838⟩,⟨(R Z2877 u127 127),Z6811,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u20 (R u18 Z983 18) 20),(R Z5464 u107 107),(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R u57 Z2097 57),Z6252,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7027 u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1082 18),(R (R Z5513 u93 93) u109 109),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2187,(R (R Z6312 u28 28) u80 80),Z2187,Z2187⟩,⟨Z3327,Z7145,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4971 u93 93) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1393 u95 95),Z5648,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6550 u28 28) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3616,Z7581,Z3616,Z3616⟩⟩,⟨⟨Z519,(R Z5240 u48 48),Z519,Z519⟩,⟨(R u102 Z1750 102),Z5968,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2687 u56 56),Z6737,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3858,(R Z7844 u104 104),Z3858,Z3858⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5378 u90 90),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1888,Z6138,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6856,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4284 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4630 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,Z6408,Z2250,Z2250⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z333 71),Z4996,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u31 Z1558 31),Z5696,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u121 Z2551 121),(R Z6634 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3668,(R Z7623 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5279 u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1791,Z6006,Z1791,Z1791⟩,⟨Z2731,Z6756,Z2731,Z2731⟩,Z3880⟩,⟨⟨(R Z859 u82 82),(R Z5406 u90 90),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1977,(R Z6174 u80 80),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6877 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4703,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5577 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2299,Z6452,Z2299,Z2299⟩,⟨Z3454,(R Z7300 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5800 u48 48) u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2632,(R Z6676 u104 104),Z2632,Z2632⟩,⟨Z3722,(R Z7744 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5320 u48 48) u90 90),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1826,Z6038,Z1826,Z1826⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6782 u80 80),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,(R Z4093 u48 48)⟩,⟨⟨(R Z964 u84 84),(R Z5434 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),Z6220,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6925,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4396 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4938 u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R (R Z5618 u48 48) u107 107),Z1341,Z1341⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6496 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3524,(R (R Z7413 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z459,(R Z5215 u48 48),Z459,Z459⟩,⟨Z1706,(R Z5845 u48 48),Z1706,Z1706⟩,⟨Z2661,(R Z6716 u80 80),Z2661,Z2661⟩,⟨Z3803,(R Z7763 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z703,(R (R Z5345 u48 48) u90 90),Z703,Z703⟩,⟨Z1847,Z6092,Z1847,Z1847⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6816,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z4216⟩,⟨⟨Z1023,Z5468,Z1023,Z1023⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨(R u126 Z3206 126),Z7055,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4443 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4453,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1049,(R (R Z5481 u48 48) u109 109),Z1049,Z1049⟩,⟨Z2159,Z6278,Z2159,Z2159⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7070 u80 80),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z261,(R (R Z4945 u48 48) u90 90),Z261,Z261⟩,⟨(R Z1365 u28 28),(R Z5627 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2415 63),(R Z6516 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3566,(R (R Z7449 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z473,(R Z5223 u93 93),Z473,Z473⟩,⟨Z1726,Z5910,Z1726,Z1726⟩,⟨Z2666,Z6723,Z2666,Z2666⟩,⟨Z3820,(R Z7808 u104 104),Z3820,Z3820⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5353 u90 90),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1858,Z6106,Z1858,Z1858⟩,⟨(R u57 Z2941 57),(R Z6834 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,(R Z5519 u93 93),Z1110,Z1110⟩,⟨Z2202,(R (R Z6330 u80 80) u104 104),Z2202,Z2202⟩,⟨Z3353,Z7156,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),Z4981,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5668,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6562 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,(R Z7590 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u76 Z574 76),(R Z5249 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u102 Z1757 102),Z5982,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2698 120),(R Z6743 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3863⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R Z5386 u90 90) u107 107),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u102 Z1903 102),Z6148,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2962 121),Z6861,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4654 u48 48),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5560 u93 93) u109 109),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2280,Z6420,Z2280,Z2280⟩,⟨Z3417,Z7245,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5022 u48 48) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5762 u109 109),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2581,Z6646,Z2581,Z2581⟩,⟨Z3692,Z7671,Z3692,Z3692⟩⟩,⟨⟨Z606,(R Z5296 u48 48),Z606,Z606⟩,⟨(R Z1815 u107 107),Z6016,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2741 u61 61),Z6761,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u20 (R u18 Z876 18) 20),(R Z5419 u93 93),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6888,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4352⟩⟩,⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z5590 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u61 61),Z6472,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3471,(R Z7333 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z404 1),(R Z5196 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1669 1),(R (R Z5817 u48 48) u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2643,(R Z6686 u104 104),Z2643,Z2643⟩,⟨Z3737,(R (R Z7749 u28 28) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z663,(R (R Z5328 u90 90) u93 93),Z663,Z663⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨(R Z2848 u56 56),(R Z6789 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4114⟩,⟨⟨(R u20 (R u18 Z971 18) 20),Z5439,(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6230,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R Z3118 u128 128),(R Z6961 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4478 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1072,(R Z5490 u48 48),Z1072,Z1072⟩,⟨Z2171,Z6292,Z2171,Z2171⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩,⟨⟨(R u102 Z288 102),(R Z4957 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1377,(R Z5633 u48 48),Z1377,Z1377⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6528,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩,⟨⟨Z484,(R Z5229 u93 93),Z484,Z484⟩,⟨(R Z1738 u38 38),Z5954,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2674,Z6728,Z2674,Z2674⟩,⟨Z3825,(R Z7824 u104 104),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z720 7),(R Z5357 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1865 u104 104),Z6118,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6841 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4602 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u118 118),(R Z5526 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2209,(R Z6340 u80 80),Z2209,Z2209⟩,⟨Z3373,(R Z7166 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),Z4985,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5678 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z6610 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7594 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z581 76),(R Z5269 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1767,(R Z5990 u28 28),Z1767,Z1767⟩,⟨(R u120 Z2709 120),Z6747,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3873⟩,⟨⟨(R u1 Z825 1),(R (R Z5395 u90 90) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1959 102),Z6160,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6865,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4667 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5566 u48 48) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2284 76),(R Z6430 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3425,(R Z7267 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R Z5030 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u31 Z1614 31),Z5775,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6654 u104 104),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3710,Z7714,Z3710,Z3710⟩⟩,⟨⟨Z621,Z5308,Z621,Z621⟩,⟨Z1819,Z6024,Z1819,Z1819⟩,⟨(R Z2766 u118 118),Z6767,(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u18 Z882 18),(R (R Z5424 u48 48) u93 93),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u7 Z1996 7),Z6202,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6901,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4929 u109 109),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u57 Z1250 57),(R Z5609 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2348,Z6480,Z2348,Z2348⟩,⟨Z3503,(R Z7355 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5201 u48 48) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),(R Z5826 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6698,Z2649,Z2649⟩,⟨Z3756,(R Z7753 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z685,(R (R Z5334 u90 90) u93 93),Z685,Z685⟩,⟨Z1835,Z6072,Z1835,Z1835⟩,⟨(R u120 Z2857 120),Z6807,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u20 Z977 20),(R Z5447 u48 48),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2086 57),Z6244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3123 u128 128),(R Z6994 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5509 u93 93),Z1076,Z1076⟩,⟨Z2183,(R Z6304 u80 80),Z2183,Z2183⟩,⟨Z3324,(R Z7130 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z294,Z4961,Z294,Z294⟩,⟨(R Z1390 u95 95),Z5639,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6544 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3609,Z7576,Z3609,Z3609⟩⟩,⟨⟨(R Z515 u12 12),Z5237,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u102 Z1744 102),Z5962,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u20 Z2681 20),Z6732,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3839,Z7830,Z3839,Z3839⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5374 u90 90) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1870 u104 104),Z6128,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6845 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4623 u48 48) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z5545 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z6348 u80 80),Z2242,Z2242⟩,⟨Z3382,Z7185,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z330 71),Z4992,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5689 u48 48),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2547 121),Z6622,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z7613 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z588 76),Z5273,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1787,Z6001,Z1787,Z1787⟩,⟨Z2723,Z6752,Z2723,Z2723⟩,Z3877⟩,⟨⟨(R u65 Z853 65),(R (R Z5401 u48 48) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6168,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6871,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4688,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5572 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u76 Z2288 76),Z6440,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3441,Z7290,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),(R Z5040 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z5796 u48 48) u107 107),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2620,Z6668,Z2620,Z2620⟩,⟨Z3716,(R Z7741 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z646 u93 93),(R Z5317 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1823,Z6032,Z1823,Z1823⟩,⟨(R u62 Z2777 62),(R Z6774 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4082⟩,⟨⟨Z928,(R Z5429 u93 93),Z928,Z928⟩,⟨(R u71 Z2019 71),(R Z6214 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6920,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4933,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5613,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z6490,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z7370,Z3519,Z3519⟩⟩,⟨⟨Z436,Z5210,Z436,Z436⟩,⟨(R u65 Z1701 65),(R Z5838 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6713,Z2657,Z2657⟩,⟨Z3786,(R (R Z7759 u28 28) u104 104),Z3786,Z3786⟩⟩,⟨⟨(R Z700 u80 80),(R Z5342 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1839,(R Z6082 u104 104),Z1839,Z1839⟩,⟨(R u120 Z2911 120),Z6812,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R Z5465 u109 109),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u121 Z2117 121),(R Z6254 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z7037,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4554 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1088 18),(R (R Z5514 u48 48) u93 93),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2188,(R Z6320 u80 80),Z2188,Z2188⟩,⟨Z3328,(R Z7147 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4972 u48 48) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u76 Z1426 76),(R Z5663 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z6552 u28 28) u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3620,(R Z7583 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z520 76),Z5241,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1752,(R Z5970 u80 80),Z1752,Z1752⟩,⟨(R u120 Z2693 120),(R Z6738 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3859,(R Z7845 u104 104),Z3859,Z3859⟩⟩,⟨⟨(R Z779 u12 12),(R Z5380 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1893 u38 38),Z6140,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2958 121),Z6857,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4285 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4636 u109 109),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5553 u93 93) u107 107),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2256,(R Z6409 u28 28),Z2256,Z2256⟩,⟨Z3388,(R Z7222 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z334,Z4997,Z334,Z334⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5700,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2560,(R Z6636 u104 104),Z2560,Z2560⟩,⟨Z3670,(R Z7625 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5285 u48 48) u109 109),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1794,Z6008,Z1794,Z1794⟩,⟨Z2732,Z6757,Z2732,Z2732⟩,Z3881⟩,⟨⟨(R u20 (R u18 Z866 18) 20),(R Z5408 u90 90),(R u20 (R u18 Z866 18) 20),(R u20 (R u18 Z866 18) 20)⟩,⟨(R u7 Z1981 7),(R Z6176 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4704,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5579 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,(R Z6454 u28 28),Z2304,Z2304⟩,⟨Z3456,Z7320,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z392 1),Z5049,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,(R Z5802 u107 107),Z1659,Z1659⟩,⟨Z2634,(R Z6678 u104 104),Z2634,Z2634⟩,⟨Z3725,(R Z7745 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z652,(R Z5321 u90 90),Z652,Z652⟩,⟨Z1827,Z6040,Z1827,Z1827⟩,⟨Z2825,(R (R Z6783 u28 28) u80 80),Z2825,Z2825⟩,(R Z4094 u48 48)⟩,⟨⟨(R Z966 u84 84),(R Z5435 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),Z6222,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6933 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4939 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 Z1353 31),(R Z5619 u107 107),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,(R Z7416 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R Z462 u12 12),Z5216,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨Z2662,Z6718,Z2662,Z2662⟩,⟨Z3805,(R Z7764 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z704 u80 80),(R Z5346 u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1848,Z6094,Z1848,Z1848⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6826,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,(R Z4220 u107 107)⟩,⟨⟨Z1032,Z5469,Z1032,Z1032⟩,⟨Z2141,Z6266,Z2141,Z2141⟩,⟨(R u126 Z3209 126),Z7056,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30478 ok30478)
