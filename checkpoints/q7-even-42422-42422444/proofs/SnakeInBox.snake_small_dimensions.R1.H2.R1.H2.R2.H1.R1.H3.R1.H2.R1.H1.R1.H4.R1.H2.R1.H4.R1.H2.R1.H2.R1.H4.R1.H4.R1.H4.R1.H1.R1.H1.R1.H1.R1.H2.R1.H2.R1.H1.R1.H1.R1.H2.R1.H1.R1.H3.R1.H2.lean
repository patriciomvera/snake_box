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
private def s30422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 123152013983796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1044925281758674980) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 101166210482214) (lf 958549) (lf 958549))) (node (node (lf 614411) (lf 15436177510) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 8265060184905422045248) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 138004682702958) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 8781695132953935151192) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 954865381221548072) (lf 10403111059) (lf 10403111059)) (node (lf 4362592305) (lf 126458467762266) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 8191093033839028895752) (lf 15772442787) (lf 15772442787)) (lf 3244351)) (node (node (lf 14966579351) (lf 8265006130714777223212) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 1130507969470382092) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498763978) (lf 8781695091172493295628) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3408241))) (node (node (node (lf 1138823) (lf 100064618643510) (lf 1138823) (lf 1138823)) (node (lf 3288719403) (lf 7527136373262611120182) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 137999850012710) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 118759604551722) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 918844281857867848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 16442327110) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 1035937872303685672) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 16643981412) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7969786148149640167432) (lf 61029808136231) (lf 61029808136231)) (lf 3408201)) (node (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 127556839309448) (lf 138001058545686) (lf 127556839309448) (lf 127556839309448)) (node (lf 1957999) (lf 7453367393773962166294) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 112159246549068) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176731410598) (lf 8634085132875273601078) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1531287650886656068) (lf 134705744511018) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 2056379) (lf 107764488126532) (lf 2056379) (lf 2056379))) (node (node (lf 1302667) (lf 116558702215196) (lf 1302667) (lf 1302667)) (node (lf 105015911276699) (lf 128656283091016) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832803997) (lf 138004279394384) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 102814874558611) (lf 123152013983784) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 1130494775062216712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274569) (lf 909801896486158344) (lf 7047274569) (lf 7047274569)) (lf 3424597)) (node (node (lf 88858040197222780681601030) (lf 1008906378532012084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 1130494776270176282) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657385143260479568) (lf 8191102056431446442020) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 954848891969896476))) (node (node (node (lf 1122439) (lf 1053965465221333003) (lf 1122439) (lf 1122439)) (node (lf 105564995944592) (lf 112162668904506) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830153878) (lf 138001461477438) (lf 135254830153878) (lf 135254830153878)) (node (lf 1810621) (lf 972885277557702724) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 1053936877918584872) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893667069982) (lf 9150621000632472748108) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338129) (lf 828744803935240200) (lf 6510338129) (lf 6510338129)) (lf 3309873)) (node (node (lf 990895282651873420) (lf 1035922479140732972) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027628456416746422278) (lf 137997836746760) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638249672) (lf 675616915288408076) (lf 15638249672) (lf 15638249672)) (lf 3490145)) (node (node (lf 57727649128487) (lf 954873077803057204) (lf 57727649128487) (lf 57727649128487)) (node (lf 12248998395249496195084) (lf 137999715483684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007267) (lf 101166076264484) (lf 2007267) (lf 2007267)) (lf 1105960)))) (node (node (node (node (lf 548871) (lf 105562444922932) (lf 548871) (lf 548871)) (node (lf 11068532857727317475340) (lf 136347495727156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1071957877524906022) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 15704612970) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8265123235300205346880) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 134702925742142) (lf 123709622493385) (lf 123709622493385)) (lf 3211529)) (node (node (lf 14295474323) (lf 1116994970222805032) (lf 14295474323) (lf 14295474323)) (node (lf 106115691389105) (lf 1035951066443448416) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 828753600028393480) (lf 59930162274341) (lf 59930162274341)) (lf 3408193)) (node (node (lf 794653) (lf 7822320301741961707564) (lf 794653) (lf 794653)) (node (lf 57729259970569) (lf 134699570298892) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 8560027923010472411158) (lf 7315742797) (lf 7315742797)) (lf 3506545))) (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1130531060959739942) (lf 14698586323) (lf 14698586323)) (node (lf 141303956054201) (lf 101166881570864) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7527046280383705464964) (lf 7527091322972686172188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886417590) (lf 9150539933640156676168) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675162) (lf 134705744511046) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927)) (node (node (lf 729097) (lf 981896874993221672) (lf 729097) (lf 729097)) (node (lf 13624713411) (lf 137999045009434) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 882806691161735176) (lf 135805726957799) (lf 135805726957799)) (lf 3375437)) (node (node (lf 55528357437477) (lf 8634085127377715462188) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 134700241305622) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 1044917583901933590) (lf 131407411994831) (lf 131407411994831)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 981901273039798283) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 12214632502) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 1130507971886301232) (lf 14832804037) (lf 14832804037)) (node (lf 2056429) (lf 118759604551750) (lf 2056429) (lf 2056429))) (node (node (lf 1433735) (lf 1116978477548732444) (lf 1433735) (lf 1433735)) (node (lf 1126003273486450842) (lf 8486457149184428113996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12913153249393756454942) (lf 1103512766159634536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408169)) (node (node (lf 120409073868947) (lf 136347495727144) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 134702523547656) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047258185) (lf 1044909887320539144) (lf 7047258185) (lf 7047258185)) (lf 3178841)) (node (node (lf 100617059360931) (lf 1035930175722176564) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478226456770) (lf 138001058578458) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 974947) (lf 101166075953188) (lf 974947) (lf 974947)) (lf 85770967482396))) (node (node (node (lf 2751602697) (lf 15033491552) (lf 2751602697) (lf 2751602697)) (node (lf 3959873587) (lf 8634058113476532584506) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 16845832262) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 1044942872669454404) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 112155286732840) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405471) (lf 1053958868151599188) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942040) (lf 675614716265152520) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473717)) (node (node (lf 516127) (lf 7822239236948668891180) (lf 516127) (lf 516127)) (node (lf 12027736546106338197510) (lf 1103509461182251016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 8560027917512914272268) (lf 1925227) (lf 1925227)) (lf 3424613)) (node (node (lf 57727112224777) (lf 13422362676) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 134702523777060) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 972867685371740196) (lf 2023651) (lf 2023651)) (lf 819749699241558060)))) (node (node (node (node (lf 548883) (lf 123154631229492) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 16643981364) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1130507971215212582) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 972868784883367974) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 774704900767809564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 123158187999296) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454554312) (lf 138001863196740) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178765)) (node (node (lf 14228357266) (lf 981890277923356712) (lf 14228357266) (lf 14228357266)) (node (lf 141300197695665) (lf 126458870415456) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 8191102041038283653128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821)) (node (node (lf 1335331) (lf 918828888695078956) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1130534357749841932) (lf 57730333745161) (lf 57730333745161)) (node (lf 892973) (lf 828759098526138390) (lf 892973) (lf 892973)) (lf 3375481))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 16845832234) (lf 1728707) (lf 1728707)) (node (lf 9445854497302812229816) (lf 972874282441506864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 385055) (lf 9150422815860589019164) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 9150593976835685220424) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 134703731048522) (lf 15101305051) (lf 15101305051)) (lf 3440925)) (node (node (lf 50031738740763) (lf 1117004865827602472) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 134705744666728) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 1044936277747367944) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539277)) (node (node (lf 94569074278532) (lf 1116987273641754668) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 137998776270870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344681134) (lf 6493992588950267789338) (lf 131407344681134) (lf 131407344681134)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 136351656640566) (lf 4362477609) (lf 4362477609)) (node (lf 14967054487) (lf 138000521019440) (lf 14967054487) (lf 14967054487)) (node (lf 2105581) (lf 1071967774337515594) (lf 2105581) (lf 2105581))) (node (node (lf 1695919) (lf 94561490010152) (lf 1695919) (lf 1695919)) (node (lf 12685107357) (lf 8486511192379956658252) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195727) (lf 7231754255613330292744) (lf 123710025195727) (lf 123710025195727)) (lf 3195179)) (node (node (lf 8043618171440365453450) (lf 1117021358502264872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111478853765) (lf 1130507969201946632) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 1044909887320621064) (lf 57731139051561) (lf 57731139051561)) (lf 3473755)) (node (node (lf 1035923583015338118) (lf 900825483422728244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1130514567479771162) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007699) (lf 7010555471708161441828) (lf 1007699) (lf 1007699)) (lf 94560953106443))) (node (node (node (lf 900799099506311300) (lf 136348502524004) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824099) (lf 1053944574500438074) (lf 12550824099) (lf 12550824099)) (node (lf 8120901717) (lf 16845832272) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 118753162035270) (lf 3195139) (lf 3195139))) (node (node (lf 96766755176584) (lf 136347495333928) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015911309471) (lf 128657088397396) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 6375596059) (lf 7084387488397454164012) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1130485979237498892) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609034) (lf 972854491231895564) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359079)) (node (node (lf 58827831877675) (lf 13690830900) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 1103489671851704356) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056403) (lf 101166210170918) (lf 2056403) (lf 2056403)) (lf 918828887084204043)))) (node (node (node (node (lf 1138821) (lf 1138740) (lf 1138821) (lf 1138821)) (node (lf 1062952877965025420) (lf 8486340043499488362550) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448841) (lf 137999849930790) (lf 5436448841) (lf 5436448841)) (node (lf 2023607) (lf 8781695105466144456742) (lf 2023607) (lf 2023607))) (node (node (lf 112710479126669) (lf 10469310492) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841239) (lf 128655746220096) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 1130525565414785092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293453)) (node (node (lf 1237015) (lf 12885426216) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151792) (lf 1117019159478976612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616103) (lf 74771488653320) (lf 61029942616103) (lf 61029942616103)) (lf 3211591)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 1130494776001740822) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 972878684648833046) (lf 15906726093) (lf 15906726093)) (lf 3473785))) (node (node (node (lf 872488965) (lf 1117002668079775816) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 111058929401898) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 104465953243198) (lf 1007707) (lf 1007707))) (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (node (lf 32439015923739) (lf 13422592072) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1103512764146368586) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 85232590957989897477251082) (lf 14227767336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 1130488177992351752) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274597) (lf 7453367386077380771848) (lf 7047274597) (lf 7047274597)) (lf 3260753)) (node (node (lf 94569074278532) (lf 128654404042796) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 1130531059885998102) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449944145) (lf 6494001601647080685604) (lf 7449944145) (lf 7449944145)) (lf 819740903148535836))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 864788446912544912) (lf 8633941019886220738618) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830153938) (lf 1130525564072607792) (lf 135254830153938) (lf 135254830153938)) (node (lf 2007261) (lf 1071975470918910040) (lf 2007261) (lf 2007261))) (node (node (lf 139277) (lf 981879282806915112) (lf 139277) (lf 139277)) (node (lf 1564735) (lf 1053954470105088076) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 5682272789415183171592) (lf 14967070927) (lf 14967070927)) (lf 3457325)) (node (node (lf 156132597514252) (lf 864785690750517292) (lf 156132597514252) (lf 156132597514252)) (node (lf 918844288368394372) (lf 137997836664840) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500509225) (lf 8781695088973470040072) (lf 66527500509225) (lf 66527500509225)) (lf 3277151)) (node (node (lf 26940786663461) (lf 105559827677236) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1130531060154433562) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 792723699739787300) (lf 679987) (lf 679987)) (lf 126453166161960))) (node (node (node (lf 1138699) (lf 1138788) (lf 1138699) (lf 1138699)) (node (lf 169332575739954) (lf 126456320278586) (lf 169332575739954) (lf 169332575739954)) (node (lf 8120901705) (lf 134705074077790) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 8781695125257353756746) (lf 3285391) (lf 3285391))) (node (node (lf 1237139) (lf 100062269456424) (lf 1237139) (lf 1237139)) (node (lf 864796144299262110) (lf 1053962166686482522) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772475619) (lf 7010501413119470108680) (lf 15772475619) (lf 15772475619)) (lf 3440955)) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 137998104870924) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 8560081960708442816524) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3391851)) (node (node (lf 90068884532267569981440010) (lf 1117009263874179124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 134701180911652) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 155653) (lf 11543830572) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1053965465221333044) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103512761596231716) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 972878685722574886) (lf 958517) (lf 958517))) (node (node (lf 1155211) (lf 1117021359509012586) (lf 1155211) (lf 1155211)) (node (lf 65425170161703) (lf 918839883811356736) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 1130511271360757822) (lf 15101272265) (lf 15101272265)) (lf 3514795)) (node (node (lf 12013723795) (lf 981886979388424232) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 9150639022727563657306) (lf 175926223028272) (lf 175926223028272)) (node (lf 1053968771877191842) (lf 8560027915313891016712) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3277119)) (node (node (lf 14966841503) (lf 864785693166534700) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 1130511268005314572) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613)) (lf 3441009))) (node (node (node (lf 1204359) (lf 1116992772206690358) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1130522264866586662) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988130267224) (lf 127555697705002) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 112711552966797) (lf 85768618278940) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 8633995070778330677320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 16844980294) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 188425) (lf 1117002666804314152) (lf 188425) (lf 188425)) (node (lf 5570601027) (lf 128658296356966) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 8560081958509419560968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211)) (node (node (lf 1017911383462019235) (lf 8634058105779951190060) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1044953874296242312) (lf 1103486372377247766) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960551) (lf 882787995705966614) (lf 7449960551) (lf 7449960551)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 1053954470104891403) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 138004682096682) (lf 14295916741) (lf 14295916741)) (node (lf 1007725) (lf 107764488208452) (lf 1007725) (lf 1007725))) (node (node (lf 1433739) (lf 9150566931048665137180) (lf 1433739) (lf 1433739)) (node (lf 1126004373065261234) (lf 136352864600136) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832738461) (lf 134706147213392) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 120407060603027) (lf 15033172008) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 137997836435464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274537) (lf 74772159971336) (lf 7047274537) (lf 7047274537)) (lf 3473749)) (node (node (lf 88859811084653856798556166) (lf 12214255668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 84670650073114) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657385143260479536) (lf 8560036937906308562980) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 954848888546885643))) (node (node (node (lf 1237127) (lf 1053965467436007520) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 135254830104726) (lf 134703329247300) (lf 135254830104726) (lf 135254830104726)) (node (lf 9445858999802391134396) (lf 1044942872669372484) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5435957257) (lf 1116987273641295912) (lf 5435957257) (lf 5435957257)) (node (lf 11732412989545260630046) (lf 128656551526476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288977) (lf 7231799291609604079624) (lf 6510288977) (lf 6510288977)) (lf 3375413)) (node (node (lf 1302559) (lf 11543150636) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1130522262853320712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 6493992581253686394892) (lf 136355080093896) (lf 136355080093896)) (lf 3514795)) (node (node (lf 57727112241161) (lf 981894675969933364) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386380) (lf 1103478676735262756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 972878685588357156) (lf 2007251) (lf 2007251)) (lf 327691)))) (node (node (node (node (lf 286731) (lf 109960223064116) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 819252) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1130500274633703462) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 909818389160575014) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 16644104312) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 138001460625470) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 14295474309) (lf 12482723880) (lf 14295474309) (lf 14295474309)) (node (lf 141300197744825) (lf 1053965465221365856) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280644) (lf 747672309632122888) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473729)) (node (node (lf 6510092317) (lf 8265042159511796252716) (lf 6510092317) (lf 6510092317)) (node (lf 57730333810761) (lf 137998105182220) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 6494001593950499291158) (lf 7315742765) (lf 7315742765)) (lf 3359091))) (node (node (node (lf 1335435) (lf 12482723851) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 918834386253217846) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1130534359494672422) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 972878686393663536) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7527046286980976582794) (lf 7527109337371195686940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 116561655005256) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 138004279394374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162395)) (node (node (lf 1269787) (lf 1008918473160097832) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 138001460928574) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 101164197134344) (lf 131407277777063) (lf 131407277777063)) (lf 3440973)) (node (node (lf 55528894308389) (lf 9150593961442522431532) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 137998776188950) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994799) (lf 909809593470238742) (lf 131407411994799) (lf 131407411994799)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 8634112154473037873206) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 1103489672657010736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 127555697705030) (lf 2056413) (lf 2056413))) (node (node (lf 1695879) (lf 10469802012) (lf 1695879) (lf 1695879)) (node (lf 1126004372998078618) (lf 9150539935839179931724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153249393756454942) (lf 1130534363923857512) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457321)) (node (node (lf 6862900449933387776138) (lf 819240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 101164197568520) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258153) (lf 1071931485487415304) (lf 7047258153) (lf 7047258153)) (lf 3359067)) (node (node (lf 127005875298467) (lf 1053944574500094004) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 1130507970409906202) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 972867685371428900) (lf 974931) (lf 974931)) (lf 1116978478555529244))) (node (node (node (lf 4899282953) (lf 15033171979) (lf 4899282953) (lf 4899282953)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 138002266783818) (lf 6510288981) (lf 6510288981)) (node (lf 141303889002688) (lf 8781695121958818873412) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 9731940489) (lf 119852807651368) (lf 9731940489) (lf 9731940489)) (node (lf 106115691372719) (lf 1117009263874310228) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668572) (lf 8191029983444245594120) (lf 140752589668572) (lf 140752589668572)) (lf 3506485)) (node (node (lf 778271) (lf 8264961094718503436332) (lf 778271) (lf 778271)) (node (lf 1646665) (lf 1130531058946473992) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 828753600296828940) (lf 61030211084331) (lf 61030211084331)) (lf 3457381)) (node (node (lf 57727649128457) (lf 954875276826345524) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 138001058660388) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 1044925280483409956) (lf 2023635) (lf 2023635)) (lf 819749699509993516)))) (node (node (node (node (lf 548899) (lf 136348770959412) (lf 548899) (lf 548899)) (node (lf 846773498580074636) (lf 7527109351664846848054) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130856783569098) (lf 1103489671985922086) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712130743) (lf 1044926379995037734) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017453136398098442) (lf 85765396955164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101717107859607) (lf 1116998268758032448) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 134703328395332) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 14228275332) (lf 1008911876090232872) (lf 14228275332) (lf 14228275332)) (node (lf 869299194305118384) (lf 128657893703776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304034852) (lf 8560036922513145774088) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195205)) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485861384) (lf 1130488178931875862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693645) (lf 7969786155846221561878) (lf 7315693645) (lf 7315693645)) (lf 3408249))) (node (node (node (lf 1597603) (lf 981894675969933323) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 8486457137089800208438) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 138001460477994) (lf 1728659) (lf 1728659)) (node (lf 9187586568371679461560) (lf 8560262124484747264048) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (node (lf 16644571321) (lf 123158724870216) (lf 16644571321) (lf 16644571321)) (node (lf 14832853205) (lf 138002265931850) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 50031738707987) (lf 13690830888) (lf 50031738707987) (lf 50031738707987)) (node (lf 1017928978064244931) (lf 1130480481410842632) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996326) (lf 1071957875511640072) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3178833)) (node (node (lf 11544076450) (lf 11543543852) (lf 11544076450) (lf 11544076450)) (node (lf 99740291233317385855918090) (lf 1130522263792844822) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 828753601236353050) (lf 131407076245678) (lf 131407076245678)) (lf 774704900767711243))) (node (node (node (lf 1351813) (lf 14227767307) (lf 1351813) (lf 1351813)) (node (lf 91880723694654925561987088) (lf 7379562422871689527354) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577667223) (lf 1130514568956166192) (lf 16577667223) (lf 16577667223)) (node (lf 2105565) (lf 118759604551760) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574581133446) (lf 837764092583575592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953559213) (lf 9150593979034708475980) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 630578719320277000) (lf 123710025195679) (lf 123710025195679)) (lf 3244331)) (node (node (lf 8043618172539877081226) (lf 15704342568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289221) (lf 1103489669972656136) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032777) (lf 1071931485487497224) (lf 8121032777) (lf 8121032777)) (lf 3539291)) (node (node (lf 1035927981061849222) (lf 918839882200645684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 137999044706330) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007667) (lf 7231916400593078714404) (lf 1007667) (lf 1007667)) (lf 94567328481320))) (node (node (node (lf 900799099506311300) (lf 136348770959460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824083) (lf 1116994970223149114) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 134704671424600) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 127550328799302) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 426024) (lf 1204243) (lf 1204243)) (node (lf 7084410014100092207262) (lf 136353669906516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 738665108498317320) (lf 6913040483) (lf 6913040483)) (lf 3473719)) (node (node (lf 4228112407) (lf 8043618180232095678508) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1130493675819008012) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 1044912086343565324) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424615)) (node (node (lf 90067113590792198824411146) (lf 1008922871206674484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 828759099599880230) (lf 2056371) (lf 2056371)) (lf 981879282806915079)))) (node (node (node (node (lf 1204357) (lf 918834388602028086) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 8633913996089433210934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223437) (lf 1103492970520854566) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 101166881308714) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 774704901304713244) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388194831515674) (lf 1103512763743715396) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326221)) (node (node (lf 10256632915856606773254) (lf 918844280247222312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231119024) (lf 15435874404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 828759097586614280) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 12013838499) (lf 954857685714108460) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906121) (lf 137998775959574) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 1044936278686892054) (lf 15906726061) (lf 15906726061)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623812) (lf 138002265882666) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 104465953325118) (lf 1007675) (lf 1007675))) (node (node (lf 1302673) (lf 9150485866255372320796) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909034) (lf 9150620998433449492552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1130534361910591562) (lf 15101305037) (lf 15101305037)) (lf 3293473)) (node (node (lf 85232590957989897410068490) (lf 119853479051304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 1103472077786349576) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 882780299124572168) (lf 66527500755045) (lf 66527500755045)) (lf 3342673)) (node (node (lf 11544076420) (lf 136350985551916) (lf 11544076420) (lf 11544076420)) (node (lf 129206509478091) (lf 1103512760656707606) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449944113) (lf 828753601907441700) (lf 7449944113) (lf 7449944113)) (lf 837755301658050588))) (node (node (node (lf 188423) (lf 14630469643) (lf 188423) (lf 188423)) (node (lf 105564995961004) (lf 105565599039546) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060287918230) (lf 1103509463866605616) (lf 122060287918230) (lf 122060287918230)) (node (lf 2007229) (lf 1044957171689521246) (lf 2007229) (lf 2007229))) (node (node (lf 3288473613) (lf 1008900880973791272) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 1117004865827799116) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 6051207670890045292552) (lf 14967070879) (lf 14967070879)) (lf 3506477)) (node (node (lf 10537361549) (lf 954857684640104492) (lf 10537361549) (lf 10537361549)) (node (lf 954873085387358340) (lf 1103492968507588616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 675616912738271244) (lf 136904835915977) (lf 136904835915977)) (lf 3318163)) (node (node (lf 22542605918217) (lf 1035933474257109044) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1130534358689366042) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 7969786163542802956324) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 128649974317067))) (node (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 169332575739940) (lf 128655343566906) (lf 169332575739940) (lf 169332575739940)) (node (lf 12691900407449987481672) (lf 138003608961118) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3318163) (lf 1044953867785797712) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 1035927976698888232) (lf 1269907) (lf 1269907)) (node (lf 864796144030826654) (lf 1117012562409193562) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 738665110377365512) (lf 15504007363) (lf 15504007363)) (lf 3473723)) (node (node (lf 12819095707) (lf 7527136367765052981292) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 1103478675124649996) (lf 57730333745223) (lf 57730333745223)) (node (lf 1126030764565946594) (lf 972878683977744396) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3441003)) (node (node (lf 1417261) (lf 14227767348) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1103503965503078436) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 882806693175001126) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 286725) (lf 286725)) (node (lf 11068532859376786292772) (lf 15033172020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 1130534359360454692) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 999900283486847014) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 1117021359777448042) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 112163071557696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 138001460543550) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 12013756563) (lf 102261292744744) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 128657491050586) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930430971973) (lf 8781388844198808289288) (lf 59930430971973) (lf 59930430971973)) (lf 3309887)) (node (node (lf 999903581552459926) (lf 9150449846254446313516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120437257) (lf 137998105100300) (lf 44535120437257) (lf 44535120437257)) (node (lf 893035) (lf 828752501456273430) (lf 893035) (lf 893035)) (lf 3457393))) (node (node (node (lf 1335431) (lf 981886979388424203) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 8633977046484216512566) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 1130525563401519142) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456441) (lf 882806693846089776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6346382602072256233604) (lf 1116978477548339228) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653868811560468630) (lf 9150503904843137646664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 138003205521478) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 729111) (lf 13422362664) (lf 729111) (lf 729111)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 8781442887394336833544) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 127557845983368) (lf 1130507970141470742) (lf 127557845983368) (lf 127557845983368)) (node (lf 7449960527) (lf 8560172038198548529174) (lf 7449960527) (lf 7449960527)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 1035927976699265078) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832836821) (lf 101166881923120) (lf 14832836821) (lf 14832836821)) (node (lf 208915397509228) (lf 1044942878038360132) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1695883) (lf 1008892085149630492) (lf 1695883) (lf 1695883)) (node (lf 9224227824150620029082) (lf 8265096220299510841420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 138004682096720) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 120409073885339) (lf 126450683117608) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681115941660810297348) (lf 1103478674856214536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 972852292208869384) (lf 66527500754985) (lf 66527500754985)) (lf 3490133)) (node (node (lf 88859811120682653817520134) (lf 864793387331960884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 137999044395034) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657384043480219696) (lf 8781397866791225835556) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 981870486713761803))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 116560715481146) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 16443179078) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 7969903274725300846660) (lf 17249018081) (lf 17249018081))) (node (node (lf 401425) (lf 11543085096) (lf 401425) (lf 401425)) (node (lf 106115691405495) (lf 136353133035596) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 675614715594063880) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391797)) (node (node (lf 253979) (lf 6863008545114027376684) (lf 253979) (lf 253979)) (node (lf 12027736542807803314182) (lf 1103503963624030216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093896) (lf 828752500785184780) (lf 136355080093896) (lf 136355080093896)) (lf 3375461)) (node (node (lf 26940786647049) (lf 1008916274136809524) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124496039062568972) (lf 792723702625468452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 1044936279626416164) (lf 2007219) (lf 2007219)) (lf 1138728)))) (node (node (node (node (lf 548875) (lf 119852807651339) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 15435874356) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 134702523793446) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8560199068592405823526) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 1008911876358930496) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026697) (lf 1130525565012131902) (lf 136903762026697) (lf 136903762026697)) (lf 3293449)) (node (node (lf 10470178948) (lf 918839882200645672) (lf 10470178948) (lf 10470178948)) (node (lf 141300197744817) (lf 1117015860944076896) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280612) (lf 747672310303211528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 794689) (lf 109962706092076) (lf 794689) (lf 794689)) (node (lf 48933703852041) (lf 1130525561656688652) (lf 48933703852041) (lf 48933703852041)) (node (lf 893029) (lf 828753600967917590) (lf 893029) (lf 893029)) (lf 3391859))) (node (node (node (lf 1597579) (lf 12483387450) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 8486421108292781178934) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 134701985955882) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360920) (lf 1044936280431722544) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 253969) (lf 8043618171436002656284) (lf 253969) (lf 253969)) (node (lf 136352328261814) (lf 9150566955237920948296) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 134706147213382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 32437539397651) (lf 112156897542184) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 16845283398) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365787996386) (lf 101164197216264) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3457357)) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1130514567211335702) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407344877774) (lf 972859988790345750) (lf 131407344877774) (lf 131407344877774)) (lf 3506557))) (node (node (node (lf 1155205) (lf 1117009265149542484) (lf 1155205) (lf 1155205)) (node (lf 4362477613) (lf 126456051843126) (lf 4362477613) (lf 4362477613)) (node (lf 14967054547) (lf 1130511270421233712) (lf 14967054547) (lf 14967054547)) (node (lf 2056381) (lf 130854232637510) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 128653330300956) (lf 1433759) (lf 1433759)) (node (lf 12953559227) (lf 116561923440716) (lf 12953559227) (lf 12953559227)) (node (lf 1576312102422429726) (lf 5534653800828964536328) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522857)) (node (node (lf 8043492070650799079562) (lf 1117019159478976552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 138001058430984) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 909801896888844296) (lf 66527500738633) (lf 66527500738633)) (lf 3391835)) (node (node (lf 127005875364007) (lf 1116994970222805044) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 1130511268944838682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 1044925280483098660) (lf 974899) (lf 974899)) (lf 1116978478823964700))) (node (node (node (lf 79791760605864921497911300) (lf 128649974808587) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388643) (lf 8634085135074296856634) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 16443179088) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 1044946171204288582) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 123151745187880) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 14227898452) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668568) (lf 6051225685288554807304) (lf 140752589668568) (lf 140752589668568)) (lf 3522869)) (node (node (lf 2080595991) (lf 819749696892747820) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1103512759717183496) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801067) (lf 101164465340428) (lf 61030076801067) (lf 61030076801067)) (lf 3506533)) (node (node (lf 10920940892388331929636) (lf 1035940071326974004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130305886822541) (lf 1103486373316771876) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 8560289139485441769508) (lf 2023603) (lf 2023603)) (lf 900814492534374444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877965025444) (lf 8043618185729653817398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465225) (lf 1130511269750145062) (lf 5436465225) (lf 5436465225)) (node (lf 2023655) (lf 8781623047872106397734) (lf 2023655) (lf 2023655))) (node (node (lf 112709673787525) (lf 954848888546983964) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669463) (lf 12885721152) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 107760394567748) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 116558702723204) (lf 105559827677224) (lf 116558702723204) (lf 116558702723204)) (node (lf 9445602264933595545776) (lf 136354475212896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 2885984291) (lf 8633995055385167888428) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906181) (lf 1103472078725873686) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693613) (lf 101165136658454) (lf 7315693613) (lf 7315693613)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 1008916276754251848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 8634031089679745056822) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 138001863180330) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 8781623053369664536624) (lf 2056315) (lf 2056315))) (node (node (lf 81605370723245044590002182) (lf 8043645193033766928412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 1053952271081832520) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1130525565817438282) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 116554944118824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1103464381204840456) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 855758700689211400) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211601)) (node (node (lf 94569074278532) (lf 126455380754476) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 1130525562327777302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 84667764391962) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 85770967089180))) (node (node (node (lf 1613957) (lf 1008926169741606923) (lf 1613957) (lf 1613957)) (node (lf 106114751783085) (lf 8043645209526441345082) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005335) (lf 134701986218032) (lf 14967005335) (lf 14967005335)) (node (lf 2105533) (lf 127555697705040) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 864785690750451752) (lf 1187857) (lf 1187857)) (node (lf 12953559197) (lf 123158993305676) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 7453115184498247565320) (lf 15101321423) (lf 15101321423)) (lf 3309867)) (node (node (lf 1286173) (lf 16643981352) (lf 1286173) (lf 1286173)) (node (lf 954875284611965122) (lf 1130511267736879112) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8121032745) (lf 8560262102494514708488) (lf 8121032745) (lf 8121032745)) (lf 3162463)) (node (node (lf 1035927981531652230) (lf 954868679756480564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 1130522264061280282) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 792723699068698660) (lf 811091) (lf 811091)) (lf 112155286634507))) (node (node (node (lf 109960357789828) (lf 1106020) (lf 109960357789828) (lf 109960357789828)) (node (lf 837769598262853778) (lf 12483067962) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288969) (lf 118759604838488) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1044953867785797702) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 837769590141796392) (lf 1812127763) (lf 1812127763)) (node (lf 864796144299327662) (lf 8634085152666482901082) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181475939) (lf 6493992579054663139336) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 6375596055) (lf 837764095402262572) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1103473177566429196) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288167125515646877738) (lf 828759097855049740) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383)) (node (node (lf 90068884478223274941366282) (lf 116554944118836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 134701180829732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795)) (lf 981879282806915083)))) (node (node (node (node (lf 1335429) (lf 954863185621057590) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 102266795671606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 1130514568285077542) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543863466164312) (lf 972874282441244714) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 95118293049477) (lf 8043555121041219354652) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642742935) (lf 7822338331533634011208) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 1130534361507938372) (lf 122610379350171) (lf 122610379350171)) (lf 3162383)) (node (node (lf 12282159251) (lf 954873077803057192) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620096901296) (lf 1117021358502264932) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808365639) (lf 7010555456314998652936) (lf 61029808365639) (lf 61029808365639)) (lf 3293511)) (node (node (lf 15235063971) (lf 8634031084182186917932) (lf 15235063971) (lf 15235063971)) (node (lf 127557845983428) (lf 1130500273559961622) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906480301) (lf 1071957876451164182) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 13422911560) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 1008906378800791606) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650886656082) (lf 16844980266) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2056427) (lf 972881985465417790) (lf 2056427) (lf 2056427))) (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957909018) (lf 126457259802696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 138003608223824) (lf 15101304989) (lf 15101304989)) (lf 3309861)) (node (node (lf 102815008792731) (lf 1117012562409111592) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 1130493675550572552) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 7969876220142187741192) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)) (node (node (lf 1368103) (lf 837769590141796404) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1130534358420930582) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449747505) (lf 747687703466000420) (lf 7449747505) (lf 7449747505)) (lf 900805692213133323))) (node (node (node (lf 319495) (lf 123152013983755) (lf 319495) (lf 319495)) (node (lf 97318457409680) (lf 8633977048683239768122) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568621060246) (lf 1130534360165761072) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1941725) (lf 1071984267011932264) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 94564711235624) (lf 5435957261) (lf 5435957261)) (node (lf 96111964126363120197550110) (lf 13691027532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 6124994647185017716744) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 121506572230797) (lf 981879282806980652) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 1130514566271811592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093896) (lf 7231799293808627335180) (lf 136355080093896) (lf 136355080093896)) (lf 3408225)) (node (node (lf 57727112241189) (lf 12885426228) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1103473179177041956) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 8560081973902582349860) (lf 2023669) (lf 2023669)) (lf 136348502523944))) (node (node (node (lf 221195) (lf 15436144742) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 134705745166440) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 1071975465952673872) (lf 3350935) (lf 3350935))) (node (node (lf 1466515) (lf 1053942375476805672) (lf 1466515) (lf 1466515)) (node (lf 860289795624386718) (lf 14630551642) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 738665111048454152) (lf 15504007331) (lf 15504007331)) (lf 3506491)) (node (node (lf 14966579355) (lf 7822284272944942678060) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1130500272888872972) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764565946570) (lf 1044936278015803404) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3457387)) (node (node (lf 26941055131685) (lf 1053962166686400564) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130525563267301412) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 101166210400294) (lf 991349) (lf 991349)) (lf 1053936877918584843))))) (node (node (node (node (node (lf 548869) (lf 100064618266676) (lf 548869) (lf 548869)) (node (lf 11068532859376786292748) (lf 126450683117620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 137999849701414) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 1044936279760633894) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 15704342539) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 116561118134336) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 1130514569895690302) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 14161240211) (lf 1053944574500093992) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421873) (lf 136354072559706) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731139018789) (lf 6494001586253917896712) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 532509) (lf 105564659515436) (lf 532509) (lf 532509)) (node (lf 48933166948361) (lf 1130514566540247052) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 7969732112650693017622) (lf 7315742821) (lf 7315742821)) (lf 3482023))) (node (node (node (lf 1597575) (lf 1008908577555300359) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 1103509463195516966) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 101166881488944) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7526974222789667537028) (lf 10469408796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 138003608223814) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326223)) (node (node (lf 5972877321) (lf 954875276826345512) (lf 5972877321) (lf 5972877321)) (node (lf 5570617411) (lf 136355146301546) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 855785093397463048) (lf 128108608643239) (lf 128108608643239)) (lf 3260747)) (node (node (lf 29140078370853) (lf 1008900881242652716) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1130511268676403222) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 82468741365782) (lf 7449960495) (lf 7449960495)) (lf 3416479))) (node (node (node (lf 1122437) (lf 13690830859) (lf 1122437) (lf 1122437)) (node (lf 4362477615) (lf 1053942375477182518) (lf 4362477615) (lf 4362477615)) (node (lf 14564368581) (lf 138001058758704) (lf 14564368581) (lf 14564368581)) (node (lf 2105595) (lf 12348686406) (lf 2105595) (lf 2105595))) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (node (lf 1126004373065261210) (lf 954875277900152908) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332690034767) (lf 1130534363252768862) (lf 53332690034767) (lf 53332690034767)) (lf 3326247)) (node (node (lf 120409073901723) (lf 128649974808616) (lf 120409073901723) (lf 120409073901723)) (node (lf 112713432342723) (lf 1130500272620437512) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032805) (lf 999873890375745544) (lf 8121032805) (lf 8121032805)) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 981886979388424244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 1130500273828397082) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007735) (lf 792723697592254500) (lf 1007735) (lf 1007735)) (lf 1008892084880637963))) (node (node (node (lf 1122313) (lf 1117015862219309152) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 8265123232001670463546) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 12349038662) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 972885277557784644) (lf 17249018049) (lf 17249018049))) (node (node (lf 663569) (lf 105557411659816) (lf 663569) (lf 663569)) (node (lf 106115691405487) (lf 123159530176596) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958095064) (lf 7453160220494521352200) (lf 123709958095064) (lf 123709958095064)) (lf 3424565)) (node (node (lf 253975) (lf 7527091331768779194412) (lf 253975) (lf 253975)) (node (lf 12027736546106405347334) (lf 1130525561388253192) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644907208) (lf 7969732107153134878732) (lf 16644907208) (lf 16644907208)) (lf 3391845)) (node (node (lf 57727649128485) (lf 1117002666804314164) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124497688531337228) (lf 1130500274499485732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056439) (lf 7969876235535350530084) (lf 2056439) (lf 2056439)) (lf 94567328546860)))) (node (node (node (node (lf 286739) (lf 123154362794036) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 15704342580) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 138001058676774) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 8781559997477323096102) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 8634085138372831739968) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 1130534361105285182) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 116558702723204) (lf 954868679756480552) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115557171377) (lf 15033204832) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 7969741112153366380552) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3547567)) (node (node (lf 10625756967207314882576) (lf 8265060173910305767468) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 57729796874249) (lf 1103512759985618956) (lf 57729796874249) (lf 57729796874249)) (node (lf 893005) (lf 7969741119849947774998) (lf 893005) (lf 893005)) (lf 3252619))) (node (node (node (lf 1335443) (lf 900825487650652224) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 138000520839210) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812360888) (lf 1071957878195994672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 253959) (lf 8264979100320919928860) (lf 253959) (lf 253959)) (node (lf 16644513974) (lf 119860189937736) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 138004682096710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277083)) (node (node (lf 50031738724379) (lf 1035940071326973992) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 138002266234954) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 972878683709308936) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490125)) (node (node (lf 88255274378863047984037892) (lf 1053936877919043628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 134700241387542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407344877742) (lf 1044917583902015510) (lf 131407344877742) (lf 131407344877742)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 14227767303) (lf 11074117765) (lf 11074117765)) (node (lf 3288702993) (lf 128655075131446) (lf 3288702993) (lf 3288702993)) (node (lf 14564352151) (lf 134701986136112) (lf 14564352151) (lf 14564352151)) (node (lf 2105589) (lf 1044946176573243466) (lf 2105589) (lf 2105589))) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 12685107373) (lf 1008918473428697164) (lf 12685107373) (lf 12685107373)) (node (lf 15101321435) (lf 7010393326728413020168) (lf 15101321435) (lf 15101321435)) (lf 3162411)) (node (node (lf 8043618172539944263818) (lf 15435874344) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112713432342661) (lf 1103486371437723656) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738601) (lf 972852292208951304) (lf 66527500738601) (lf 66527500738601)) (lf 3440987)) (node (node (lf 819750800901554310) (lf 12482723892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 137999044624410) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1007715) (lf 828759099465662500) (lf 1007715) (lf 1007715)) (lf 10469212171))) (node (node (node (lf 79174032212100) (lf 128652189450340) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388627) (lf 123157785346106) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 12349038672) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 1071967769371164742) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 6711312424) (lf 11879456905) (lf 11879456905)) (node (lf 105015911309487) (lf 126458065109076) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589652184) (lf 693629114103578632) (lf 140752589652184) (lf 140752589652184)) (lf 3359031)) (node (node (lf 4228112411) (lf 100067101294636) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 909804095509184524) (lf 61030076604459) (lf 61030076604459)) (lf 3539301)) (node (node (lf 10920940892388331913224) (lf 1117004865827602484) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062970472097464516) (lf 1130507971080994852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056419) (lf 8781695104366632828964) (lf 2056419) (lf 2056419)) (lf 900814492802809900)))) (node (node (node (node (lf 1106053) (lf 425995) (lf 1106053) (lf 1106053)) (node (lf 1062946280693858444) (lf 837769592960401462) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 134701315047462) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 8560289140584953397286) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 85768618180636) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642841255) (lf 126456722931776) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 138001863278660) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 14228357252) (lf 1116998268757737512) (lf 14228357252) (lf 14228357252)) (node (lf 1153027620231151800) (lf 1053968763756265572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 855758700152176648) (lf 61029942616135) (lf 61029942616135)) (lf 3162439)) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 1130493676490096662) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 101165136740374) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 1089541) (lf 109957874253835) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 16844898346) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 8781695110963702595632) (lf 1007723) (lf 1007723))) (node (node (lf 1187979) (lf 864776897073512476) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 1117002666804543560) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 1103509465611436106) (lf 14832853149) (lf 14832853149)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505150531) (lf 1130485978969063432) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 882780298453483528) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 11074289796) (lf 9150638997438796218412) (lf 11074289796) (lf 11074289796)) (node (lf 113813212455107) (lf 1103509462121775126) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449976913) (lf 1044936278955327514) (lf 7449976913) (lf 7449976913)) (lf 85765396856843))) (node (node (node (lf 13221798021) (lf 119853479051275) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766673) (lf 864793389747929146) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716375) (lf 138000521101360) (lf 16577716375) (lf 16577716375)) (node (lf 2007277) (lf 1044953873154637912) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 954857684640038952) (lf 1140957193) (lf 1140957193)) (node (lf 12684992669) (lf 1035940071327170636) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 630578719991365640) (lf 15101321375) (lf 15101321375)) (lf 3440941)) (node (node (lf 1946378253) (lf 837764092583641132) (lf 1946378253) (lf 1946378253)) (node (lf 7822338331541218279556) (lf 134699301781512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047028777) (lf 8560289124092278980616) (lf 7047028777) (lf 7047028777)) (lf 3244383)) (node (node (lf 8486322024707295297670) (lf 1008911876090232884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1130525562596212762) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7453277329477995986980) (lf 811059) (lf 811059)) (lf 9328951336))) (node (node (node (lf 109960827576454) (lf 819211) (lf 109960827576454) (lf 109960827576454)) (node (lf 1387172460461703204) (lf 8634112156672061128762) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120967257) (lf 138003206307928) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 1071984262045827142) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 918834384642424872) (lf 5570256915) (lf 5570256915)) (node (lf 864796144299327646) (lf 123159932829786) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 828752500516749320) (lf 7181492323) (lf 7181492323)) (lf 3391803)) (node (node (lf 6375858207) (lf 8633913990591875072044) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1130494775330652172) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407546245347) (lf 7969786150348663422988) (lf 131407546245347) (lf 131407546245347)) (lf 3359083)) (node (node (lf 90068884532267570048622602) (lf 1035944469373550644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1130514568150859812) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8560081975002093977638) (lf 1859763) (lf 1859763)) (lf 1008900883591462956)))) (node (node (node (node (lf 1597573) (lf 1008906378532012043) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 134701315129382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 1044931877552914474) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112710479093893) (lf 774704904525938716) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 8265060189303468556360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 138002265882694) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 12282224791) (lf 109957874253864) (lf 12282224791) (lf 12282224791)) (node (lf 1597507) (lf 15704342628) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 792708305905909768) (lf 65428391780423) (lf 65428391780423)) (lf 3342663)) (node (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 118760746287240) (lf 134702523662358) (lf 118760746287240) (lf 118760746287240)) (node (lf 130307833036972) (lf 882787995034877974) (lf 130307833036972) (lf 130307833036972)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 981896874993221643) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 8486511180285328752694) (lf 16040583343) (lf 16040583343)) (node (lf 1531287650685304900) (lf 138003608223786) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056411) (lf 1044939579503476798) (lf 2056411) (lf 2056411))) (node (node (lf 1695889) (lf 918820092602056732) (lf 1695889) (lf 1695889)) (node (lf 11585104749883086422042) (lf 9150639012831959007304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 134705744511056) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 120407194837147) (lf 14630469672) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032807) (lf 8560172030501967134728) (lf 8121032807) (lf 8121032807)) (lf 3391829)) (node (node (lf 56628540153895) (lf 954863182198259764) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 1130493676758532122) (lf 129206375243971) (lf 129206375243971)) (node (lf 7047094321) (lf 7969741127546529169444) (lf 7047094321) (lf 7047094321)) (lf 918820090991050763))) (node (node (node (lf 581639) (lf 1053965467167572064) (lf 581639) (lf 581639)) (node (lf 105564995960976) (lf 109963645616186) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254427451542) (lf 134702926594110) (lf 135254427451542) (lf 135254427451542)) (node (lf 1941693) (lf 107757508804676) (lf 1941693) (lf 1941693))) (node (node (lf 139273) (lf 1035922479140667432) (lf 139273) (lf 139273)) (node (lf 11732417495893935505438) (lf 8634112166567665778764) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 6493929528659879837704) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 14832345229) (lf 1008900880973856812) (lf 14832345229) (lf 14832345229)) (node (lf 954875284611965060) (lf 134699301863432) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16644907238) (lf 7453160222693544607756) (lf 16644907238) (lf 16644907238)) (lf 3440993)) (node (node (lf 26940786663433) (lf 918844280247222324) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531386436) (lf 1130494776941264932) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 8781442902787499622436) (lf 2056437) (lf 2056437)) (lf 136348770959400))) (node (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 34638307680295) (lf 109964048269376) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 127555697860712) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 1071984262045827152) (lf 3449251) (lf 3449251))) (node (node (lf 1728659) (lf 12214255656) (lf 1728659) (lf 1728659)) (node (lf 1581121) (lf 8634112174264247173210) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 7969732104954111623176) (lf 15772442819) (lf 15772442819)) (lf 3522875)) (node (node (lf 12819095703) (lf 8043645201829859950636) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 134702523580428) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126029664987136202) (lf 7969876222341210996748) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3285391)) (node (node (lf 26941055131661) (lf 14630469684) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1103509463061299236) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 909828290939273254) (lf 958565) (lf 958565)) (lf 1116987274648551468))))))
set_option maxRecDepth 524288 in
private def p30422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7945a64f4b8c9a192411d82150c823d2417e828d053a2e827a4c02f1e5e00cc31f863d019e060c0bf83d3173a2e5c5c98bad176a07f42b7849713453c7e78f8b9a8fe71934324821505ee1fcc14688e51e8e3c8c6184ef58c9a191c32080bb1de93d1e31e89529e4719040f8890a8fe700bc7978033003a1934324823b01060854320863f0c7a0bd478082fd05fe02a405280cf02c6060c0bf83d502aa0f4c7918b9d17362ed45cb8b93175a089c03f80e50816125c0fe87f30dbd3c8e02d8f1f1e463d06116807f18a62fdc65a81fd01ca102c36f4f238c7a15bc4a94f1f985e2f1461f8c3b01ca089c03e80f51e27102c24b800885ef19343248f2305ee08546028f0319013c2e28a83689e071904184828d05e9301617b8c051e823c2c6158f0303b63d22781cf1305ee3014615819300ba3d040418f0b0c823d1c62e8237188601fc1148f4b1e3e0bf417c827d06120704361878f1e061a8406983f701693c7e621822900fe01743208183198e3c1405a86a10cee1b0c787827d1e3d3d2e7a08f0b01be3d265b780451d613c7e78f82f49e8f0bdc791864d0c923d1612182149e4f088c02e8641016a1b7c35082ff0cee0bd4361827d03810bde7a08f0b1e4607ec320820b009e310c62e807f04420bdc0638163030605fc6638bbd1e0a016c07280b50d4219dc3618f4518563c9c36f8f0f05fe09f417a4f2783be3c9a792cf250d7d3d167a08f37809e3cb60cc81b685ef3cdc06482f71e8a2dba17bcf3701923cb409182f69e8b3d040278f0b00dd3d0e3cf86be9e6f3d04791820b009e3c2c32686470c820be418e8f371d622dba7a0cf231e7e1934324821b1e8205fc5de81231e853d067918f3f046e19047a04f4396de3b560298ed49e833c7c17c4f3f8c9a192410c4f0b9e4619343248641017602f417c825704323c8c32080bb017a0be412b8c5d05fe3c0405f80b703f61934323863f0c7a026c07583cf198a0c745b78cbb1e260a3402c80811856088c0ef8f0a9e7b1e7c38b4f3b87f6017c0b880b50d423ce633b871b06c11c9e35686798f421a7a004c1370d5a1abc33986790d3e1c9c05a8009075d3c8e7918c809e531abc3bf87269def193432386411ded053e042814e9e133c240ab808317213c0e2f985e700c601941518f029e473c8c03080c91e713c8e3208f291e46317418482f901760962791cc431e4607f460281ff17223ca47998f3996de3cde79b817f1e693cde32082fd051e3cd60918bbc9e67013c798c0eb00dd3cbe0bd8eee9e533c8c62180bd019a08dc62e81fd03fe30145c8804f1e523c9c796c123177a3cae07c81209e5302f46218f23046e31740fe8c0503fe2e441478bbd009e048c793c06f16dd3c963cf86869e473c94640830918ba3c744728641036630140ec8c2b1e460a3417e4f259e3a190417c8f2391ca08ec11b8c2b18ba07640d98c049e431ec43c54f1f8612320275dc0871d753c762f885e7030605fc2314f1b808a01ba3bcc7a70ef13c6614781209e2f1b1405a867b0d493c36320863f1e1906ce0d9801d03753c561cb8efa9e27058c320863f02ca059c5ed8bbd1e23021478640af816202bc787c19703810bde17b8bbc9e1b04040a946df84a602d436f879f0d393c2e07482530dbe19bc34e80b507f632ba784c15502ae2e44783c04d01493c162038cae9e07190406380c905f93c063208eff817602f417e4efd8332073a77dc06100e93be622381128f0b170c340c6810f093bde05e80ef1deb0c7417c4ef3803e00cc0d847a38f461912778c0ef04b93bbe320863f1ddb02140a942f7851e320217ac2f7019a0bd2770c607069a12fc2254e9b9dc21bd23cdc607090218c20cfc19f034217ea341c2d51d35188621e87450c421a0c3cd4eeb81320fd2774c7930dcb1e9c3724ee784860c0a772c6130c0a199c15386309dc73af401a46ef8f621bba770c7b10dc53afe13c86e78c8a3afc3734edf8bfa18823a0c7970e813b7631584ee8e971ec43a542c78c820b1a358c6b11db71e5c3734ed9805e00c42814e9b898602640b046858bde178474d467f85aa198a191c6450f461ea4342867f0e961dc43b484990a1614342e583230086148c0c98421084a0d0400a87110f3e19b276bc599096a0f041f7475f89ca1e543cb875e9dab0184077806e9da701841cd80749da303f40864ae181f2043256bcad70a72151c5704ad795b614fc56b437b86f6353c1bb8d4486f70e2c6a8837b1a853b3e086802f036d3b3633285668593190416782c89d9719041644ec9817602fc26e4ec78c2218ca762c2d30cc50e2e1c583751a913b0e06280cb00693b0632287691d7f1e5c3d44ebd833606742fd4ebb881a0f4a75cc6110c593ade20880d29d6b12ec1f84eb38c1e18ca758c06100dd1d563cf87549d5f12ec1fa4ead8c7a190453d4eab80c203bc0394ea980c23a9e1cc80729d4b107c38b879f0e653a8e11c85b288c311842f5845a9d432d7424b8b668e13191418187a50f4e1c2274fc59d0be2178c74ec4c305ae198a74dc2d51d33130c3314e97893219143a58e958f621e8a749c5fd0c3e1434748c7930ecf1e9c3b34e8f8c8a1b643c387aa9d1b18e41d4849a9d17041c0a64e898bfa182c310442d885610b401a4e878c7609a416d82ba9d0b163c1ef4e83837e07b230ec5fd0c392b4e20c841d15a5) (ReplayFast.packedGroup 6 0x2c4c2708bd29f8b3d1c32586470c7a13a42418077167201ac5604fc38b622ef2310c5fd084211c43104fc1846a3bf27bec2af062d1bd675686f51ef93efe017801b036d19de33b8c0a8e9b1e9c3a646f584d218f450786031e8e18d415e86f50f621b8c31e8a0f04ee06ac58f4fbd84a20c0a3cac7970f293eee5e58be717493ee67838b929f6f2f9c5e4473f8f4e1cfa7dac60304ce09e27d9c0ef11393ec61e98c869f570bfc7d58eac9f5f18f43208fab14b13eb61848bc89f5718f47be82db15313ea67a88fa78a2a16b2793c26704ed3c766438405191d2f9e0bc8be6988f021431f864101f6056c0a84beb978a15bc5e841bb97d60bdc0dd8c469def02ec77b4beb837608fc78e88e5181e07640ef8beb169a01247934ea19d422ce278ec641047e3c7417e829d0bce17c42318fa58c7a2f7e20885b08fe708841118c0682eb104426e411b80b630fc3f98175023506ee12181bb0cee08fc4728fa5051a3d345a081e503662f7a7d2c1bb048619dc11f863d0c823e867d082fc9f1f19040bf828f05f93e2e11f8f858c7a16c2783c0fb1e5d330605d80c11e0d06ee0dd8cc1047e3d360238f2780c218f403780bf0b6106ee7a68cc101ca06ec00d8f2f1e263c647c28f2700a63e3a0ddcf8b03763c66031817f1e3106ee7c58f2f1e2633040728f4d1f0a3c9c0dd8f8e9f4718f42d74f859f2a2d0a793c23f0c7a065c7c28f269f17330411f863d1f163e8606785b09f1700bc660823f01ca3d34111805d0c7a190417c82ff03623e3c3e886df1f0b0fdc2d84f4d998208fc320816305fa0a3c780cf831e9933063378cc11e02058c7c1c0fb1ddd3dfe0b38bac9e0301840b18f0100363c647a64f0180c23d341478f0100dd3306337816319823d34777802f003606c47c788e49e9b059c0b28b92998319bc0b18be702ca2ce40ef88e497e7058c0b28167178a2f9c5cd466f848619ba5b9c1f5016a19e4368466f85ee19dc02e822701ca3d347d08f83010202d434e866f0d22330401b80450092012c79f8f7f11ca07645b98bf307b602427bfcf8b1efe2de2660c5e71e9a0bdc61180610be201d4660839b08bd3e0e7a680610cee19cc17b864b0c9218fc31e85ef0bce14d47c18f85010e0f4c1e7801f06523cc41fa4f858b7a32ca769c0491da53e0e030864b0c92190431f863d017e031406780d100de0bf417c801f008a012402582a71e7e0fd42af83d11f0a3e0c4da4fa187fe3e5e2048ca29e9b0bdc33b8c231f2e3d327ccc12317253e5e7cc8f971f3f10247cd4f9d82462eb27cdc12317553e6603f8f949f2f077c0728f231f2b048c5cd4f238c7a065c7938f2312a53e4e0cb8521038d3d4e7a98f0e9f2303d47a74f839f062fda7c7c1d903be2cf27c5c20303fe2f82345c78f0d153cae0318f2a8cef19dc611c06302fe0a3c79546778ce63e2c6118b9902ce19da7c5c07f180d308e06a80e1168201847c546778ce62e6402d82f71f1a089c05a86a10cee1c6c6114c2984fa3d3a611c05b1f1a048c0928b41184601840238075072e0e6c60c8c1518520c8428b83689f1b102460c4f4f80b63d3a7c5c0e101b62d0478d8b769f1303a405a4f878f621bd2660c5bd0b7633027c2c5190a4232aa7c1c1fd18753e0606782fc9eff07f45b94f7d8c7a293a7bdcc1d0a42327a349c7a10d253de613e8f0e9eef2f042908bce9d2b176c3228e950f153c8628685db1e421d927bac5a316093dce02780a49ee301fc02e81971ea207d4360c6c10f421b427a9cf530d853dbe02e8f509edb05940ab80b5011e3dae34e879f0d213da6041804501493d9e3208a789ecb018c02380709e3f10142048c9e8cfb1c7c05a867d0d4d19ee35f86c50cde19ec343871d1e3d3d8e33b8f618d4202d27afc5bd18793d7605a869d0d4219bc33b86870e363c7e78f806c9eb702d41b186a11eb31e3c38d4f5780ba017c60c4f55844e16f46108ca31ea21024362867b0e3a0d9a7a8c19703853d262908f41864a0da2786c40918a13bd62b78325092e0ed25f3c0851e191fce07980f51e5e2f12339c2f70fe619cc11d80650c9a191c320831d05ea0be414e80bb17423d4444ec04700dd19ce79f823b00ca193432586410c7e18f414682f51e020bf40e782ff0182033c0b1818302f600740198191033205841e98f490ce62f1c5be8be7185e31646298157092e080444e467380b63d5477a867303fa07fc5b94ef580b62fdc77a8f409eab193432581610c7e2de45f08bc5187630fc1018157092e22727a4c17f01823d245cd4f538f1e1a827a8c12316991fce79b87f29e9f02d435086770d52046a7a6c5bd16c11b8633d86e09e9716f45e94f2982da05c45da4f1f800e0d8a789c07d00fe2f123f9c23b0c9a191c32087f305f20bf4146831c8fe705fc05d87f3173a048c5a3804517fb019403747f385ee08ec3f9806517fa311e2de8c7097fb0a340e747f38c9a1924041821505ee18fc31e801d005e00cc79787f3188e02ec0678163030602a405283d307aa05545fe817f1e3d2ff60178f2f03220074032807f045a3d2c02d8bfd1dea2f1c62c8c5301ea102c24b856f07663ca409b46af8efe1aba77ac1e503fa19cc0378b5c8ce708b403f84050ade07d436886730d3e039405a4bfd97ce2efc5fe8bf701ea03947894c478476019432082fd051a3bd40378beb188e)) (q (ReplayFast.packedGroup 6 0x8ac15b8011002604ec1d681f89f5f3fd478986df185e08ac0b18059016a1a8c3bf87031fea1b7c5e3840b02c6033c06680c701823ebc62c8181173b048c5ce4faf985e08ac15b863f0c7a190453582e3092e09f462983d30066073a7aec0591eb93bf633e8366993b0adc52d4c8186c20dcc64e4bf79f222e6a5f0cc331fea3c4c06780c100b218fc31e803b032a00540fa831f0ade3ec236fc40b019e0334060864d0c7e191c324863d0b6219cc18c90070dbe0c041288c8f186631845f0803303320f4c10a8c870ade23825f0c40b019a031c0e782931fd91b7e20580cf0c7a03342d886730c8e193418c90071e0a3fd432486411dfa1b7c5ed8c4312e208540cc840b019a031c0e78c8105263cd236fcff508163c4c0b180cf019a031c06080590c7e18f480586df03ca40340e78be11f5e00cc0cc856f17ed40367fa8f1302c6016480580b50d461dfc381827d05c13bf67fa840b1e26058c02c8c8f20163bf436f500b8c7a169454c50078496093448c4efd83ca3bf47f6c12317493c7e78f8caf080232ea7eecc8d03022e92784c69d016925c618082b712e13bf65f78c6105263bf2782cff1044a30ca205c0cf019a18f42d8840a97333c4c5e281971e2d102e5cc817f08161c06380823104663042380cc2b045e323a205c0df173205fc380840b1856323c6638c431fea2f6c03e816300b23c1405a869f0f421b4435680cf0176030431f863d056e065c0f981fb1e1204d409c8011092e32ec1e98caf065232741b98f3b1989102e06f8b9902fe1c047fa840b184a32345eb8c3f056e3f742048ca69fbb30fc0cb8ff517ae01f40b180cf0182016431f863d016a1a7c35087a10f1e1b4438d81f90ade32d41e98ca7063e0ca42908fed1931102e20580df1fea058c06780c100b218fc31e8fdd098e3c4c5f580b507a61a847bb8bcf063e0ca43c78bcd0e363fb27eec40b01be058c02c807d016a1a843c7871b1fba401c351877f0eb2402c24b8c3aa017058c26650098c7e30ec24b8b00a00f033c06080590c7e18f41e9831f065230d46039003186d3f7606f85ef0bce14d47ee50038a423fb27eec7011732191c32584eb0c7a030431f80cf02fe102c0b1805900fa02d4351877f0e063f741e783d50d3a1e7c399864120060adc53c8a6f09c2328c802c5211841400e6458c8509c20de420f4fdd82c618fc31e8fc32006321a7e1c63f0c6a18f432082b714d60b8c53d8497092a15b42b58c1d165e3e7e141827f1d292e660918b9917353c5e78b81c29733048c06780cd0c7a3f0c0918b9904521c045da8fdd1fea2e4c31f863d1f3e2eb4801c4970ade2c127cfcff5172601f40b180cf0182016431f863d07a62eac18f83290a422e9c1b983630e361e3c35080df01691c060918ff50be6179c320818303020a945d28b9317321c045cd82b71f3e06fc50e4f9f824606047fb8ff51726060c5d28b9b056e19047cf8a78a00317bc2f3863d0c8214d453b4f9f8bde179c29a4701824606045cc8183174a033c066863d0e023f0c8008ff5172601f411780df02c6016480186c50eb61a947cf80b4a00708bc32081c105b6242a380c12303022e648008183174a08bc06780cd00b218f438081c30a2a16d45de8521175540060cb8b9a8e0306040918ff517262e640c18ba5045e058c361878f0e022e6c15b82de9fff03342d8478d8f4e1e342ed4ffd832e0adc7fdc1fb03e53f8e31f86411fc60b6c5354a8b8c7e2a2a7fcc2b705b93fde06780cd1f093fd60be8ff397ce3f2a7f8c22b044231227f7c23318852f865f08efd819a031c77e4fed86e60d8a7f5c51503a13fa61708fe785fe097a7f2c40b1e093f8e31f8a3a9fc302ec066825e9fbf0bfc0fd82589fbb101c5d54fc7880602d233cc015016a19e43384fbb9f762f6a5fbc3d317ed3eee15b8c428e3f1c1c38f4fb9847216c27b5cf6b01691c9e15b80b50e4e04d27d5cc2f056e31227ccc2b703e53d1e0328fc0976708dc17c470580fe07ca35dc23504b202ec7c144c780b21cec5f380850dea09f47a3863f0c7a19045d982ff1f32058c0bd817d00d22c1444381231f762ed45cd80fb0456054417081550e0a1d6c35286bb016a131c0c74f999f061cea37bc7a70ded2ece39d8be70dea17cc2f3864117660a84151817b04760be25d9c73b0dea3d1c5f380850c9a18fc2f985e70c9219045d981231f722e7462380fb054a054c11a80bb04b23cb410d4f4d80a606da5dcc0bb04bd2ece0338fab176607ac0918fdb17711cee37a8f470e762f1c7a68b3903be2f245e082931f313d3639d8bc700c2011c03780bd1e9a2f4c2de8bda9e5b014c796473b8e763ece0308fb28e772ce47cc8f4701f21cec11a8bc103b62efc094805317aa044c228847d1f8e2f5a39dc0f91e8e1934325873b1782076c5df8053021a05847eac0ed1fa93f6e31582b28e771bd41498bc88dab1cec383869a8d331b543ad86989fb303b410582589ee7020c076820b1ee53f5e14683189fab082c12e4fd3846a073a7e8c61f1f9f19143c987a70f493f3637486cb8f0e1b2a37ac6f517ce03ec777817d1f97179c2f884629f8b1dfc3514fab824a04a459b4bb39766048c5b146f58dea3eac7d782d90c9a191c7e28b9302462ce4030804700de03bc18c4fc98176031c44e4fc580c603e409080bb03022f5c7e28fc78c7a) (ReplayFast.packedGroup 6 0xd8c60ac5150b5d102e02c84071ec6016438d86c306c60dcc60a8c4d032e077c0e140a5814a08fc10f80d10186125c31f863d081632146438c8b0d170f4c18f8f3a8817029411e8239043e0344061849702e201f431f863d0d16102c1e9831f06523e9c79a4185830a02d279ac17100fa3cd46108c571946325c0ef80e1080e0dcc7ae4f3582e201f402c80e307fa3cec60c8c51032e077c78b440b80b218f46598c53183a038c1fe819703be02ae7d38f16814b18f42d880a5092e179c2f8840f1fea118a052c63d20161a2c1158f35092e05c4205807d00b218f416e8cb301ea038c1fe80b50d3e1a843d0878f0d5a1b4438d8135204232cc1fe80c5019602fc64f8379015602940f9468b892e18fc31e8c3b0d16021c207802707a525c60ff89709e6b018c205863d0d1608ac805849702e201f402c863d1966038c1fe80b50d421e3c38d8f35204316d428a8c9f202b0ff4807c0591fd70de41b34f3580fa125c65980e302e201641fe80b50d421e3c38d869f0f421b443568063018a02fc64f8379015607cc0528135170f00441b040ab80b20644009819706c63fac60e40a582aa192c32481fb170e0294055805107dd2e1e32586490c820fc45c3808b14c11a2e3458c368817403c79a840a9fbb009c0694f359fba01f431f863d202a021c20783d3063e408410f823f19163cd464250218c7a402c80a501b83fa06ea80ad00f1fdb048c16e4fdd892e18fc31e82b71fba008401380cb1fd9403e8079015191a08fc80bcf8f18f5405615b8c3ea01f018c7ee9015190a08fc8075015892e018c7ee863f0c7a3fd4043840f07a60c7c807821f047e3cec645500f8c7a125c7fa900b881e16c27facc87047e3fd27fdc23f0b613fd67c78c6a9fbb0adc61b82b70d17125c096864b0c7e192431e8c3b010e103c1e783d3063e0ca41fa868b1ee730f479dc07d1e6b038c1bc8f3a8d17087c11280d301da30ba0c2c6a10d1601b2096c0df1fea04b40c28bce9deb0adc09d4cc1995e0ffc6514be1990a2e9e31f8641173b0adc53546a78d4e02d25c1c2b70c7a19047d842dd976a125c5d64185830a060416e46df9fde3bd2205c123176906160c282dd825a3e6a0c2c12d05ba30dc7fa8f1302c601640bf8c85056e08ac05a81850d3e1e8435686d1026a003c0f981fb1fea3c4c0b18059016a1a8c3bf87030dbe02ec066901705bd0b7606780cd1f0a3f946534185825a30dc0bf8c8504563fd4789816300b202d4351877f0e06321411582b7030e0b7a096cff51e26058c02c8ff71e6a04b45ed8bc5170608b405a412d85ba3fdc31f863d0c8204b40c28a690816060c6198c8f17c215bc643440b99823f2a096c12d19820b7479a8ff71fea3c4c0b18059030a102c05a8f731f95102e66082dd0dbe3fd42058f1302c61a7c3d086ad026e03d45ce8ba4830b330416e8f351fee3fd4789816300b22e9c05a81851ee7060c77acc33045a323a0c2cff5030a0bdc1168f94974f0b745d384c50306048c7ee4ba78246330479a840b019e033406380c10c7e18f45da8497175a0f4c8058329174d330616e8f351fee3fd4789816300b204640bf8fdd1866323c11680b50d3e1e843918be11dea321a5f0cff508163c4c79a816300b20b747fb8c8f186608b405a80cf019a031c060863f0c7a0f4c8058329190504b60968be102fe1b7c2058f031743048c5d04be182aa0b7479a8ff70dbe3fd4789816300b230cc647822d02ae02d45c0869f1ee633043d08bef03f619c43688be085bb3fdc7fa8f131e6a058c02c8fef016a0b745c1cf351fee102c7fa80cf019a031c060863f0c7a40541e9900b06522f3216ecff51e263cd40b180591fee3fbc05a86a30efe1d6416e8c3d1706403c61f8fdf89c2132a16ec2dd1fea3c4c79a816300b23fdc7f780b50d3e1e8436886ad0dbe02ec06682b7026a003c0f981fb04b92e2e223849097073fd47898f3502c601647fb8fef016a1a743cf8733019e030431f863d187a0de48078c3f092e138461d841f07aa0f3a16ec2dd02aa3fd47898f3502c601647fb8fef016a1a7c3d086d10d5a02ec0608fdf056e04ec0ab8011001e2e0c0f981fb014a406c1bc8b8a9fbf05547fa8f131e6a058c02c8ff71fde02d434e879f0e6602ec0608c3d06f2055c5bc804d014e2e5e1ea8189083d0b767fa8f131fee3fbc79a816300b202d434f87a10da204bc36f86a30efe1c0c16e815702aa3f7c0c08ff51e26048c5cd8b71172e33040ca8ffa9fbf3fd4097815505b206140ab8fdea03f13845374fdf81f204345c1c40b1fee3fbc79a86df1fea3c4c0b180bb019a031c02a804d16f23f7c5c142dd88163fbc0b180bb019a031c0cc81cf04fa3f9c16e501d8176033412e501b9fea102c7898f3502c601647fb8fef016a1a8c3bf87030d421e3c38d86df0176033406383630a2a40660ea825904fa0bfc16e4fdf80b202d4351877f0e061a843c7871b0d3e1e84368837306420d8c28a81d103aa064413e81f31fbe0b7280bc2ff04b140567fa9013898e40465f58bda876b15bc1da500f83023e527f7c22b1fdd40362628fcaa0171a843c7871b063e00cc02c83731fd60d8a79acff70812101c66381811e693fb61e98c3a9f5f3c0c63d4b9d9e062e8236fc6df1f5e31240bf8b9c9f5f1b7c06780cd0c7a3ebc78685b118b93ec62b78a7a875b))) (q (q (ReplayFast.packedGroup 6 0x30dc2b6871b0f1e1a8405a821f20423fba345c06916563c7c64082330d1515b602c856c9d2b0de41b04c83846601f40b78059016a1a843c7871b1876301c61b80591e9132060348c43165718f42088b2b18f708f42d84b2b8a3a29e43458c37080230ea53cc225045e302a345c16f00fa016405a86a10f1e1c6c61b85b780b230ec192856d86c20de461e451d8822046e31e8fb8814b03d41408f4e80d30294034811b194e1a2c2b682e3191a0594205ccc70a3a08b4204807d00b2065c20585210b6e3c5a171c56d00fa05bc15b82e28adb038c65e42e3998e0b8c62c85bd19790b8e2b68cc7194e10241168059016a1a843c7871b14f20194351877f0e0608d465e8b2b1fea14540ea827d05c52cae11a80870c7e18f418f83d3017e3f9a53cccc7194e102402c8c250a420d9a345c069187d16de0ef8c588adb329c1bc8cbc8a3f14d424ac52114ed046e0528069198e32d408d8c8d187e15bc24a851d984a3ebc339449580d218f42058c5903be254a205c12d0c8208dc63d82f88573059405a411b814a01a46638b83187d01a606f811b014a102c03486a9057219cc246cc490b7a322a15cc0a51fca046c20580690d520ae47cf848c85bf168c80742b980fa05c41168495025e0ae416f848d99163c0c63842df846a016405a869d0f3e1adc0968fdd06f215b428f851d0bbe179c31a86470c7a168c2db8ac11d2a17f43008b2b164e2bc4781848d0c6101a60b8807d056e01a411a8f5d00d208d41158fe500b202d464086a10d461e3c3bf871b0e060b7a034c68b0c8201a4485468b84563f9402c80b50d421a8c3c7877f0e361c0c3458c8105bf0b7c641864114f2315a641c63d0c8229ec7f280590b4616f47f58c5099033f941158059016a1a8c3bf87030c82317416f8a7984a2242a345cfe500b202d4351877f0e060b8c16f827d05fe0194326864904be03b47e0821b04b515b602c80b50d421e3c38d90148817046c2b680a50d1629e420580e101c6322c11b8c56881702942b6811b0d1629e435480870c7e18f406883d306520c7c10f8fe502e201f402c80b50d421e3c38d8c81046e3c8c20585210ced320605286a900b232146089003190529e6043863f0c7a03441e98329063e087c2f385ef0a6a3f940b8807d00b2190415b8c81016a038c6518cc5200a29e2640c5e70bde14d431e86411f861a843c7871b1fca01646408cae8d17037c08d80a50d161aa41168fe502e201f402c80b50d421e3c361901f1e463fa47f2807d02e21aa41168059016a1a843c7871b204a148480a5025982219de33b8c0e9e47321460c8f2318a1407e0528fe500fa05c408d868b0d5208b402c80b50d421e3c36185e70c7a17bc29a8641204a3f0c03e8171045a016405a812f203e408a813cc8505f20c2463450259fd2328a80fc69d0f3e1adc096901f1fbb13847ee5023825a1904647cc11191e0be280fc6a10f1e1c6c290900ea02f09f417e4fe9845a04b402c86411842322c0cb852105fa09f40e34fdd8c82321417c82ff031d1a2e05285e70c7a17bc29a811b02e201f432082b71f861a2a7c7c32901da0fd2345c68b01c63312345cc2b0456179c2f785351fca016405a86a30efe1c0c3454f739fba0f4a345c64114f20b8c0df890a823704b42f386410be21a2c08d8c3304763d8e17e829d08c5323e1848c0e8d530bdc647411b8d1602947f2817100fa01646218c07186608c435490171ec6046a354c0a51886301c1188c370ada021c31f863d01a20f4c18f8f7282371aa4096864105fa09f408d8b9b1f1e30c27aec0e101c6315a345c56d010e18fc31e868b01a20f4c18f821f1ee630da345c56d014a405c7ae8c371fde021c31f863d187a3fa405f868a9fcf3fbc7f382de9fd330f47f2807d02e201647f780b50d461dfc38186a10f1e1c6c621900f0a2a3fa42de8c2e9fd301940ea827d1fd1405e0718c3c9ebb02947ae8c429f8729ec2d18a789ebb02947f2807d02e20b643808059016a1a843c7871b186e301c290900f1879313605f825e8adb029424b8fe502e201f402c8cb301c615b410f80b50d461dfc3818c3b189a321c11d8237183a314c791c1df1e45313624b8cb31976313411a9016989b125c6268cba8adb125c65980e3014a32ec24a8fe502e201f409680590c8230ec11680b50d3e1a8435187a10f1e1dfc36886c30e0615b47e18c871eba0bf27e1c2b71f85405e2de8c529f8732cc7cfc64b0c8e1904275901e8adb08b40968641183a15b464382fd05f209f464c456d983a065c1168b2f02e201f431a82b703e607e4171858b0ada3e7a64cc0591e1e077c635830918a531360b8822d1f85029631f863d014a3134043840f07a6329c1948c99007a0dcc80b8cbca043103c7c2501780fa016407183fb1f0a087c11c823d047e31646128c8d03be05bc0c24c4d814a32d403e80590c7a32f407183f9189a034410f8239047a08fc62c8c25191a30fc0ef819702de02aa79dc3f900b20c9479d4ff580b23cee1bc8362989b029465a8cbd194e3cec6468c3f189a405c7944fed9e1e305433d4c4d8c8204b417e8379014a32d419283f900b218f47f68c4c98f70c2463d4fed996a0fe4071807d00b21c6c3c786a1016a08a46128f5d853a3fb279dc0a5194e0de419283f901c601f402c863d02de30fc1158f35816a1a843c7871b189b) (ReplayFast.packedGroup 6 0xae47a48673191531ae003836085730f244448191048201f402c8c6b0d52102474b8cc1057131ae1e48191048218f47fd8c8a879322240c8824107923d2479c86a887930de41fd88890c7e01a4096819109ba137c120807d00b22cb43548cc11ece04c405a8c6b07913d9e2f385ef0a6a3e7a596c37907f601647c2821f047e30cc6088c49032e077c52e8361063e0c947e08c8694bb18f438e875b0d8a3e9c0e148898c7e01a4096819109ba090403e8059165a2cbc4448f230d523c7c61e822d02ca02d4659856f14b9325e14e82fc94bb0c9411a806500b2192c323869f0d421e843c787230e360ec41b0836907aa0dac1b9851503a2007401984ef192e11f41ab4889965a08d4096863f00d2064426e8b2f048201f432083fb1f0a1aa44448c8718760bf4116827d053a05947c88bac9113090402c819100d218fc09684dd09be2cb411a83791f0a1aa41fd807d0c96191c31e8641064a0d8438b871b0f3e1e3c39986a1083e0f641d48889016a04c452e8ead890613ba444c63d045a2de444480ed0a3d2cb60c8824100fa016408d86a908122cb47b38e9705731c6c3c786a105713a5e20480591d5a0c7c1928fc11ef63a5c1b34fc18c7e18f47d7c08707a53d9e1168231180d3ab62048059200a0da2596c2410322046c35484090c7e01a409684dd09be01f402c83791d5a0f245968f9d045a0ae2596c059032201a431f812d09ba137c120811b0d520de475683c90812179c2f7853500fa2cb47b34f9d8a42301a1e4c4090c7e18f434e86a10f3e1e3c399871b083e0d841b383d5063e0f247bd4ead86f209040c8811b0d52102431f8069025a137426f807d00b20c941b087170e361e7c3c787330d42107c1d48ead165b04c405a821f0462408a0c8c24100d21044354819119462cb47aac5bd18a12cb609680d10c8209048138191848201a420886a90bde179c0c88c8b165a315c3398c210a6a14840ef894e965b04b406886410482064464582f9061231c20c8c24100d210443548191165a3ce633985bd18912cb60348411032209043548b2d045a0de420683f700fa016431e8641191e15bc63580b5026229ea647c05918a630747bd81df1ea931ae350878f0e3607de1bc80591f5d06461208069081a323c0c88c871e0631aa0c8cf9d191e090403484110d522cb4116837907ee02fc06880cb00fa0164192856f03ee07440c881f91e721b4a0fbc5151e761c6412e87a103f61b440fb4f9d991e01a420680d1048204b43208fc1190e0bf414e8f9c9f830fdc03e824100d210443548b2d045a01640988fb9816a1a843c7871b06f23ebe1928360991f09040348b2d081a034409686411f5e323c64382f9061231aa647c0690822179c2f7853504821aa4068812d0c7a19042b78a770a42323a7d7c24100d210443548b2d045a10341fb80d100fa04b402c8641026202d4350878f0e361b0c81181970a423cec0e39017190d2cb60348411165a090463d86a89f3f3d9c29085bd181533061138231181531ee7af8c2e965b0904068812d0c8230cc367c2f9061230c2120c0df04811a2e140856d8ade286a28fc065046a034a191ccb3198a15bc2f785e70c7a190428f8c20848301a42b6822b056e0904206868b1f3e0c8c65186898c7a0ffc63d8cae8647021c31f863d00d210341e9832919222cb418f83cf07aa0e9c262807d0c6a306466085a10236314465181df032e00f402c838500da1a1c344879f0f421afc3678713038607e40f9834309ee162c29c83229f3f1a2c0348241081a15b431e840907f6331463d866d810e18fc31e840d07a60ca418f8031004e046c115807d025a01646108c57192e065c0ef803d06e601b4343879f0cda1afc00a8f0f01ea09f40908bb08d1718fc034812d0482103426e84df010e18f41e98329063e0f3c1ea856d045605bc03e8059016a1a74350879f0f1e1ccc38d868b1922328c1c2841e965f021c31f863d07a60ca401383cf0c9208d406980ed1d5d1a2e02c868b06c20dcc64b424184822cbc64f856d04822cbc15b83ab07ee3e7c08d8f1e9f3f0b6432686470c7a190462883191ebb0c0452c4b2f88020fec65942418ada09045978b83193d2cbe1208069064e32bc5978f498c7a31ea791c2351f092cbe03483270ada08ac03e816f0c7a30640cb8caf165e16b402c85151e2e077c6284b2f84722cba052c16f00fa0292597c3271f0a32ba193c411195d09062b6822b00fa05bc02c80b50d421e3c38d869f0f420adc03484c50c6a09045c18b2f1d2e0c9c1b04e9786f232ca193c6d100fa004c19381f90ad63a5a74ac0bf01a20972120c0690c7a090474a8cbb082231ea74ac56d045601f40b78059016a1a843c7871b0d3e1e8436886ad075a3d2411e836106f23312120cf230ada0adc3208241183a314c0ef890a848315b4115807d02de016405a86a10f1e1c6c34f87a10da21ab416c80690c7a0eb43458c811d2a09047d383689e9315b4115807d02de016405a86a10f1e1c6c34f87a10da21ab403483ad0d163a52791c0690c7a3c8c65d84111f713c8e2b6822b00fa05bc02c80b50d421e3c38d869f0f421b443568069075a1a2c74a823919893a5602c863d19020da428a85b5198932062088cc48d17016474a456d82de01a403e868b0ada2cae61b83fb187915b631f840d010e18f41e9831f00b2)) (q (ReplayFast.packedGroup 6 0x90405a42b9881e029403e8059185e30cc11282b90169029609680a505c6102c651840b07ee1004203863f197a32cc59784dc88170fdc31f83fb07f23dd426e8b2f193d0b8e0b280a5046a04b432082e308160bf414e8f9a88170b8c1dac06917c230da171c2e3014a08d403e812d0c82104c17e827d076a046c17b872501ea30f41168f4e876b104c052812d046a190417e829d05c601a403e8059099a0bdc806840b081a30f4659822d07691c9620980a5025a08d432082fd053a0b8c5d843b5816a0ed4193869e899b179c2f884cc8b6f104465e441385c601a431f864119162e7461e42e382ca0b8c052812d046a190439242e3882602941718ba11e923214034812d0c7e18f43208ca709ba32bc5978c37056e29a42b78c9e85c7104c052806900fa04b402c863f06f22e845cb86df016a1a7c3d0872305c630cc3548c8d076a13745978c8685c71a843c7871b0d3e1e8439186ad014a01a403e812d00b218fc17184dd165e0d842db80111de90b8e034807d198e30fc17183b519692e8603e805917421b7c05a86a30efe1d640348fde9743104c5cbcf230149104e0528235025a1904209872585fa3c0c14e8ba0876b0c941da440b881630fa266c41108c5104e2098c851dfa104e20980a500d201f402c8379099a05bc0b68b850d522e942068c87064a3e14392878f0e362e5a266c4130dbe01a403e8059016a133434f87a10e4631c464686a9081a321c1928f8498e3029420986df00fa016405a86a30efe1c0c350878f0e361a7c3d086d10d5a133405f823500ca01a463882b7027600440078ff503e614540fd901898e330fc20685b78d421e3c38d85b6972f2e5c63044cd80fa016405a86a30efe1d642664b97846a019414981d50a2a0d9a209c0690c7e19042088b85082632446424b8582de05c46464af78c96191c27084eb15ed104e207841100d201f402c864b0c8e13ac20980b515ee1384646822b187d2bde31f8af68827029411a863d04833054350878f0e361a7c3d086ad1e763fd41208c86814b04b4052841307ee2e1408d8f9705ed2e161fb83fb1e723dd2209c0a50c8208dc09682f9061231a40528641046e04b417c8309181e179c20985ef0a6a029417b80690c7e2c02367c4e115ed104e09680a5046e190417c830918e202940b28641046e04b417c830918d202943208237025a0be41848c0f014a01f420982290c8208dc09686ce882704b411b864105fa09f402c80b50d421e3c38d86c308263fd400981c6882708dc0fb40a5814a322c052841307ee046c65184091989104e20980a5170a05bc03e805902361c0405a86a10f1e1c6c6628e9719452e16034863f0bde179c2088c8119462e5c610441380d218fc320841314d60adc60344138826046c5c244cd80d213325c2c0690c7e17bc2f38535170a3d9a209c4130e023bf40b7807d00b202d4351877f0eb201a42f785e70a6a3d54034863f170b2e14580c52116012e16034863f0c822e74621441381a205bc052807d00b2103c6598c2119460c9411780b50d421e3c38d836903ef18f460a40a583ee0294608841300d22e1408d86a9190a18fc2f785e7172f148429a8b00970b01a403e8411081a32143548c870a420c9479d8f8507671c64193c7a10e45029605281f787ee0fec1ff811b195d029620981f702361c0431f812d023601f40b78059016a1a843c7871b064e1a7c3d087230da21ab434e879f0e66137426f863d183232bc0528bab08a232941c6841f07aa0ecc64f8889810e0f3a1d9c06900fa2e5c1da8c36864f01641bc888883ef05bc209807d00b210442068701016a1a843c7871b064e30640fb8c1c864f01f40b78059016a1a7c3d087230da210340348c8306f20c9c64f8b85076615bc61b4c8380fa05bc02c80b50d3e1e8439186d10d5a104420680691906327c5c28b97075d320e03e816f00b202d4350878f0e361a7c3d086ad00d2320c15b8b87970e04ea641cc8318853dd61fe8ca69ecf18fc2f785e70c7a32bc29a8f7516013c5e02c80b50d3a1e7c343806d000a3c5a209c4131ece32127c2c3b518653d9e2098efc9eab13346124efd80d218fc3208c9194d60adc61b4b85845e02fc062807d07aa0f5c1ec8c91170a014461b8ffd01512e5e0b7807d075a30da209c07d00b20fec1bc841302361c0477e8c8d02e22e5a77ec41302361c041bc83fb00fa01640b78b97816a1a843c7871b11130d841b3831f064a3f047bd8cba88270de41fd807d00b2104c6468c1102e2222435487010a423bf2444c0d107f601f402c863d081e321c4448c151e75222638d878f0d4202d41148c3288270fec03e805902de22243808413016a1a843c7871b0d3e1e84356869d0f3e1ccc0b780c506f20fec034807d00b218fc31e8361063e00441e88b97026d2226207816f06f20fec03e8059057202d411583c9845e301a15cc0590d3e1a843d0878f0d5a1c6c1b0824182de01a403e8011064a04ec15b8c3a80d3037c03482b9194506467c586a880d306440348f49048219cc1e442418482064409682b900d23d2435483ff00fa190411a83c905fa09f414e8165186e2eac1168f9080d30ae4034812d0322090444486a907923d5479cc63f09ba192c2f985e70c8e190411b82f905fa13bc1848451054522260c88f8b07930ae41208c848573064412088890792) (ReplayFast.packedGroup 6 0x8fc3618f7905f90f3e0058003025a17cc2f38641046e0be417e83091f6e0a8a005c003001619da055c4111e9101a62008c84801701a4055800b07fe18f431f8087025a179c32085f1099a0f3c21144cd97ce108e0018bdb1e962f1a1ffc40f1e91002e0b4863f0156021c001812d0c820ffc03480ab0c7a18fc043812d0bce19042f8800b17ce0f3e0a9803107a61034231400b94f20b7c001805917b62f1c5e08f77081203840ef83cf1f820ca45e683731e2e19ec00581c2879f000c206868917a50b7e31e8003025a01642078fc100620ca47778bcd178e2f3c5e08bc5007a0dcc07081df00da1a1c3cf86bf1f5102ae055866d08150a0e3528bbc8483314c617856f18b902ae141866d0482000c5e88f49064a10040348003178e0894096864d0c7e17cc2f386471782077c5e281970156137416f8bd508a2120c5c982a517a60c6414083790602287a16fc05906fa29741b040ab80062f040ef8bc5032e1004040822501c2016431e80a5015509fe7f88f05185d090603484111fe6000c20880a501be0fdc02c8bc717a22f4c5e7822501023ee2034c003025a18fc320806905722f2a034c069025a192c31f86490c7a090413f8f830816021c1e783d31f1e147a13fc27f050719b416f427f80d21c041208003025a016431f863d099a021c1e783d307aa00c418f83291dde2f345ed8bc11eee00f41b9840906d21c5c38c871d0f3e1e843ad87110ce21b141a183410006131c2c384f51652016431a8f13178a065c7a88f93002a078c0ed828304fe108c79044cd825a01a47c1840a848309042668003098e32042068cb30ade30f2266c5e70482000c2f884cc8817000c80942418482102a16fc003179d09060628069025a18fc320824105bd1a962b78b9a8d3b3e7462142df81c60fdc00184c700b22f6c1198f1317d6103405280b50d421e3c38d82de8d13000c5ed8bc10a42179c2f785350466038c1fb8059014a21fc05a86a10f1e1c6c807406980d2000c33bcbcb0cdb18fc3208085025a0902034c63d047216c400185e70be210442058069099b0b8c5e9440b80060314096863f0c820ffe1208bce80d3000c208840f0bce17c40348bd105c72f9c2314069818a04b431f86410482000c20880a507ee037c11c8bc5045601a215cc085048303ec0a9413b9e7a1a1a052c17302ee2ed45f38bd680d318f460a8059010219f479d400381be000a007cc110d5218fc2f785e70c7a14d4642852115fd000e03480a5001e000c12082f70ce604ec1718f8c8483000c00783f71f15000e034863f0c820ae45ce800f0482000c7cb86a8876b0c0452a42418572000c6458ca3001e0fdc7a480030802101c659866d197905c61808a8a82773c3462e400f814a01a4120813b02e219cc007863f127d05c609d823f000604b432082fd04820ae4110817104fa01f4610829d176203d40b68f4e82e3090415c8221025a04ec320823f05fa09f4001807d00b218f40ef8f0f0d8a1d6c35280b502e216dc2d8413b8006322c1da8c31027630cc0b28241014a3c14034864d0c8e0ffc7f1831915150ffe03e827d05262fda1dac069174d0b8e31f81df127d04ee15c8241000601a431f8641184204ec64542b9800630f2120c003014a315a001c0a500060fdc1fd83ff195e1a247c58c5107f601a431f8641183232140ef82b9165504ee0ef82b8801f077c33b40038276003c00185bd195d04ee052800318a1003e001812d0c82003c11f82fd02760a34634413b814a31447c5812d0c8208fc17e827d00fa01642088c19194e077c1118171016a3d4c61b400f876a000e05280690c7e17bc2f38003001e19cc60285350b7a2c04605400f814a000c03484cd001e000c03480a50275000e120863d1ff602941208f49000605bc596400386f2029403e805905c63fc405a869d0d3e1a843cf87a10f1e1a1c35686d10e36102c00182b71822077c635806c881701f402c80a51fe202d4350878f0e361a7c3d086ad00d23eac5c342e3814a0b8c2058a7904463042205c2e304820de403e863d180e077c7d38f1685c702946174241814a01a417182410ce61334205800f82de003a205c069014a0b8c12086730277133436f837900fa016405a869d0d3e1e7c3d086870d5a1b442058003056e003e2de86a8800701a403e80590276000c007806d049607ca266c63f0c823eac535440b985e16f4621424185c603440968641082209045c28c971e51090620882e301a204b42f386410be23d8c12042e386f20294034863f0bde179c31e82e30a6a102c0b781710d5216f46058c59185e14842068aff0ade323a205c0a505c61334068807d025a016432080b508161a843c786c30e4a0bf4602827d1f2619da392c2e308160de405284cd00d21c943f98ba718211fce03e8059016a1a7c3d086ad0d3a1e7c34380690256077c78b806d0a42000c3548fbb02751c965d38c48899b1c046608c04881702941718c7b18850b8e0688379014a04b402c863d0c82104417180b102e22e146128c5905fa077c13e8fed187d0b8e05282e30816104e3f982291815102e171812d01a2190412082fd04fa0be4207807d00b202d4350878f0d86102c64c8c1c881701f402c8fb885c703441bc80a500fa18f46178c070446077c60a8f1685730adc481424186f20ae420780d1014a01f402c863d1fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x193418c82410c961924320821902c2108c1e4800f015a191c32683190482192c0b08423032e017415b8a7902de01f424a87a10d3e058c17b4495856e01f43688b8303e607fc5c8442396f20c040ab88b88827000c31e864116de2d0c2b782b71eb9090631e864104823eac53d440b8c9618fc3238c59092e13ac3678c56815b18f405683ff819e3ffa1e4c97116ed02b600780ad076b30ec15b8c530c9a191c18c83010c82296a09ac6a30169046e326864b0c92190410c816102360adc09a83b5092e25c45c643b58c7e19041da41358c7e19045be8c5902ae125c456411b8c7e30bc5bc8c3f02ae0c0424b88b48163000c31f864116862d1c75082b7076902b608d8c07056e003c60580ad00c21934325863f0c8e190418c80b101d601141808a55092e04d461242dd87f23e22038c36b00e104e602280611e61046e00780ad00c229e4326864b0c7e191c18c80b101d6011408d813588221374277848300e1046e075805d02de01f407482b7032e0a0c34f87a10d5a1b440f981fb1ed2046c0aa8139026a03d416e428382c6315c65e80e51f8d058e1fc80e70169046e02280eb0106192c2f386490be202a47b283ef072e1162074c6470c9613ac31f8c2f187e30f4180849709c22a22058c6470c9a003c18c864b0c7e17cc2f3864907e20584074841109ba13bc22882a5016103a6325863f0c8e190427580e9056e058c24b88ad14ce062c52a40e98c8e192c2758c2f16f230fc61e83d90602138454040ad94f205bc03e800316822d845a18b4700ba03a41fc80b50d461dfc38182b702de000c325863f0c8e046c180841109ba3fe4277828108a22cda007c00f015a3fdc191412d80063a845d38b428163193432586490c820fc40b08283056e02c41e48281184204b45bb43c98c822ec40968b70850730f46038b7917360f640ab82811151058e3208b8d197a04b60ab83d91155046e323864b09d6000c31f86411d422d9c5b084e114cd02c631f863d0c82286c50a83a9142502b600780ad00063f245a840ad8bce003c067811b0bde14d42f980ad183a32ec7bd80b1054a2eb41408a4c816332cc3258647030213ac65a84e1162102b600780cf02361c042f385ef0a6a058c2f980ad054a04b405882831706301a141c28105060adc5cd40b18c7a190405882b70ad904b678f807d18562ef4662828101ea039c7a740ad801e033c08d8181079204b461f40a59ed60242007c5ef0bce18f432080ad014a0c8c0b78c87182230cc354856f0a6a32140078521026229da052c3ff1796147405243ff8a3a2e12056c003015a02be7d98b50815b179c05785ef0a6a0ffc19185f3015a0a9432082b7081630745d68cbb1ef60a0450c440b87fe02bc19182b70be6179c05682a51f96102c20980ef00c218fc2f385f109ba117c2418076850718f4320828117562ef4141849488270adc31f863d0c82104c5348a150ade108c6154413856e102c2098423098f2e0c615442385022eac5de82830a424002209c0bf0196179c2f785350c96192431e8641143628642b783a9185632bc509851b07e20fbc66580451d4d102e001863d0c822d0459b868b16dd0ffe05785f30bce02b41528c33180e2e6c14080b18bde179c61b85350d3a2932057c0ad0bce17c428e8462815b02c40568323015e0f4e07783cf80c622721e4c2b70c7a19047d882df198d0c8e808873a85ef0c8c65140af800617bc2f3863d0c822d045a88b5d16de0adc2b78535092a2d62056c0af05ee2f4c07380ad02350bde08d80b1015e02b417b83c905be039c2db43c981ce32ca17bc0e719150b7e24b8ba68323000c0738b60825b17bc2f38c370a6a1a7480440b1987602c46218405180e01740018b4301de018c0578f13025a02d406c8f1b16f104b66218405180e0174350878f0e3630dc192869d06d102c6031811b187630f41fc8c0700ba000c5a180af1e26104405880b501ba2de4059c0451e6102c661d8c37064a2f1461f849707f2000c5a18f130d3e1e8439183af07ae0f6461a8b7900963cc2057c0af045608a460840af879230ca056cf5708220fdc78980b50d421a8c3c7877f0d861c0c05680af017e08e412f40af815e09f479540af85fe3d5c0588ff9015e2f02058cf57182202be11c863d032e30540e340ad8d461dfc3ac83f718762f1461e8c3f0017125c7ef40038c8204b40058191000608ec17e829d1e01000e096863f0c7a190405780870006054c01883d3081a0b7a001c003178a0f3c0018bc71782077c0578bcf032202cc05680b1001601641ff82f71eee3d4433d837917a50ffe005863d047e402a057c0af17ce002c1ff82f70322000c2638bf30ade3dfa1ffc00b0c7a08fc5ef82df97ce0644091816b176902be1e7800317822f1c0ef800317a20644005812d0c7a19042058bc5047e0bf413e80af0d8a16bc3ad85150e3a2f4c79d8bce832319b4096800b01be0ffc3368191079e002c001805917822f3c5e381df04460b7c17b84090a422e620c8c66d0016064409683ff8c8208ec17e828d00062f220c8c0df001604b42f985e70c82064410f82f905fa0ffc5f382a30612104c7ca43ff8c82002c096821f05f2000c5e082231f5a2f1a0c8c66d079e002c16c8003178e2f445e083ff07ee10140c843ff83be000c5e88081001604b402c8641016a1a842058bc50f1e) (ReplayFast.packedGroup 6 0x1fc0fa413780fa04da1b2c05f06c90d8e02f8362811b01ec046436180be0d821b4c05f06d10d9e02f8366838b01740e241c380ba070a1d7c081075d023e03d808e812701ec04946a988363a1213cc60304f109ee301827a88831804220443f8c0210fa21ec601087909de30182768c3f17f430f42bb8c760aea24dc63909350afe31d82be857b18ec15e46238bfa188a21dc6010875144e2ff85128a1717fc285450d8bfe1432058c60501611a963cb87728d471e5c3b4456d8f4e15b200ac78f00291a863cf8f088d3f1c3c386469d8e1e1bfa345c70f0dd91a2638786dc8cef1c3c36646758ec61d82338c7630e8919b63b1872e8c8b1d8c35a46358f0e1df2319c7870ee918c63c3872c8c5f1e1c3b544cd8f621332316c7b10eed176e3d887708b6f1c1c38a45b58eb61af22c0c77f0eb115fe3bf86b88afb1e84389457b8f5e19122bcc7ad0c8915b63d286448a3f1eac322451d8f521912266c78b0bb5005633a8014899701947e944c78c063c9a257c6110f3512b63028eb28957014c76843cb810e0f2a054c0830151073e03281ce879b021c1e643d1810e0f42254c63d0af5075e03281d683a701940e941d180ca07420eac06503a90b1632082c4894f181431644958c7e12a2246c63d0afd112e31f84aa884718fc25644138c7e129a090c063024101de0308076814f020c053440b8c0e112a201c63d0af90f2631e8580876b18f42bc407380c201ca1d8c6050c5d0eb630286328757181431842cb8c820b2a161c64105850c8e0428e8a829b02140a6414b810a052a0a8c08502a10c6e31f84ae8627000c5b742f780062d9a170c00316c50b7e0018b608507000c5ae428180062d6213fc00316a909060018b4683f3000c5a141f780062d020f9c0031679071e0018b3682e3000c599415380062ce2096c00316a1046e0018b6a81d33af40dc40b589fe00d2059c7870db102c62438eb8815f137421784ac815b0c6c32a831280d301d40058641046e0c245dc82f8801f1e7c355400b8016000c056800f0c8e193418c800b00d2000c5a3830100062d0c5a3864d0c92311c599821903fe261a056cb5100d303ec7e48eee801f003c03480ac8157086c037c0ed04bd01a60078065001604ac05586f51fa600740178eef017601bc007800b00062d745a180690ade2dba055c00f015603bc0238bfc8157003c005800316ba01a45b78003168615bc202822b17ce2cdc02d8169010208d45b08191016a1a7c3d086d10e4602ac35d81fb03ea004c0ca83b1167a0f647ec8b3281571a8c3bf8703045605a413e82ff05c101a60b48081046a0194042863f0c7a190403481710a2a16d40e880cf005e054a03ac0031699003e0078003015d003e0058be70be6179c1528fb302561bd45f3800316822d7459b822f02d20a040078b6f0ade2d0a007c08100ba000c5b0819107f202d4350878f0d86003c0e381971685003e11c81f68017003c0058bd106462f3c200832500ea3c4c5e58169179e017c5e2822b178e039405a86a10f1e1c6c18086470c9a0c6411e80650156066478581d081572f1c11e8bc50c9a19245df821503fa23547d181e70a562f6203ac00b17a2003c1918bcf064a100411e8bcb178a08ac789806917a62f641bb805f0c7a05a40738f3480e308d412e4069846a18f429585ae801701c4643800f1e2604b4120806902ca3124072827f190a017c05a86a30efe1d646458f490822002c64640718c8e193409683190c8201c46298c3b06023272038c00f025a191c3268319015601c402380b100ca01bc325863f0c8e02ec05f84dd09de120c03a40b181d20b7c15b8c59060207ca038c00f047a04b4323864d063202ac0b7827f1e2618f47a480bf0822046c07480b308160114141869f0d421e843c786ad0da21c6c1d685af0166019428a852b00e207e41b18ca30b7e32aa055c003168e02c40558412825b04b400780ad800602b45a8412d825a000c5ae80ad001d04b6007812d015a000c5b78b83168504b6096800f046a3e920fcc40107f2328a0b8c003168606445b08b5916d608ac1fc805f064a0ddc7ad412d825a321c6468497191a2bdc645412d801e02b409640b38c8e192c275864100be30dc6538ca3056e138441340ad8c9a3b54077823500ca192412e8f1b0435003e0568bd1001e2f2c53c8bc70c9a191c18c80b306462f2c5e0873b03f20eac0b841f981ca05a402e8081016a1a843c7871b082218f42d685151e822f3a059c00f015a2f2c323864d06322f1c1808bd700062ce40308bd10e76192c31f86470c922f4c27584e115120ea454080b307e102b6056800f190e01f40b281f91e3a31240728c1100ba088c05a869f0f421b443548c330446000c5a88061032e15bc0fa81fd03fe2fbc7998b808483123435441f998c2304412081f885bb0184024807284831044323864d063218f47ff864b0c7e17cc2f3864709ba13bc2428451054a0ac20fcc16500fa3124072805d0446323420180b50d461dfc3ac84971fbe322a0f9c63f0c7a190452a8a59092e15bc66340ad801e02b41da4163899602d47e28758815b191c326800f063202b453c816f00fa090420981631eae0f2415b82f705ba1a7c3d086d103e6065c26341f381d60114041864b0c9207cc0fc81fb0ade02a41f78ea90b7e332a1e4cf5f1885058e00780ad0c8e)) (q (ReplayFast.packedGroup 6 0xb4474c4f2188620cc42fd4f1f803a043278ec05506b20d7422383a49e37056c08b4f17896a0ee43d34f0f81d601ca15cc2d70572058231ac51f0c6a15c2786c6350ea13c2e31686e296ef0b345bb4f098f261d9c2854f058c820b343314f03884e3c0630c85fa9d73164c75c4ec58cd23b1277ec0471df53bd6309835e9da313d42854ecf8b9617346054ec7897a13aa75cc33b0a9a142a75bceb70c5e14342e485d70c3e3ba413b4eb78dd21e6413b85cd0c3d3ace32883189d5316340d582770dd21bac31786710a1a175421e4ea782c201340544ea187820fca74bc61908b12d0e76d86a3168609e2354c6bf0d513a2e2d184f70ae13a1616b859d0146086239dc0870e75358612185c29abb3424665cdfb06e637f2663c6a30f0533160df8e069983199c0584cbd8a8e15543eb47df8fbe152c4394cbb8c0632ca65ac667076132ce28e8caf9db609da655c56d0ba210f2653c2031ad932960d48512994718045884c9f8ce210f264ec0870806031406180870e8932662438bce992f325c6b083d71ab9325e1ec83db1b4532463b1831c991f030c646c02b039d322e5a88c20990f12145e74c858d163ed2641c087010616641f84c818ce210ea63dc4c307e131c62d983c898d71e4c3728fb498d309e462ec68b0f3a3b7a62cc08317b6084a62bc50d18a718bc3744c5184ca09e2618c2d5010602146184c498c2a117a623c745080530de2fe8c36988713d42864c3d8186030404382fd001530de7e78c32986b11f42774c338aaa187a618c4bd02c12c062bc851d0ce22c02608cc1105aa1dda617c3a90ae130ae2a5850c984b09e46028c2188d63076210843c9833184422f4c15810e02142598bfc982300a400c810c981710f4603c279180b1a2c3a34777810600a400c80850eed2ff6214842297ef097c10945258a4a17ea5f9c51f0d0217025f7c1b704351e163c2851e97d7147c5f0c62f0a151ec620087b097b7006401581b697b318ec2b6486f8b1a16144374bc58d162f125ebc2671d7d2f56043808517a710bc2114bd18cba197c0b04bcf8c220eaa588cb110a392f365a8843a979718e42b64bc98bfa18743c98bc78ece15b42e7850c978b1e7430f4bc1846a2ef25dfc0510151247649a8927067624725dec19903a12ee62c68b6a976b3a4430f4bb180c61182288c4f50a212eb60428eca97573f3c7444ba7849a1c225d2c5c317431a043cc4b9d879216641e54b998cca184424282a907551eb61fd83790f5a0d9a5cbc05302251a5e3578697011d2e4e2cc84a8972308ec0e74b8d846e0bea5c3c057036d2e1602b8034970706541008704970313ec30b85fa96fb02fc05e85b08d67095c169859d013608621f3c08b07ce1acc0ac4b7985f20b043b04261841a03b4054425b84c202f412d4b7785ca09ac1614b7196e223c42a58a0896e315542a388ee96df08dc17e4b6b89e614325b3c6670cc52d8e25c840a822f03ec0a54111822e006c0884b6188523b825aec42908150d7e2b084a686ab0d5400f835e96b3147c34085c496ab0994345827696a319c42bc4b4d899e13a25a3c58714252d0e2eb850a96831cfc3b3850b0baa10ea59ec58f11692ce630c8462966f18641504b338a3e18d42ba4b2f87821e5a37cc6f91db63ed2596c4b50782104a595c4b7028a1252594c07d010222a4210874f16231d0421e4b018f2a10f42e58ede95ff106c2c783e295ef10a42094a8b828a2a26217849495030b3c3314207849a081a53cc7310d120822533c6350a3d29762bd85c71dbd29563d182671f0e0afa50dcfcf0c3928663188750942b099c15f48b5810201ec45a4a13810201fc45549718f2a1dea481cfcf1dbd22d620d83e2915713d42ba48a98842126a359c6310d652276041816090ff197c33083ee904f12d421147f391123ebc1948eae8f630c941bf87af86c61eb609d806c8f5713e41da47a9808a029a3d3c4d9085e104a3d2c1790202052a3d0c59d07e50c8e25083228f3f02fc05e870309db13e42d844e789da194c273479b82f204823cbc42f0962133c20941f58452065c0fa478f81ba01041ee80908f1702ec12e4787807601b205ac50101691dfe28185fa8efb1304331472780fe08ac3934777822613040b04775884e102a3b9c3fd0d411dc6031817f01a50c3e18786628ed7060409047698b3212323b0c2f905f60b443b04763847209723b0c26b1d951d6e17480d28eb3060c38d47458b6616c439dc4f909191cbe23f84271dc11cb6271841e8e4b0c841b047238d9a0d6a38ec4110e051c6e11f8eb68e2f13e4298471587ba023a389c3991df51c3e223835a842318ac2b3420f8422083c331430b86160aca386c30b0cc51c1e0198358800f001c1b04703847e16ca380c0bb05f91bfe0248eb08ddb0c841b146df8b36085210bc17f1e55084e10b865f04251b762c6856c8db3166433146d19d821442367c4df09211a662cd821883eb023434c81f48d9b0cb419585fa8d8b08fc17d46c3808e3ac235fc66d0af11af630c829e8013020400440a580f6029235dc0d91ed919ee02f867a8d7301fc7cc46b58c0a3b1a1bdc53706f51ab60298ece8d5708a47b8400380063a821c5c38d071501b602c806c8aeb18dc2ba45738c6e15ca2b8c6370ae1126631c84988a1f17fc28745118bfe14420e0c05d0381024603d809083eb) (ReplayFast.packedGroup 6 0x1fc2cd83e30c721cac3fa88570dae06b419f82090d7e0f92395c72b07c61fe4040807f094630e236bc59b0b0601ec03f87f510ae21240d68a79106d1afe344873087c7205c30185830d7e205c3e8877b0cba19442c1808100f622d41f286d7106e13bc1f18852906f160c3bd87d1116a1b5c32e865118691ff63e888868ff301f403f8bc28fb718e442d43e3867e0f8a395c8170fa21dec2c187fd0dae22d431887310d121cac35186030b06147c2e787db00f601fc402883710ed1f6e3e885830b361fe461587da906f06b410443e388ca020403d8483106e106419c83e30e561d0422047fd8cba194427547f98b3621b236bc58300f601fc430859b0ff21b5c42e47f19db609ea3eac1451f851f462c187d1142621da3e8c5830c6e180c533477b90ee160c3f887d10b3616744218a1309ea1dec3518c2b0fa91fc62c1807f00f61b5e0d682090dae3b6c344860304ee174c2bd47d18b061fc42cc87fd142613d43bd86a30fa230ae0d58c2a8a7b14f40d4859516d53f9611a81d49fc71d9c3644fdf8332074a006c00d06c13f762c6850a92e325c476f4fd98bee14c25cecb9d09513f4e2e28ba10c45001607080048cf717e4151436586420d92002c0050cf53f2e2088fc9830613727e3c5850b1e163456c4f278a923c9a56fc58d1772143427a8ade8aa715242a08553163135561bc8d5295772af42d18ac087230e4429f855512410e46491854315750dee1c8837a909703bc12f438b872235441c58d548723212c1c84fc59e4e2adc2aa891e9e4f155c2a9894892370cfc19e891a820f041c793471b80c203ac38d47a981d61ea27e1c4290929045e0be81169f7717ec3668de989fa00d2451c2fd05f60b34765489f820e1294776489b881a37a244bc1011e31224e2cc84ff077e0ed2448c8911126226c0d5889e9127069c0d488a29123224444b81ad11253ee600f83291e653ede07c828b024116be30a852c8b5b16b406885ae9f6317a42f085ef0bea067c11a81d09e730e041ee804101ba0fec1908f390e323d642be8737068211ac20f4fad86420fec3c786951f573d641b04f4181de3d027d4c5930a153e2e30484f31e12187a77cc0cb019216c221dc4210875398e18782b29b53128c0a64d9f8bc617742314d539aa60e141c48e729aa7397c1c78e6287b7367c1ed80611b520f6c6cf8d5300c23be469b8d430706352277cc3711a7e0db46a84da99a5634a41b68d2c9b470e0c6a1437186ee0dc26cac1231b29367e6d18d9f070a0f6c7c54da39b3e0e246d180631aa636a2048c2030121367e1ed8d9f1b470de41b983db00c6368a1edc3db0046005c77c430f86220c3a6a9c3db0c56354a0e0c19303813e9e168814c9f4b1a2c13d4fa38bf217b423143db87b613145d84f9f8c3e3e4677482789b5b0de47294b83871a391a425c37d06f20dfc73d43db90963e446d683da845308a45c14f9d8b2a06b47cdc27b1f33314c28943db90963e441c8836b07b53dbe1148f6e9b3f018c0918d9e9b5b0de41be8063024636b27c8c84b06d601841bd8f9107b635227c8c06106f60dac7c883db1aa93e46030837b06d60dd46a883db9f223d5a1d7c3db075d0bce1798d3496c7109c5b14d4d80c235341204cdb99b6049467f4f95978a31427c8cf931eca15727c7d01b03f139d601180171b4f181c0894d4d819601840138fc100d1335e6a683db19ad212e6d3884a98bb31747da4da788fa3d5a6a9c36b0acd21a62e682789097212c4344d138f261b94628439187220e341c78e74872339c41c88e729097137c6d3841d00c2212c6a1437186e234ea5c5c4f50b0e1432425cda7109521ee2fa85e908bd20d641a8d129097107469180cb019201940308d0d1716353c239884b10f614842d98d529717018420e836b1a462e2c69d83710ace35426f4c4a309b9369e20e836b1a46018c6f48b8b1b4e0dcc6d1c1231b451aee03e86ba9b4f018c0918da69bd33e4429b841d1f2a0df47c78de89f2f13cc2854de99f2a0df420e8d2300ca00947088f4d1bd2076c3ee4f959a463e54239888a9f2b1074738484b88e6119c4258f938c2a3d8a7c8c41d06d63e447398391071239c46918b8b1cbd3e4620e837306fe39a41be837f083a0dac6918b8b1cf53dee372827a8a673dec1b4452f8a6617a42974f8f8ebe188a7c6c37d1c953e2e7238f8986e6390a7c2c3c107693dfe2ce80a307e93dee1d983ae9ef30b4417c4c6b864a0eba3d7cc6b0c45004e7208d2a800b004c00287ae994b16546524f778b06198a720c379070a39027bac6871e7a0d8265ac613054e32d26d4c1231b513dc624081129edb07640ed8d209ed72ee47b4cc5304ed3d7e06580c700c63d7a7b3cd87024633fa7b2c6111ec5363e032806300c2343c0918d8e9ec7018c213845e9ebf117c21784dc89db14c427685329a47348c5d880cb018e018c26e8611085e117a7aec667179d3386697812519c1348e2408f56906b0764691482f906a06344174f578046005c0894f55819202e412f4f53896e198a6decc051f6933f66de81e319f93d460ef81db1b9d3d3e0ed8d509e97077c7134f49802e00940db4f41873601da33dc67b03853ce6190836f06c13cd60c9823103853cce089810d1e1f13042054045808a3c3a78ac04b1e293cc61f48f2986520f2a793c4a11dd93c8e0cf81ce9d33))) (q (q (ReplayFast.packedGroup 6 0x170a54cc18d0bfe261c54c89dd20a2152c48c50eb8b0a4242874c4f50ae5439e2d18a0ca1cb0b440a284b721ca1fd421784d908463b2c1e68273003e0ca48448112a1cb12dc0a282d117aa10bc4138d23077a3b2c853809f02c1416e31b905aa1c7042c1a590a6a1c3099486fc1ad18873da4621470b8e160c0a86eccc70b892be631c863715f1436e27b860d0b46148e0df8522a1b30b4476550d79e1a15c25fec4c1028a2ff21efc3a907bd43565a087210725434e20d8b5892ff0aa464c491192fe06a44884e658bfe40b24b8c9710a2535fe19c8e671cca0f646bf50d182c2433e02681129e4708f47914c2584ca309282bc63720ad1c2e340870aa19b11bc4f250cb865e0f42487c24d0496243a864c3a707dd431e2188332a18b103444450c38496170a860c24d0b85244e126824b122532ae17d82c68ebb18dc59344e589ca1d7439f8caaa17f10341e650bd8c6e15b285dc7990c66148a382c6150a611b4e1328ebe802b065400a86d30e09425e84b8a42a17318c43a14edf8c6e425a3afc75f1dbd2bd631c863715e9426e31b909a94bb297434582770ba6173448150b795ce11cc55550b5882214d2855d0a70585204630586091499203e408880f215542ce20d841d13bd27f631c863713f942c620d85c0a15f17f45dc50ad810a0b1a855c2d1214e00d4854c1411d95429e138827300693afe3018ebea02722248098462a14b18e431b8b0294bb1e7452e50a3866600d23a5c7a30e963a32850d09318d1268e2c28591134526562c28994a13f04ac746509d898242262139088a13718e45825099834e403a84bc60b205d2f3631c8bcca12b0ca41e85001884e4002849c60b149d331666285c70ba631a27c5cf8b0c4540fe0d6903ea12326e42ca8b1ea11f174c13c508d835a32ca845c1ad0356236a800c48120014226240840aa10f06b483350858c2e13f42fd5083835a06ac4714cc58bfa3312840c5fd120541fe20b84e491b306b446c4a1b8bfa286a83ec4650ee941ee2fb82c287c709941f18158a0f306a44795077896610a42059075865241ce02a8358998b40bc28e85cd198941c619a906e9283069c4a0506fa0921442836c1a911d941ae62b827aa0d309ac17782c2a0cf180c81f50658c0a190413586130bf5418e301856ca0c309ac165505f8b0e2ed4768505d8b2a15b2640cc810ed923560d681ab11a93bae2618eeaa0b73b047685059839e14c274cc6411d31415e2c58578979b10845e65055867e2d02829c1a91d2541460d6902ca09f069c49a4c07980e110281bd0370ed941360d588e4a097184c153829e899b099430684cc9dcf0b64773504998a609ea252c4a50bf52f363008bcc8a77182429d5047835a403a7d2cfa50af541161668b66a08740e45875041835a09ea81ec587207940fe5aa857a95b3103c06949af859a09ac17282c4932b26bc2ca8593132926be4d7859715b140f62c58589132140ee2078534a07311a47fbcecf1fed40de33884409dd33ba430e5035834a09da819c4370292125229dc53b0c3d1bae375868b0ce215ec2e8843ea063164c5334bc3978610fa817c60312052d465a88440873b0e7402583a4a05b18dc27a858720573b0428646358c6e13d42c38634a05318542fd4a818c822a02813cfb504f2099450b5025810e10b420583292047042401a5021831222da80fc0cf05f5406e1698b66a03303ec08650178bfa17fc504501587b620ea809c0cf02413fc62c68ff0a02300c400f8112a01f099413b500d8c0a19943315009886200d2455c5871155401630a8458a007185429a50018c2211627ffc63b17af180c5eb4ffd887e25c6338876c906f18244b888369ff317d42f48458820305e4080814c9fef3b7c614c7930dca1cfc6144ff58bb210f27f9c46518153fc62a38bb89fdf1e4c31148698ada14743c98edb10d2187a7f6cf211f5d3fae27985390b1a2faa7f4cb51087d3f9e3bc87810b813ec619780310c0a190430884631e4209ac0904f8b9ef61e4a1c5c4330bf50dee1bd838a9eff17d42314f6b8866047459c4f6596821e4a781c01f036d3a6e12b821c96cf18145b34a15942a3a6c2634ea18b462bba615c58518553a2e02b83f49a9b0d3c1fa4d139a263a22662cedb04f1321e2fe860113f1320e2eb82be90170f6c4054c3d84a22d6261cc7930c392cce2ff8b32985710745ac4b338c6e161c5994c29887a2f0e2ec827894ab18ec52a4b3389ea2cca5dccfcf0c452a2e30589c2939718ec31b89ca94f314e47b542b9897a0ae2393c16f0e4d299e29d8f8a8a8b151466243e78b2e0f9a3d6c0e30f59284e2c68c2a8e37020c38d4091807e02421b8c37f06e122d625a8ea09137181c781471581ba1c5235cc22b0d7121b608c900c8daf12dc36b47d589661f52430c17d113521760be8da890af130c7bf48438976320a288c5870a2120de2c28e8a80e303bc03847fd8a722ee23fcc1830d891fd625b8a8a8f3704043cd47d18c8218f40648023018e3bbc789806300c2071c0a980f50502009c31f80cb1f5e0a0c2008d4d00ca07dc111816d0016039461482fc820f05f4083477b8a4e3ec2398c4811ec91cae3328c86864705f419145d58c8230f224dc5d509351b5e0a2844a8d7f17e476546b188fe1dd21f2c07d00fe28521f1c6b104f1082640b87fd102e1dec2c1808100f6) (ReplayFast.packedGroup 6 0x119440587f305a209ac1f584bd0c8218645e68eca931319942774903835a41aa3f9c26b15e90ede75a87f3076e3aea405c4d308ca0fac40589030fde262423c898c9313134c232880b12060fac3f7898908f22b024c4c3eb08ca1fbc25e8989035a109c7b9498988f227a2481c80b09a6240c23889a09207202c26990eb120626224cac47913c126262388af0920711c42a38c9e910711c423c8988901743ac4d189bb0eba17fc51b47ef96c226a23f6cf9904ed134e1f5888309a611f41f587eb897a1f9e33484ee89a7220c5818b2b07d612f42fc8a990816134c30d826b055a09c408581b91bc606b43f3899519891f9e1358263069a1f9c3f690e28fcf1fac3f7860b20791dae22f876b08b1134e4418b0316560fac25e85f91532102c30d826b055a09c408581b91bc61f9c4058995066a181c2ff82d10c82167c33184d30a8e188c3c987670a161724481480b869a202c87147e781061f9c71082011af50e761d2839d1d6127f627a8eb8920727f44814b2b960617fc8758b2b15ea426c5dc4bcd82b62f32595c547160526a625e834d1dc210ac4d4865107de3aec27347ed87b61fb2588c14508452c0e5818a9911062c9c1f584bd084e102c5088335210641ba581c3eb097a19942778a99910611f41f54a0385660a8a4fcc4f50ae126de2078a98910726dc441909b1fe126de58183ea8fef0cfc3fb4883910626dc4fc44d387d619a413585f9097a0b440a28b2b0846134c26883cd02c232ac00f80bd015127e61f58b03214a280c13585ff13f22c445834a378af61a2c65749f9a14a280c4cf89f9210e28da64fc9fb21c228e2581c4cf0fe9220e4db875d140617fc57a8af311062c0c588c4211621220e5798e830842220a5e6c4e709de1354328864f1fda3ad25d5c665173312144d449b787d6199424283eb135312f427749a397320faa441c9bb0bfe327c82b480f8ab6129a3fdc665091e13ba3fbc33d15491e8e29c85a30f4514467868e8c87d714445878511163e0fac28887f70b1626ca3fbc4770bfa282c4d98a5d034e252a1f5c51107d62c82288c8831626220c4d1827304e2098c2fc89a9098241b44db84650816042c19a880f0a221fdc3fd803508f20d244c5480f9352268c2fc84c1136e1194085840b20da220c138880f08f20d244f249b7936e3b7c83649b79346220c836826b1382182c82349a99756414c4db89a9110626625d5c9a91106268c135895f1382182c65949b79352220c4d1826b136e161c31b9096936f2eac4d44883934609cc13885f907d641c45e684c1136e1194205810b08ee2214441803508ea0d2455f49b7934641c47b489b704d6098c85049b79ed241c41f58a03136e1d7481f4bcd934609ac8388f69179a26e484d8595210e293a7b4d071141d14460d68f690a213b7e4d1826b04c6419c76f896e9757268c1358baaa02743148094bcd979a268a838d07120d93b7e2c38edea0e311dc8384bab8b0e18dc2ff8baaa0e318dc7f8506da0da268c13183eb20ce26ea836c3eb1421419e2c386370bfe42323a5c6370e9540f623c8c68a05b18542fd8de989f637a24d1c9a3162640b44d1903ca0a7161c31b903ea08f161c31b85ff120540f62c386370bfe40f44d64cb3996623b24ccc471133140b64d18a049ee3165481f4cb389ea161c65949a39ee211dc4d186391ee23fc62ff8ff097572eac4e149a385a23b2c0a2909b205a268c81f89a4a05b0b44765814513fd3dc61f5902d1ee140fe2ff903ca05b18e450185ff205a284281ec1ad1f4940b628e90830fe13dce838840a9ee30fac741c2d11d9605145834cb38a9e414a645c54f11c926a61f58b2107d62c541f589bb13520fac50182630bfe1d748468a10935326a41f58a0315ea17fc3ae8c8b160d32be508904714a12f3625b814505a209cc8684af5828a4362547c42f104d280e2ca8587136d26a61f58af28dab1b5420f48638bee16ba3d1c5950bfe15b43d1902d0f0218b42e181fd21d1217e19f833d153d19de3b786771d050fae42f83eb161d217e1f585ff179a26a42ca8a03035a2a3c5bb8a4104ca217c4318af51965218e5bb82d10c82051425b87f5085e136426d80af1d9609cc0908f7090bf0fac5e68a03151e2ddc52089a9035a165442f8af504ca17fc659485f951e0fac5e681450d060b4442f88630fea3c5c26d80d3174f0b9c1634a8fa1ca0fac5e68a8f1352280c1688af5035a16542ff9067174e29025e6c3eb195e257c27a85870c6e17fc5e64caf87d632bc0d6906c995f17fc816854b12852f3628f862f1426236a54cc0871ee51d0635187fc87d70fac58f83eb15322ddc33386050c6e40f450586d314910fae1f5909b0bfe2a645bb8bcd0e8242444dc903f149d1d06333858721de161c2ff851d1db61d0487a90f704ca32bc826c1ad209943de6108a38a1eb41044d24bcd8bfe199c507896313fe161c87789fb11e611ac0d48bcd205a0cf429b80b113d10fae54c8b770cce18141688145096e1fd42178f0509b2136c2118ecb04e604847b883eb02c140f62c18e99207923660d588d89d53152c75450f398a6284a878c55b01613dc630883cd08be007c7b8504da09a258a877c6110bfe13042409089094e0cd429b905a95332a640c68a94a1db41c48444ff588d6147475f87411fe92e9e13582c305b22e9a828c2510a96)) (q (ReplayFast.packedGroup 6 0x182c5e2900e92bf04ec1b348ed91da28040d4895e9283422c4a089a6a2a7175c13b495b8352256a7cdc58d1f3545462d09102a29f163475b514d8276445a8a5c5952285070e0c9822303851c4679e8710a2930fa41ae51478b1a13cc5f5505b8b0e416a8a2c61705490afe0f882be8a47183429150539f9a414a2edc5db0dc50c0e16d8f450605442612191088efb181c16b877c822f045c2095143835a3ada5b0cb611ccd45065a08c388e0f0074383513f852e073a871c1ab1d6d437631c851c9bef437428946d787821b5a6bbc17d1aed370e2179086906b370c41a8d029b87370c0ef81db1bb9370e6e181e51bed016e02c805a99cb1934324821521c50c2e314830a91af094446b405b80b6017c6724ffb89c2063a73cc05901c2088409a4e6f806600ac012801d05a242aa4bac4b1097a0532216c4c10859255e4ba89570356234a736d08d0652002a570c427081601545704e0f897211f4706c0550815129632084a51d9530ce3058c3290bb166c16382c30bee041442e848c9c1710447fd4af581f62bd2353c16901ce1a9a6c9cd931bca38b40ec8e069b27364c0f381dd1be5364e6e781e11b752c66300856c8917199424584a68e2f1c5c7068e6d0a4239e238bc7171c16145c70747178a36146473745b18b621c5c2d9494d9b262c644a48539129928260d381a914112e865d085c49b2715542a3853f12892c662a58543163120064398801035a204a646cc8d01a5338689f8ce099bf337c09481231b25337e8a08cde9b0f336c0948d86a2830494690513f8252048c6cc513d9d7a3d3289dc2d502c1351e6a384971a8144e62068f28a26f0c942008362986b19a425c8c349af7006c6bd513584d20af2899c17d029535ee01883588d3700cc0188d7a8b6f16dc34d5131809206da655c2d70b3632aa548c04715c1231e02381129173231c54881891171231e0c68187118d44be11c8c4d1d451cb61ba872ca25b0ca485f512b8782209a0dcc057037144a664f8112a1f7199487d4bc98a8e16342ff8bc90b92171c81543318bea12542118331217d449e20683ca933f267c23589aa933311dc4cc51258c7a16645b35123897e0fd2216c42d081544861e38412a23f10cc22f510989ea18bc884850c9fcf3f9c2b84ebb9d7611627b4c0571b95123e332848f094d2a660338a991ed1447629085191c9500161118004a237056c0a6418580b2061288cc08304261f4a88bc401064a0d827e1c4b31f85361e0918d86a22b03840365113835629e2888c4f922051aa62c786a89f2305142fc82c497630b6c445c267057921f623b8c6890eb0dcc73448418fa2031c0118f050cc60b540a54815902a184444548158c2a21f47ab8815202a186406580c708fe1cbc5d884dd16ba0cd4888826510ea21047c8853a90eb40c443a5111903640c44104ba19742187a887c5f70bd20a8a886cd090a4234aa885c26905b60a12884c1a50429441e16782c2a20b41ec881c59b0951440615285f908bd43ee30890fa8f43028c3d047fb89761fea4fcc58713f12c4625b8b10a1ff19a47634ed18b0e3b4238dc1830e3542de16786de8123036c04848b58b3222d22b9c4b10ae5405e25b90b696bb12cc5ae4fb98c06405a797c6411e5d0cbe1978fb8a0bb17fc82e4b518c022d425e3c5ff178d43f612b825501a543ee24284a686af01541ab4e9b812e3a6a87cc04b1df52276042889ca1ef020c04383f2a1eb02140438422a1df047422f50e98bda117a872c2d1010a0304061876121592f3625b8bcd08461e9c0be80d2a1230f44005506f82c203ec5cb4f0b84de3bb270ed06f1535386e01a8141058d2b1623b8ac4840b07c41024573899e2a220ddcf0b0ae505c612081bb02e1372631d863714f529ae31c863b14d50e2e30a838a994f386c6538dc89b97021c8484d7783060b126b3cd671c3a35dc1008dda9acf359c0fe82031ae1359e6b381ff1b95438e120800b1f1e07ca870c0b70186096286cc2b3053d42de0a18af49e0310bc7804f838cc63e0c0b050a5815e112a850c2390951092612481ee837706ec0ff81f88e2b010438a509b82f63bb284bc7d102c2021479780fb1e0e01540059091865200d2797c033005e18fc7768f2f019e42367e0800aa10f0cbc1e550839a5e38ac0ef8e02990f180c643507184760742837ca7d05b62942836d0bf084541ae09f8494a0cf00ec3d650578c2e3fc42fd4f5191fe242c16d8918942b069c50a4e219c4233dc7a88dbaa0a7069c0f650478306118281fc0bd01760be281ec28b08bd40361bb838f1a553fc61368ff088a7114c7b9c44f0bf538867b98e209fe309bc01a4fed847a07427ccc4c10852056c2114f7383ca07646844f699c5a077c7034ee19a62048c6cd4edf9dc23b7c85b4c7b814631ea786c6190bf20a7a52ac60314a93b865618af308ce2c5276fc46d08d22aca741ce3d060238aa710cdf31ea2346a6bdc2750d9932ce02a8112995f047c59c4cab897a403264fc0fd07152a6654c8df303c6346a272c60109c91e8626187a0979b12dc2094bb981f605825b0c62b1c8528de20b8a369657025c0b04b0381a6025c15c4af5886e125254cc1e103d6342251bc3391353119c733478584a21e124d1c2af01591d6e173875a9017166c31e84bd1d891fce16b809704ae08623f3c3eb097a134c23287e709a6) (ReplayFast.packedGroup 6 0x384a6a2c33f1f5135062e78e929a6b194c1fa4d1f8b9a172457e89ff18a724fc0d590f304ed143e629850e9a3b16348714d1980d634c2385c70b0b85345e1948fae9a173e9c1614ad98062007c086423d810e019411e8ad899a7334c6bc8d6903fa35ca683c17d1dd933ee1358f0a99f319a416a83168ef70dcc1c28d44862b18143098667196a3b9482582a1062a1dec7b94cc78b1a14e427985c1198e142a4ccc06513311b9e373909899e7166c88882150b423582678c1ab128533be2cd848c99db22d41a580350a0233ae1e0876899d316642ce83ea98f7167463d4ce787d24252671c0fb2235336616a831899a7334c70f82011bb9334e10181ff1b991dce0738772999f16b42d9840f0919333604182d1013e386a3d5c3bb0b321eaa65ec3e9177d26660cc8998970f06645c34c8f9e8e086a2dac379114506be8a6806c8327076c0c9803b114606bc2da868c838b071454cc03b153132360cf81d098e3012c7584c59833244c2389c04b0e251bb61fd836d0dd92eb60ef9114970b124c2644b5b86da1c920c2c17f208d038e071818495333c940364a8f80c203bc0694a6982d20894350499f80fe08ac7b049998d9a2e12451c0e300d91496294852486e70dcc69e83791ccd0dce1b683731a9d21be31b886e910b292454a82db14e922064cc899e90e712dc835486f8c7218ec534486789860fba42cc6590c9e181430384eb092121365a9883916b5211630282b316fd04560268114907301443038329229120d61598b36905318141598b48893b12746f28e0703b634c224ec49d03c6077467b449d9b7607a4684414f82fa12740a7482783ba078c68247e58bee228a3e9c1a5216d0d8e26e836301a50da6082814a83c320d43e9836903c220d43e9836919e91f7e47388d512291f5e3088481094d1f4e41a81e703d2077468341e183c233c23e6c63b14bd1d2e1bc836d1a7d19f6077807689db16243a54499884e40a222ac083010a130489d43b18b061cec4374021997a00821d7c3a90b12435c24c43638c7e03140608087010a429212cc6530caa22720d8c59b0e7505b62ce8e9c805314dc1bf8d52804300a406180b71822008412f8c5880431f940108c11016e030c12c81e903d60164043808300f20064015808503620ebc6e78dd71b6237546b18dc703a20a4c1468401064a0dfc06b85151b0637441b1816d045619f2010cc11055200821d7c0c3016e0064015825903620da2010c0210182031405b80c3191a304429b80c3016e097c54c87e486d3078c0f581e91b710d761358bac86370b5c3bb42f3810a0ade13582c8845317b47ec4029805202dc00c8eb0805300a43eb888082330314061808718e100a606180c1010a0adc01485ed0c2e228a014c2290f9a00a408c853705e63dfc29642f38a6e0bcc15b80c3005644fc1b442f3818a030c2764229810e021418d82b7075e14dc1ae863f0452031406180c1010e0214057865d0ca61854179874506e214bc29688390bee1f4c1d843af810e021429b84b1084617ac2fa85f90a5a14c41b4c7d3018a030c04385370e8a19441d887de86bb3054043802d00320214547835c80531454114802908aa1f3460a8493010e339c1928401010633340168019010a10bc1b488270e320d7419383af19c51f3622a8229018a030401680190a6e13743e686150a6620a4241835b06e220e2299c42708fa117a22ac5370c2a115422885330f9a20a643985370a920e9441c4533810e020c0168019010a30545e98573104e194c1ae84a70746213443388451072119c6bf40298a6614dc15b80c10052048406280c30c2e0a7427645338a2a08a4043808519b233ac6738497080e0c94299808719ce020c66683d919d10ade15b87de8fb31c7c35347cd818a030487d84dc856f14dc15b860f018a030c64784ec856f02148308537196a1f3400c802b036e021443c882d0fca20640d582b68f9b006401581b70106333c68b8cf904021f3467c80c3016e079c12f8d1c8f9b030c05b825f22310ade67682b719e51b0604286b9859a0b1a179c02d0032305425a835d074108a629b87d9045234ac35c865d0e760bca35cc6b921ea21640428cef1a32351c30a87cd10521b0415b8d348f9b030c01587cd0bee09ac82c47cd96ae0a0404285fb1d9613e432f82f385e6221235cc0c3018202142f585f50bf214c43e6808519de346469a82cb0d711f4e06180c1010a1f3614688a28d83030c060882905f204bc61887cc8d730adc41442f39a32021c6a0856f1a96031406187448453020c06180b7003200ac29b8229196a06dc67d8bf70106334c68c820121c21f4c0f38d1e8453145460880c30056073c685801922c234640ee82290d823dba114cd19032e0214677808319a6030c060820104521ae415a82f28fb31f643ebc5390a861f5a6a3c873050203140608087005a00640428d47015e137425a8c15108a0d74426833f1a6d351e0428cef010e351c42c831b885e0c6a3ecc7d90186006401581d11a1607748b0c1b719f5457e31b85890ad944ce0188435104e44cc209515d859e08dc765817b01a5438e2a790e28773167487e83b91d69456e16790b722b3086c07680a6a1172da48458cbea2af08fc254515587760ed2845c37919512f162c98eb681c3038c0708c54838b064c0ed81c49403232c0d58898934f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5481c8acc882719842c7842f08263a4c1e08e9b8b1a2b72574c58d0b0a2ba25d8c485153522be0c68187115d116e267845a8dc7163c16782d30dc52c763d2845c8dc716342c28add152a10bc53a8a0b14922c7c895902702561b8c7c38bb0822f198416782d7085e045c58e83c11d2716142c68b1e963b0b5c3308b1d08fe19545a688b985a622e258ec2d7059e0b4c3308b1d20ee11f445c4b1d885e045a570c61115c2117a115c22f045637c240ac8151ec5116e2178a890f4a116a585d04315d92ba65078b0b163a40e45744af595ea19ea0a8c151084539e62c890c09ce3164c82a4ded8ec637b23a5c3770e95126630384989cc30ef4899485d859e2172102c58b0409397e03f8e789a870b5474d4c6b8c82350a3f7c4890fdd10062008c6a87030e3c1c04db98cd236e268ac63d1a292d6e1fd8b5a82e33cfc0b84cab8c7a32aa0dcc19d03712bde2598af69c1f109c7074e1f82f23c4270dc36d1f592f362178bcc9887161c6214a5d8c062972375c6010dd5350e32690969a77162c86f4bf3898240925aec63f1e01228e1369084812b02546a6477b80a63b8a33dc10d022201545ae438780a20ca41f48358870300ec0f488a2860f0c1c186866286e717ac33d436f87020dcc1be837506de34ea1c0c77b17e60e1c1c08d4297e7397c1c68d368ef71dec73040138026391a43fc10b021237a23d1c39910ad18d64a585ff0b46161431b85371c361e8c82d86350ada2fcc28f88e5074e0f5c3c089330b86167443f91089c3717fc19a91469c3308ec0ea4e17867e11a48a04a1b8bfa147450d86a30b923ae2709cf650c45382e2408783095d37b61f5859d1d31375e1218cd89ba313043584dcd943618742e78f089b8f163c85841cd839a2f7a6e2c59d0ef92e965d2861e88b3185421384589b7312f42744a818b3a2a026d8c5910a391dee3bd8e709b4306747a64d9d964a168c5934d7f9b3a048c6994d678d7a0482439c4db10e5348e30286111b8617ea648c10304e9323625f840a96e7111c6b4488b80fe2dca387c0550e1d21c623e8851899e139a420c45f01f21daa401c54321b51f760d5904914250a8615082a3047632323cfcd8d024634222b8c2511c5914461d485110ae11e362408ee48f1313cc6a24783884e102c02a835900620cb4194845908be060478c81211f6e002c44d47638b323a623a2c60b0d4b17f47e84675835612822dbc63b04d21e322d8c42f1659148e3c186a50a4514ce02083410b6e023a250c6030a3e15ec317868b094114a62ca81ad0ece1b94250d1530a19113667585f522550af63018ff4836b067c13a40f181e2181c32b823f030636846d880fb036a0af44308cb307e50af632786070cae3ab46b483f4836b03c432b823f030636846d88411036a21843a241b58c0e195c11f8411099e36e43a240f1836a35fc11f81831b4236c44018f0701e20bf40a282c11f9619a438e86150f3e11342fd42978a92151c56140f1847e060c6d08db1100603ec172909b036a35fc78380f10e3a1e7c7808297045103c630c823f030636846d8880305aa03ec172909b099e128c08381b51afe3c1c09580850b42131438e8e0b0f3e12842928263053209b422f852908ca14dc4638cb3116a03c415e86230f321a0429942bd88ca0c342d88c9905b214cc3c087890dee19d415e8a5f14c241fc53745b185b214cc3c086f714fa222c508453384860c347bb85c28a53042c22390a2836b08fc0c18da11b6203ec00b81b502ea051417e86191ebe044c23f9014836b1c7473a88030cd208fc0c18da11b620b5405c88411df2166c648823f030636846d888030cd221042d88ef90b363c1c3b1852900c6005c184901510a214cc0128017036a1f72250c183047e12840a28525050e0bf2428c0fb0912044a3b1c0b905aa36845b38d230cca3be42cd87631dba0c722d8c71d047e104403286150b61200e11f81831b4236c43fc82f9028a05047e586191b8a005c3ffc0630a66044a3eec7dd10a2200c2388d668fbb018c03088710ffe1f740d48d869b8b1c746bf87f9030608fc17c86190c8209ac6e286570f3e17ec6d0823f030636c417c81451f963714328844d889a13ba6e2c23f030636846d882f9028a1fe420881410c8209ac70584f9113612346dc8dc199660fd26dcd011079536c60b0913b1ef1368625b84bd1f9535fe0c1823f0eb202143b0913b186212dc0ba4d7995b2140c76c8f1e9ae7099c3f64c2b8c6e30aa68bc40d1a2d05460a5815102fa104a69ccd3b07b234e248ecc971b41246e48d891d125935a602a901106b5358604481ff194d247e19f89e0923b247448d8339123d246e48d891c9aaf19a47824a7f85b629fa2dac5b507f63dd26a9c04d02c1352e28e85cf0a1503fe07f90089a8f13542304d158b36406a688c5930b122c7a08bc11717a5343607d814c814f01340534b9d81a208e45ce4921891a086c2078f308a83248429c8541123d2486490854912890e462a983909a0316647c2450f8356143c13d469788d2286a06cc04101b2055c34b813699fb012477d48278b360b3c10d47098c061c220f1c1e31c3237bc0ed8d5883c7209c68a81e91b8907766a381dd03c6138467e41e39b82078c68041dd83d2077468884e11a19351e6a38ded09c237aa6a3cd471a96076c2708e169a9713846ab4d479e9e) (ReplayFast.packedGroup 6 0xcfc64a40c98b36198a012c34b1919008e69c8cd0802f005c01280230e62044a063c3210681009601287e08173392470185211cb1019633482d50639018e2b3849c804b0f6c012883a80c3162461740259eae009440a402783b22cfa012c0631a4201840138017019202e412e80250046343c16a82910ffd018601280c7004625d425c84bd135e1f2c3da87bb0f82155423887ae804f00943e880271cea3b12013c02500c6348406580c7004e160c2cd859d079a01841068b7700ca1e5c15c40658f961f2487187b480c3009c2ce80cb0b360f34012866900c63d241698d21018e0194030802303c2157c3dc8cd905ca1fa486887971dd91fa62448f928f731f2c3e48d1d0f69018e41788231a421ee441080250aaa19a43e8806300c21fa41578ce11cea1194244816d0c46207440d8e710f251fa6410858d0aaa1fa48a188069a430554687c023002e043266fc6390d4920be417827d055d20be241806300c23382012c82f1abe3f6c7a480250fc2018466f8cff1a1e3d546904cdf99be1f840ef8f551b05337e6c78025804a3d347aa87e100ca018c0308cdd99be04a40928d8703b233726c1c7e100ca360c0938ddb03b637d26c1c06500c6360c0ed8d8a9abf1f840328061019202e412f8f4903c135567a186871759352624983ca9a1f019403081e503b2343a45fc265117d2f862c6853917c1347e2c98e16902b11fc40a4be189e62f82417c82f00c601847ab847f19c120be011801702260f6c417806300c211f46704d0b888e32ca651c4f32175325e0f28d0e990f13cc29c850a990b0b2416385f704d6060c362910290eb17fc7f5474b8e96354443a8e72988717dc2f685f30bf214c479188628e9735543a58d4892fb373c3158dda8b4b1bac13c85d30bb23fa220ac5a5082a17024a0c607193e110c3bd48ed928223b2491c5b90b7e38d246bc8d712f91a26344820488cf119c7938fc50a96248a1a1c3dd00820db419086ed0e220d0a24fc49f081a421a165c2cb1dd915c62aa857098570c8402f84091eb510de21b84350069247664b891d1abe0f746d54c058b3a3aba48bc8e3049a245a1d7c4f70b460eba5d8ccef081e440a027c04f036d2d4631d8a7c969b166c28084a8963b0b3c34c42cb9a160b2a1b4c17b05820da2002c37900092c0616682c295d341344798ae1835206ac4b14ad5885e117252dc3910aba395a52bce5d223a381a50dce7d0b7638c2500c2f5214e3b2a1e4c0c5078a112c21187590bea0f224f0c07f04423d821d9c4010766445a4edc27b1f9a07ba4ebc33f206e3512148c669063a0a4466c499782fa103477780311f81165e4cb8adb0b2e26c24cbc5950b26265a4eac54b0ce9274e642876e93a3301460e48cf919e43344f949c78c7218ec4e349c58bfe16345ec48cf88ea11ac4f048c38bfe416a460c58d0a3922fe3058f9e91733ba47da48b388361712434c5fd10d122c623f8110915f3fc401a8501113522b62a685931435045e6f18e2b03b2380a00dc2d7003622e206ec0dd022d1e262c290ae8e47103c1e544e989aa13a2330c58f1d3518d60e882350425147e2c789f088cf151c7e243f98b1a19d200dc01b08ca0fe200dc01b07f3198432a84ee822f0f641fc80a48037045c0c382d7114e121416b847d00360b3c4608467118622b468f8c5c88cf05447fb88b082a336f460e411785a611f44ee8bb11fee2a1a00dc15108ce18d4232801b0caa1984167851f190e045c32a86610a3e33144e789fb0c762c020a8c01b059e045c0a846358caa19845a684668a3f11f45a6446785ae22e222dc8cf162a062c54d415194223ffc53e40b185b644d200dc2d7059e006c308842f0ae6133c2428b1c80370b4c16782d7022e006c0588a5b115e02c632a866102a23ffc453863b0826274c4eb89d50c02147c317845b13a243c405889d913b614dc3c4445b8672119c5a84151885e1204570401b8c22045c16b82cf05a619540a8845b0fae129c87d84650036372431a8bd7114e1b8e0c48a048c6b29942bd88af138915ee65185d91d7d116e16982cf05ae045c22d84810221006e2408611085e0b5c167865b0c9a2cb489584db06d2052c00d87231dad116e0a886610c2210bc74e912b08b618d42bd89dc8c6b14dc3018dc90dc618d44a58b0f163e2ae41288c2a8c6b18d446688b31402099c62146359b9218d40c58b1312862b9c0d590ec8dc7246433a8a948c6b180c2bc8ebf0ce21764133843d14be119c53741518c22198432a84870162116c76c80b10a6e43c40a8857b0dc6254c31a894e8dc7372437188bf0cea29d245fc267117e232c5008c42917f062c33a8b0e8dc723340c58b128af7229c209c18b140905464ee8dc9016214dc301857b0d16246433a8fb514ad045e16b82cf05a619542c786e30c32054408b80b108263b647494413950a16340c388be822f104c26781170b1e2ba456a8ae4958b11c45624ad595aa27c2496c58d12592ba632d82d3059e0b5c08b86e30826133c26d8e61085e193475c912b15d13ae630c8eb89cc339845744ed9885e44ac76b87a5072a117a75cc7a506d20acc1504e9d8f4a117a541c46f08d62a7a0a8ca83022e10bc0a88e929cc310bc27c912b06d22d72541c413099e163c169858d159e0634541415185ae19841678e610782054400d835b1dad2c2e5858a0a95ab)) (q (ReplayFast.packedGroup 6 0x14e427989d691fb10a447e8329084528d65c0883b103528be30f87930f2a1d9c6a54a25896e05141984a1b8106086a00acb4713f222ac116801485b70b6c7de48fd885241b47e147898f1223f450d847908e211dc5128a3514821cbc53f8cf9145e0cd45259031148d286e47e860b156e3e5450748fd91fa1e242388a390f1211dc23c88fd08ca2adc50d8a2714fe0cd42fe872f19f2204430f905f0f26457c5154a1b8c6e28f42c386a50c12286c51f4c6f82720e7a47ecab70c6e16143a247898f12283c3c48c6f156e23f452381ab1f1531be3c48d13141d251e2c6894698cf06ac8074b4b8bfa161485e4789956e18dc3c4495990ae1fdc63d48d591aa1f7c0d489588b6b2d2c6338c6f064216d26dec41d131d36ae07c90ce9b4716b472c4a8d883a2b3a45bc8b7030e40845464bfd8bda2ff26c7c61b052d172e23485ca8f83130c3e042918c7e0a42595c2d31655190e2e386428e5b039c39648c581ce2312643c58d190d0526167814898d7192c6354d8b8c9a361e324821a924324842544315854e0c526a5c5ff1a950cbe018832e9a83184470547e5847e1f9240ec083103916262c28fe68a23162428845b586f216d2321c6431a8135861218d6094d30394534477382d61dca0e2c1db0389360e2cd915a899b180c266472d87f61cb2462c16b1ff520568568814916f22dc0c688c49afb3914725836d1ca9357e050805507e9333655b86a497ab18fc5ea8ccc9a2f002c68b84629437185467649239246286a69cc4bd01f644ea4e0c6510caa08524dfc9c108d226fa69bc13b226d34860bd86c49a3f0d341fa4d0f8c1618245224147828e343c22585f91aed343e0a384229887179462149078c7618dc4834cfb88e22bb267cc61508fe33b6213884099af00c4218876a99ab290c2348a38830b0b540c2831894ef18ec31b8a7686e30abc67c402980520dc46d18d3699a34034696837f1c8d3336217882e98d3182c132847118d1331667d82a49917327c08749538866322a33fc4bd0cd219fa386c63712a507460e8823504290c16182870c82e305c40054c958c762992645c61921dd32161a487e8896312c43314a718c7629c2640c42708c50e7623f839c90e710bc4394c5d885e136c657445988fe11620b8c06902e1315e706803498733c741d042f185de0bc40694c2f991626ca5fec5f90536118a55ac1391543006c10d47bb95421eec55a4bf39b2e048c696404f842a013c10c4aa18f7616245504bcd823a04325b1ce0f08fa0d645b14ab78a8e2ada5dac63b20b921fe31e887e89a3134487f4b0398ea40ba57bc637163d29c631b8a70958303e41514abd85da034a55bc55512952ace1679104955f10c4417477589821dd2554c309216d2a8e19a8a7f88fa2d8a52fc4bb09dd294e16b80a30986058250fc47118b90a5e14b8ac294032ae44f4858d21c624924c6c66919b10a5e0658ab9144e0a5c2c68744852f0a5c55c49758b5216ac06949419282287c4a08a7f14a5250652f82db144d22f62ff8bea8cef19dc29e43ed89e23f721ebc13d100d07d61f6909c8047008c66b83d707ba335206bcd7d0072035c0fa48b58d360d62344c2d70d1102ae0558214915f06945b54017802e250243fc017115d1dee00b877a8793005c1e4485d802e280241ec01710fd03fe00b80fe9077005c6f4482f802e40b2411c0171999208600b8f68903b005c8ae43b9802e0ee240dc01720ad0d8e00b8362885b005c2164815802e42aa403c01721f91ffe00b8bcc8fef005c6e5475b802e1d6a3f4c01720451f8600b8ff08fab005c58147d1802e429a3e6c01717e51f2e00b8fba8eb3005c3ac40d3802e034a01ac01700691f2605a91028f832a043b187e68f77164c2c38aa287f3152c1fc47b98b3a406a2e5c33f1a3e17242e58c811f511ed67388c3889d711c4275470b85aa130c892413382662e2a344c59d0146086a33cc6810b1a44242e141338d121dba098c131026619e2275ce711fdd0f9e2c686a486a70b3c6424149a0f633ba065c639155e032c2148637158220f43e683e7225605241a98ceb009a02d21a9c01719da0d4c45a43e78c722abc1f380cb89d62ae406587b50f9a18dc560870b0c722abc1e087b910ba26342e986430b9e33ac27c8abd0a7227a40d68c5704ed1ee61688f9116211ed631b8ac10c7216c455744eb8c722abc2678639155e18dc5608ab90b6213aa398c5f50ed113ae55584eb154e171c2e78ac3052e2ed46a2470b8c6e2b0431c8aaf0f721c7431c8aaf0f760f9e25984290e622acc3858637158220f43e68aa70836120483b840b17fa108c02a8335117a04ac0a480b507ce1ed2057c411015d1eee3dc87310c6e2b0431c8aaf01961c762cc83c119d6100c27c871c8f731c2c31b8ac10c722abc2d887b915ee120483b47b98e6218e45578637158216c406547b599de2632065cab915562acc553835501951cc631c8aaf099e1c2c275c639155e199425884ea8e172b0c385873108ee2aca398c7310c72133c55747318e16119431b8ac10c722abc3988edf08522bdc59690768e631c2c2328639155e1f34258873120662aac3ea867a8e631c2c2388ac28e172b0c3218cc513d1032e20d80ca886f2aa43fb8ab687b7005c21b912100690f3605a85fa868309cc08640b5802e02d215cc2510e150a4625a86d88197) (ReplayFast.packedGroup 6 0x282a569cad3043510fe19f843e8827104c2c68beb9e0a27c25e1d1071dce42da284c27b0a122f0a375cab717d62adc2c986ea88273734209481b89f2206a6e6c59311cf2adc5444413956e239c2c98beb145e229c19a8a7f08252fae2c98f5291cf202c473859321c62772473c80b156e164c54488e6945f17f451785c90b8e2faa456c4730b2622b2562d14b135922b6456833b1b99245e5628477122d26562388994951321a42e385d31f3d034e3cd8a88805b00b406948fd8a02068a36cc4b311f900160ef80048857181c36c402588560092098c07d02610e7605f839c8e3b18ec43a43db9e460f6a2d8c71d0b6100161fd8004882b161420a43c9817e0f2206cc16501b12076076881c95eb12cc57a4ee39da23e5c5914d1181f6426a55fce190abe2afc7788d92957f157c798495d8356269a47ac26504ce23d2459c8370d4a06a431c895c90172adc55f880b11661634871870d10d12afe40588b315ba2bdc688886890173d5c40588b30b1a2afc871894308ee3b8a7abc80b11662974570858d1e0a1bae8718939067e1baa782d0e312652afe40588b316ee198447fd0e3117e23fa405ca5d10162c3c3308abf14ea18ec23b90ae957f33ec55f480b916619844058fff14e9202e52e880b157d33ee2cd90b7104e350c041809d07ae1d6c5d885f7016a0504164480b9862202c2f285e11e092a8e2c9906293fb3f1c35248b394ba0b4c50588f313e2153c2c98cfb154628142e589fb08ee188c3c987990ece1a0445982430dbe283c4fe8ed113d20cd46e84f5588fa1faa7a9c9fb067e11c47094f058b36350c85b8827176220741eb4cfb914e1b8c551c9f1141623cc2a78a5d19f6283c27589fb1546230a67dc9f1141613ac4fd8ae18c0e2b82380c0bd0e020c621ebc1490d722acc20783d6922f245c4f94c378b363c12570c63d0b36146252eca5d15c2390c55b914b21c6239241bc643106e1a92570ca5d156e23cc57086431c8617f476086430a1a172461b4a5d9366282c4a581a71c8633ec587847714b933ee61a8a0b18532adc5768cfb18513d3e30f914b15152aae19f833b15553d2619f85129e7f23944a5914b11e51f663ec83609e63386424e4f2598fe42ba791c085010e112a78fc2d51cf91ebe50787af14f507260e481d095a701345694f1183960a92662ce1f19893c2e005830900e92abe55785f908c53c261ca84ee9e0b21cc25b82d70f4e201c10a478b855e1e2a767c66b0ef930a67678c290c391bae43486eb211d3c062c788b29df303bc10e4eef8c7242ba4f2c41921662792774cde31a5e07947154ee3a15e3b7e31d890a9dbb2a2c3524ed98c6e2b8a0e4c1c901553b0e30c85fb08be0a3c0054eb989061faa750c47908e22aaa258c669096110ee236843a922f11c43da43cd8c7a0f323bfc77f122d251e2c2894697ef020c05b80c317ed2bae015802d0a0526161cc83f48eff09444c242bf9d7a1dfa134c269057d24de49b854b15d536262c78ace930b092c4c2492d8b1e24b2539c9090a9629ca6c1c5910b1a23724b9cd890246340a2ddc6390c7625ca102c5bb04092b2e19e90d487e73c841f947418e821472546c419151910de56584368da317fc3684b078952100c27f83ca957f360c0268826906f172472c444da19220da058c0b102561132556c639160d2a9655f8aa507522ab217dc33f1ffa35120bdc2c305f60b0c0bd8eca876b25d41da4e9d867634fa74dc5910b1a26c236cc4bf0db115de28085769b9b171c6e645778aee368a6cdce57024a366a749c3470b320efc4334e8181a2407a33cc5390cf139f631f8f529c9313fc72445778b5a02d42bb80c30b6539ee7508af09ceb18e451d4ad3a2b20852565cacb15a62baa739c5470b952b4e19c833d15b52b2e19d833d1595146e569851a9cc319941d546d98c7a1b62258c63f096139662ff902a8b6713fc6d18ec30b6539261df87689497168c58d47ff842e292c7e484628f4f0f143d340d390e6034c3ff4e478c7629d2721c5911323163c2c689909c83204430f4e358b32372a719c56708ce38ca689c64b0c7e192431e800b1cda344a705c5671c152dbe73b8b6f1ab138ce2488edf1cad1a5e30586969c6316b455d8e5c9c2f185441d8534838f05940b3815317ce071a705c467023537d63b580311d7537a6809803107a124f649e89509b5b18544204aaf87162abc01a4da58c7a13e424c492b883a10644954d3f9a7e048c6d24b83957635fa28dcaa508362ac21e1cb831b59034e1e180d286f30de4684451989723b1228bc5170a32146c72645179bfa145c7044dad9c9236b469743799bfa0de47004dcb999e12a26dfcda31d46333c27f8ec29b4712a420180870169132e2658b910631325e64b8f6d19fe077c6ed4c979bea325c6df435b80aa0d6a6a5c355002534a66dd8d6b040237c2689c3f511111d2e11f8fa0805300a43a54cd19f1a34c25b7c3791cfd0e264038212870b0b7c13f836d05010e0e1c48385071e0e0c69443859a620e147224b4799a22dba009c013168e3e246964b83970634b41ba8d2a97070df45c1492392463a0471985bd1cf52dbe6988e5506f2392a49ec931075224f25a3ce4106da34a2525c0d11f0129066ce8da2947f41c415143899caa34b41c48e428d931b240f7478b863a0c5c5b782370f15148e2918dc693af))) (q (q (ReplayFast.packedGroup 6 0x10c1cd85b4836b096c46c89110ae223aa057c8ff015e420431d89cf229625e2057c2d109a617d4057417d896e405c1ed40098a8e002208cc4f90dad03de2cc80958776219a004c0b10c361dd404a86070012028c2ce811915c2146408587ef18d603da08cc7750162130c04a860700120bf43c9876701461154085913b02121e6c08c8335069a0d2c63584431da200d46e2817d016a2d3474286b30d121da42078ea3062201cc0cd85251dc105f65078f7b02df0694344411981621dd442b800881ef19fc07b8e0a8013186c0048669012a02c430387750f82245a004c0b105aa1dd404a810b08aa186c3978009140205bc08c834b0fa220546d282e707d904662cc872f01ee042405a81191b4a1f441df90c682df1dd404a80b10986002417e87930ece1cbc5008599084e115430d816f066a3f7427881b50c2a369424680fd07820fa41da913b088e05f43cd845c836b1cbc2ae8ceb02160424223837b00e602ec776868282df1dd40048ed707cd04662ae802881ef3bac03940098eea002417e83350f261d9c76889b9141d0026058809508aa0f5c3ba883d0212130c397907d07d6363c16a810b0c0e0f540aa85ff21d60bf43c987990dee1de434081b50dea23043d783e70c1622fc27a849317aa258c4e782630232107420a81f10b6e09a42d38fd311560aec07b816f049e00220dac61501620fac21386071dfe1d2c2d8823b036916c605883eb0e96400a1f3c6f50c160f9a1ebc77507ae0cd42d88e9105f911367c7824087af025405887750e5e0fac6c7810b0c361574339861b102202c43ba84c3012a41f430e83eb0f260f5c16a86f51efa22fc328844d141919ce77f807300510ed62cc84c305aa3bb40b08683070e0ed22d8d0eb1dc50f9e53583e6847708ec12e8672836b06d42fd43ed8212042c05a8e3487af283c29488b912ed0dc607d8cb285fb188c30f860b07d90ba64de877a828f0f5c58e409581621dd404a80a3098644ec07d8cb310ad025604a82fd01620fac6e482e90b0e051a174c0b107d6283c849914b133a287c4bb41478dea230434b85b082331e4c3b38ed1066a1e64340877913f2170c1d382431d660fba04ac37103661dd42cc863d0162130c30d80950bc213e4342830505ce2afc79f40958eea166404a873b023102561b8861b05fa1dd42cc80b109860abc71982e9028e157c36b8683012a050408946d792ea2e4a0a3c1b31bca051c47642e9a03a0ba4056414785aa02bc0a38e5b09c23952342c5f71601134e1e08b108773186c440914b08e211dc4f941478b3213740ba9154815f18f426183c11a021b5c0a28147015d0dc617e861b06e223a44408f4f176a1e4a1b8c5ff0c461e4c1b8914b0b1a2f644bc43718c461e4c4e78bb512c50bf605887750c36134c051859d05fa43fc1db84c3014644ec0be8c3107723a1217ec4c3014616743348685227634e474f8c311e460dc40be82fd1dda0ee44c64371965a426c1b844d38162134c23287ea8b6327ec8a589a089a702c43c586230f261b9429485b109a625e482684c68b631e2c31187930a521cfc05887750c3616c41b8478b816219a416a861b119a134c3c548cd951618743c9873f01621dd430d88cd06e1245e33482d50f1516c62d889a1183a2692466c5b113f630744ff42fd83060bf411f8b928eeb1dd46e6880a8eeb245c232880b034a02c42c68a8b0c3e1e4c3b38513066a1dd448b846501621fac46649bd80663c0a4b7c7f30eb5245e40581a5179123a623b847114c523364df860b122d23065628a0490d3083c837481d82fa3b1a37acf3113850fb65218cd508e61cbc51340b18a8e1bd43c488e9016221a41f6914b134e06947ab82cf216e209c724808301421f4440a8e8110390fb6305861f0f2a17fc4ee858d07da258c0a490dd13fd0fb630f87990d021e4c3b385991cf223342d084b5078234041f683ee90d302c43c488e91386452c4b7858d029239d443445bb834a2f0a058c0b1117e02c42dd878911821e043c9853b149a163400d8eb7034a33ca460c9c514390fb619a83ec81631bd43c488e91516187c3c987950dee26f44ee80b114d617fc46049bd9516187c3c989c5137916ee7ad86f511fe187c3c9878911d2270c53d858d0b7529ee37b89dd016302c44e748ff8c163cc454548cd8c3e1e4c8a5905d0c7227fa37ac5470de921f627c8cea8deb1bd42c386371dba161c54446f591d23d7c2ce88ff0c0e12fc7778a0f119a424c52782650dea355c43e46f58c0e293c132909314f61bd443ec87d16251bd61698ec509621bd40978b049ddf3d7c7b188e90bfe2a2c30f858d0f262f644e78149179627fa47fc8ff1ddd3c8e31e859d0976210c76285e50bc23c8a47fc58d11fd3bbe7af8a0f1eca23a44fd8f53140a16340a484691dde27fa7b2c63d11d2167425d88431d8a17942f08f231ea53d8e2c68a889373452c4dc4f5f9eb6258c2ca9079106d3d6e8a58f57917e25ba7a9ca8b139e18ec1f34f31a29625ba2ddc5ff0ada2f1c4e381ad0b7505261e085b102913c8e8838bb10d661d6a782c7930dbb17fc36e417ba22216ac0bd443b867a10ea474c54711d2104c6e6c1a5229d23a647388e90826069428f883691d3153c47448e78a8e164c20981a5106d104e473841315b923f613888fc91cf37342c788e69dcf15544824dcd8826) (ReplayFast.packedGroup 6 0x35ac79c8e00812300346fe87ef1ad6206c4108dfb1c0203bc6f9881500be38041fd83dd012237e440880d501b23f2c26f87df083d02460778df300f6380453486910b7e024470340d99c020f7419083fb00be204424980d91b66128c1d98dfe81b3010470083dd01de37cc40880d502ae1aec06c8533044a03cc21c8df9080a011c08748219e2a206e3d7800c8fbf1cdc7ac8b5a8803035405d808f08021f7a3f7c00d01d61eba110c45102463632006ce011c0a13847028dfd001a35ac03d805f1c020ff440880d502d608843b98f610e660c9420f8d0907aa0f641ee80ef1bfe37ec6f9804b0b7e381c1cc87ee84431d5c68480ef04411d5e0b58e0107fa204406a80bf064a1cdc3ab841f07aa0f641ee8dff1bf62e14794432580ce38047ac81290f3e380c07c8b5b00a3342c6fd400d9bfa38140068e051bfe0c940b580ed1be6017c70083fd102203546f88fab13c100360b580ed1be6017c70083fd10220354006841f0b7e0f547038df113c201447ac881a80a303ac6848321025237ec7018051072a1fba40dc8111c020ff41b0400d80be38041fe88110e6e1ccc7ac881b001a1dca40dc0ed044337cc1108df0902b16f470447df8fbe37fa408c36b1c020de46fe836d21f237ea3f7c32906b102460488ed31b751f7e0aa81571b6603ec6d447b99a1635723d7c4510f3d1e2e0948e028eeb3cac3cf42fd8146167425d8d1f05fa301233bc24b035219da099c24b0352152c0994601828a180235ec7e10d791d6616782c68c030d4c3fa45a58c02169239dc59b220e17dc6e5471b8abe253472e444d9f7e014c38d844d036d1c6e43481b28d4b387405788848c131cec4ba456f8946449a29dc609194614ea202c71b01e10a0e3ac808301e108c630f87950bfa1a946d8899083ef06cc0968bfe83bb048c5ca412d95d204b20cbc1dd162904b64a48a0913610396405893c80d304b400f87750c7a1904018803300d21d2c3d74069825a007c3ba8031006603943c5806881cb007c3ba87b903ee0c4c118805d025a09043ef8283080a07e467280e5032e15bc77981c703f6222a3efc01f006200cc3c547b9825a007c3ba803100662e443d7c00b0f171fdc1c2412d803e1dd432686470c8200cc3c58b91025a132c4a0478b8c9a18fc323863d0c821e2c3a583ff16fa04b400589b7128208e418c478b8bde179c31e83130a6a2aea3bac641008a01cc05f8eff1a251d462c890c28b1713046a045098e7e1b942848b1883e3150c12581bf20a642620ddc58b03e206ec7da44d589aa1d422f5c5f90bd63c423a8c9150496260a3a0ca7f1d41088e0cd8c9083b317ec75e81051041070611181d903811cc630c91008d2b1a547ac86ed0a2a157a388c6511a691bd647c8c2512751ace476818d0d4723543ef89d9034e260a34bc45f08c210bc76446858cce33622dcc99b209e27d2288c58d0e81134e1e0873109a50f7e27a85851d1a14443a787510d4618c47ee85b907bd19e62d186788d07180c7d245db9006176c628467387ba3a94376465f8dda1c64349878f03520d0a30eccdd192d03460688c4c8b6f2ae45558aa68b6b3c841e545b18c2639822d3cbb9118d15c656c810d0fc22b02292c4191b7914666fe84071c090a7e7588c591dee0a7a26ac251049a2372206c431218e118c20684dc89230b5c2ce80a309863e0a244c63f096a1ee222ec18d13b1113679790d0888711340f9443b8ac601cc24e442da14236fa20ac1ab12b50b9632082e4862b283c0d58a0f035a2382172c26b05ca0b3418a43ed9e420f421f3c9ab031222821edc6510cbe0c7211dc47f021608ea176c2d505da0c5a199c3bf06650f5e012810b0fd10ee61359106876b10744d4437195ca0cfc579434f8776100a063c711018d0d3631e881a85cf185c23f810b107a14c40e5823a819318f406442bb81420d3c60242ada22212342d4908684d33994507423b990a10b2057c0090f1202c405786890b3206d40db8b4d033608ec7428da5225d08ee05182d7098641ba057c0af0e5e08ea0dac4c3013e3a2a057c547015e06d42328a5f0caa193c27380b10f12166417382ad1d2618f413484f90c2a1da415d83e918dd0bf605182d709860dc40b0423b847606d2173ca01110626542a6914a855b130c04f8d4c84d302bc26a8789165e210c058826907cd06d605780090f12166405884c30c3606d416b80a30d120ab415882fd1d5e0d3483742ad81621e240da8689015e166405182d7098641bc24482e6836b02bc0da847d055906d60da82ac85fb186c2b385471cad0ab630d80090562096c3c485990162130c2a38e570ace0ab409c8984855b06cc6f18d2f1dd21f7c0918e83042e36620dac61b00120ac40578789055a28042b38547165e188c3c9873f04b638b40d98de5036a10ec48788d685cf130c5b983f484d31f44854826885773abc1a79128855b120c0574269816a2e4c3818814815f151c057424f877e00d2057c0090f12166431e80b10c360ab4057824f1d9e38ca127c6890146130c39782d720dd02be004861b049e163415680af0ace3c92057c72f015d093e057872f047711e450040af8f1202c41dc858d015e08ec2c683b90c461e4c2ff90e30ada171c459423b8b1a002430d83b90c461e4c15685ff047615b42488c748477188c3c985ff0ada2f1c5178c7518fe)) (q (ReplayFast.packedGroup 6 0x35540e043258c0636c40d387f080c313dc03043218b0e154456543018e7e3072174c58d1b110b0e3f9865d16550a660ab894e84d30bc416142478b1a152c0d587ec848b153c4ae422b8fba173c1fc42258a8638b2110c6e518cd087e4618a7483ff29b40c68a5883d3439c2e141e7856628fa0ecc2d3019105fe47a8ebe82f316342ff8bca82ef2ddc004416ba14201ba0b2c28b055d058e71e8e3906fa349a0abc51714ad052e574894b1366069c5054137825a2fa209ac12d1bc9043e0128c56820b25d48884101808a169a07ac2cd174d03ce5078ab720bd03b602680fb02b60432071c0e30b1a282a071c58d1851037652685a3149d036604e821881ab34cc0ef8e2e818f443469940a58c061b9a049c58d035627542e98a78812306ac5b5876f0d1609dc2e984a0811f06ac128858d178e1b22028c3fb0ce50106047804100a2012c2c68836811f2ba4020c08f0ace010426a804b0366096c1598dcf08ee11c409488ed0b72346c04683990d61023e26a805104b6023a020c4d500a2096c020855f011f0acc716404189aa0144020825b0a2a0acc7168e2b0ace0e541cd836b1c4a389c7148d1b00860d0c19086ed1aea1c642be8123068a364421c8daa808313540d98040811b12ec25e841280a32adc025404184b60102025c25b03661dfc09680418566373a01fc4a104d100e66c2812319ed00b601680391ab207946f7403983d6079c682402d9c6e34940f48dde8023124c7d7400f96b601041ee80c6801b2f6c174400781f2342a000c001000e1b0c684400780ce04a470187af0f3e03e406f8dfd002236cc003800d022210e42238dfb1aba0c84086804d1ad6055c29983dd1c0100360bf81551c0a05ac06f80671bf236cc28c80590019001e00880670252380c3d785191bfa001c3cf80f901be00046068c0f0eea1864227800f1ad6020c026882f219e342c23f90011bf6357401e87250e3e1a3c03682e90875003e6d985191bfa055c007401180ce04a470187af0a32001c702816b0f3e03e406f8059000202140bc879b1ace00b46b5807b002205540c481010296124c1788df102c6132411685811c121ce42078e0106f237fc1ec841e805b021478d815b19c60bc478b80a6802337f4007c0f91a1600e46fd87250e321a4c38a8e00800f019c0948e030f5e38140b5879f01f2037c02c8001181a303c2fc85ed000e35ac03d8011053209ac6858dfb007237f428c803f001e36cc0428e1f0f4a00b43bd8e011a52386a007ce0502d6037c0ab800e807f087c7b08f590e4900e607c8d0b199500460038d6b00ce04a470187af1c0a05ac3cf80f901be1dd410b879b019a36cc6fe851902ae1ee4007c0511bf200e403d805900021c9438c8f590d263d84046822503f609746f940078bee17b403381291c061ebc702816b0f3e037c02c8c0d181e0134003817f02f236cc08f800f1916111c23f90011aba0a5a007c5191bf20554006cdfd1be21c9c4cf80111eb20de41b04007809a020c3d7879f01f21dd414c86bd1bf2044c18f8dfd0a32111c6ae83611eb2267c6f84001816e02ec00385ed000235ac075800d02aa1dd40268570801b00046b580eb1a1203b46f98e01001a38141fe816b001e15fc72f8df0801f00046b5800f01da37cc075800d1c0a380400380bb118a0c046fc82990ee900060068e051c0213841fe881101aa01ec048841f0e6a1ccc39c86930afe012c462808f000200fc01c87731b76342476a8df3048a024a025c04b017605540ab810e812338041ee8dfb0096380405f83d507b23ca46ff404b8926012c0488db3014a055c6b540a5801a001c24980911f86012c0aa80fd022902460258155000e02ec082814b04d602446b580eb0ee90246003804b02aa0da46fc8df1001a38140bb8e0107fa03540488df301de342402c899f064a37f2048c0070096055408280bb029637c403f83691bf208ac0068e0502ee090c0ff80911a12011c1a040919c02003470283fd000e17dc2f685f9102203546068c0f00ce016401c80e301ba02947108dff07ba07646fd404b81e635ac700800d1c0a0ff4003881101aa02ec27080911bf2012c6c680f51bf61e7c09280d881eb0f7436a8714812300347028e0109c203cc6b58091118a0c046f980ef1a121d5c6fe4091801a38140b58e0109c20ff404840f39c02003470283fd000e02ec0768df309c205ac007804b1bf20c0446280918d6e1d54264404b82060a64090400f81d61e7a006c00f1bfa00346fd80eb1ad6010470083dd16b61c6419386930765003e0068dfb1c0237f43cf84511c063ce40078d6a801b380400683fb1bf900360068e031e2a1eba006c00d08ca001c2f685f908be001c2f685f90532040c3b5400d9bf20034684804b0122036678a8e028123003468480ef1be608940078d6b00f6001c4088e01017602dc0928d8d1e5637f43f0805f063e1f62007c0eb1a120036110878a800f001c68480910f15001e6fe80eb1ad601ec0778df30122380c0068e0101aa02dc60680d91bf6012c00383d507b237fc194849f225a44e42b784931b66055c0b2800f026e03cc07a83cd08ae3632007c3fb00be138c357800f026a1adc123818e800f38041fd80911c060034408872d0e6e1cd47ac83270d26001c1d9c0eb1ad6035405d808f080205540ab8493021f34346d940d981d6) (ReplayFast.packedGroup 6 0x3b9401f4023804602943f58942814b029433380231dca181426f80dd01a61c2c6f68947020d034e77284f701a611ac49c40d381a6106c49940d38cce24b477290f10242034c47d8945125e099419f8c0681a7184477284e5098a040c25b80d315a9040e08189d70de9040e08188f682433b9427b893881bb008c06e8121124a11d43338611094e162c1aa891b124e105c5b041218046249423a82e109be02943338ee50c0a048206ec023124a11d417084df014a199c772860501ba04863858ded02da43ac083c90702fd037606e8439124a11d477288f704ca246c6034103984a24a206ec4390c223b941ea8cd706ae28dc49240a5804623ca034ca5f1409018664f87d104e9008e772861119da008c088403f99da0442011c0611eba04cc01f802300d20c2474286051eba0b54308866721e2130c77e83091846447c7728cd70366110c5b381030ed61184213810706b60dbc1a240698cce184401180dd1dca0b546088cd900d2029400e8121213a044a090c61119ae43c41ad84270ed5040e26190d103ea2f42052d01d0c0a130c034812121e23bf41eb90d1014a36b421782ca814b06cc13a834500d6052c66d4069886636b2011c61100d2447c03480a50cce1844878858b06aa0b5477286050206057c3f581d903660fac2cf8f1f05fa426c8688efd0045076633390f102063d742c590cf06122e5c109415f8cce43c42c5835503562ae477e836e820701a416a8777014a199c8788611094e181466c83430486057c08188731cfa2b5426c88070b3d057e0af866721e2162c1a08cd90486199c30884a721e214dc0f8415f8cce43c42c58b9680473d9c0af802282073f1c0d58af9048d01a63338611094e43c42c583550a6e3d747728c230682336412180691e8e0dbc0f881ab157101a67ae8ee503b2199c30880a521e218141848069020604841ff8534848f180c29b81ab15722a345ac41f183e204a44ed41f186aa33fc6f3806b0b6d076677285f51b59008e21d802315062a72081c103071506162d49110814b13e47728dad085e02942cd82ac814b181433386110c7a3b9427c8c9f21e2162c089801d1b5a10bc16a84cb172e404477e87eb030a18745ce869704b900fe0308133007e2c6c77286670c22129c27b85370b1a06ac0528a33145a0cfc21f85d9048d029677284f715de199c30884a70a6e09940d5858d048e403c19f86e90c5e143456f85cf03b232ac052899283b3091c19f8ad109fa3aa201fc133007e07c20b8c1390b4d00fe38586670c22129c29b8ee50c0a1fec01f8ded148a2c5c53b85850da500fe3e08a770356163401f41338cce18442538ee50c0a0a140ec8a0705f61c2c3e08a0f139204cc4b0816d1d3e12243d180a31bea05c217dc2851dca13dc4fb8a0713da0bec235835e85f70cfc77286670c22129c27b8285068e14dc738878105f6148c190835f8fd62812190cdd71e010bee38987eb16c2106c50242858cce43c41428ab900d63bf417d87eb1a9e107450242fb88de11d44fa8f5514090a16333832105f61fac878858b06aa233c4f28285123e399a17dc66721e20c842c5835513be0bec19e87eb076a2812190c7eb0cce43c477e870b141e1814502835f119e0b840b681b313d201ac20e8cff064210521afcee509ed0bee2c589ea850b43c41ea833b0b160d54733406180c214540f8c66703b318441af41858866199c7728121203a0612030c3691982018477284f703b214dc3338605136613cc0d58a130ade1dbc4b4868b098e0bec4b287c112cd076677281a704f61ba4317853d03e22922030cee51eba330427b86250a6e0da4030856f050a03740ec4285837e099430682d9050a1bc4379873f0c66200c58f8d15195612dc57e8b0f18422bb20ecc6670c0a0ebc25b81d90bb62c7a1d7cadd15fa18e45768421075e13146dc8b0f18421d0c39e86330d0213344018dc709e2454458f43af88420ebc58f8cab184a2c3a17ed0cb1be903763338ee50c0a05b43858e9f091237d400540619dca292428a8ee509e6284c3b2862d087a36e426782fd1956293c51d8a3101ba018221ecee5148613cc509876d0ce228e4235843d0bb23aa22b7c4f30356284c5aa876e8a6704e437f821c8a473d741848519192d0b8677e82e089ef184467643698a460da4507870b0a2a0d1c3338611094e14dc77289c313e206fc27b8a0508363842291c369141e199c30884a70a6e3b944e184f7140a11ac67689fa89ef32ac505867712c50da62d185150ad216b41a38ee506d213dc70a43699dca1fac1b444f7837e270a1b4ca0508ea11ac2d184f713d2270c4fd83690e5e27c21a3cee51c323f943424333868e0cca28ccfbf172d10fe19f8971087d145e43a8b24824f438c5074023923a049c01144fd88d62b22264c91311b50bee13b85d905f5128e5078ab71715003e21c8e6b1cfe003c73b44a18c1e203a24fc2d70191115e2fe841b21a6171c5d0444f956e187a065c0cb07f22ae221dc47508de2b9a218cb4321b9107e2368e12880b2744628400f86da003a06cc2d701b11006320904487fb16a43d543dd9e5e3d321ecc615155d0ece27c85b2834713f40d1437d8b3624821bcc43108bd0da62a18522840f1644103436189f215da1a2c7c115710d0e3338b98868319f466c40698c7a18fc0349090864f0e9c35441c18076)))) (q (q (q (ReplayFast.packedGroup 6 0x109c3038c4908b2047400f85ef0c7e4314761800b04ba3bdc1e7401f801e11fc2138c49023a1cbc006801b0c0e228c00f823b146a05d4706401f801e11fc2138c49023e047422c8019018a30540868eb909b9003e031800d005e18642138607035e192444d800f033e055c2ae8503003e1b342ce8efd0c6a3fb40148261157600b44924157801e00340d786491136167403184270c0e2e04293907316c63bf42338029157224940ab880b0a36279c0d58dea82af06bc2ce8427001a19243038b8116c6018c00784671136149c5fb883d0566104c165400f835e16743248063001a00bc2138607001e2e048398b6303fe14bc5be8077005224940f0823904be2f7c4058196801f00bc0d7861900c616742ae865d001e3bf40f08925008e1e0c5b98028808f16b414c400f805e06bc30c80630b3a157432e820d1dfa011c2d683910aba1e0c1598b73101636740074047968e011a072c5ad164a36740ab871703c60394159400f801e36020d7c2a1035e006c031800d005e1864213860705f607c444d81cd03a2067c281852708be1114233821f166e398c10a421f851a3b820e8c1af0c32003415281f11136443c00d84270c0e117c222830b0cc5073600681f1113606bc00d86190c0e00cc27d8379088a198c0e8910f0c32003400d81cc83a3006c0f8800d113613ec01981d083e3006c17d80631c1506be00d800d005e18642138607023a06bc223805505f6079c36683590d1205fa0f3c63f04ba0ca475d41af835e047400d8ad3043e04320d7c1ff14fe047400d8a1b00c6003401784270c0e1304787810b08a20bec12381f104ba28d43be8aa1023a006c17d825d0f4203b40f383911c9635f46db8e451a62393c72d87bb157200f406f8aa5092e06bc87189e283cf0bec1c880290b5a19ac55d830f03cd097603a8f19001507c600d82fb001a00bc30c86071542028c1f6838503e609fc0f8811a848f047c3fa8fc31e362a8210fc4bf1abd07fe0318566839b074418582a4814301d477b807280c7028424084271c1a018c006802f02fe073432385ef0c7e12bc0ff80a318d507fe2138607212a3b0a0e6c0a10902262400684270c0e18640318481014238340bf81cd004644f4344825d0ca2129c22f8c23220e00bc44d8ff9225a14dc7e384f103fe084c7cc886f048e21bc7e38335043e2f5c45e845c843f21bc7e388bd14e907fe00684270c0e18640318481014238340bf81cd004644f45fb868904ba1944253845f1846441c44d8537005e042451a84f1066a090c6e4826d043e07fa136cfc717ae283c505850b0ece1e040f4425d8036028430381cd084e186489e806309023834006817f0d9a1a248398663042a189c7d983a4848f28145eb8a6e839b003430c860700c61b3444d8481084e383400d817f0212008c2578285113a19440ce81a10d7a0854550910f046e03b408f876082ff05fc08640a18892018e240800d0036109c844909d191a1974325889b1b422b4a006c0a100c609bc0e6800d08fe3744123810c839b0284031826f084e12041238f32801b028413785f3005e186421386071dfa00340e6880b04b9073605080631dfa29fc01781cc8453006c0bac65d15a50286031826f04da17dc21384bf0b3a43dc0508035021a431c52983bd05f9018e137826d005e01540318083006a0d2c1a48045045205d43c689bd101607362b381cd0a36119c1458d51024636ba0bac22900aa09b41378063010600d41a4834b005e186421382890902400422f80ed023e0a6c14586d902ea385c2b086b485130154136826f00c6020c01a8349008a00bc12ec2b3039b159c5a381cd008d08a602a826d04de018c0418035069201141a5802f0c3211f425c87830e5613bc1e180471d9a0732031c619088e109c02a826d04de08a401a845f05160a6c1a48063137a3bec71083c31249018e30c8447084e0154136826f045200d422f828b05360d2400d89bd0cfa086c1e18651124a12bc031422984de015400d825c8143006c2ce80a100a6086a0e6c22910c607345fe42878ace0e0a123c01b084e383432e84c109562b4a023c3910aba38c2017c02f048e0a1c023826d04de021c4de8034848f011c017826f04da0a1c3fb8087021a427431e859b0efa130411d8a7f0bee091c303859b0c7a006c36f866b10160c8a143c02f0bee33ba127c4cf0fa9091e2cd848d009b021c12740478b3601540269123005e015402390890902194c257828b05120a1c398404780aa011c123847f073d091e02a8053009a042c2098e0f008e006c123859b043a18f430383410cc611141b743418ca6166c31e866b0647146c233830f0ace3952190c4a90e46123217ec26f04d6341c6578eec85f7011477c80728597146c72a42ad8cd60322017c63d113600bc27f85010b36006c1428053054301345504285806a09763bb810c848f2ac40c488ba805f18f444d811d10f636942408607084e18f444d8445005e0474280859b0c32006c12382a51e5a0742123c63d060a0a820fac41308b507c62838ab883cf00b45b7892483b30e5c88f417f823a18640bf911e805f0474137802f0c32079c41a417f9162047401886190e1e447a0afc05700920e7a099cfd70639048634a878e820f0c8c706901882071d6c16240dd9fca0852052c1710221008e01180a481a72f8437440a58c22) (ReplayFast.packedGroup 6 0x139c26b814d1d962a44874408585ea387404240a199de1e22042ce391c7a0dd471d4029802e00340144073805a06da014ca7f0051015e00b800d0051005e031800d002e0abc07d4017801a02840698607001e015c031808500361304213810b00e63c3c072859b02120d840758c110c2a03b434d8017186d03ee006800f00ae018c00d84c1021601cc05082970aa6296c2ae8cd081db003400d84270c0e18546d2804704e903ae15880ed01d6250423c8d2f00d63d42075c2f5056203aa076c2b101d9039606980a10036003c2608057021601cc031800d01ca0ac43c480ed85ea3874075ce3d0252349a072c0d3084e0284787801b001e130402b810b00e60214031800d0c0e039434d8615052e15741bd40e5884e015c08581090142304401a8f0f001e294c38340d3884e02840848057001a006c3b585ed1d950286223801b001e130402b810b00e6018c0068297055e0a1a039c07301d60582042c057001a109c042847d0c7e179c31e86410ffe002c5298de8810b179c4204063801a109c240806280af0034213879b00ae120460c40578212042c042800f001a181c05080d30c2a20ec02b8eab00ea126407d827503361a2414b88b5050d015e00d800d02b60284042810b0212034c41d805701ca1e2407680fd0c82387463040fd810a042c084883b02b6003424c80fb04ea066c10940fb810a042c084883b0c2a1e6c0a2813d0fa2335c23e8447081903b678382f505821262072c3db0431034e0078efd0142015c006879b001e039400780d30aca02841c140e58b5a2e0a069c44701420034007879b0aba0e446cd40a1801a0aba02bc057001a1e6c23e8d4715c20424042810b016a006c2cd815b0d3212346d190a10f9a11846908e6f09ae093a02bc109010a042c05a860700361304064859b0c7a056c006879b084e19ac34c848d1542368c12a8861199e185475e83d8808f3af4280837c8053116c05888b6803f0abc72a400f801a33e40238351066a003405080d3001e0024592801f021a03f407d82c916a221d200fc0290212011c1a883490e5e015c016801f0fd1015e050800d01a6003c0048d9d0b5a0abc38d40298982034c050800d182a21cc11d802901da015c403402990e61e9c5a688070051003e06980a1008e0d441a4872f001a03942cd800f0212007c1b0823b169a12342078ea300531c0c4d1400f81a60394570804701423ee419a847f0e5e003400784b315ea19ec08380fd17a60b241d38e4702ae00a4586400f808e034c0728ae101420d441a4872f02ea003c2094175961a062446441579a1e333428f858f02ad039605080e5164103b606980a1008e1cbc006801b0db203b410c82af07b503960068d0f15ee2adc39789fc81a7028400680d3032e05d40d080e4832f034c050800d0562011c23f872f0872067c0d080b1032e2c920d0c01b0b36011c1a883490e5e04241b0801f04762d34015848d081e3a8c2b980ed0d31067e26f836b0f1229046ce85ad08f61d2479e8851212a394488b8e4c832f011c1a8810d01f615cc00680b1155a0cd443a417581421cbc0ba86ad082505d65498187119103963c48b2081a70284006801b0c0e039406980b10f12130415640d381ca02840238335164a145c50885d3008e0cd4069827881cb028423f872f001a0394549818d16190396053815701ca343c51e8b0904ca14fc7cf40e59a1e0ac4072415795ae22fc51540e58b1e11dc58140a788ba2812050c47f001a13da031c6111081015e2af839c808f011c6e886ac808f1ac4329800d008e25fc3978dd114fe07d4023c047001a33e423f802304ae157c36183a2808f006c358865d1ba21cbc329800d08fe08743d480a701763cac670804700460abc670404792fe0ac2016c0330057166c2808320803f166c01580c3182a0ecc190400f8b3606dc0ce8320801b109c017800d001e007c397847f008e0d24016863f07a2002c30c845f00ae186408e81e7051e0a7a023c6b11ba2192c029889b1af211fc2138bcd1891007e30384270c3200bc006800f003e018c02383910ac633f408d4047937a0afa00fc01f005b181c30c800f084e44f200fc00f005e003403189bd084e014c2f78607005a011c8468fc1003e11f476180a0808f18fc2f78619017e0b7403a8047051a0a4c68b40478ace14c2016c64b0bde18642138a7f0816007c05f807700ea3cb41088530803f18fc30c908d1f823f247b58c8119fa0972007c00d005e18642138607005a007c00740298d522b6a00fc08315d6362c2fd400f801e00a46e88349084e042c084801f00c618643038035008e067c1598649156a01d2023c01f00c6003430c8a03005e003c39780291ba20d24016801f00c6003408f861900360acc86c80471d9641a40ad82130abe212c78e4047a07e2ecc6388e210abe011a016c00f005237441a4810b0212003401680350396068a016c01f17ed00a6007847f084e00a42058e0d02fd00a6007872f0451007e017801f001a00a444d8aeb001e11fc3978d7909822ddc016887306623fe478d84d9071100b62138619001e11fc22f8607005e00a430c800f0e5e00341f6801f11362bac6bc823b16ee068426080631c3e2cac1e7855f0e5e202c0724029801e11fc0178619084e1924325840b1c1a05fc0848d4308be0f3c0f3401f801e11fc397800d005e)) (q (ReplayFast.packedGroup 6 0x21146368c651c36048c6318b9f023a32ca0c2c6050ace119c1598c7c809718142af8605129a012c0c281f704aa178432b8dcb03fd07de30281f6809718144a6818500961784897910303ff18142d68d9d199107d60918b48830b17840c286572142372a0f8c5a3163d07a65258b16830b2adc2d68cc91662090c62081851646292c2b586071cf62adc3c480470f261e64340850903d106162d18b1f156e2cc40c241e7a116032a0f1d0a10d31032e49280cb13d1027604b809d077209ac17882c91762050405a4185835e1e22075c18501d5036e06d820304a5074612d8dce839b021c3b441bb84e23b2a0d7c58d0335068e4e3856c834324ac4924135836604d20cdc5fd0335067e688913a83373f3c02341978d9a0fca0bec31b100d05d60238e4080af015c02341638bfa43720aec2672225056e02387930bfa026e2b6863900fd011e0ad804714fe0cd40068ab7089e17342e4809b13663f743b7868b001a09e44b1409b82b6011c53f8335089e17342e385c9156e026c50585911179026e2c88ebe808f056c006809b008d056e55b862308e227ec576844f0b8e0fe449c4047961e011c4d6414d9212241402388d2805700ac615414380561a9a09fc02b0d4104360158f60820f401c4c3825111c903ee707817e81cb17bc736903b001503767ef80dc810302f405f87d480ff2bf44ff893f07f2173c2e98c5280fb2e5c303877a80f7329c6b082011b9d01e609c82d30cfa33f41ed821c80c708140dd402b805621dc3f18d1d102d015e3c985fd179500ae0728831030e1f3c44680e5175600ac41880570fb601ec03f8805102e180c07d405780ae00ac1f584d3106221ac402808100f601fc10386db0cda056a02bc02b100a20ac03e807f102e28543f1402b805601e403e808100c6041a015c05714a6015c3028ded005601ec03f810d1ada225c3148d5b024a35c2086ce6f0282015c42b805512b1015e02b807980f200ac086808100f601fc1e08d6e821b020403f88771666221a03cc4b700560b5c0b0886b00f200ac2cd814300c60b5c5cb821a820f20ac42d885311521d4c34e83e5102d015e03e8081021a21aa015c02b10d6028c02b841b108d015e03e807f1b6900ae0838651005604fc435814300ae0514051814c80af027402b415b95fe211a0abc36119dd04fe43580a300fa0204086c07b108e018c42d885315fe2864454402b81462184015810c80f305140a6402b8056041c43086470ca202740518079202e05f41e283610336348a03cc10710c2028c03c864710c2387c30286111f46118c2da80cf113d01e6051802d013a01e409e81411f6200d2015c1070ca201e40ab802b0063025c04e80a30c0204f40a090b7020a00b41b0842c8057041c0ab802b00620f1c7768fe1138100ae083815710c2194404e80a3138200ac0be80d1079500ae04b80a300562d3409f83c50c123a8a0abc861014604364358847021a04f40a28fb107a10536423810d910e020403d8aff0e5218b47c3858f00fa01fc2ba8c831055041e0ae82d70c0a041c1048662820f3c4c5f3808100fe2e6c61d886d132e30fa07dc2070b223a3a072c0e5111a03b6242802281d7166c4b740e581ca03ac44680ed01f6008c240885281fb121c01140fb8046119459440ed804611943338605101a1204243884910660824076882501f6062441f8e990f8903ee040807b01f503b637c83e481d703944328855004611942408b2915cd039644680e505ca008c23286670c0a03ac10484011e3e12d407684870312020403d87bd0f7e03ee20b8339088242e41f040ed80fa01ec502881f07c61f1a075c02301d6008c3338605090208240c48f1f0f85039641586670c0a082478f80e5140a06243db40e580fa01ec03f83e50df61bf4318864502b21f1c59e8a550b220392075c48115cd03963df84890f65028630d8009015e027c01480e50b26011c00480a1015e03ac4c0896b1316182c2a6861f0f321a0429285c504a21322075c0eb01cb011c00480af01ca25ec0c6898e81cb027c05780090c3600a204fc0a1015e0394573885f013e2a7c174854d083d03960508a0101da11a42a6833d01c903b605080af01d62a7451484731d121e4c51489eb0442249a075c0eb0a9a22b2075c0a1140103962c68e1281a73a1c88582db0d55028605080d3013f027c5218e731471027e3c480e50b26011c04f8ae71342151c22b8745134e090c3e98c94813f164c19f809e81cb281473989fa81a702842c980b1008e005c6e88cf9066a299c4da40a18b1a02bc5f5409f8a8e28ba04dcab708ee188a042c4c30b32219c1fa809f0099018630d8040808f011c0fd814a808f2adc2ca8836807f0bac55e4025805221c42ce8a7f08fa003c01f8387004a0edc2734025807e021c23e8029004a21c47078a7f001a006c21386070c7a021430a84f91b4a011c0304085805200fc007808708fa009400b88711c1e003400d855d0722139c26b8d0d10ba0d4c15886a51c7d00fe014859d08fa005c0068085091a17a401f4085801a003c00b802910e2021405084d71a1a11f400d8e0f004a020c42e8759052e026c3c48e1d056201dc0b140a188fa139a042c0290b3a12e41f8405786c21232014c00d0556005c007800d084e00a42238d7b20e641d419680570142034c042829681a71e5c00d8ac30786) (ReplayFast.packedGroup 6 0x156430d82af1dfa3462009c0130195016e04e882680b3163415e40518a96023a025c475019500f6168826b04d100ee20c80ca806f0cf4065402b897203ec844402781c6056a00ec1a90491006655b88bf04fa02c450540058c0e044430380050cb2196c0b8400580560064302803d0a2a009c0028b45185a30240708f6f1e861a1c00e836b1e4e159c62d401d8032181c3c3806d17c600dc7df8112800b006432d8657000a06cc027801d1f7e369a013c02b004e181c28c40058c0a00ac013803d0a2a006432d8657000a00ec5af8b3f0b7e070c5b486c70ace012c38f836b043a2d5c89b86ed109900ee01e86050056009c00285150032196c32b80e10076307c2df8c270ace012c1b5821d182e1e1c3438f3d1e761bb460d8839182500ee01e86050056009c002803b0a2a070c7a18687175a3c9c02c40058a2a00ac59d8bdd000a2fe2013c051004e2cec0ef8bdc804f0794013405180322d145f181db1811012e01e85150c0a159c1b5804b0a6e00ac00c8d8300a22d145f18c0901c207143c3812d0c161a1c5d28f431e69014628a814b16762f74002c00517e9012e015801916be307c62a8bf901c2077c54c81c2807b00ac302855f129a2da461381e706d618144a6855f197e181c28c803d0032316c32d86050cae2ffc10a8193025a0704020827d001100ae00c865b0c0a195c0de802b0abe25345b48c5b197e00f40288bff042a079409688df11ba16f429d403d83f606cc00c8c5b17fe07f4620402b80ba016c037805b00b200f402e804b00550166302836b0ace422a025c1b30a2a012c2958cbf19522ffc0f290668097181402082ff0366145402585bd1806079401d87ad1959012e6618ca117f2089c0f2803b00b21a1c3468f3d0dc244dc06d8cb110722e22015c605007a06cc02e805b0a2a01c4295856700960dac0158ca080e3422c1d080ca8097012c28a85e10bba1814296856706d616f46568c9b18061bb409d8058807b017402d803d00df2da42958b6d0b7a2d7a01ec05d00b600f46508ca90a5616f4656403d80ba016c28a80190cb6195c01e852b197e422c06583a1170e08745ff8839007601640378cb6807b07ec02e85150bc21774302852d0ace0dac038802b014a326c01e86ed0e321c7c349868f0f1e01645c78f37180502962de805c8057006407086051986324c113802b18da0abc1468293191205cc5d740718032196c32b8b87043a20e40388bf9196200ec69b805880e316f46018cb900760164037c13b1e75017602d80190cb6195c62d8c55189e017410a801900b6316c6278c5500ba052c5f1405d803218145c38f370366312c5bd81fb0241016e00c805b168a31541c780cb0a6e145462783a1071e00645c38be307020fec4af405b8a6e145402d85bf19420dfc06583a1170e07ac00c80e10cb6181432b8bf900761ec46588839171208741018c2f0259016e2df8b5e80b3079488a404b80962d4c0218b3a80a3006432d86570332013c0d9404b807a00ec5f8401980961454302860703ee09f402d8071023a017405280190ace0dac1ca80df00a2071401d8c171826307c3d6865f219e2dd2028c019014a07dc02d85dd00a2181402580710ace0e541b5845100ba016408e85150bbe178c037807d97b626f403e406f97ba2fec5fa8bed17e22fe4203822f00de0d9200cc019014b016c2ee804b0bc214c202ec05b0bba012c2f0853100ba00660fb805b0bba01c408f804b0bc218142f19003200a08e485a8567014a03bc7588019151d02960fb8071023a181c659839e80bb016c02880710096145430284511e822d9459f8b57169e101c02e822f0ace0dac1b38b5f00df1c7c0a1405180e201bc184805107a62d22028c06f0612016c02585e10bba02940288530814b04a4639405180e2114442c806f061201c42288c7918ca037c02d800103ee0bac13e804b0a2a0dac1ca81c518c631b45f484e11faa01445bf407180b607dc037804b0bba179415183092289016e03782ff009614542f180710a5602946248f4100b604dc18480e70c0a181c06f812317522eec5d18111081208cc0b48155021a04fc7ac86b706ce063c1b586ce81cf012c2f18c491e8214543028b3516da2d5c5a781670466159c1b5839516a62d7c073802a826f07d45cf40a583ee0a7432d806f0c9e0a4c18b407183ee02941498071176e048c7d98b6880e318140fb80a5156e0a4c02585e10bc616bc6248d9f08ca104409b81b300e204b40ee8b3a826f181c30281f7156e24dc5b8802100de179432d880718ba35dc53982671ffe0544603850515f5029602581f700de19642f0865b0c9e18143038c7d156e04dc12b84670b5e044480882ed047a31ec0528c38826f18140d9813683ef07dc0d9901d00de181430382af17d204b400485b908e231cc0ff804b0bc201c41008efc83ef196432d8607014a07da100c39b0e0907de0fb80cf0c0a0abc0ffcb4902463cac5cf41f780de095c12a8c110cb6193c30282af16920c5c3b88123173d0616524814b013f269c505406f813e07dc0ff86570cb63f8402585e10bba178c11b806f191e400c3fc8f2b08c5027e30281f70556317c0ff86590bca193c30391071c3a221404f8ead030907fe30282ab0366052c5f441f78bba179430281f7046e08d486c41f78c0a0104037884b03f6181430382b31052))) (q (q (ReplayFast.packedGroup 6 0x13e4058900280db011c013808d0c7a186c03681210cd60b5c05180ab0362166c040825f0431011e04684f919d6009c0048885008e02c62d0805700122a5455b86610571011e888808c804f009c13180470f261b9413c8009141502be31e80e3176233bc84382cf024633ba055c4f9039a02f406686d6804f023427c811f0c7a126401340a58c362974020409b82e20dcc2f5816d056502363c480470f2600245a58b1e80db002400c405f9016069402f4065801a010202bc0091295010e2cd821502d6086a00ac63d01f6064a004c00900ae005c05880a50013151c02180150162015c3c4859b193a002403680db00ca0774310807e80cb1bac04d8015001201b45108065121901b62c686eb002a02c402b87890b36327416b8569013607ec518860b0c3e1e4c3c8879d0ece1bdc377869f00da298406988af060501b6518860b03ba337c03f40438dd6010a00acab7002a13ac046806d015e0054023879d0d3e1e4c55b809b0b1a298406f826b1632015c2dd8642811b005404d808d1db2026c7e3819a811b011c3c98767156e35142e485cf015501b600a8ab709d6026c405809b156e011c3c9876700da06945c58ae280db02bc00a80470f262adc04d817714c205dc02b859b0c7a1d9c2e5806d14de0694046810c81bf005455b809b09d62a12057c63b035d02ae0238793067e2a8c0794015802a010e04d8acc802b026c05580af01be09ac00a807f144a047a00ac0ab015e037c13582b5008e1e4c3bc874d0ece2adc02b81fb01de213c5788ed10752010c19b80150592109484f40ef815602bc06f80470f261d9c55b8b8b15e1037e135805705e6163402387930e9a1d9c55b859b02ee0b2402d81dd0256055c0d2807f074e126c28640af8b1a011c3c985fd192a15b2055c09b11cd020605d8080814b003402b409b813602bc0238793014a06940d580df00ae16740bb80aa814b02bc0238793156e190c36e409f898605046e0409b815e011c3ca80570c3603bc04d809f0b1a058c03f801b0cd6056a04fc58d01de02bc04f8b2f0149049e2348300813702bc0bb804701361e4a077c0af008e283c31b8f04813f011c3c98057029205e403f409b938a273a02bc0610012011c3c98767156e015c5748b8a80af163404d8057024e238202bc58d00c2002455b80470f261d9c04f8513066a297402b8ed700fd015e03080090b1a015a04fc0610012163404d80470f2617f45bb8bd912ad026e04f85a100c2002455b80470f2614a42ca87670bfa297457484a30a1a13c4680809a813f018400480470f321a0455b87510f2614a447940959f8601fa01ec59905a20d747758095007901b62c98f4880cb09f400480b10c36076c13e87890ad20024305854f0c36010430f81fb0f261e443ce87670dee1bbc34f8065048a01b40d287fd01a62772036c27d0f120024122860b0a9e187c3ce869f0b360c0c4ee406580ca151c77340658c16187c3c9890b139e088453a405f813e2922001c06d0c920b5410a806d05aa361c12a806d007e028c09c81f9027218f403281f30bce17c417182f7032a18fc03f863d0c82054c001888919ce402c1e8828107ee0b7c0c8827f06260c7c02f84e1008608b40988a6e80db01b476a864b0c7e191c32082d5063204e40cf406d80ea01b400580ef0c960b5410583dd02c103be31f863d04823a1444482df081e16f4189406d8c9618fc320819f0612308c0e38097048219bc141863d0c8217c459c874a80cb18fc8628f0a807f1fac24180ed097a0b5477e817d00ca025c065806d186219a415781bd131a04cc611803f09d2382c07784670ace202c0f08b2112622dcc74e41bd82fa3bf41068e0b02d1019625e806500ea0834086417d802e03b403682d5097a19a40de880b06aa058440e8efd08ce159c21b8d3f1c8a1e6c14a8c2305262ddc662898d09a205f20abc14102ae33bc20180d909f244ba0eec145096e180435c82c307921d6a0edc2d700810716305846915da003c11840ab859e41a405541c38b3a12ec08641978c061e12002c005032d0706002849e837b001422641a3800a12420c9c0050699032600280c8831f00142584173800a0f320b8c00508a505b6002830482d3001433f4167800a1f020adc005052105360028762828700146f6413f800a2a0209dc005060d04de0028998824700142524121800a05b208fc00516b9047600288a2822700143e5410d800a3b1207dc005170103be002820e81d3001475e40e7800a198a071c0050bf503863c4845a80c729f45088b211376018c59340b3829a23c44a4895111c6018e27a8fb50dd202cc13381ad00c634ea06fcedf0db9029602387930bfa068a050c0050c3240f42fd408f896a01fa02ec0a500de02bc1aa805d011e0284065854d01621e242fe87410c461e4c3ce87950d3e037c51c89fb159a452c5e2859321ba26840d2807f0b360b5c300830314c9037e3728e71146231444f8408f80de0284065805d0c36023c065806f00ba2a1c23680db0a9a02bc3da8a8481b7182c51140a580de0284065805d0c36023e15880af08f211f45b18cd70c2a296a038c00500a603a2037c06f00ba0182037c06f00330064524406f802e282c5248c6915d901b600284bd0cd20b4c2ce816d0146294c6af8f2f17dd017602e8009156e22fc524405d801223bc30d85670196) (ReplayFast.packedGroup 6 0x5846a98ecb03061f4405e8195015100f616886be80630b4476582c70bee455a013c185000a0fac00a82d11aa61f447654015831e066c0d74011808200163208027007e12f4872806f027a050402e82c1000a015c2cd815700620044177808300a602d43e48dcb01e2185c00a84e7015e00f40268137013500462cd90e5171a1b1406c400580de009c01f805d028a04f40958009000a2e347428025016100162b4806f00ba0b0401381450c82186404484bd007e16740518e85000a3ad406880108113009c01f8025001201bc0a2812b01610176013803f004a441c03781450112108402e4089804e01bc0a2812b007e0024044874f012e015c2cd8157074e22a402e40978bfe161c86e4089805e01bc1318145025600242ff8edb0112015c13b84ed034a1a2403640899db6009c017826300de00fc81a80318b364394018882680df0b441638027007e0094013803f21ca12f41688d53056e404442e4027813e01b403080090bfe025c013818500de19ac0e080d302fa005c0d78123064d01be0138185012e03d4595817d032201fa013c09f00c218e4013805700da0ea4004863900da17fc35480170245009e04b8009013e01b42c9802705a2166c16482c704c60b64044814d005e01bc0d28f450e11025e04f8027027a051406f84f90b3604145d8848d012e35244de882681bf0514095809f0012015c00b80b180da017409181de813f294c00b80a30b3a027a013c147028a009c529806c804f051c0c28145025a00241ea81e70162015c06f8193198e0e9c0138122828f07a402b80b18012051c03685930b3604b42798061016219040f3894d02921e043b38fdd0ffa048c0d2877d19f619aa0a4c1490b36170478085a10486036606c87c8828f166c32080a30986050c742866b0276051a0f4c12d00c2002416881e900da167433c8743002e308402e41e98752064e2b48009025a13cc0f380df129a16220c1c2d11d960b1c0c18b78832306440c9836283cf106c03041b1828a06140d841e582b6230a0edc28103b60b7a013c027035d078e29b894d091e184c0f188fb0a9629120f1c5430a7223e20f0ce5508fa395c0e98e4a83bf10841ef40cb8726032a0eec36d0195076e1bb80ca83a70dd4065406b80d6032a0e7c5510195073623780ca838f107406541c5871a032a0e1c557019506f624984dc836b124c776407f892a01fa0d8c44b00fd06be211807e833f0f0403f419b878e01fa0cac3bd00fd064e26c807e8323136c03f4145828a01fa0c7c43500fd061625b807e82ff12cc03f417d885e01fa075c63f00fd02260d880ea80f7022403d410380aa05fa04ec2cd0205020e041809c81cb179c072417b8b1a4142082c1b1020905e62cc834e82930b440a4400b810e002c2ea86410182030c17c863d0c9a015c32382a7063905de2ff851082eb16346fb410f897e043a0b8c5430ced05ae27f8332828f1b040a3416385ce33e20adc5490195055619d80ca82a723b4351818b1121053665d802e829309cc85441359a96032a004c009164102ce00480b280c700240314133801204d2098c00908b504b60048b24824f0024096412380120dc208fc00907cd0436004851a81f7002474d40f380122d42077c0090b2d037e0048d9c81b7002470e40d780122002069c0090eb9033600488128163002444740a5801227ba046c0091141020600489cc80fb00244aa4073801226aa037c009153501b60048ae480c3002458a405f8012294202ec00915e5016e00488a480af002450780570eba0fe4590405780122542023c0090fce2c82021c009137500be0048a10805b07c40f44027885201fa00cc2511445002601780091c8e0064016808d004e015c2fe855502ea1e4c02186610ad9010e16b80a30d123d342cd8501169a078c667402f80860064013861b005e011c2af805b00ba096c74a8ea303660064168808d00ae202c47e814d09861cbc4498311061a208c2d3849c80bb009c00c802f00b6186c2af804700ae06cc1578d9280b7074c70c8e6e808f02342cd801902aa009c02b861b129a157c64e81dd02ea1e64365804719f6016c74280d900e5016e0d281fb0ad2090c12a820b03da07bc39d830901ae388a023c61b004e00242af808d0b3600bc00c82d101ba015c1558b1b0a8a2922017c08d005e166c2cc80a4805f02340138019005e0b441ae826b16ee180402d809d059241a458e8141008d010e00c82d1004e023402e8b7706ba010c2cd860100b602748348fbf163a011e6e5912f01a20d840da8b0680870174017cb7700c100660048019011a00b40178110805b015c2aa802702ea1e4c37280091416052c13d40278012009c01680570aaa0612016c08d005a13e46778bb1059e18f430a8047015e370c139807d011a202c0214047811a13e40168cef059e06c4004802700de18f41df80470576070c3e8817a808f0024013806f001e2c2a016c009004e01bc046863d00ae011c016872f038629245878aed18661e4c43e812700fd00b6046859b008e0b4c016818f10160024013806f1c8e13e431e8615085e038c621853700be13145248add161e106c30581c50ebd017e27c86150c7a10bc071822308c500b60468009004e011c27c802d01621c1429b805e808f009c046804700da00b404080b189f2073c2d59102810300240138885011a)) (q (ReplayFast.packedGroup 6 0x16340658b410e41009e00480fd004d00a603581c31aa1009e0ad81c311dd00960028110803f03f40044017801203f4004864d0c8232d400b80090cce19f43808076802f076c08d4015807630f2007c2d5030a039a006c04f03322702005c19f035d0026017807d04560022002c00d001e119c0028c35001a007c00781c700c10016006800b000a005c014801b004a19ac21580e0800b0014005800d0562009c00f8009001e109c5b981c7002a07846d6855c804f003400f8009001e29fc0e38014800b0cd400f800f001a009c002800b0562077406d82f51c71009e0068a7f0261007e00f800d001e159a010c1551cd1007e006800b003d003e23f800b084e36b4006800f0e5e03bc09680090abe2534279800d001217fc09381b30a1a30047604011838e00ec567400d8c221204676800b801a109c00586530c9612e4260817f097e00442408023095e1f5c29b80271c86054c31c86191cb213c401080e2804f002c25c80110902008c26088b6804317dc05040118016130425c8427002204c45bb814f0f4a2ce2008c00b097e00340778fb90012003425c8027002206240394011804e05fc31c851d1db612fc25c802b00220082015d0410149008625c80210dc5009e260800d00b6009c04640118c7215e432281ad011600445024027835a008601e817e802305640c5812f13ba26bc040400b801621e400580112112040c08480550902008c0068427004214dc01f90fb107a06e405a825b09aa16b401686b31bbd008600884811312002c00884810046029c00580110902008c0068021004e096c26a86b303663772013c0112112003401084810046009c0d987130d6607ca013c02100561864213800d00e2004484481030072002c240802304b613543598dcf0c4e0284073883d004d00ae213800d0022422408180550212008401a8039001629c424080230caa12bc050883d0ac21cbc72186b30d05009e2b0872f0b3d008600884811311002e008908902060cd42408023001a109c01084f10bae13d401f802b0e56002c01c8a0f04f21ba431780268017438400580a08057109c008908909020084278803f004613d40818031141e00ac01c403f8c3214dc35a84a70c8e0282018c0210bae0044240800d084e13c413c86e90c5e13d48448335006212bc013863d014100c601084f50022422419a800d04b200e4013d0eb062a144a010c027084e003400884810046422419a8055036600840818109006200d401c89cb0b1a052c368403982120154240887f016a39241978349091a19442c54035a0ca02d41f5403180224224006848100460cd401381b30042040c01c87dd0b1a00c40a2803f0a6e056c29c81631dbe00d201fcf9d0a16274c4694039884e003400884810046422419a8055004e06cc010825b020604243ee803101d602540d787cd065200e408e887f0e5e0fa42a085ad0ac2334c491804b11b500c631c9089066a00342c680310a6e056c29c8163006b3dc446f40318bfe10c2010c25b004200ac2c68030805720240c68a04804f004484484810c321994245872b004e3c243c14027801a00442408665036600ac08490890c32122c389853700aa0cd401184270e5e3bd412d802710320ec4018c50f12064462013c34b021e1f8408981cb08860392008c01100c900560398f9d1409004601380151ba20044084810b0c3200342138455007e3bf409381b3006205940b98034807f009c00a8dd11dfa009c00a8dd10c320034213807500e2049c23385671bc900d62338567016601ac6814031824e06cc233856712e5005622384271d2e0034008802701f60cd400a810b021200c41a5887f00c500c6013810b001a004407d8335002a111c01a80310c32109c07580711eaa00fc1a48783021a049c6f0403f81e60cd421387e9023a04b443a8008807321fc85f40358c32109c0c0845e8063004401381091eaa06d489d81bd066a003400480bf08222efc0bc872f03ca015a013c00d0022040c53f800901e6047c7b8802e802b0024010882d01ae35cc0664011802200140818a7e802300145bb8130800b00440028b77002a25342af82af0265005600a800516ee00d42618ce9004e1e6c09e803f07d6010432080ab07fa046404c81b3024e0abc0188d65027601ea01ac005008200545bb800900c2017c03e806d0352152c0b8841b049604b401a817519f2048a018c0ad151e06cc0938038802b00bc0048041035a00c40218595000a167c00a803d8c721a0a018c6410061005616881451d960b440a281bb097a00542fc8273035e021c01e4043800a16640234041800a010a01ac567024e06cc6f5403182d20042013c9af000a0fac01882d1037600fc3208027017e01340b08d531d4e0ff40eb8053058a05b401a85e9091900d610b80ff07fa04b4067803501c61f9402083ef03b2011201ac03502e60cac07b4053800a00fc2fc87d101ee05ac1a58d68809b02fc00283eb05a20eec753402785a2009c76540419afe000406385211b29009e1688005007e0fac0b08d530082013401380bb037a26bc7958fa2809b0b440dd8cbd015202741398084808300141f58031188d00fe32090e502d232741f540278c8206140138087016e030406180c521ca06c40b48362807b354c01a4027830a009c0be81ae804f009c320816905a20614002803d00fe) (ReplayFast.packedGroup 6 0x2009c001800700122c6c002858d003d00260948009009e0002004c00d0002002c00480070006014458d4001804a001c005800f0c72173c00d80010fba2bda007c00f00160094003800d0c06004419289b305ae2b74009859d0146018410c400f800e0fe400540018002003a004c0010011004e00081a2800b0014577400d801600cc1158006800700540198015004600340c380070016005c00a88cb000209f428a84bd00b22bdc010801303c616b401680190006065a00cc00102421e8c1894017802a26cc032803f0042002c00381a7036601740948018800300040104015800e024c0054007800e002a009c5610041001e50580210026001c020801b029605dc5064007805200dc0218013000e008400a8537002e052c4b18175038a0072014c00513f5004e0148021002601040218a0d190e1dbc3b3869f0f0205ec2d085a3141e3ef416c8ab30e3a273a014c005004200044fd833f13e200ac0098041141a13cc2c68537005239640b788a6805718e431d808f027e273a014c02100020054021818b00d1004e0028013006e27ea009c00513f60084000801500d607340128efd05c2004c69e401d839e00ac7f1801c804f0104010c021008600840c68027140900860108027001608ac011c18d161d0086005822b0065007e2bd85d10ba6302a00cccf502721c4c6b18dd91ba63ce46ea4001809a000200ac03d000100360148000800f093412888d080073f1c0e08e42800300c4000804f00050006005800700de00040068a0d04562c6a006c031000a01d423589fb01262bb2000c007000201bc02d8c750016015c3288023017228341fc8b1a800f00c400140018002011402980410072012c001c06d00290006031853700022834017800b163609442c68c450ce9000603180190016003400081bf000e31dc7158117210602e40018049036e08fc0238f0d01d1001e00f800b001a00040df8019017a001c0338035008e00e432886550a65001e2b0800b001a000400c8e2100e608fc003801f001606fc061815f036e008401d805f138629240ae8a1c8077002c2718074801b015432a8651001a007a00cc01900e22ef4032814b1b9d00660058001037e006401d80470006089200cc00b000206fc00c80670ac2001c01a804700be00e44a9800500ea106c03b804304a2138c71540778a6e002c03b80330b1a024203bc01f0732019c005805115ba1e8c08a8710806b270c5248051006900660058e21210601dc2d680070032057c0db801f033a166c6e5407780e6002a03aca0501262c3a039c00101aa031c2908f4a803f06cc0a5801e80e307545de8047138200e2037c04100a5008e32a801700462f04006406d838e001a00cc1c503a634aa001c00300310026250800880cb000c08340638d6a0022030c0031fc1017e2d8800880bb25f4004405b800644ba02cccab0011015e64c800880ab2f3c0044053895a0022027c4870011013631380088097199400440478c260022022c60f0011010e00189dc8083156c004403f8006096a01ec62b001100ee1d6800880730eac00440358006288a019c003152900be0018a968053000c154400f830a003a013d0fb0011008e00181c901b9004e0908354800f009c0118d2d02522fcc72980070025009e00480231a5a04a42438e528047008c72981251b2e03e400288c6804700242438efc804300cc3e89106803f000c08381d08037000c0d9814b020e096c5f24017800606cc0a5810704b6376a005c94b001624cc00b88f28017252c00588f2802f005c2c9833f0b49002e0028939001612ec04789430c720162005c0031232002c0c388988017163400580090cca059c7ff890a8017250c0028939057a18e476f870d02fa05140054017800a24e200ac00515ce2814587803702b633c47cd40118386163c00a400f80360322001c009002e003c00280fd0022007c2dc800302210046004801101fa009c0d5801f801200440e1800f000a00bc57381c7003e008c3158deb001200440078005005e2b9c0e3801f004618ac67e8028802f0024008800f000a00bc573801f004618ac0138017158e06ac2a580fd038e00a467e8dea802f002407e80090022005c2a5800f000a00bc573841b0046007c31583550041005e00780348023002407e8009001e00140178ae7126a16340138fff1202199c01c814303122252007c00f0012174c2e880271fe6008a007c009003e0a9c01d85910b1a00444b680090b06008c00f862b002e009c2328667080a003c01240118012007c011862b002e160c80d8465004e16142c7858d007a1014047802f0012163449680fd002100f6004801f054e009c0118465007a023c0a88c1d0e8e1a2c13c827b04c606945238a171552441a01ec009003e0a9c515403b8012008c232857b004d00e6004801f004618ac00283550342246c0ad8e6880230044004801f004618ac77e8028806b001457640318e56002200fc025003e00c40028355003e004c01a801f00f100d6004866705aa0c5c18e82371de2007c0188005026900c600480fd0012001401182d5098604045b98012805f03b400440038012199c00181208057073c65240278012008c24280fd140a071c4798009004603f40358027000a119450589fb006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30422 : (runProg 6 (evenMask 217) (s30422,get4 s30422 0) p30422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h74 h76 h80 h84 h85 h90 h99 h104 h107 h114 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,(R (R Z5397 u90 90) u114 114),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6395,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7592 u28 28) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4708 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨(R u107 Z2271 107),(R Z6568 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3335,Z7851,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),(R Z5105 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u16 Z1614 16),(R (R Z5831 u63 63) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2551 121),Z6803,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩,⟨⟨(R u71 Z749 71),Z5240,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z6068,Z1829,Z1829⟩,⟨(R Z2771 u85 85),Z7036,(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4346 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1132 7),Z5432,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6432 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7648 u28 28) u85 85),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨Z1390,(R Z5657 u114 114),Z1390,Z1390⟩,⟨Z2334,(R (R Z6634 u99 99) u104 104),Z2334,Z2334⟩,Z3385⟩,⟨⟨(R Z540 u76 76),(R Z5133 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6835,Z2632,Z2632⟩,Z3653⟩,⟨⟨(R u65 Z853 65),(R (R Z5276 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6196 u28 28),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2825,Z7266,Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4530 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u85 85),Z5490,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6486 u85 85),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7741 u28 28) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5020 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1485,(R (R Z5704 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u126 Z2393 126),(R Z6684 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨Z631,(R (R Z5172 u84 84) u114 114),Z631,Z631⟩,⟨Z1734,Z5980,Z1734,Z1734⟩,⟨(R u56 Z2672 56),(R Z6863 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3710⟩,⟨⟨Z938,(R Z5320 u90 90),Z938,Z938⟩,⟨Z1905,Z6244,Z1905,Z1905⟩,⟨(R (R u56 Z2899 56) u64 64),Z7498,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4659,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5541 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6536 u28 28),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3209 126),(R Z7799 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5069 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1578 u63 63),Z5745,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u16 Z2463 16),(R Z6754 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3550⟩,⟨⟨(R Z702 u80 80),(R Z5203 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1787 u43 43),(R Z6012 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6912 u104 104),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3762⟩,⟨⟨Z977,(R Z5353 u90 90),Z977,Z977⟩,⟨(R Z1946 u46 46),(R Z6356 u85 85),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2951 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4264 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1101 u30 30),(R (R Z5406 u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7596 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R (R Z4720 u63 63) u127 127),Z247,Z247⟩,⟨Z1369,Z5625,Z1369,Z1369⟩,⟨Z2279,(R Z6582 u104 104),Z2279,Z2279⟩,Z3352⟩,⟨⟨(R u74 Z473 74),(R Z5113 u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1637,(R Z5838 u114 114),Z1637,Z1637⟩,⟨Z2579,(R Z6808 u28 28),Z2579,Z2579⟩,Z3615⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z5248,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1834,(R Z6082 u104 104),Z1834,Z1834⟩,⟨(R u62 Z2780 62),Z7213,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6444,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3116,(R (R Z7692 u28 28) u104 104),Z3116,Z3116⟩⟩,⟨⟨Z296,Z4955,Z296,Z296⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5670,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2344,(R Z6646 u99 99),Z2344,Z2344⟩,Z3425⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z5140 u84 84),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R u65 Z1692 65),Z5890,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R Z6840 u28 28),Z2644,Z2644⟩,Z3671⟩,⟨⟨Z877,Z5294,Z877,Z877⟩,⟨Z1879,(R Z6206 u99 99),Z1879,Z1879⟩,⟨Z2863,(R Z7276 u99 99),Z2863,Z2863⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1193,Z1193⟩,⟨(R u74 Z2180 74),Z6500,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 Z3197 126),(R (R Z7750 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5045 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1498 u85 85),Z5712,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2423 u43 43),Z6710,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3509⟩,⟨⟨Z644,(R (R Z5181 u84 84) u114 114),Z644,Z644⟩,⟨Z1740,(R Z5990 u28 28),Z1740,Z1740⟩,⟨(R u56 Z2678 56),(R Z6867 u99 99),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3725⟩,⟨⟨Z954,(R Z5335 u90 90),Z954,Z954⟩,⟨Z1918,(R Z6256 u28 28),Z1918,Z1918⟩,⟨(R u57 Z2939 57),(R (R Z7502 u28 28) u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4670 u63 63) u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u57 Z1248 57),Z5562,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R (R Z6544 u28 28) u99 99),Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R Z7810 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5077 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1582,(R Z5775 u114 114),Z1582,Z1582⟩,⟨(R Z2503 u80 80),(R Z6759 u104 104),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3568⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5212,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1791 u43 43),Z6022,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2719,Z6957,Z2719,Z2719⟩,Z3778⟩,⟨⟨Z986,(R (R (R Z5362 u63 63) u90 90) u127 127),Z986,Z986⟩,⟨Z1957,(R Z6362 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7557 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4288 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6416,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7623 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z270,(R Z4904 u84 84),Z270,Z270⟩,⟨Z1374,(R (R Z5637 u63 63) u127 127),Z1374,Z1374⟩,⟨(R Z2294 u76 76),(R Z6604 u99 99),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3372⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u90 90),(R Z5119 u84 84),(R (R (R u74 Z489 74) u76 76) u90 90),(R (R (R u74 Z489 74) u76 76) u90 90)⟩,⟨Z1650,(R (R Z5846 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2585,Z6815,Z2585,Z2585⟩,Z3632⟩,⟨⟨Z811,(R Z5262 u114 114),Z811,Z811⟩,⟨Z1838,Z6100,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7238 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4467 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6456 u28 28) u85 85),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3120,(R Z7723 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z314 7),Z4977,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5691,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),(R Z6654 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3454⟩,⟨⟨Z615,(R Z5146 u84 84),Z615,Z615⟩,⟨(R u65 Z1704 65),Z5947,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u99 99),(R Z6846 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3679⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5301 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R Z6216 u104 104),Z1894,Z1894⟩,⟨(R (R Z2875 u120 120) u127 127),Z7309,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4586 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1200 56),(R (R Z5508 u63 63) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2222 107),(R Z6508 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3201 126),(R Z7758 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5057 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1536 126),Z5733,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2429,Z6723,Z2429,Z2429⟩,Z3519⟩,⟨⟨Z650,(R Z5188 u84 84),Z650,Z650⟩,⟨Z1753,Z5996,Z1753,Z1753⟩,⟨Z2682,(R Z6876 u104 104),Z2682,Z2682⟩,Z3738⟩,⟨⟨(R Z966 u84 84),(R Z5340 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z6272,Z1922,Z1922⟩,⟨(R u57 Z2943 57),Z7513,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4686 u114 114),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5573 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2258 12),(R (R Z6552 u28 28) u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,(R (R Z7823 u99 99) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5086 u84 84) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1591,(R (R Z5785 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,Z3574⟩,⟨⟨(R u7 Z720 7),Z5222,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨Z2740,(R Z6978 u85 85),Z2740,Z2740⟩,Z3784⟩,⟨⟨Z1032,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1032,Z1032⟩,⟨(R Z1974 u104 104),Z6370,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2959 121),(R (R Z7568 u28 28) u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u85 85),Z5426,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u56 Z2042 56),(R Z6424 u99 99),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7632,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z288,(R (R (R Z4920 u63 63) u84 84) u127 127),Z288,Z288⟩,⟨Z1379,(R (R Z5649 u63 63) u127 127),Z1379,Z1379⟩,⟨(R Z2316 u46 46),Z6620,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3378⟩,⟨⟨Z493,(R (R (R Z5126 u63 63) u84 84) u127 127),Z493,Z493⟩,⟨(R Z1656 u80 80),(R Z5855 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2620,(R (R Z6822 u85 85) u99 99),Z2620,Z2620⟩,Z3644⟩,⟨⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z6184,Z1860,Z1860⟩,⟨(R u126 Z2806 126),(R Z7253 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z6471 u85 85),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7734 u28 28) u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4990 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1464,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z6670,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨Z623,(R (R (R Z5156 u63 63) u84 84) u127 127),Z623,Z623⟩,⟨Z1723,Z5968,Z1723,Z1723⟩,⟨(R u56 Z2667 56),Z6857,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3692⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5309 u63 63) u127 127),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1899,Z6228,Z1899,Z1899⟩,⟨(R u56 Z2884 56),Z7490,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1229 u84 84),Z5517,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6524,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3205 126),(R Z7765 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5065 u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1553,(R Z5739 u114 114),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6748,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3531⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5195 u90 90),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1761 u114 114),(R Z6004 u99 99),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2686,Z6883,Z2686,Z2686⟩,Z3754⟩,⟨⟨Z971,(R (R Z5346 u90 90) u114 114),Z971,Z971⟩,⟨Z1928,Z6288,Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z7517 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4692 u63 63) u114 114) u127 127),Z194,Z194⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R Z5580 u63 63) u127 127),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u12 Z2262 12),(R Z6558 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3324,Z7842,Z3324,Z3324⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5096 u84 84) u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1603 u127 127),(R Z5824 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2544 121),Z6797,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩,⟨⟨(R u71 Z742 71),(R (R Z5234 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z6056 u85 85),Z1825,Z1825⟩,⟨Z2766,Z6990,Z2766,Z2766⟩,Z3803⟩,⟨⟨Z1049,(R Z5380 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z6382 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4250 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R Z5399 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4714,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1359,(R Z5602 u114 114),Z1359,Z1359⟩,⟨(R u107 Z2273 107),Z6572,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R Z5107 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5833,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u114 114),Z6804,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3610⟩,⟨⟨(R u71 Z751 71),(R Z5241 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,Z6072,Z1830,Z1830⟩,⟨Z2772,Z7204,Z2772,Z2772⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),Z6436,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7650 u28 28) u85 85),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4946 u90 90) u114 114),Z293,Z293⟩,⟨Z1391,Z5659,Z1391,Z1391⟩,⟨Z2336,(R (R Z6636 u99 99) u104 104),Z2336,Z2336⟩,Z3386⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z5136 u84 84),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u1 Z1668 1),(R (R Z5865 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,Z6837,Z2635,Z2635⟩,Z3663⟩,⟨⟨(R Z859 u85 85),Z5288,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1868 u99 99),Z6198,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u56 Z2826 56),(R Z7267 u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4539,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R (R Z5493 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u74 Z2171 74),(R Z6492 u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 Z3181 62),(R (R Z7743 u28 28) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z325 71),Z5034,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1495 u85 85),(R (R Z5707 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u126 Z2394 126),(R Z6686 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨Z632,(R (R (R Z5177 u63 63) u84 84) u127 127),Z632,Z632⟩,⟨Z1735,(R Z5984 u85 85),Z1735,Z1735⟩,⟨(R u56 Z2673 56),(R (R Z6864 u99 99) u104 104),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3712⟩,⟨⟨Z940,(R (R (R Z5326 u63 63) u90 90) u127 127),Z940,Z940⟩,⟨Z1908,(R Z6247 u85 85),Z1908,Z1908⟩,⟨(R (R u56 Z2900 56) u64 64),Z7499,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4660,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,Z5544,Z1235,Z1235⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6538 u28 28),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3210 126),(R Z7801 u99 99),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5071 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1579 u63 63),(R (R Z5749 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u16 Z2472 16),Z6756,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3563⟩,⟨⟨Z705,(R (R (R Z5207 u63 63) u90 90) u127 127),Z705,Z705⟩,⟨Z1788,Z6016,Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u114 114),Z6948,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3763⟩,⟨⟨Z980,(R Z5355 u90 90),Z980,Z980⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2952 121),(R Z7527 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4266 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6408,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7612 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,(R (R Z4730 u63 63) u127 127),Z267,Z267⟩,⟨Z1370,(R (R Z5631 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2280,(R Z6584 u104 104),Z2280,Z2280⟩,Z3353⟩,⟨⟨(R u74 Z484 74),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1639,(R Z5839 u114 114),Z1639,Z1639⟩,⟨Z2581,(R Z6811 u99 99),Z2581,Z2581⟩,Z3617⟩,⟨⟨(R u16 Z774 16),Z5251,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1835,(R Z6084 u104 104),Z1835,Z1835⟩,⟨(R u62 Z2781 62),Z7216,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4419 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R Z5458 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6448,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,(R Z7693 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z297,Z4968,Z297,Z297⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5671 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2345,(R Z6648 u99 99),Z2345,Z2345⟩,Z3441⟩,⟨⟨Z599,(R Z5141 u84 84),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5918,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z6841 u28 28) u99 99),Z2646,Z2646⟩,Z3674⟩,⟨⟨Z879,Z5296,Z879,Z879⟩,⟨Z1885,(R Z6208 u99 99),Z1885,Z1885⟩,⟨Z2864,(R Z7278 u104 104),Z2864,Z2864⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1195 56),Z5499,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2183,Z6502,Z2183,Z2183⟩,⟨(R u126 Z3198 126),(R (R Z7752 u28 28) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1499 u85 85),Z5715,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2425 u63 63),Z6712,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3512⟩,⟨⟨Z646,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z646,Z646⟩,⟨Z1743,(R Z5991 u28 28),Z1743,Z1743⟩,⟨(R u56 Z2679 56),(R Z6868 u99 99),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3733⟩,⟨⟨Z958,(R Z5336 u90 90),Z958,Z958⟩,⟨Z1919,Z6260,Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R Z7508 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4671 u63 63) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u121 Z1274 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2255 12),(R Z6548 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7817,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5080 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1584,(R Z5777 u114 114),Z1584,Z1584⟩,⟨(R (R Z2504 u80 80) u104 104),Z6761,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3569⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5215,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨Z2723,(R Z6961 u28 28),Z2723,Z2723⟩,Z3780⟩,⟨⟨Z989,(R Z5363 u90 90),Z989,Z989⟩,⟨Z1960,(R Z6364 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2956 121),(R Z7559 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u85 85),Z5420,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6418,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3048 121),(R Z7625 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z271,(R (R Z4905 u84 84) u90 90),Z271,Z271⟩,⟨Z1375,(R Z5641 u114 114),Z1375,Z1375⟩,⟨Z2295,(R Z6610 u104 104),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R (R (R u74 Z490 74) u76 76) u90 90),(R Z5120 u84 84),(R (R (R u74 Z490 74) u76 76) u90 90),(R (R (R u74 Z490 74) u76 76) u90 90)⟩,⟨(R Z1653 u80 80),(R (R Z5849 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2586,Z6816,Z2586,Z2586⟩,Z3633⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1844,Z6172,Z1844,Z1844⟩,⟨(R u62 Z2789 62),Z7244,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4483,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z5468,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6460 u85 85),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3121,Z7728,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4978 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5692 u63 63) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z6656 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3455⟩,⟨⟨Z618,(R (R (R Z5147 u63 63) u84 84) u127 127),Z618,Z618⟩,⟨(R Z1706 u99 99),Z5956,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2664 u99 99),(R Z6847 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3689⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5302 u63 63) u114 114) u127 127),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1895,Z6220,Z1895,Z1895⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7322 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4055⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4587 u63 63) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1203,Z5509,Z1203,Z1203⟩,⟨(R u107 Z2225 107),Z6512,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3202 126),(R (R Z7759 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5059 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1541 126),Z5736,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,(R Z6724 u99 99),Z2431,Z2431⟩,Z3521⟩,⟨⟨Z651,(R (R (R Z5189 u63 63) u84 84) u127 127),Z651,Z651⟩,⟨Z1756,Z5998,Z1756,Z1756⟩,⟨(R u56 Z2683 56),(R Z6877 u104 104),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3741⟩,⟨⟨(R Z967 u84 84),(R Z5341 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z6276 u104 104),Z1923,Z1923⟩,⟨(R u57 Z2944 57),Z7514,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4688 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1280 121),(R Z5575 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z6554 u28 28),Z2259,Z2259⟩,⟨Z3320,(R (R Z7825 u99 99) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z387,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z387,Z387⟩,⟨Z1600,(R (R Z5788 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z6794 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3577⟩,⟨⟨(R u7 Z722 7),Z5227,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6048,Z1822,Z1822⟩,⟨Z2741,(R Z6980 u85 85),Z2741,Z2741⟩,Z3787⟩,⟨⟨Z1044,(R Z5375 u90 90),Z1044,Z1044⟩,⟨Z1975,Z6372,Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R Z7578 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u85 85),Z5427,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u56 Z2044 56),Z6426,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,(R (R Z7633 u28 28) u85 85),Z3071,Z3071⟩⟩,⟨⟨Z289,(R Z4921 u90 90),Z289,Z289⟩,⟨Z1381,(R (R Z5652 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2320 u46 46),Z6626,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3380⟩,⟨⟨(R Z519 u43 43),(R Z5127 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1657 u80 80),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2623,(R Z6829 u28 28),Z2623,Z2623⟩,Z3645⟩,⟨⟨(R u65 Z845 65),(R Z5271 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1864,(R Z6188 u85 85),Z1864,Z1864⟩,⟨(R u126 Z2807 126),(R Z7255 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4510 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),(R (R Z5487 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u46 46),(R Z6472 u85 85),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z5000,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1469 u30 30),Z5700,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),Z6672,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3473⟩,⟨⟨Z625,(R (R Z5166 u84 84) u114 114),Z625,Z625⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨Z2668,(R Z6858 u104 104),Z2668,Z2668⟩,Z3696⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5312 u63 63) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1900,Z6230,Z1900,Z1900⟩,⟨(R u56 Z2885 56),(R Z7491 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4066⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4647 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5520 u63 63) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6526,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3206 126),(R Z7766 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5066 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R Z5741 u114 114),Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6750,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3533⟩,⟨⟨(R u74 Z683 74),(R Z5198 u90 90),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1762 u114 114),Z6006,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2700,(R Z6905 u85 85),Z2700,Z2700⟩,Z3756⟩,⟨⟨Z973,(R Z5347 u90 90),Z973,Z973⟩,⟨Z1931,Z6292,Z1931,Z1931⟩,⟨(R u57 Z2948 57),Z7518,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5583 u63 63) u127 127),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R Z2263 u43 43),(R Z6560 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3326,(R Z7844 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5097 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1604 u127 127),(R Z5826 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6799 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩,⟨⟨(R u71 Z745 71),Z5236,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,Z6058,Z1826,Z1826⟩,⟨(R Z2767 u85 85),(R Z6997 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z3805⟩,⟨⟨Z1076,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6390,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),(R Z7589 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4251 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),Z6400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4716,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5607 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2274 107),(R Z6576 u99 99),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R (R Z5109 u84 84) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R (R Z5834 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2572,Z6805,Z2572,Z2572⟩,Z3611⟩,⟨⟨(R Z754 u80 80),Z5245,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1831,(R Z6076 u99 99),Z1831,Z1831⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7205 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4391,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z5450,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z6440,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3106,(R Z7689 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z294,(R Z4950 u90 90),Z294,Z294⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨Z2339,(R Z6640 u99 99),Z2339,Z2339⟩,Z3388⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u1 Z1672 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z6838,Z2640,Z2640⟩,Z3665⟩,⟨⟨Z864,(R (R Z5291 u63 63) u127 127),Z864,Z864⟩,⟨(R (R Z1869 u99 99) u104 104),Z6200,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u56 Z2828 56),Z7270,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,(R Z5494 u114 114),Z1184,Z1184⟩,⟨(R u74 Z2175 74),(R Z6495 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7746 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5036 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1496,Z5710,Z1496,Z1496⟩,⟨Z2401,(R Z6688 u104 104),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z635,(R (R Z5178 u84 84) u114 114),Z635,Z635⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨Z2675,(R Z6865 u99 99),Z2675,Z2675⟩,Z3713⟩,⟨⟨Z941,(R Z5327 u90 90),Z941,Z941⟩,⟨Z1911,(R Z6248 u85 85),Z1911,Z1911⟩,⟨(R (R u56 Z2904 56) u64 64),Z7500,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5550 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z6542 u28 28) u99 99),Z2242,Z2242⟩,⟨(R u126 Z3302 126),Z7804,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1580,(R (R Z5752 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6757 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5208,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1789 u43 43),Z6018,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6949 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3775⟩,⟨⟨Z982,(R Z5356 u90 90),Z982,Z982⟩,⟨(R Z1949 u46 46),Z6359,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2953 121),(R Z7529 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z6410 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z7621,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,(R (R Z4731 u63 63) u127 127),Z268,Z268⟩,⟨Z1372,(R Z5632 u114 114),Z1372,Z1372⟩,⟨Z2282,Z6592,Z2282,Z2282⟩,Z3357⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),(R Z5116 u84 84),(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨Z1641,(R Z5841 u114 114),Z1641,Z1641⟩,⟨Z2582,(R Z6813 u104 104),Z2582,Z2582⟩,Z3619⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5257 u63 63) u127 127),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1836,Z6092,Z1836,Z1836⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7217 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4420 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z5459,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z6450 u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3118,(R Z7695 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z304 7),Z4971,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5685,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2346,(R Z6650 u99 99),Z2346,Z2346⟩,Z3443⟩,⟨⟨Z605,(R (R Z5142 u84 84) u114 114),Z605,Z605⟩,⟨(R u65 Z1695 65),(R Z5926 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u99 99),(R (R Z6843 u28 28) u104 104),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3675⟩,⟨⟨Z882,(R (R Z5297 u63 63) u127 127),Z882,Z882⟩,⟨Z1888,Z6212,Z1888,Z1888⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7283 u104 104),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4584,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u56 Z1197 56),(R (R Z5502 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2216 107),Z6504,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3199 126),(R (R Z7753 u28 28) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5053 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1530 126),(R (R Z5716 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6714,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3515⟩,⟨⟨Z647,(R Z5185 u84 84),Z647,Z647⟩,⟨Z1749,(R Z5992 u28 28),Z1749,Z1749⟩,⟨Z2680,(R Z6869 u104 104),Z2680,Z2680⟩,Z3735⟩,⟨⟨Z961,(R Z5338 u90 90),Z961,Z961⟩,⟨Z1920,Z6264,Z1920,Z1920⟩,⟨(R u57 Z2941 57),(R Z7510 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4116⟩⟩,⟨⟨⟨Z164,(R Z4679 u114 114),Z164,Z164⟩,⟨(R u121 Z1276 121),Z5568,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R (R Z6550 u28 28) u104 104),Z2256,Z2256⟩,⟨Z3317,(R Z7821 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5081 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1585,Z1585⟩,⟨(R (R Z2505 u80 80) u104 104),Z6765,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3570⟩,⟨⟨(R u7 Z716 7),(R Z5216 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z6026,Z1819,Z1819⟩,⟨Z2732,(R (R Z6972 u28 28) u85 85),Z2732,Z2732⟩,Z3782⟩,⟨⟨(R Z992 u28 28),(R Z5368 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7564,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u85 85),Z5423,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u56 Z2036 56),Z6420,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7629,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z286,(R Z4911 u84 84),Z286,Z286⟩,⟨Z1377,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1377,Z1377⟩,⟨Z2308,(R Z6611 u104 104),Z2308,Z2308⟩,Z3375⟩,⟨⟨(R (R u74 Z491 74) u90 90),(R (R Z5121 u84 84) u114 114),(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,⟨Z1654,(R (R Z5852 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,Z3641⟩,⟨⟨(R u1 Z817 1),Z5264,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1858,Z6178,Z1858,Z1858⟩,⟨(R u62 Z2790 62),(R (R Z7250 u28 28) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),Z5469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6464 u85 85),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,Z7729,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z317 7),Z4983,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,(R Z5694 u114 114),Z1447,Z1447⟩,⟨(R u126 Z2382 126),Z6664,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨Z620,(R (R Z5151 u84 84) u114 114),Z620,Z620⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R Z2665 u99 99),(R Z6849 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3690⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5306 u63 63) u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1897,Z6224,Z1897,Z1897⟩,⟨(R Z2877 u127 127),(R (R Z7338 u85 85) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4623,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1210,Z5513,Z1210,Z1210⟩,⟨(R u107 Z2228 107),(R Z6514 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3203 126),(R (R Z7761 u28 28) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,(R Z5060 u84 84),Z334,Z334⟩,⟨(R u126 Z1542 126),(R (R Z5737 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2432 107),Z6725,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3524⟩,⟨⟨Z652,(R (R (R Z5192 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨(R Z1759 u114 114),Z6000,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2684 56),Z6879,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3750⟩,⟨⟨(R Z968 u84 84),(R Z5342 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z6280,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7515 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4690 u63 63) u114 114) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1282 u90 90),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u12 Z2260 12),(R Z6555 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,(R Z7828 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z5088 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1601 u127 127),Z5819,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2512 57),Z6795,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R Z5229 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z6050,Z1823,Z1823⟩,⟨Z2744,(R Z6982 u28 28),Z2744,Z2744⟩,Z3789⟩,⟨⟨Z1046,(R (R Z5376 u90 90) u114 114),Z1046,Z1046⟩,⟨(R Z1976 u104 104),(R Z6374 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4330,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R (R Z5430 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z6428,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3092 u64 64),(R Z7639 u85 85),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z290,Z4929,Z290,Z290⟩,⟨Z1384,Z5653,Z1384,Z1384⟩,⟨Z2325,Z6628,Z2325,Z2325⟩,Z3382⟩,⟨⟨(R u107 Z535 107),(R Z5128 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1658 u80 80),(R Z5858 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2625,Z6830,Z2625,Z2625⟩,Z3649⟩,⟨⟨(R u65 Z847 65),Z5273,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6192,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u126 Z2818 126),(R Z7256 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4512 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R Z5488 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z6476 u85 85) u104 104),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5001 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1470 u30 30),(R (R Z5701 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z6680 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3495⟩,⟨⟨Z628,(R Z5170 u84 84),Z628,Z628⟩,⟨Z1726,Z5976,Z1726,Z1726⟩,⟨Z2670,Z6859,Z2670,Z2670⟩,Z3707⟩,⟨⟨Z917,(R Z5313 u90 90),Z917,Z917⟩,⟨Z1902,Z6232,Z1902,Z1902⟩,⟨(R u56 Z2888 56),(R Z7496 u104 104),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4075⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4651 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5528,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2238 107),Z6532,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3207 126),(R Z7768 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5067 u84 84) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1574,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1574,Z1574⟩,⟨(R Z2451 u127 127),Z6751,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3534⟩,⟨⟨Z687,(R Z5200 u90 90),Z687,Z687⟩,⟨(R Z1763 u114 114),Z6008,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6909,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3759⟩,⟨⟨Z974,(R (R (R Z5351 u63 63) u90 90) u127 127),Z974,Z974⟩,⟨Z1937,Z6350,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z7520,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4706 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R (R Z5586 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u107 Z2269 107),(R Z6562 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R Z7845 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5098 u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1605 u127 127),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6801 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩,⟨⟨(R u71 Z746 71),Z5237,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,Z6060,Z1827,Z1827⟩,⟨(R Z2769 u85 85),(R Z6999 u28 28),(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z3806⟩,⟨⟨Z1077,(R Z5393 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6392,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7590 u28 28) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4254 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1100 u30 30),(R (R Z5403 u90 90) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6404 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7595 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4719 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,(R (R Z5616 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u107 Z2276 107),Z6580,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R Z5111 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1634,(R (R Z5837 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2576,Z6807,Z2576,Z2576⟩,Z3613⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R Z5246 u63 63) u127 127),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1833,Z6080,Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z7211,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6442,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3115,(R (R Z7690 u28 28) u99 99),Z3115,Z3115⟩⟩,⟨⟨Z295,(R (R (R Z4951 u63 63) u90 90) u127 127),Z295,Z295⟩,⟨Z1427,(R (R Z5662 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2342,(R Z6644 u99 99),Z2342,Z2342⟩,Z3390⟩,⟨⟨(R u12 Z555 12),(R Z5138 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1674 1),(R (R Z5871 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,(R Z6839 u28 28),Z2643,Z2643⟩,Z3666⟩,⟨⟨Z875,(R Z5292 u114 114),Z875,Z875⟩,⟨Z1871,Z6204,Z1871,Z1871⟩,⟨(R u56 Z2829 56),(R (R Z7273 u99 99) u104 104),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4551 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u56 Z1191 56),(R Z5495 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u74 Z2177 74),(R Z6496 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 Z3195 126),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5041 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1497 u85 85),(R Z5711 u114 114),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2403,Z6708,Z2403,Z2403⟩,Z3506⟩,⟨⟨Z641,(R (R Z5179 u84 84) u114 114),Z641,Z641⟩,⟨Z1739,Z5988,Z1739,Z1739⟩,⟨(R u56 Z2677 56),(R Z6866 u99 99),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3715⟩,⟨⟨Z943,(R Z5332 u90 90),Z943,Z943⟩,⟨Z1914,Z6252,Z1914,Z1914⟩,⟨(R u57 Z2938 57),(R Z7501 u85 85),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4095⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨(R u57 Z1242 57),Z5559,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R (R Z6543 u28 28) u99 99),Z2253,Z2253⟩,⟨(R u126 Z3303 126),(R Z7808 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z5075 u84 84) u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1581,(R (R Z5773 u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R Z2502 u80 80) u104 104),Z6758,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3566⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5211,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1790 u43 43),Z6020,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6955,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3776⟩,⟨⟨Z983,(R Z5361 u90 90),Z983,Z983⟩,⟨(R Z1950 u46 46),Z6360,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2954 121),Z7542,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4286 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z6412 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z7622,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,(R (R Z4732 u63 63) u127 127),Z269,Z269⟩,⟨Z1373,Z5634,Z1373,Z1373⟩,⟨Z2285,Z6600,Z2285,Z2285⟩,Z3359⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5117 u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1643,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1643,Z1643⟩,⟨Z2584,Z6814,Z2584,Z2584⟩,Z3620⟩,⟨⟨(R u16 Z782 16),Z5261,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1837,Z6098,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7223,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6452 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3119,(R Z7696 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z311 7),Z4972,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5686 u63 63) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2347,(R Z6652 u99 99),Z2347,Z2347⟩,Z3446⟩,⟨⟨Z609,(R Z5143 u84 84),Z609,Z609⟩,⟨(R u65 Z1703 65),Z5930,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u99 99),(R Z6844 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3677⟩,⟨⟨Z887,(R Z5299 u114 114),Z887,Z887⟩,⟨Z1893,(R Z6214 u104 104),Z1893,Z1893⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7285 u104 104),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4585 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1198 56),(R (R Z5505 u63 63) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u107 Z2219 107),(R Z6506 u99 99),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3200 126),(R Z7757 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5056 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1535 126),(R Z5732 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2428 107),Z6722,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3517⟩,⟨⟨Z649,(R (R (R Z5186 u63 63) u84 84) u127 127),Z649,Z649⟩,⟨Z1751,Z5994,Z1751,Z1751⟩,⟨Z2681,(R Z6874 u104 104),Z2681,Z2681⟩,Z3737⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1921,(R Z6268 u99 99),Z1921,Z1921⟩,⟨(R u57 Z2942 57),(R Z7512 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4680 u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z5571 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2257 12),(R (R Z6551 u28 28) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,(R Z7822 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1590,(R (R Z5782 u63 63) u127 127),Z1590,Z1590⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6772 u99 99),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3572⟩,⟨⟨(R u7 Z719 7),(R (R Z5221 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z6028,Z1820,Z1820⟩,⟨Z2735,(R Z6976 u85 85),Z2735,Z2735⟩,Z3783⟩,⟨⟨(R Z996 u28 28),(R Z5371 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1971 u104 104),Z6368,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2958 121),Z7566,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1125 u85 85),(R Z5425 u114 114),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2041,(R Z6422 u99 99),Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7630,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z287,(R (R Z4915 u84 84) u114 114),Z287,Z287⟩,⟨Z1378,(R (R Z5646 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2310,(R Z6612 u104 104),Z2310,Z2310⟩,Z3376⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u90 90),(R Z5125 u84 84),(R (R (R u74 Z492 74) u76 76) u90 90),(R (R (R u74 Z492 74) u76 76) u90 90)⟩,⟨(R Z1655 u80 80),(R Z5853 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2619,(R Z6820 u85 85),Z2619,Z2619⟩,Z3642⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z6180,Z1859,Z1859⟩,⟨(R u62 Z2792 62),(R (R Z7252 u28 28) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4491 u114 114),Z35,Z35⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R (R Z6468 u85 85) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7732,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4985 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z5696 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z6666,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3469⟩,⟨⟨Z621,(R Z5155 u84 84),Z621,Z621⟩,⟨Z1718,Z5964,Z1718,Z1718⟩,⟨Z2666,(R Z6856 u99 99),Z2666,Z2666⟩,Z3691⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5308,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1898,Z6226,Z1898,Z1898⟩,⟨(R u56 Z2881 56),(R Z7360 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4627 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1222,(R Z5515 u114 114),Z1222,Z1222⟩,⟨(R u107 Z2234 107),(R Z6516 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3204 126),(R Z7764 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5063 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1546 126),(R Z5738 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2434 107),(R Z6726 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3530⟩,⟨⟨(R u16 Z654 16),(R Z5194 u90 90),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1760,(R Z6002 u99 99),Z1760,Z1760⟩,⟨(R u56 Z2685 56),Z6881,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3753⟩,⟨⟨Z969,(R Z5345 u90 90),Z969,Z969⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z7516,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5577,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2261 12),(R Z6556 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3322,(R Z7832 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),(R Z5091 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1602 u127 127),(R (R Z5822 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),(R Z6796 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩,⟨⟨(R u7 Z725 7),Z5231,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,Z6052,Z1824,Z1824⟩,⟨Z2746,Z6988,Z2746,Z2746⟩,Z3801⟩,⟨⟨Z1047,(R Z5377 u90 90),Z1047,Z1047⟩,⟨Z1977,Z6380,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7586,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨Z2052,(R Z6430 u104 104),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7641 u85 85),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z291,(R Z4931 u114 114),Z291,Z291⟩,⟨Z1389,Z5656,Z1389,Z1389⟩,⟨Z2332,(R Z6632 u99 99),Z2332,Z2332⟩,Z3384⟩,⟨⟨(R u107 Z538 107),(R (R Z5132 u84 84) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1659,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1659,Z1659⟩,⟨Z2630,(R Z6832 u99 99),Z2630,Z2630⟩,Z3651⟩,⟨⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6194 u28 28),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z7265 u99 99),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4523,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),Z5489,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6484 u85 85),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7739 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5006 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1472 u30 30),Z5703,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2391 126),(R Z6682 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨Z629,(R (R (R Z5171 u63 63) u84 84) u127 127),Z629,Z629⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨(R u56 Z2671 56),Z6861,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3708⟩,⟨⟨Z926,(R Z5317 u90 90),Z926,Z926⟩,⟨Z1903,Z6240,Z1903,Z1903⟩,⟨(R u56 Z2897 56),Z7497,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5531 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6534 u28 28),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3208 126),(R (R Z7798 u99 99) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5068 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1577 u63 63),Z5743,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6753,Z2454,Z2454⟩,Z3545⟩,⟨⟨(R u74 Z696 74),(R Z5201 u90 90),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1764 u114 114),(R Z6010 u104 104),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6911,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3760⟩,⟨⟨Z976,(R Z5352 u90 90),Z976,Z976⟩,⟨(R Z1945 u46 46),Z6352,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2950 121),Z7521,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4707 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1352,(R (R Z5597 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u107 Z2270 107),(R Z6563 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3333,(R Z7848 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1606,Z5828,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6802,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3596⟩,⟨⟨(R u71 Z748 71),Z5239,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R Z6062 u28 28),Z1828,Z1828⟩,⟨(R Z2770 u85 85),Z7012,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z3823⟩,⟨⟨Z1079,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6394,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30422 ok30422)
