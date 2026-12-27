import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24491 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 981870486713761816) (lf 548869) (lf 548869)) (node (lf 15906218149) (lf 1008916274405441608) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395977) (lf 882782497342128140) (lf 53331750395977) (lf 53331750395977)) (lf 958565)) (node (node (lf 1663115) (lf 819740900799725596) (lf 1663115) (lf 1663115)) (node (lf 136352328261814) (lf 137997836255240) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950553) (lf 936853188446388286) (lf 16711950553) (lf 16711950553)) (lf 3293453)) (node (node (lf 50031738707987) (lf 1008900881242652716) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570617411) (lf 1130511268944838682) (lf 5570617411) (lf 5570617411)) (lf 7181475939) (lf 3424597)) (node (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1130534361507938372) (lf 50032947060803) (lf 50032947060803)) (lf 129207851638955) (lf 116557561364504))) (node (node (node (lf 1597579) (lf 112155286732824) (lf 1597579) (lf 1597579)) (node (lf 12819226795) (lf 1035940071327170636) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 972867685371379732) (lf 1728595) (lf 1728595)) (lf 1693419988264583272)) (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 12685107373) (lf 1130522262853320712) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 1071984267011932264) (lf 121510733439131) (lf 121510733439131)) (lf 3375389)) (node (node (lf 8043618172539877081226) (lf 100062269456436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 1130534359360454692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3490145)) (node (node (lf 3691307043) (lf 126456051843126) (lf 3691307043) (lf 3691307043)) (node (lf 8043708269824413548682) (lf 1130534363252768862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315497005) (lf 954863185621057590))) (node (node (node (lf 11074084997) (lf 918844280247222296) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 118753161953300) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1007725)) (node (node (lf 1543675923) (lf 981879282806980652) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309487) (lf 137998105100300) (lf 105015911309487) (lf 105015911309487)) (lf 14832804045) (lf 3473717)) (node (node (lf 6375596055) (lf 1117004865827602484) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 1130517867088445482) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 860263) (lf 3441009)) (node (node (lf 162734700544008) (lf 116560715481146) (lf 162734700544008) (lf 162734700544008)) (node (lf 112713566560397) (lf 828744803935240200) (lf 112713566560397) (lf 112713566560397)) (lf 7449944145) (lf 1008916276754251848))) (node (node (node (lf 1677860873) (lf 123152013983768) (lf 1677860873) (lf 1677860873)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104726) (lf 7674593222366639472676) (lf 135254830104726) (lf 135254830104726)) (lf 17249018081)) (node (node (lf 84022336846697872777953286) (lf 105564659515436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 141300197744825) (lf 127551604064276) (lf 141300197744825) (lf 141300197744825)) (lf 53332690018385) (lf 3195205)) (node (node (lf 15033680028) (lf 819252) (lf 15033680028) (lf 15033680028)) (node (lf 57729259970569) (lf 138003608961118) (lf 57729259970569) (lf 57729259970569)) (lf 136355080093896) (lf 3416479)) (node (node (lf 129205167022243) (lf 119859653066816) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 882780298453483528) (lf 6376005711) (lf 6376005711)) (lf 2056437) (lf 1053965467436007520)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 13422592072) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 999876089398591500) (lf 53331750363153) (lf 53331750363153)) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 9150422815860589019164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439015923739) (lf 1130488177992351752) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 936856486981271620) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 102815008792731) (lf 1116987273641754668) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 1130522264061280282) (lf 14161633475) (lf 14161633475)) (lf 15504007363) (lf 3359067)) (node (node (lf 1351717) (lf 8265096208204882935862) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 138003608223814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224435015574619766954) (lf 85771235524636))) (node (node (node (lf 7158066364012550996100) (lf 6711312408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 9150621000632472748108) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 972868784883023892) (lf 1745107) (lf 1745107)) (lf 141303956185273)) (node (node (lf 1695883) (lf 8634085118581622439964) (lf 1695883) (lf 1695883)) (node (lf 12684992669) (lf 1130534357481406472) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 7969930296323065118788) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 156132597514252) (lf 981886979388424244) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111747322053) (lf 137999849930790) (lf 117111747322053) (lf 117111747322053)) (lf 61029808365639) (lf 3424613)) (node (node (lf 100617059360931) (lf 8633941019886220738618) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 828739306377019400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1957999) (lf 1035927979182309430))) (node (node (node (lf 13221798021) (lf 13422362648) (lf 13221798021) (lf 13221798021)) (node (lf 1387172460461703204) (lf 1117012562409193562) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003002018649834406084) (lf 1044949469739221012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056413)) (node (node (lf 12013756563) (lf 1116987273641361452) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299262110) (lf 1103509461450686476) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332690034767) (lf 3359035)) (node (node (lf 1564831) (lf 116554944118836) (lf 1564831) (lf 1564831)) (node (lf 48933166964805) (lf 1130534359763107882) (lf 48933166964805) (lf 48933166964805)) (lf 860261) (lf 3252619)) (node (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 7674584199774221926408) (lf 114912724033677) (lf 114912724033677)) (lf 1007735) (lf 13422878792))) (node (node (node (lf 109960357789828) (lf 819224) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015642742935) (lf 1117021358502264932) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 936849888569327652) (lf 53332287332377) (lf 53332287332377)) (lf 3195139)) (node (node (lf 12282159251) (lf 8265060173910305767468) (lf 12282159251) (lf 12282159251)) (node (lf 12953559225) (lf 134702523662358) (lf 12953559225) (lf 12953559225)) (lf 123710025179345) (lf 3227975)) (node (node (lf 1335331) (lf 15704342580) (lf 1335331) (lf 1335331)) (node (lf 119311039013061) (lf 1130511271360757822) (lf 119311039013061) (lf 119311039013061)) (lf 61030211084331) (lf 3539325)) (node (node (lf 8633913990596238000266) (lf 128655746220096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 936823494653034504) (lf 6375989319) (lf 6375989319)) (lf 2056439) (lf 126453166162020)))) (node (node (node (node (lf 1335429) (lf 954857684640038936) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 6051225687487578062860) (lf 123709085573325) (lf 123709085573325)) (lf 16712130791)) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 105016045559963) (lf 134702523547656) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 114361557975110) (lf 52232909905947) (lf 52232909905947)) (lf 3195157)) (node (node (lf 120409073885339) (lf 9150638997438796218412) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150531) (lf 134702523777060) (lf 55530505150531) (lf 55530505150531)) (lf 1053968771877191842) (lf 3490139)) (node (node (lf 55528894341157) (lf 119858981978166) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 1130522267282505802) (lf 129206509478091) (lf 129206509478091)) (lf 7315742821) (lf 1116987274916986924))) (node (node (node (lf 4630585349) (lf 100062269456408) (lf 4630585349) (lf 4630585349)) (node (lf 1573038) (lf 136353133035596) (lf 1573038) (lf 1573038)) (node (lf 1794259) (lf 114361557975060) (lf 1794259) (lf 1794259)) (lf 9445854497302812229816)) (node (node (lf 1433759) (lf 8634112140179386712092) (lf 1433759) (lf 1433759)) (node (lf 96111964126363120197550110) (lf 1103472078054785036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224362949183415074970) (lf 8781695128555888640080) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195179)) (node (node (lf 14832345243) (lf 918839882200645684) (lf 14832345243) (lf 14832345243)) (node (lf 954875284611965122) (lf 1130525563401519142) (lf 954875284611965122) (lf 954875284611965122)) (lf 131407277777063) (lf 3359083)) (node (node (lf 1035923583015338118) (lf 8486403096093294919738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 101164196724744) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994799) (lf 12214919222))) (node (node (node (lf 188423) (lf 13690830872) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 9150639022727563657306) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 882806692101259286) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2105565)) (node (node (lf 29139004497941) (lf 8264961094718503436332) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475369022) (lf 138000118136852) (lf 21475369022) (lf 21475369022)) (lf 123710025195727) (lf 3375425)) (node (node (lf 14966579355) (lf 1117012562409111604) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 16443179078) (lf 57729796874311) (lf 57729796874311)) (lf 8121032777) (lf 3449251)) (node (node (lf 102816082665643) (lf 8634112156672061128762) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 855785093397463048) (lf 130305886822541) (lf 130305886822541)) (lf 1007715) (lf 1035944471588290644))) (node (node (node (lf 13422895236) (lf 774704904525938716) (lf 13422895236) (lf 13422895236)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 882806693175001126) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 48929945346069) (lf 8265096202707324796972) (lf 48929945346069) (lf 48929945346069)) (node (lf 17248559289) (lf 1130514567211335702) (lf 17248559289) (lf 17248559289)) (lf 123709890961617) (lf 3408201)) (node (node (lf 3422904355) (lf 837769592960401462) (lf 3422904355) (lf 3422904355)) (node (lf 128107668971721) (lf 1130525565012131902) (lf 128107668971721) (lf 128107668971721)) (lf 109412288167125515646877738) (lf 1105931)) (node (node (lf 1351139264859291684) (lf 918844281857867848) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14966989007) (lf 8560226073697495678984) (lf 14966989007) (lf 14966989007)) (lf 2056419) (lf 1117019160754192486)))) (node (node (node (node (lf 1335431) (lf 1053936877918584856) (lf 1335431) (lf 1335431)) (node (lf 1433767) (lf 116561923440716) (lf 1433767) (lf 1433767)) (node (lf 114912791199944) (lf 747680004065902612) (lf 114912791199944) (lf 114912791199944)) (lf 16577781943)) (node (node (lf 918820095354028164) (lf 9150503880653881835548) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9224227824150620029082) (lf 134699301781512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002650) (lf 1044946176573243466) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227927)) (node (node (lf 6862900449933387776138) (lf 918834384642424884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042054213) (lf 1130514568150859812) (lf 55531042054213) (lf 55531042054213)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 11074289796) (lf 1035927976699265078) (lf 11074289796) (lf 11074289796)) (node (lf 120410416439491) (lf 1130525566220091472) (lf 120410416439491) (lf 120410416439491)) (lf 893005) (lf 116557561364532))) (node (node (node (lf 2483200005) (lf 12482723864) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 1035944469373681748) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 936856480001851412) (lf 14698569875) (lf 14698569875)) (lf 1007675)) (node (node (lf 1140957193) (lf 819749693805723692) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405495) (lf 1130496974353940492) (lf 106115691405495) (lf 106115691405495)) (lf 14832853149) (lf 3522861)) (node (node (lf 2080595991) (lf 1117002666804314164) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 1130507971483648042) (lf 954875284410613892) (lf 954875284410613892)) (lf 1908841) (lf 3539307)) (node (node (lf 7046750245) (lf 9150503897146556252218) (lf 7046750245) (lf 7046750245)) (node (lf 114912724082885) (lf 972852292208459784) (lf 114912724082885) (lf 114912724082885)) (lf 131407344681134) (lf 981886982677020730))) (node (node (node (lf 1237127) (lf 14227767320) (lf 1237127) (lf 1237127)) (node (lf 11437512784544503578662) (lf 1053965465221365856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060287918230) (lf 8560226081394077073430) (lf 122060287918230) (lf 122060287918230)) (lf 1941725)) (node (node (lf 46732801187861) (lf 837764095402262572) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691421881) (lf 16844898324) (lf 106115691421881) (lf 106115691421881)) (lf 14967070927) (lf 3506497)) (node (node (lf 12953313437) (lf 1117015860944044084) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852101) (lf 138002669437008) (lf 48933703852101) (lf 48933703852101)) (lf 136904835915977) (lf 3187075)) (node (node (lf 129205167038635) (lf 9150503900445091135552) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 936849886690279432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 811059) (lf 14630838362))) (node (node (node (lf 614411) (lf 981870486713958428) (lf 614411) (lf 614411)) (node (lf 12886417590) (lf 138001460928574) (lf 12886417590) (lf 12886417590)) (node (lf 15101272277) (lf 1071957877524906022) (lf 15101272277) (lf 15101272277)) (lf 3383707)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1130494776270176282) (lf 4765294659) (lf 4765294659)) (lf 17248821457) (lf 3490125)) (node (node (lf 12013838499) (lf 7527136373262611120182) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766045380) (lf 1130517868833275972) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 130307900137643) (lf 9328558104)) (node (node (lf 11611234445) (lf 9150539933640156676168) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 747674506507747340) (lf 16040845519) (lf 16040845519)) (lf 1859763) (lf 15704612970))))) (node (node (node (node (node (lf 286739) (lf 1008892084880637976) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 9150593976835685220424) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 76970511728652) (lf 5436448841) (lf 5436448841)) (lf 958549)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 16644571321) (lf 1103464381204840456) (lf 16644571321) (lf 16644571321)) (node (lf 16711885001) (lf 1044939579503476798) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 8634085127377715462188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 137999044624410) (lf 13624713411) (lf 13624713411)) (lf 6778806307) (lf 3473749)) (node (node (lf 12013887651) (lf 918834386253217846) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 138002265882694) (lf 58829979623499) (lf 58829979623499)) (lf 9224444023324234498250) (lf 123154362794008))) (node (node (node (lf 1335443) (lf 116553870114840) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 1053954470105088076) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1044925280483049492) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583256)) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12685107357) (lf 1130525561388253192) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 936856480001867844) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 1286173) (lf 12214255668) (lf 1286173) (lf 1286173)) (node (lf 112713432342723) (lf 1130496976098770982) (lf 112713432342723) (lf 112713432342723)) (lf 61029942616135) (lf 3514795)) (node (node (lf 3691372583) (lf 128655075131446) (lf 3691372583) (lf 3691372583)) (node (lf 8634004080183119200394) (lf 1103512766159634536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906726093) (lf 1008906381149601846))) (node (node (node (lf 13221568645) (lf 954873077803057176) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 128657088397396) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 122052099489812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 208915397509228)) (node (node (lf 1812127763) (lf 1008900880973856812) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 1130514566540247052) (lf 105015911309471) (lf 105015911309471)) (lf 14832803997) (lf 3522869)) (node (node (lf 6375858207) (lf 13690830900) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1130522265135022122) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121032807) (lf 3457393)) (node (node (lf 162734700527624) (lf 8634058113476532584506) (lf 162734700527624) (lf 162734700527624)) (node (lf 130305886871693) (lf 675614715594063880) (lf 130305886871693) (lf 130305886871693)) (lf 1657385143260479568) (lf 109960223293512))) (node (node (node (lf 4899151881) (lf 15033171992) (lf 4899151881) (lf 4899151881)) (node (lf 105015777091735) (lf 1053968763756265572) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 882806693040783396) (lf 1777753) (lf 1777753)) (lf 17249018049)) (node (node (lf 10256524826167014998022) (lf 7527172396562072010796) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581247) (lf 138004682096660) (lf 1581247) (lf 1581247)) (lf 1585320401457315920) (lf 3227973)) (node (node (lf 123158188507292) (lf 1053968763756265524) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933703852041) (lf 134705745166440) (lf 48933703852041) (lf 48933703852041)) (lf 136355080093896) (lf 3441021)) (node (node (lf 6862972516324592599178) (lf 8634085138372831739968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 7674728314962298044424) (lf 7449747535) (lf 7449747535)) (lf 2007267) (lf 1117015861950873696)))) (node (node (node (node (lf 1106053) (lf 10469212184) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 9150620998433449492552) (lf 3154468903) (lf 3154468903)) (node (lf 6510223377) (lf 1044912086343385100) (lf 6510223377) (lf 6510223377)) (lf 2023543)) (node (node (lf 81000834017446539126980612) (lf 102265050841116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909034) (lf 1130493675550572552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 972885284000301124) (lf 136904298930377) (lf 136904298930377)) (lf 3260687)) (node (node (lf 120407194837147) (lf 11543543852) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1130525562596212762) (lf 15235375299) (lf 15235375299)) (lf 15504007331) (lf 3391835)) (node (node (lf 3557138469) (lf 954863183272247350) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385855918090) (lf 134705744511046) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 9224444022773874507946) (lf 819740903148535836))) (node (node (node (lf 872488965) (lf 128649974415384) (lf 872488965) (lf 872488965)) (node (lf 12953444525) (lf 126457528238156) (lf 12953444525) (lf 12953444525)) (node (lf 14698586323) (lf 104465953177620) (lf 14698586323) (lf 14698586323)) (lf 136904835801273)) (node (node (lf 1302663) (lf 9150593952646429409308) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 134699569807372) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 8560226106682844512324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 156132597465100) (lf 1035930175722176564) (lf 156132597465100) (lf 156132597465100)) (node (lf 112713432342661) (lf 1130514568285077542) (lf 112713432342661) (lf 112713432342661)) (lf 65428391780423) (lf 3457381)) (node (node (lf 127005875298467) (lf 9150449853951027707962) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 630578719320277000) (lf 1679437) (lf 1679437)) (lf 7449960551) (lf 1053942377691824182))) (node (node (node (lf 882795696314450053) (lf 954875276826345496) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1387172460461703188) (lf 14630551642) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098999269854716114) (lf 1044953867785797652) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2056381)) (node (node (lf 14161240211) (lf 11543150636) (lf 14161240211) (lf 14161240211)) (node (lf 864796144030826654) (lf 1130534357749841932) (lf 864796144030826654) (lf 864796144030826654)) (lf 12913153249393756454942) (lf 3391803)) (node (node (lf 1826975) (lf 1117009263874179124) (lf 1826975) (lf 1826975)) (node (lf 57729259987013) (lf 134702926594110) (lf 57729259987013) (lf 57729259987013)) (lf 66527500738633) (lf 3375481)) (node (node (lf 90068884478223274941366282) (lf 1053944574500438074) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 8560027915313891016712) (lf 121510062301325) (lf 121510062301325)) (lf 974947) (lf 13422911560))) (node (node (node (lf 109960357789828) (lf 15704342552) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 15704342628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 1044936279626416164) (lf 66526426865737) (lf 66526426865737)) (lf 3227907)) (node (node (lf 12282224791) (lf 918828888695078956) (lf 12282224791) (lf 12282224791)) (node (lf 12953559225) (lf 138001058545686) (lf 12953559225) (lf 12953559225)) (lf 15101321433) (lf 3260743)) (node (node (lf 2617548835) (lf 16643981364) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035269) (lf 138001460543550) (lf 128107132035269) (lf 128107132035269)) (lf 61030076801067) (lf 3383707)) (node (node (lf 8633913991695749628042) (lf 136352327729216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 972852292208869384) (lf 7449731143) (lf 7449731143)) (lf 2023651) (lf 136348770959460)))) (node (node (node (node (lf 1597573) (lf 981879282806915096) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 8265096220299510841420) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 1044936278015803404) (lf 123709085573321) (lf 123709085573321)) (lf 2040055)) (node (node (lf 112711552835717) (lf 9150485866255372320796) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 138001058430984) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 118759604551750) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 120407194820755) (lf 128654404042796) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042021443) (lf 1103489671851704356) (lf 55531042021443) (lf 55531042021443)) (lf 59930430972003) (lf 3539291)) (node (node (lf 94569074278532) (lf 1008906378800791606) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1130525565817438282) (lf 120410282221763) (lf 120410282221763)) (lf 7315742797) (lf 100064618266676))) (node (node (node (lf 1409392645) (lf 1053942375476805656) (lf 1409392645) (lf 1409392645)) (node (lf 1573036) (lf 119860995244116) (lf 1573036) (lf 1573036)) (node (lf 1728707) (lf 118759604551700) (lf 1728707) (lf 1728707)) (lf 2056315)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (node (lf 11732417495893935505438) (lf 738667312957390860) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101305051) (lf 3244331)) (node (node (lf 121506572230797) (lf 954868679756480564) (lf 121506572230797) (lf 121506572230797)) (node (lf 7822338331541218279556) (lf 1103509463195516966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1108016365787996386) (lf 3391851)) (node (node (lf 1035927981531652230) (lf 9150485882748046737466) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 882780298318872584) (lf 44535388872717) (lf 44535388872717)) (lf 131407344877774) (lf 900822189115768890))) (node (node (node (lf 319495) (lf 116554944118808) (lf 319495) (lf 319495)) (node (lf 34638307680295) (lf 128657491050586) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564352151) (lf 101165136658454) (lf 14564352151) (lf 14564352151)) (lf 2007277)) (node (node (lf 46731190542357) (lf 819749696892747820) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475369022) (lf 16443179028) (lf 21475369022) (lf 21475369022)) (lf 123710025195679) (lf 3408193)) (node (node (lf 12819095703) (lf 14630469684) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 16845832262) (lf 44535120453641) (lf 44535120453641)) (lf 991337) (lf 3473785)) (node (node (lf 129204361732267) (lf 126456320278586) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132676) (lf 882806691161735176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007699) (lf 1117009264881107028))) (node (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 9076653869361651826838) (lf 136355146301546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 101166210400294) (lf 53332287234073) (lf 53332287234073)) (lf 3482023)) (node (node (lf 48929945346057) (lf 954857685714108460) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559289) (lf 1130525562327777302) (lf 17248559289) (lf 17248559289)) (lf 15101305041) (lf 3195211)) (node (node (lf 6644129827) (lf 8486340043499488362550) (lf 6644129827) (lf 6644129827)) (node (lf 119311039013001) (lf 1130534361105285182) (lf 119311039013001) (lf 119311039013001)) (lf 131407546245347) (lf 85770966892568)) (node (node (lf 11068532857727317475340) (lf 9150503904843137646664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 675616911396077580) (lf 16040730831) (lf 16040730831)) (lf 2056403) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 1116987273641295896) (lf 1597575) (lf 1597575)) (node (lf 1564847) (lf 1008918473428697164) (lf 1564847) (lf 1564847)) (node (lf 123159329751244) (lf 101165136265236) (lf 123159329751244) (lf 123159329751244)) (lf 2023607)) (node (node (lf 918828891447050372) (lf 112160655638556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150619963546) (lf 137997836664840) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388194831515674) (lf 972891881070067792) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 954863182198259764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042086981) (lf 1103496268921569316) (lf 55531042086981) (lf 55531042086981)) (lf 107598678058756990325784612) (lf 3408225)) (node (node (lf 94569074278532) (lf 1053942375477182518) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 1103509466014089296) (lf 129207314800843) (lf 129207314800843)) (lf 892973) (lf 126452897726516))) (node (node (node (lf 4630683653) (lf 918839882200645656) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 1117009263874310228) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 972885277557686292) (lf 1744981) (lf 1744981)) (lf 2056427)) (node (node (lf 5435957261) (lf 837764092583641132) (lf 5435957261) (lf 5435957261)) (node (lf 106115691405487) (lf 134702523580428) (lf 106115691405487) (lf 106115691405487)) (lf 15101305045) (lf 3375413)) (node (node (lf 4228112411) (lf 13422362676) (lf 4228112411) (lf 4228112411)) (node (lf 954875284611965060) (lf 1130511270018580522) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047274597) (lf 3162479)) (node (node (lf 7046750217) (lf 112162668904506) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082829) (lf 999873890375335944) (lf 114912724082829) (lf 114912724082829)) (lf 131407076245678) (lf 1053944576715079738))) (node (node (node (lf 1368199) (lf 119853479051288) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578646) (lf 1117015860944076896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621060246) (lf 882806692369694746) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1941693)) (node (node (lf 83418980732527781374738436) (lf 8633913990591875072044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575613) (lf 138002265882644) (lf 12953575613) (lf 12953575613)) (lf 14967070879) (lf 3522881)) (node (node (lf 15100797085) (lf 15033172020) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874309) (lf 134704671424600) (lf 57729796874309) (lf 57729796874309)) (lf 136355080093896) (lf 3219847)) (node (node (lf 102816082649251) (lf 112163071557696) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 972878683709308936) (lf 1695823) (lf 1695823)) (lf 679987) (lf 14630871130))) (node (node (node (lf 1155211) (lf 85768618278940) (lf 1155211) (lf 1155211)) (node (lf 136352328261814) (lf 138002266234954) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 8560226090190170095654) (lf 14564368585) (lf 14564368585)) (lf 3178761)) (node (node (lf 50029725442067) (lf 8634058105779951190060) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 1130496975293464602) (lf 5033730115) (lf 5033730115)) (lf 9445746397716005191888) (lf 3178833)) (node (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211803272) (lf 1130522266879852612) (lf 972891882211803272) (lf 972891882211803272)) (lf 131407411962059) (lf 100064618266648)) (node (node (lf 130303739125901) (lf 116561655005256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978771065200842) (lf 765688905285664780) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 1728691) (lf 16644104312))))) (node (node (node (node (node (lf 548883) (lf 85768618082328) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 936825693675880460) (lf 6510223437) (lf 6510223437)) (lf 958517)) (node (node (lf 42334217805837) (lf 7822257242551085383708) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 1130485978969063432) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 107764488126532) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 9150593961442522431532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1130514567479771162) (lf 14161584323) (lf 14161584323)) (lf 7181492323) (lf 3490133)) (node (node (lf 15235113123) (lf 8633995060882726027318) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 138002668585030) (lf 58829979607107) (lf 58829979607107)) (lf 9224444023324234498218) (lf 1105944))) (node (node (node (lf 1597587) (lf 119852807651352) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 1117004865827799116) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 101166210138132) (lf 5704933395) (lf 5704933395)) (lf 1693419988130267224)) (node (node (lf 1302667) (lf 9150566931048665137180) (lf 1302667) (lf 1302667)) (node (lf 12953559213) (lf 1103509461182251016) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 972885277557702724) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 15944730714125) (lf 918836583665713204) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 138001058676774) (lf 117111478853827) (lf 117111478853827)) (lf 61029942616103) (lf 3375461)) (node (node (lf 6912663591) (lf 136351656640566) (lf 6912663591) (lf 6912663591)) (node (lf 8634058124478226456714) (lf 1130534363923857512) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906726061) (lf 100064618643510))) (node (node (node (lf 11074117765) (lf 1008916274136809496) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 127550328717332) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2105595)) (node (node (lf 10403111059) (lf 94564711301164) (lf 10403111059) (lf 10403111059)) (node (lf 864796144299327662) (lf 1130517865075179532) (lf 864796144299327662) (lf 864796144299327662)) (lf 14832738461) (lf 3359031)) (node (node (lf 1302683) (lf 981901273039798324) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 1130525563669954602) (lf 1646665) (lf 1646665)) (lf 8121032805) (lf 3482023)) (node (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 693629114103578632) (lf 121510062301381) (lf 121510062301381)) (lf 202317522370664) (lf 1035937874518523976))) (node (node (node (lf 79791760533807327459983364) (lf 126450683117592) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107859607) (lf 1117019159478976612) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 101166076182564) (lf 53332287332425) (lf 53332287332425)) (lf 17248821441)) (node (node (lf 10256632915856606773254) (lf 8265042159511796252716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17248559295) (lf 1130488178931875862) (lf 17248559295) (lf 17248559295)) (lf 193520556818520) (lf 3162439)) (node (node (lf 15033958558) (lf 1117019159478976564) (lf 15033958558) (lf 15033958558)) (node (lf 57729796874249) (lf 127555697860712) (lf 57729796874249) (lf 57729796874249)) (lf 16644907208) (lf 3473789)) (node (node (lf 8633859947400709554314) (lf 1116998268758032448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 7969876220142187741192) (lf 5302214727) (lf 5302214727)) (lf 2007251) (lf 15033491552)))) (node (node (node (node (lf 1138821) (lf 94561490010136) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1071933684510261260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147495)) (node (node (lf 81000834017453136398098442) (lf 7822284264148849655836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11585104751532957909018) (lf 1130494775062216712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867454554312) (lf 999906881764573252) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326223)) (node (node (lf 102814874558611) (lf 9150620983040286703660) (lf 102814874558611) (lf 102814874558611)) (node (lf 1017928978064244931) (lf 1130531060154433562) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 15772442819) (lf 3440987)) (node (node (lf 6778363941) (lf 8634031089679745056822) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 138004682096710) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941613) (lf 954848891969896476))) (node (node (node (lf 1409359877) (lf 136347495333912) (lf 1409359877) (lf 1409359877)) (node (lf 12886327468) (lf 9150639015030982262860) (lf 12886327468) (lf 12886327468)) (node (lf 14295916739) (lf 107764488110100) (lf 14295916739) (lf 14295916739)) (lf 9445854497302812360920)) (node (node (lf 1433735) (lf 1116978477548732444) (lf 1433735) (lf 1433735)) (node (lf 35738356244535) (lf 137998104690700) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 972891874627551302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863)) (node (node (lf 10537361549) (lf 1116994970222805044) (lf 10537361549) (lf 10537361549)) (node (lf 117111478853765) (lf 1130517866820010022) (lf 117111478853765) (lf 117111478853765)) (lf 61029808136231) (lf 3506533)) (node (node (lf 127005875364007) (lf 105565599039546) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 738665108095533064) (lf 44535388921925) (lf 44535388921925)) (lf 13503516619794991923246) (lf 1116992772206690358))) (node (node (node (lf 1105927) (lf 1008918473160097816) (lf 1105927) (lf 1105927)) (node (lf 11363716796102272647188) (lf 8634112174264247173210) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098997070630109380) (lf 828752501456273430) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105589)) (node (node (lf 945853788618670227) (lf 7527091331768779194412) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 860289795624386718) (lf 137999044263956) (lf 860289795624386718) (lf 860289795624386718)) (lf 1576312102422429726) (lf 3277119)) (node (node (lf 10671579287) (lf 14227767348) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 138001461477438) (lf 40136939708425) (lf 40136939708425)) (lf 8121032805) (lf 3408249)) (node (node (lf 90068884532267570048622602) (lf 1116994970223149114) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 828753600028393480) (lf 130306155323533) (lf 130306155323533)) (lf 974931) (lf 981901276059746388))) (node (node (node (lf 109960357789828) (lf 16643981336) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 16643981412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 8560172045895129923620) (lf 48933972287513) (lf 48933972287513)) (lf 3252619)) (node (node (lf 819742003734659206) (lf 9150503889449974857772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581245) (lf 1130507970141470742) (lf 1581245) (lf 1581245)) (lf 15101321425) (lf 3293511)) (node (node (lf 2885984291) (lf 7527109351664846848054) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1130514569895690302) (lf 119310502109321) (lf 119310502109321)) (lf 61030076604459) (lf 109960223064075)) (node (node (lf 1417261) (lf 7822338331533634011208) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1044909887320539144) (lf 7449862223) (lf 7449862223)) (lf 2023635) (lf 1106020)))) (node (node (node (node (lf 1138823) (lf 1008900880973791256) (lf 1138823) (lf 1138823)) (node (lf 7449600047) (lf 954875277900152908) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 936825693676290060) (lf 123709085556937) (lf 123709085556937)) (lf 16712130743)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816351084699) (lf 1130507969201946632) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 127555697705030) (lf 50033349713947) (lf 50033349713947)) (lf 3162391)) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 134701180829732) (lf 46734412161093) (lf 46734412161093)) (lf 59930162274341) (lf 3211615)) (node (node (lf 11544076450) (lf 8634085132875273601078) (lf 11544076450) (lf 11544076450)) (node (lf 129206375243971) (lf 1103509465611436106) (lf 129206375243971) (lf 129206375243971)) (lf 7315742765) (lf 109960223064116))) (node (node (node (lf 2483134469) (lf 12214255640) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 1008922871475208276) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 127555697704980) (lf 1728659) (lf 1728659)) (lf 1007723)) (node (node (lf 1695919) (lf 128653330300956) (lf 1695919) (lf 1695919)) (node (lf 11732417495893667069982) (lf 1130493675819008012) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 14832853205) (lf 3309867)) (node (node (lf 12684861581) (lf 1116998268757737524) (lf 12684861581) (lf 12684861581)) (node (lf 918844288368394372) (lf 1130534359494672422) (lf 918844288368394372) (lf 918844288368394372)) (lf 1108013067185963174) (lf 3441003)) (node (node (lf 8486322024707295297670) (lf 109963645616186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386436) (lf 74771488473096) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 131407344877742) (lf 918836587893719098))) (node (node (node (lf 581639) (lf 1053958868151468056) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054487) (lf 936849887629803542) (lf 14967054487) (lf 14967054487)) (lf 2007261)) (node (node (lf 46730922074117) (lf 8633895976193365557292) (lf 46730922074117) (lf 46730922074117)) (node (lf 21475369022) (lf 16845832212) (lf 21475369022) (lf 21475369022)) (lf 15101321423) (lf 3440961)) (node (node (lf 14966579351) (lf 123152013983796) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 138002266783818) (lf 48933166964745) (lf 48933166964745)) (lf 860233) (lf 3506553)) (node (node (lf 102815948431523) (lf 128655343566906) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 101164197134344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007667) (lf 14227767303))) (node (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 137999045009434) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 936849888703545382) (lf 66526963769369) (lf 66526963769369)) (lf 3514795)) (node (node (lf 48929945329673) (lf 8634031084182186917932) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105537) (lf 1130534358420930582) (lf 2105537) (lf 2105537)) (lf 15101272273) (lf 3244363)) (node (node (lf 11208532131) (lf 8633913996089433210934) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 138001863196740) (lf 128107132035209) (lf 128107132035209)) (lf 131407546245291) (lf 85771235328024)) (node (node (lf 1351139264859242508) (lf 112163608428616) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14966972619) (lf 693631310173995020) (lf 14966972619) (lf 14966972619)) (lf 2056371) (lf 15435874315)))) (node (node (node (node (lf 1204363) (lf 11543085080) (lf 1204363) (lf 1204363)) (node (lf 1958063) (lf 9150593979034708475980) (lf 1958063) (lf 1958063)) (node (lf 123159329751240) (lf 101166075904020) (lf 123159329751240) (lf 123159329751240)) (lf 2039929)) (node (node (lf 918828892453707914) (lf 954848889621086236) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9224218816401005428890) (lf 1130514566271811592) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350219) (lf 1044949475108126800) (lf 122610379350219) (lf 122610379350219)) (lf 3408153)) (node (node (lf 8043618172539944263818) (lf 981884780365135924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042021381) (lf 1130525563267301412) (lf 55531042021381) (lf 55531042021381)) (lf 107598678076771388835266596) (lf 3440993)) (node (node (lf 11544076420) (lf 1116992771199893558) (lf 11544076420) (lf 11544076420)) (node (lf 129207314768067) (lf 1130534362313244752) (lf 129207314768067) (lf 129207314768067)) (lf 7315693645) (lf 1105972))) (node (node (node (lf 4630814725) (lf 954868679756480536) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 14227898452) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 999906875724562452) (lf 48933972254741) (lf 48933972254741)) (lf 2056411)) (node (node (lf 5435957257) (lf 918828887084269612) (lf 5435957257) (lf 5435957257)) (node (lf 106115691405471) (lf 1130507969470382092) (lf 106115691405471) (lf 106115691405471)) (lf 15101305037) (lf 3391797)) (node (node (lf 6375596059) (lf 954875276826345524) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 138000118366250) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8121032807) (lf 3285391)) (node (node (lf 7046733833) (lf 954865382295502906) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 1044909887320129544) (lf 121509793849541) (lf 121509793849541)) (lf 1076488969238724782) (lf 12483354682))) (node (node (node (lf 1122313) (lf 1117012562409111576) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 15033204832) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254427451542) (lf 1044936278955327514) (lf 135254427451542) (lf 135254427451542)) (lf 1810621)) (node (node (lf 30238247673875) (lf 9150422824656682041388) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953575609) (lf 118755510910996) (lf 12953575609) (lf 12953575609)) (lf 1008928926708908190) (lf 3547567)) (node (node (lf 15101075613) (lf 126450683117620) (lf 15101075613) (lf 15101075613)) (node (lf 44535120437257) (lf 118759604838488) (lf 44535120437257) (lf 44535120437257)) (lf 16644907238) (lf 3375485)) (node (node (lf 129204361715875) (lf 9150539929242110165056) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 999900281473581064) (lf 5436465227) (lf 5436465227)) (lf 111830139851395718072385586) (lf 123154362826848))) (node (node (node (lf 1269899) (lf 1116978477548339228) (lf 1269899) (lf 1269899)) (node (lf 136352328261814) (lf 134705744666728) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 1044936280029069354) (lf 16711885013) (lf 16711885013)) (lf 3178765)) (node (node (lf 50031738724379) (lf 9150566939844758159404) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644342851) (lf 138001058578458) (lf 6644342851) (lf 6644342851)) (lf 1859683) (lf 3244369)) (node (node (lf 11476983971) (lf 8633977046484216512566) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766045320) (lf 1130525565414785092) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 131407411962027) (lf 109960223064088)) (node (node (lf 12684992677) (lf 9150566955237920948296) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 101164465160204) (lf 1712209) (lf 1712209)) (lf 9224480056518695862450) (lf 837755296490422296))))) (node (node (node (node (node (lf 548899) (lf 1053928081825431576) (lf 548899) (lf 548899)) (node (lf 8707709974640019669132) (lf 1117002666804543560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 972854491231715340) (lf 6510223433) (lf 6510223433)) (lf 2040053)) (node (node (lf 80999653353768227677749252) (lf 8043618171436002656284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 1103466580228128776) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 909834889216999492) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 85232590957989897410068490) (lf 123156845821996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1130517866014703642) (lf 15235326147) (lf 15235326147)) (lf 15772475619) (lf 3539285)) (node (node (lf 8338730055520019054755) (lf 112162400469046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 138003205521478) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9224444023324234301610) (lf 85770967089180))) (node (node (node (lf 1597603) (lf 123151745187864) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 13691027532) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 936839987327189012) (lf 6107586579) (lf 6107586579)) (lf 136905775456473)) (node (node (lf 1433739) (lf 1008892085149630492) (lf 1433739) (lf 1433739)) (node (lf 12953559197) (lf 1130531058946473992) (lf 12953559197) (lf 12953559197)) (node (lf 122610245001371) (lf 1044942872669372484) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 156132597514260) (lf 954865381221548084) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111747289283) (lf 1130507971215212582) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903) (lf 3391845)) (node (node (lf 88859811120685952352403462) (lf 7822284280641524072506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 630578715964833800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906480301) (lf 100064887078966))) (node (node (node (lf 13221601413) (lf 109957874253848) (lf 13221601413) (lf 13221601413)) (node (lf 837769598262853778) (lf 8634085152666482901082) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510599237829) (lf 972891874627551252) (lf 121510599237829) (lf 121510599237829)) (lf 2056429)) (node (node (lf 12013723795) (lf 1035922479140732972) (lf 12013723795) (lf 12013723795)) (node (lf 864796144299327646) (lf 1130525561656688652) (lf 864796144299327646) (lf 864796144299327646)) (lf 1826911) (lf 3522871)) (node (node (lf 1302679) (lf 1008922871206674484) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 1103509463463952426) (lf 44535120453701) (lf 44535120453701)) (lf 7047258185) (lf 3359091)) (node (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 828752500516749320) (lf 130306155323589) (lf 130306155323589)) (lf 202317388120144) (lf 1035937874786959432))) (node (node (node (lf 9195012228) (lf 136347495727128) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 15435874404) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 909828290805055524) (lf 66526963769429) (lf 66526963769429)) (lf 141303889002688)) (node (node (lf 10671546515) (lf 109962706092076) (lf 10671546515) (lf 10671546515)) (node (lf 17248559295) (lf 1130496975025029142) (lf 17248559295) (lf 17248559295)) (lf 193520556769360) (lf 3211591)) (node (node (lf 15033958556) (lf 15435874356) (lf 15033958556) (lf 15033958556)) (node (lf 99135754527527676485861384) (lf 134706147819630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1925227) (lf 3506557)) (node (node (lf 8633913991695816810634) (lf 12885721152) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 8560172030501967134728) (lf 7449731147) (lf 7449731147)) (lf 2007219) (lf 126452897726564)))) (node (node (node (node (lf 1204357) (lf 918828887084204056) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 828744804203675660) (lf 114912858317001) (lf 114912858317001)) (lf 8121147447)) (node (node (lf 95118293049477) (lf 9150449837458353291292) (lf 95118293049477) (lf 95118293049477)) (node (lf 11585104749883086422042) (lf 1130496974085505032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1044942878038360132) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 120407060603027) (lf 126455380754476) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1130534358689366042) (lf 1613893) (lf 1613893)) (lf 15772442787) (lf 3473755)) (node (node (lf 6778429477) (lf 116560447045686) (lf 6778429477) (lf 6778429477)) (node (lf 120410416455883) (lf 1130517869235929162) (lf 120410416455883) (lf 120410416455883)) (lf 893035) (lf 954848892238331932))) (node (node (node (lf 2483101701) (lf 426008) (lf 2483101701) (lf 2483101701)) (node (lf 1425580) (lf 128656551526476) (lf 1425580) (lf 1425580)) (node (lf 14295916691) (lf 12348604436) (lf 14295916691) (lf 14295916691)) (lf 9445854497302812360888)) (node (node (lf 1695879) (lf 10469802012) (lf 1695879) (lf 1695879)) (node (lf 34638576148527) (lf 1130488178260787212) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1044949469739221062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457321)) (node (node (lf 12684861595) (lf 12482723892) (lf 12684861595) (lf 12684861595)) (node (lf 117111747289221) (lf 1130522264866586662) (lf 117111747289221) (lf 117111747289221)) (lf 128108608643239) (lf 3539301)) (node (node (lf 819750800901554310) (lf 8043681238323460374586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162635) (lf 747672307484491784) (lf 59928820162635) (lf 59928820162635)) (lf 131407411994831) (lf 1116992772475125814))) (node (node (node (lf 73735) (lf 112156897542168) (lf 73735) (lf 73735)) (node (lf 1387172460461588500) (lf 126458467762266) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1098999269653364932) (lf 828753600967917590) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105581)) (node (node (lf 46730922074131) (lf 8043600165833586163756) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581121) (lf 134701180551188) (lf 1581121) (lf 1581121)) (lf 15101321435) (lf 3350935)) (node (node (lf 12819095707) (lf 1053962166686400564) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 134703329247300) (lf 48933703852103) (lf 48933703852103)) (lf 7047258185) (lf 3424633)) (node (node (lf 90068884532267569981440010) (lf 12483067962) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 7674593206973476683784) (lf 121509793800333) (lf 121509793800333)) (lf 974899) (lf 1008922873824018516))) (node (node (node (lf 13422895238) (lf 774704901304713244) (lf 13422895238) (lf 13422895238)) (node (lf 9076653869361651925142) (lf 128658296356966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 8560226089090658467876) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 13745439023113) (lf 112161729380396) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581241) (lf 137998776188950) (lf 1581241) (lf 1581241)) (lf 17248821471) (lf 3342663)) (node (node (lf 2886000675) (lf 8043618185729653817398) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 1130517868430622782) (lf 128106595131529) (lf 128106595131529)) (lf 109412288176133265261609034) (lf 112159246352395)) (node (node (lf 24741897609229) (lf 8265060189303468556360) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 7969930263337716285448) (lf 14027448523) (lf 14027448523)) (lf 2023603) (lf 1053968765970890854)))) (node (node (node (node (lf 1204359) (lf 94564711235608) (lf 1204359) (lf 1204359)) (node (lf 1433771) (lf 9150539935839179931724) (lf 1433771) (lf 1433771)) (node (lf 1008921229322191048) (lf 738672804676943892) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023655)) (node (node (lf 774704907278172292) (lf 918820092602056732) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9224227824150620029098) (lf 1130511267736879112) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844703002698) (lf 130854232637510) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211543)) (node (node (lf 120409073868947) (lf 837769590141796404) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 137999715713060) (lf 55530505183301) (lf 55530505183301)) (lf 107598678076773038304280644) (lf 3277151)) (node (node (lf 94569074278532) (lf 123157516910646) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 1130534361910591562) (lf 129207314784459) (lf 129207314784459)) (lf 893029) (lf 116557292929076))) (node (node (node (lf 4630618117) (lf 954865381221548056) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 107756837699604) (lf 14698569923) (lf 14698569923)) (lf 1007707)) (node (node (lf 927837191354269830) (lf 136349911810076) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11732412989545260630046) (lf 1130494775330652172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832853197) (lf 3457325)) (node (node (lf 990895282651873420) (lf 12885426228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954873085387358340) (lf 138001058709546) (lf 954873085387358340) (lf 954873085387358340)) (lf 1108016365720846502) (lf 3457387)) (node (node (lf 2617548809) (lf 918836585276473402) (lf 2617548809) (lf 2617548809)) (node (lf 12249124496039062568972) (lf 936823494652624904) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1076488969238724782) (lf 954865384644313146))) (node (node (node (lf 1122439) (lf 1117009263874179096) (lf 1122439) (lf 1122439)) (node (lf 65425170161703) (lf 1035951066443448416) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830153938) (lf 972878684648833046) (lf 135254830153938) (lf 135254830153938)) (lf 2007229)) (node (node (lf 46732801155093) (lf 100067101294636) (lf 46732801155093) (lf 46732801155093)) (node (lf 2621505) (lf 138001460477972) (lf 2621505) (lf 2621505)) (lf 15101321375) (lf 3473729)) (node (node (lf 14966841503) (lf 1053965465221333044) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 134704134553680) (lf 57729259986953) (lf 57729259986953)) (lf 8121032777) (lf 3539321)) (node (node (lf 129204227498147) (lf 136351925076026) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 909828288926007304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811091) (lf 14228185172))) (node (node (node (lf 352267) (lf 954848888547082268) (lf 352267) (lf 352267)) (node (lf 136902151184567) (lf 137999850315814) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426767385) (lf 1044936279760633894) (lf 66526426767385) (lf 66526426767385)) (lf 3547567)) (node (node (lf 1261056275853246472) (lf 9150539918246993887276) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1597507) (lf 1130493676758532122) (lf 1597507) (lf 1597507)) (lf 17248821465) (lf 3457357)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906121) (lf 936856482887630916) (lf 128107668906121) (lf 128107668906121)) (lf 130307900334251) (lf 9060122648)) (node (node (lf 11611234469) (lf 954873078876897352) (lf 11611234469) (lf 11611234469)) (node (lf 16040714443) (lf 738667307118788620) (lf 16040714443) (lf 16040714443)) (lf 1859795) (lf 15704580202)))) (node (node (node (node (lf 1335435) (lf 109955995041816) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 123158993305676) (lf 11745452199) (lf 11745452199)) (node (lf 123159329734856) (lf 936838887815544852) (lf 123159329734856) (lf 123159329734856)) (lf 13872496543863466164312)) (node (node (lf 7527046286980775231620) (lf 8634031075386093895708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953559227) (lf 1130517864806744072) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350171) (lf 1044953873154637912) (lf 122610379350171) (lf 122610379350171)) (lf 3195163)) (node (node (lf 8043618171440365453450) (lf 1008906378532012084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926090784102505085681668) (lf 1103509463061299236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 107598678076773038304034852) (lf 3473761)) (node (node (lf 1368103) (lf 12214632502) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 1130534362850115672) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 7315693613) (lf 900819990092513334))) (node (node (node (lf 9463472261) (lf 12885426200) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 9150621005030519259220) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623812) (lf 114354578571284) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056379)) (node (node (lf 1204243) (lf 954857684640104492) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 882782501033508876) (lf 106115691372719) (lf 106115691372719)) (lf 15101304989) (lf 3424565)) (node (node (lf 4228112407) (lf 112156897542196) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1130514568553513002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047274569) (lf 3408241)) (node (node (lf 162734700544036) (lf 9150539925943575281722) (lf 162734700544036) (lf 162734700544036)) (node (lf 130305886871749) (lf 6124994647185017716744) (lf 130305886871749) (lf 130305886871749)) (lf 7449976913) (lf 954873081225707592))) (node (node (node (lf 1677795333) (lf 14630469656) (lf 1677795333) (lf 1677795333)) (node (lf 101717107957911) (lf 128657893703776) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830153878) (lf 828753601907441700) (lf 135254830153878) (lf 135254830153878)) (lf 9445858999802391134396)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575609) (lf 134705744510996) (lf 12953575609) (lf 12953575609)) (lf 1843297) (lf 3178821)) (node (node (lf 12886196380) (lf 136347495727156) (lf 12886196380) (lf 12886196380)) (node (lf 48933166948361) (lf 134705074077790) (lf 48933166948361) (lf 48933166948361)) (lf 15638249672) (lf 3391869)) (node (node (lf 129205167055019) (lf 116561118134336) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 1044936277747367944) (lf 5436465223) (lf 5436465223)) (lf 2023669) (lf 1053965467167572064))) (node (node (node (lf 1400971) (lf 10469408796) (lf 1400971) (lf 1400971)) (node (lf 16644513974) (lf 1130480481410842632) (lf 16644513974) (lf 16644513974)) (node (lf 15101272265) (lf 104465953243198) (lf 15101272265) (lf 15101272265)) (lf 3244301)) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 1130507970409906202) (lf 5033746499) (lf 5033746499)) (lf 6913040483) (lf 3391829)) (node (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1103509465208782916) (lf 1663051) (lf 1663051)) (lf 131407411765419) (lf 116557292929048)) (node (node (lf 11611185293) (lf 119860189937736) (lf 11611185293) (lf 11611185293)) (node (lf 6510223439) (lf 855760899175251980) (lf 6510223439) (lf 6510223439)) (lf 991349) (lf 918820090991050776))))))
set_option maxRecDepth 524288 in
private def p24491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b40e44dc38c7a18fc6e182ad138d374631e89e09b9f2d246d98b209b9b17a42f984609b9708545a44dc9869a0cfa6e3c5210361371615a8d33859e08c21f6c3ed1a65370e31e89909b831cf43664dbf816208c26a3c0090146351c3344dbd9b7a2c3a6d9c1771b6536f61438b488dc71d243714dbb842e2c8a367c6cf0ddd36e603d863b0c7e07e40f34db7843a16e26bacd750145354e31f8d529b6b01fc44f4db38c7618fc03f81f703d136be16e82749a5f016c6974b0d84360b22584c19d0bea17a46a2885504e92bf603b81c880db1fdc036819d0bea17a46a2826f04ea2b961778854959b085c0f5489f8c7618fc44f46cb8ec21b2a036c06d15991ad6177826c8d071b3c34146818d6a1c643404855843208c2403c74f0da901b66d9885515fa0a0c403806d1511201e42a87f7050636bc07780f515ca2c24132862b15f206ec586406d8c92178431d85f300ae36d4403844b089e1224021806c9b6b015c6b8cd7100cd36ce31d8968913f05f410f81ea90ab0bbc57e4807900e034406b889e900f215406c88069b6307fc1174da7843206ba6d0c62115d7190c3a687610ebd1abe3a286ae8fef369c6be8da10fee0bbc56a47f79b4e1fdc6be8da11b620514696800f00ce36bc1778a9301de2baa6d8c6490bc218ec2f98afd1b66290c6d8844a9b6736bc31d80d712d136c623e827e9a6b028c69a80648fef18ec3fb4daf8c7621aa6d6c14701d9188e2ff842308de188a697c2191a5d36ae68b84e49b4f369c5a68da985de09e26d3c63f058a369c0a7821b05991c2e011800f03311b263b0870a8cf319e43644da785be2bf23a7c7510e9d369657f819d15d92bae575819d15f91bfe3b086fe9b47181411c824a9afb0b3c6be8ce89b4318ec31f89a91afb18ec6be82ad13d1367e11c8248833b05340ce4d9d805a2b5a6cdc63b045236661f985b89b2f2bec2b68b049b2b01046784cdf99be2a226c9c3f90b7136461f980b69b1f0fe426e4d3f80a22d1469f814101c9098e17f800882a718fc0a982630599363631d85b89a6f01640a98d369b17003c0334d898c7a18ec1d283bb075600ac0444d8782de14b40d34d8595ce2b445478d8381de03826c0c05101c535fe2b68b2a9ab301446ac43bb8c7a18ec04083a515820eec5c24d7d8c76268a6bdcb2b0a5a2e0a6bccb2d1a762ada69ecaf90a5a2c0a665c5dd0c86332c3a347258a32177469e87249aef16ac5294d758d0a1d6433e4d738c7e274a034c05900d235c632586491adf00fc09b4d3b87de34ea6b6c3e707d62e0a338c6ef014619c4346466d8cda35ae34480a29ad31d243744d678d5a1c643764d6580a601545944d638a5a358a69dc07b0c7a18ec69d4d6385fe0d0a6b0c02303d5067603e819c9abf1a640704d3f817e030c69f8afa9ab7356c0514d5d8d321d243444d5b8d16342c0704d5981461a24336869901c9355e03a807715f51a563ac86949a6b34d433d4d558c7e0b746a9c2610589350e0968d429aa305d40cc4ce1875618f41e083bb171a2e045ce805507be0be41a38d4d17420fd426e84df19c1353e3ac86e49a9b0f7c02a813d1a97028c3448d498cda1ba419e4d478eb61a1a6a2c1490c7e086c17182c89a8718fc31e811d80fa0472698c5f50bd2016402d82711a61350631f814905be0b2269fc14f1a591a463ad86909a7b1dac3a34d3b87760e9267ec08119f919be33786ac9a7300fc03347338ec21cca69bc26301d9067631f863d1a6d06560ca8011033934de06281209a6b1d643424d3387d22e32698c63f015602b41664d2f82ea06ba3a1c5c50ce719cc3a1475d8eba190a696c63f0c7a0b1e03e8120858b0b1c05882c48d8f182419484c1089119de33b86c68ceb182423e863082ff05fc0c085fc8c47110438286230cea1d52695c0fd024d34a63a686bd8ec21af2368c6150c0e198c13b86308cf319e436882d28d8b1dac3624d0184961afe3218d010d7d349e2ff86229a4b1a94380c7510e011c263b587089a471a94690c7510d7d334e2f885e319a5347e153865e9a3b087c0f24d1b8b4612dc1cb83d29a33138c68bc74f0ea21c7268ac2991a2601fc0bb822103c928865108a298a7615145144a21944a14f4510429d8c7e0a8414e4d138c7e0a72688c2a50cbd343e05981609a1b015c0344d0b8e7a1a6a684c0a9015e00a2683c5971a0b180428f8d038c861ca4680c7510ec533fe0bc817b0bf933f61fa83a899f7184c3164cf9828e057a67bc3f9016d33d625e83d499e7051c0b04cf180ae019a1b6c05706da01a2677c4bd07b1058e055816299db13b4675c3f1083933a631d863f13a9339e02b8ce586de01aa671c2ef0461338619e840d0dca1d6437d445f843a16ea22cc45f0bda1162279c4f909e6197a66fca9d09262a8a66dc0810606336a66ec14b09da0fc426e4cdb87720fbc1d04cd98c860b443af87610da5335e26282a90cbd33562f985e519a70a9c668c4c50cbd333e31b83830b26333624b86430e12332e3b5875c999317fc3108519198f1d34393c7610e4d33160f88cc38c861adc3a28764998317ec2f6814d029e09ba65fc6370706126a209c413016d32f6065811a997717fc3078622885f10b421780289973166c2e3428b8c7208ec156828a996f05f410f81b4996b16641da4cb38b3607c230fc5ff0c3d287620184071439) (q (ReplayFast.packedGroup 6 0x14dc1f6813d00ea013c31f82871702028c05c80bd077637dc4e9852d1af12e062f485f10a6e18ec31f8e1b0d121d2437483ed009e2e045c642b7856e34fc6a6c0b9017a35146ed4d3f82020fb403a813d02a60adc336820f009e028c34487490d5638446ef8b211a7e01d409e820f009e028c6a68dc496a72dac16482dd16a534fe69f8b849a9b35345b94dc59bbe18fc670cce1164d353634487490dd214b470242cd84a20b32590c0810c7a18ec5904d3f841e377c027863f165a2dbc0b7852d059a09440d34b739a8a2daa15bc1010bd218ec70885f10a6e054c09e80750c7e0a1c70d82b7017202f46fb42b7966a08342f485f10a6e0fb402780a30d161cf436682b696430fbc6f083a8856f18fc4e981a5056d054e6ef85e90c7e17cc59081531b6a2ce411282cd04d211820a9c153042e054c0808b210cda38446ef863f1c2e2dcc6ec821319c30b2416e8b2496e718f431d80810c7e07ac01383a707560ea41f7817703ce07b42f485f10a6e0fb409e8075009e028c34287590cfa38646f383c11a9919b66a28b7282a72c84708810107da04f403a804f16922c8c59c821319c2385c336815299c32c8410d8b3882a71a646ef863f059a094469f8ae702a62cda590cb2104322c8410b8ce09a9b1924323863b0c7e0f6404a8e1d0c76384a670ce11010218f431d8b21016a0ea417b820902022cf45a48d4d19c202e46fa4b219c22020408083ed027a01d4027863d0c76385c590805b1b6a2cf46e580a31b8a336c1f78b3b1bc60ea2699cdb51b960ace69982b29b8b36d45a083ed00ea04f40278dcb01461a2c39e86cd0d121d243748e050a42016c0d982511b89385e0408ddf0c7618fc05c80bd1bea07ac00c80b707de36e45624b2182020aac6ec85e90c7618f470885f10a6e02041f6813d00ea013c31f80a30d0a1d6433e8b2119c2079c0f5802702ee0e9c70b8e1d81fa386e4ea85ab13a53866015808a9c2f0eac0f6804f01461a143ac867d0bd217c429b863b011a379c04a8e13916a22ce2d588b29bcf2adc0db8ab499c304041f68075027a0aac6ec804f01461a243a486e90d0a1d6433e85e90c7618f470885f10a6e020431f8b3d164614b44e980fd1c0a2d046fa83ef0056379c0444b21810201d46ef863d0c7618fc5a481e703d607b40138177074e2c841d58ce1005e022c5654e118926385c7098e17043204042498e19167e0a1c7084e19842e385e24982311c2b0bbc5aa4e11972e17c42f4863f1c21384e10d8b6c9c2314dc6bd89d29c1b35145b64e0796da0b2416e8b548203040410e8dff87ee3632080c21d1c1a087431d81010b710fa61ee804f05fe0fa26f6c04f07d30d4c19f410182022e4c5cc83e91b3335145b84b1d85ba2d821f4c10117120d4c17f80a907ba02f403a804f0c7604ec0818b45041a028c34487490dd20cfc131c5210b69040e31d863f113e07ac5988177036e2c72080c21d0c7616e408084930bd217cc1fb8e0708c1040631d8d990c76382c131820d1bfe124c09e810100ea013c31d8ded171e030c05e83e101461a1c344875b0e921a7c35886e9020638445c783e1015202bc5c183531a820fa40e44263892618f431d8dfd04c602041fb801b075137fe31d8d9900b2040431d8263041a382c249813d00ea013c31d8b8f017a0f8405186890e921ba46ff8e118b7a14845c18e0f87c238160278353068137fe03a8493171e02f409e804f07c2028c34487490dd21a1c3ad86b10d3e01640548b8306a635040e483e90206371e002833c9a83013c0b4800702de0cfc6e38b2a87d3048c324864703da0fa404b809d008e0f4a1f4c6490c8e18fc1ea8ac3010a26ea131c4931bfa38146ff8b3c820303fc08083e91a8208a41318b709a83098c5b88d4116c10fa610e83e89c1b0fcc6c64de1803602da1f4c63b1c160fa42498b6d045235045aa43e9892618f431d863f050e0fa400c8015003602b405781eb1bc1098e03a863b0c7e0a1c5a2807f113e088c70281eb16622e4c0b4817704222c7401782631b322e62131c04f017a0f7405186870eb619a41318b889c170fdc2dc4e0796da08a47034e09845216e2703c15316a90fa6249828707d22cf45c18e058c7e01fc31d822303d6009c31e83f707510fa6143849301fa03fc03a8ddf009e18f431d83e91bfe0ff41f98e03167e37d404083a5017200ac05b83ab011208246ba4dff8926377c31e863b1bfa02041fb83a905ee37fc6a680b704462d026fec63b0c7e2cfc03f889f044637f2701c3f30c76380611185b89a9b01d405e83531a9937fe10480b69bfb07ac59581771bf706dc58c4df9958e34ec5cc4df7959634ec5ce4ddb96e22dbc55e84931bb537d65a28ab91682124c69d8b3e9be70a1c0834df19aaa2cda346c68d014537be143863b0c7e15b44ea4ded95e6124c5784deb8e9219aa6f4cdcb1672083c5b94de787560e92071c0ef01c50ac60d9822d04a20b3c1584de580da365c587438d8ada0e326e5c20d1b95378e34487490dd20bdc013804f069a371c19f4de187522cfa1c2c20d050e00140038107070a073a6efc5e90be6051c0a584609bbb19c41a04b81867a0d345c04d5f8e92357a6b6cd6d171a0f945cb4ddb9a762db26eccdd9042608545934dd9966a08445b94dd78c7a2cfc2498a4e9b9314b46e44dd5816216e26e9c16f050e) (ReplayFast.packedGroup 6 0xf5431f89ba805f001c1ed80b500ea377c31f80ff01fa0acc07d802f09122ce416482dd166d00be003810107f219b41fa83db157200bc55b42b3800e04041fc866d07ea0f6c59f8b2b005f084c01740fb80560bfc1d880890cfe1d24374889e800f040431e8007017a03ec159452b84aa15b44ba452987e22e1207dc101000e02e405e8b1d00f614ac1438ddf00ba18f42f885e90c7618fc29484dd14f6054c07d8df70a6e34ec1d28b2d078213ac29685bf06f626c253dc05b14f514a608083f50a512c7631e8cdd158903ee31e815319ba2e3c5ce856d01f514ae31e8cdd158a12245a04529800e02f405c810107e22ad45c78ac5091237bc5a040fb8be217a431d863f0a522cb2003c00701f614ac08083f502a618f45c683e3056514ae07d8101000e0fac1ef852b07ea054a2dfc355069a2dea295c63d163a040207dc63d0202377c00383f509ba020431d83a906060bdc2df820d027601d402780a30d121d24374852b01f62ca45b4c0810c7a18ec1d4801b14f7086405b40fb800e020431e863b02020fd41d483031bbe13741d283ab05ee16fc10680750276013c05186850eb21bec34487490dd214ac5ba80310d0e1d6c334867d09be05bc061800915de03ec22a8d89170e0d8c206452b809e227c19e8355069a2dec2748b78800f0404003852b17060404003852b07ba29de31e82b28a5718f41f283df16d1001e2df80070a5637bc5c1452b800e04045c6821d0a55030e09d8075018514ae0b88d8d171905c61fc8b8c800f16fc10680750276013c05186890e921ba4343875b050e04042638ddf0c7a18cc5be8def14f605c426e8301000e0cf2180c35506a62e442748b8e800f1ac403a80070602073c2b48ccc82e316fc10680750276013c05186870eb61ac45be8def02e2016c34487490dd20a1c08080b507e22e3c1a98d41039207b424ac0b5045d05c65be85a90b7e083403a813b009e028c343875b0de61ac434f82870be217a429b817102e735ec6b941718b5217a42f88537050e083409d80750c6618ec31f8495070a15b41c481cf13a207342d0816f02e605c42958a7719952df6080863b16fa2e5c1fc8db696fb16fc10680750276013c05186890e921ba4343875b0d621a7c0808ddf0c7a0e1444f8ab51632137410e8b9d067a13a45b9c355173d2c666ef804f0c7a18ec55a84dd067a0d0c1aa85210b7a2e742748b9e956b0fc41fc8b9c913f013c58c45bf8276040403a863d0c7618fc44f808107ea0ea401385bf159a18f459e83df19ba2d022dfc63d07ea020431d83a9004e18fc566863d07ea020431d83a905ee013c59e85bf0dd21d2434480a3041237fc6e5489f820218f444f8ab507c60f9c5b4ccdd171d2ad644f82150276040403a804f01461a243a486e9156a36d459f8b3d165f36d402782ff165e16fe6ef804f0c7a137419e835506a616fa597c3f116822c661a9833c956b227c10a813b005e2d0a159ccdd17090a2659784e9165900be03f8075009e028c31d863f042e36cc24481e703d607b40b4828917061a1c3ad86690d0a1d6433e8075009e2c5c560802f05650a2603a804f01461a1c3ad86690d0a1d6433e8ab5005e06dc5958ab705fe0a2255ac6870eb619a434287590cfa01d40278b19156a0bfc01582898512021a5a1c21500ea04ec02780a30d121d243748b3f16462cf40278d62913f040415b863d172e227c1ee8b1d99ba2e7244fcb4900fe227c1558dd9027601d402780a30d121d243748b8d1bbe18f417f8b1d06aa0d4c5cf8b9d07e213a426e4b1d809e0cf2563cb4900fe227c59a81b71b9d29e653c8b83167a0f747018b8494f30f941ef8b3f1c062e3a2dfcb4109d22d0a15bc3f902a718ec6db40c38186040e12a8d58820304040a982b7020636641c0c5bf00ea04ec14383808b7f02e405e8df887030e045d08b8907d6083c02780a30d121d2437485bf0d161cf436682191a6516fe5d08b8907d6013c598852d0681040e0a982b702062d121c0c63d17120d341a98b7d19b62e62081c081042e040a15bc10102a62e845c982b701722b1c6a28b7109120e02294c537092314b44e84489842e36e215bc15317260adc5b881531bbe18fc10d8b1d05910ade080815317420adc6da83819bde2d1215bc10102a62e841f380750276013c10a80a30d0e1d6c3588b31056e2d142b6828702de073a15bc15302022e841f380750276013c10a80a300fe1a1c3ad86690d0a1d6433e815300ea013c31d863f042e36e40f381eb158e07b40b4802b056738640438381051303ec00441538202054c15b82b31a9a04041f68075027a054c70882b7056619b4107804f01461a243a486e91bbe08645908289091218ec31f89d516e60eee2d58e048513377c10c8b2100ea04f4107849105120eec244cb6f1aaa2d621ddcb7306a60eec29585290bc217a431986450c7616ac2df8a0f199617fc3018a7914e6290c6aa84890c61274e6a28b6e856704f403a828704320acc31f806110710ace10683ed009e028c345873d0d9a0aca1ddc04f01461a243a486e91c1d0ade0a98e1102020adc1dd89d3017202f410d8dda93a704047088153056e0eec040863d0c7602d41d4830305ee08241f6813d00ea013c05186890e921ba410d81010cda013c5b58b271b922da21ddc0810c7a18ec05a83a906060bdc10485e90be2))) (q (ReplayFast.packedGroup 6 0x46da802f1bd201d402780a30d161cf436686890e921ba4343875b0d621a7c0b4821900b6001c1c58287020e00140018ded039214840f682b0871736d45a283f502e71a243a486e91b6a2cbc59f4105820a2d320b4c075009e04f6051868b0e7a1c5c0b441058432016c13281b30a420d02017c0011b6a001c31e863f07f2030c0178b6b02031aac59e40c3827604f45b8402f80ea013c01780a3018604041068b4c820300046da80c3166d00be06183f706a600bc5a640c395ca00066a280c3000e00040a98b6b0cda1a1459340018002030c5b78b27000e18f42f885e907e62dac29b82cd0cd9030e000800701860f6c080815314ee18f41ed8ddf09ba001c07c863b0c7e0fac6b68b9d01020e945908cdb09d2105410b85bf1b7a26ba080c10107da2e841f583fa82030f6c0a940c381860004080813b00ea013c0a98dd901461a243a486e9020a05cc53b41058c7a377c26e804f173a2e342748b7302090406003863d0be217a41f883f9156a14a41c58b2c8187001c6ef863d0c7e030c08089c70fb21f6c05b82871b7504060618153020105a600384cc8203001c31e85f10bd214dc08083fa8187030c6ec8169027601d402780a30d161cf438b80070be217a429b839f000e18f4080c101059b14b45274101800e18f431f86ab158d030e05a813b000201d402783f707e62e3c5968b8505fe084405186890e921ba41a1863b04c500060618001164e040400382cd02a619b45b586858c7a17c42f4838b8a5a14dc52742cd800e01d41fc83f516d619b45b6852d05fe0fa434186e705131d6c37940018002030e1ed83df07c6054c5c64001820200040a98dd9018503ee03f8217016d030e31e8ddf02a601d409d804f01461a243a486e901f61a1c3ad86f30d621a7c34287590df6137426f863b16522e340618aef08aa2e1c1b1840d07560a245c182b381020e92144c00700ea0a241d8838d1582122459e40fb809e0d4c08240018276040403a804f07f20fd46ec80a30d121d243748001165203ec595400180ea04ec02780a30d0e1d6c37986b10d0a1d6433e83f5016a02a4003863b0c7e1bbc1a9817117060acc1c583870ada000416646ef80ea04ec02780a30d0e1d6c37986b10d3e0fe41fa80070dde2e0c1598289070d1bbe03a813b009e028c34487490dd21a1c3ad869f000e1bbc1438dc7020d1bbe03a813b009e028c34487490dd22b1c5a1852d1b660fa46fd46ab850e271a1fdc63d0be217a431d8b8d0a6e35dc527410182020fec5b54683871a0e1c59c83b109122af21fdc10102d10e7e2668b30870b0bbc0af4169800e18f431f8b29138e0a1c0b442cd967a12240f38ac103da022a159c211015201d41d583ad07622dd45608489008e2cf46e9809a851304ec03a838502d32cf40db8db3162d040603a804f07be0d4c08081531bb20a245b8813d02d10a2608081531bb20d4c1ef8075009e04ec0b4c0a30d121d243748105867a0d0417b82ff039e35ec5cb410186a60f7c03a804f02022dc4593813d020a19b46ec852d1bb9041605a83df000e01d4027863b07ee2db417f810504c60fa2082c6e70dd21d6c3a486f30d120e1c05183b104162af42448b3882030f7c1fe8075009e04ec0808dd907f6028c34487490dd21a1c3ad869f0d0a1d6437d813b01520d4c1ef800700ea377c027863d0c760cf417b8005074e04141d58123081a137c0b0410187ee04ec05a80a906a60f7c03a804f0c7618fc01780a3041a08446fe8b2305fe12240f3833d156e07b437783b10d063862017c04f0d0e1a243ad87490d3e1ba419e813b000e01d400282ff020e0a1c6fe40078202001c01780bd041100be6a2802f000e2daa017c101000e08240b48ddf005e2da40038e0d009e00bc080863d1bbe137426f816906a60f7c17f833d0dca1d6437d840d070618ec3fc8a7a82d3001c0808169041318f466e89d282e70fac31e8ddf09ba013c0b982f705fe073c6bd83010681073e31e863b039b02041d4417387d618f46ef84dd009e0cf41a183550a5a0a220b4c007005e054c33681690a5a35145934169809e00bc080863d1bbe137426f800702a619b41a98173039a0fac2f485f10a6e01d40b48d72839b0fac31e863b0d0a1a243ac87490df61ba4206833d06820eac17b839f1af505ce1a98007005e054c33683eb0c7a04046ef84dd09be01d402782ff067a1b9437487590e921bec344840d070633a40b4c0ff014608241098dc4805f377c05a863f000e2d4c6ef80b50c7e001c08083f1005e2dbc16482dd16b103ee1a9804f02e500be003810107ea03ec0178b6d1aaa2d52017c2b301f6001c08083f90cda00bc107835307b602d40578075009e0bfc2b681cd036205a40e78d490d65073629083e90dce08bc3ad81ed0d620732159c10107ea001c70683db00ea001c08083f90cda00bc107804f01fe028c34487490dd20d4c0b9c2ff067903ee0038101005e0fd405a8ddf0c7e03ec703810107f217a42f88537000e19b405a8ddf0c7618fc2b689d10a5a338207dc00702020fe4336802f041e0fd41ed80b500ea377c027863f01fe028c34487490dd21aac6e2816f0a5a0fa40d382cd16d900be003802f1b6a37c459c402f800e04041fc866d07ea0fc42f885e90a6e00bc0b980fb056612246a28b388567001c6a28abc81f7192432380830762) (q (ReplayFast.packedGroup 6 0x38e2f480030be214dc6ec802d0002377c027863d0c76082407180810752009417b83031a5a2c045878d3d069a0fac19f87f50dd21d2434480a301720e2c69d8aae81c717a4001802d0be6038c2f485f10a6e00046ef8b0f15f20174296807f042e1fcc05b41018c7a18fc1c6405d80023792016c02d00ba02d405780031b6a04040ce863d0c7e02a46ef8121004617d42f48da704de02d46714101800201b46ef8b07161e2c846cb405d800200b40b880b5015201b46ef863d0c7618fc02e81011606048401181eb167a15b45c18b21170905c605a80a9000201b46ef863d0c7618fc1f88ab507ea2c1c5c781210ada008c0f58b4080bb17a401680b50002377c2f9805d164205ca02ec0010412000c6ec80b5015201b46ef863d0bea17a431d863f020606740908275004602fc0f5805d017205c41fd856d1a862b0a0b8c5e90be214dc1f483ba820700040368b0f15f207246cb402d87b602bc05480030002377c027863d0c7e02f401681710412040c6da8dcb005e06740908023017e2cf45778ad900ee03bc0518da70d1209446af4103800200b40b88209000637640814171816a02a4000806d02e20fd418081698ada2e0a081c0bd07b602d40548ddf009e18f431d863f005e06740908023017e07ac59e8b2915de2b6403b825501de356a02ec3db000201b4027805d00ee028c34487490d32040c2b68b2b15e216fc56d4103809e2bd457185bf166901761ed80b50152013c02e82b116462b9c03c8255014635746c2402f80022c0a016c0b5015e02a4001800100da377c31e863b0c7e040c0ce8121004607ac6e5802f0362148429483f50ce20d4c05e83db016a02a4027816905622bc456d8077005a03bc69a4529800614a4081402f8c7e02d431d80a90c7a377c090802303d602fc0ce800100da17d42f482750a520fd40178671827e2bd4578839f8ada2b9a017cdcb017a0f6c000806d009e0e7c1f4807701461a243a48699005e013c2968af515c616fe12a8d82873f17a42f88537017a0f6c0b48b2b073e2bc2294c19d1b990fee6a18aca87d32d242968b2287772c8c573839f84aa2682081c0bd07b60004036804f161e08540818db51aae365c1fa820901461a243a486e90775040e0008b0f00da2be41cf8d9707ea040a1cfc001039336cc0db8af6820700045878af90a5a17a42f88537042a02f41ed804f04121fd4032c0a30d121d243748e04800700046ef863d0c7e08741c0838b00ca2bfc5b7807d0242005c05b80011b4a2b5c0778d9d009e0f6c1fb8b6d16d60bfc00140658c7608742dc8381000217a42f983f9020601940b9c0e3160d040e00083f904120f6c05780a907020e2c10e8ddf009e18f431f8301160601dc106819d0242028c57780bf0d122b643a480ef0d32038408182551651019600083f907ee17a42f98065160a038e0ce846080cb01946da800107f208241ed80af01520e041c5821d1bbe013c31e863f02e606740908023017e06c429083e902d21bac106873d15ce2b4434d80e282e701946da800107f208241ed83810716087457d820d0391019600083f904120fdc1ed80a907020e2c10e8ddf0c7a18fc0b98b2b05622c14108807700c905ce00083f904120f6c054821d1bbe18f431d863f02e6048401181eb073e08341f6c21116450e7e17f807906a60e041c5804f1a9505ce00083f904120f6c1c0838b043a18ec57c821102e50e3603e8121002e02da1c5c0011bbe02e405e8ac51a862c1a081c0011bbe013c31e863f160606740908aef004602fc56c80ef01c209446d34065833a048457880bf0205000e1a9800300c90e061f9815284c700046ef863d0c7618fc57f8b3900fa098a180c0011bbe18f431d863f1606098c59e42b18002377c31e863b0c7e2c1459f82639ac20482104c13f02862bcc0ce8b0a839318ec0b9c26302d3013c03c867107d104f6593866d0c7a17c42f4863b0a6e2dac2968a4c800f1b7436d82d68003001c000863d00c2217a083cdc31ba100be6bf8b34800719ec3ac86e5067900066ef80010432000c1ed802f020e36341f68a771711041e01783db04320f940838b2102a635b2083cb69171d00be1ed83df07ba2da45c14003800600bc09d8d450412030a017cd45005e00046da8007167a2dac082c63d0c7e1aaa080cb8d07e62e12017cd450006000410c8db5000e01d46ef804f0c7a041c6c68de901461a1c344875b0e921bcc37481c9027a041408084dd16d205cc18082ff005e2c6209ec075009e00046da8219020e36346f4813c820f000c0008db500ea013c08381691bd2028c1588b6f07e22dc2158c6870eb61bcc0018169000236d40038075071604041f883f5156a00bc5c7416987f20fcc5cc4107800600046da8007020e37a40b441c996722dbc3368b21005e2db2083c63d0c7e0fcc5b786ab1681041634487490dd21a1c3ad86f30d3e00046da800700ea377c027810116d20cf40b980051be50406003807517422d141c0802f1725000e00180010432016c0038ddf0c7a1f6c05b40039a8a000a017c2ff0719000e0018b6b000236d400180070c7a18fc0804003805e00040038075009e0d4c001813b0272030c3368aed07ea2db417f86830dea1d243748104800700046da802f1bd2001c03a804f014605a4343875b0de6000c5b8866d07ea2db417f86828007) (ReplayFast.packedGroup 6 0x6ca0f5c07f03d5078e03f81e283cb01fc0f241e780fe079a0f4c07f03d10a6631f829887db181c31643e98c12112a1f3c63d09590f7631d8588877718f425743b18c7a12c21d4c63d095503b602c80ec80df015c037409980f6026204bc07b012d027603d809c874b1824228439f8c1211321c6c60908910e2e304844e870f18ec2c343818c76162a1b6c63b0b050d0e303862e8673181c318429b8c7e0a6a14bc63f052d0c0603e8cbc823701f408d411980fa046208fc07d023d0bde1bf8066859b010c1b642b780b632da158c0011551098e0008aa084af000454f425380022a72108c001153508260008a9683930004540419d80022a9a0c9ccff033505ce0f6819282e314340144169879210620a9c6670cbd04f636081218e8a1ada083c0591b5904162418cfa80d301640a380688207137421884b080cf3514001c06700b6000c0ce807d0c7a17d42f4863f028a04840118da704de0bbc58440ff804a0ce2033c00300fa18f431f81450242008c033863b0c7e2b32033c63d0c7e000c03e81450242003c00b819d0bea17a413a800101fe019c54a40ff8c7a18fc03e81450242003c00b8d4301f21fdc0ce80ff00ce04060008a9281ff0bbc0338107000219243238a8d153a2a145478255070615b44c38aa907020f52071c18f199101d602d814704ca03b2001c0031b6a016c325864701c6030c03a8219045d038e10c80a3046103860a380b68187016c0208066814700041778a9280eb34e41034071844616f2035c057008201aa01ac0b31ba900c634580a2805f00fc67840038006052c6e68147000700bc0008003151100be0178001152a000e001863f0c7601fc10b803503d500be03a813b005e35b46b2863f000618ec03f821703d600640f381ed091236cc0388031017f0fc405b4071805e18fc001863b00fe085c0f580350bd217c429b80010c7a2a345548a9b19be0b32017c63f000618ec03f821703d600040178035151100be001863f0c7601fc10b81eb000200bc01a8a94805f01d401783810c76000c03f82170c7e079c0f681eb091236cc0e28d6514f200c601a803080bb00246f5867e806300040188a9c806b00640088066806300045468a9f151629fc1088035076202ec6ba808a800717c42f4863b0c7e000c0178de502762db45938b390cda15b429b8b6b027a14b407f89d0805f00bc57f82b7041100be15b80c2800701740188de50bd200042f8863b0c7e14dc0018a9516da2c9c5b5866d00ae14b42b680bf0279000e2f480310be214dc02e8de50bea00bc13a863f050e000c5958af1172e35ec12a8972800701740188de5050e17d42f4802f04ea373403880e107e2000a070c0570c7a17a42f984dd08ba11fc0374003850e01c431e863f000603844b740038bd217c429b863b0c7e000c59a856d1afa2c9417789a8800718ec31f825515de2bd4001849081c302bc2f485f10a6e1924323863b0c7e25d44b9856d07062cd45c6896d0a4e0f541e98ba5007e3392038c0010c7618fc5468a850a562aa202ec0310bea17a4017827516722c8c57382550be217a459e853707d22682018c02f0bd217cc15b8460805f00c40178de500ba01640388d7119f101c602c85f50bd201c205fc9d101fa35c4458405d800217c42f4863b0c7e2a3454a8a9d15520a1c2b6853709222a6a017c15300b200042fa85e90be60fe40178a8908ae0174038c2ef04da01a66c580ec805f0fe400085e90be601a40178aa308ae01741778b6080d300042f485f3153a115c70a805d82ca33e423f8068805f35941ed803100b200bc6ab849300e21d6c34386e70e2a028c02e84cb09be35c4679405d892635941ed838100022a7c54d82ff00ba132a038c49307b60e0402c86f300e202fc5b78b6b05fe0e1c1d88d39157902fe249810480e3124c000863d0c7e1aac54a405d88120cf2018c059005e355c000863d151e2cfc591805300622d241f380710146017457d80bf168901c659f8b4907ce2c8c02986890e921ba4038405d99ba01745a040bf8be217a459e853707d2375a038cb3d05fe0fa41a1406d808601c2018c05902a62cfc1c08b4107ba2c8c0298001151e00bc6ab83f90062028c02ec0bb1a722ae2018cb3f167a0bfc57d8b4509260f740008a8f1aae1a1c3ad86f3070e0eb459d804300cd00be017820d04162c9a017c3ed167100b610e8230800335140004003873e2bd2000c00100da377c027863d0c7618fc001802d15fe3694336807d024236740128ad701de00bc03b820f0ada2db41d48b6b07b60fbc1fa838b16de2dc41a981411a6900be0168263042e2ce2016c0031bbe00b40178db50432040402e808114f500be01680011bbe18f431d863f006200bc04083a916060094090402f8062000c6ec802d000201b46ef802f0202085c5c68169033a2cfc573813f0c7a18fc03e8ddf024202fc0ce800100da013c03c83e70ada2c8c5688ae701de0954070869b0e7a1a2c05180b91a862ae2018c0031bb200b40008ddf009e18f431d863f01c602041d283a90756009c01282f7060634b45808b0f15f234f4018834d07d60d0c37286e70dda1d643ad87190dbe19a43568321063e2b34000806d0b22140453a804f0c66355c57d816f1b0e00240dd81b704ae094c212872481c700b431e8ddf01c6137400185e90be6040c0ce84eb08b9)))) (q (q (ReplayFast.packedGroup 6 0x198c59283390906157a2b6c55d0f5e1ea43e38b19054a0bbc05480a7010201fc3d38c7d193218843a687270f5616dc3f7856d19411eae040807b00fe16941ee87e9040e13f42cb81890a311e9e3e380a7003e06bc58c82a505de02a459587ab0b6e1fc42cb87a68f57029c00f81af16561eac65047f18f5601ec03f85a50f4e081c0c485c5152a1d0632187408f57020403f85a90b562ca43d547af8f8e029c00f81af05de1fc43d78b2b834a31da594c5a5070d1f1e2a98b290a7215542a087f10f8e198c0824b29965218442a987ea9653154c1778539164a1fae2a487ea964f1844592c66306852c8e2268b219a42092258ec66305de2c2a354c08100fe0e1c05480a7010201fc3544b19814e08ba58bc483156d2c3e53f84e49617120455b4b01810201ec010800d0b462c02584c585087d2c1e03d807d026d2c1626283d496071d3435e8da296030f5c1ea8415066d2bfe1258afb8b7e1d5c6934af98a322bde25886c095eb08dc068824a95e708dc1254af18c2e1172577c4bb0fb51ea6307860d0f512bb635f842495cb17fc5724ae78a021462572caeb15c7154c3104acd8706146a3ccc5490a311e3e06b824b15a21e262348781884611023bcc08100fa12d456647758eea1e243bc80d90f011e2606980d10f311dd63ba878901ae1e3a56dc3830a392b662208ad784962b462df8706959b10ac1d84acb889e19cc2e14ac78332081a3a1c743089d2b162278ac38962145a553c63908a1096e307825a8cef16fc553425b84b6349c33b8756958310741ea4abd8472340255cc43107612ade30983388e8f1d1c226489f913e10fa55ac63708a12abe2ff861f0e9a2aa639384510ba21462553c7570c412a8e10f817d036105d610c81749543060c0c285fc953f17f40c28d12953b1c6c272417582ea06c2116c2ef04592a6e0a580b6952f085c11741738cfa05cc0454a958b2e26ba549c42309312a3e6638620951b016422c4a8b8a020d02544caeb19752a16339875295031984309848104f20ce253fc589091129e62d183f094ef086c1654a7581920b1a527c0490331293628486190bf91b5669086d493a70ae411e829693a3154c2a4895e93630fe422f49af89fe14624d4c6630cbd25d625d838c92e70884165496f88560e3219dc40709cd0cc61988013067525b622786730b8d22c611b85bf0491227e2c28488900f12d421583e88e2f164438b47f98bb2145a3fac6ff0e4e145c2eb843e8fb710a423c83e88ed710ac1c54769822204da3b3c61b08c11d9630d826e8ec710a41cf4761889e14a428e475f89761d6e21483e883970e5c0e5475983b20a723a8c4b7072e0ea23a4c4b902220f9a3a3c70108811d1638d871d0dfe1d3c22085cd1a4d1cf6088873b88620f9a39bc2a10cbd1cc640382d28e57056c05b47298a52113a392c1d907e11c8e24885c91a4d1c86575861e8e33076414b428f84720a3a38bc07900ee1c4238acaeb1a4d1c46280851c8e0b108c24d46fb896e0ec237cc14b017d1bde283836c8de700fc04c46ef818a041a374c4d908620ea2372c14d018a0462370c5a707ad129625283008417010c67341cb886212cc26783a882df082c0b781ca811702ec01b83b30115032e08c811d01960ea21b9c37300dd05c628781708dbf14442fe46dd8986197a176c2f505da197a174c2e90cbd1b6e0a3838482ab055407646b18b460f72164c2c905960a8c35846cd843a08ba070c05901c11b1e176829a8d8702c40af46b98162338a35bc4c10cbd1ac611e8d128d5b086c11846ab857a02da114c15704511aa62dd85b90d4f141c1ee46a388f610a4363469f85f2069a342c3f90d0908a61148cf68d3713041f44699804e0662349ccff03311a2e315856485c30b8432f468983361a1e01383348d0b08a42dd466b8cd61a3a341c4f302c91a0616f82788407165c2284135808a080c09a80968cf7168c32f46759a060d020e5c0870d02072a338c307060a17f2102c045040a0f4404d466d84520b2a335c6951b0109ce2c1848884d709ac2f78272867f359c19f457180aa361a2b7c63f1a29147631a85708a3718d42b744978c6e125a1c4c6010a350d06300851c811701cc04541cb80ee072a19fc055067d021e0398086867b01e41c441a780aa0cf2072c0550681014e02981a680a30144072408980e60222046c073011919a62028cb4849b1814126424b8c0a092a127c605049d111630184448887180c22144418c061102124c605049118862ff8620893718dc24d44998c6e1262147c639051d0a3631c828c8c4b17fc312443f8c0610fa28fc6010a3d145e30085168a33180428c41058c0e0412321c7510e5111463b084508c631d8435140098e920022317c7490d2518b63ac873a8bbb1b7436d45bf8dba1b0a2dec6dd0d71162e36e86a88b131c8c39045878e461c422c2c7230e09160e39186f88a571c8c35345298e8a1cda265c7450ded12c63a2872a88971dac22544af8ed61cc2256c73d0e2d11263ad844889571d6c37044918ed2190a244c7670c8511463af8642889f1d94321444d8ec6190a225c7470bb900263358008889319a400444258c0a367a204c6130ce90fee03f8d1c874302041d0409f80f6027a04dc07b013506be02d81ae874702041d143a781020e9a1f8c63b0b0906d602d81b48363016c0d841b380b6) (q (ReplayFast.packedGroup 6 0x169c02c84590fba1f3407e87b70542197c17984ef02c508b602b83cb079e2fa41ac8be082731f743c6412580ae01645e180f108c61dfc050c4c30eb5021e02b8059178603040438bc5027219ac09240878066015c02c8bc3018202b405580170236048c06d868f0c5e1a5433f8d810142021c0f6822c89bf118c02c880708b2131c267805f0f9e11c43e941258066049406d42f1868a18ac2438b8105e106861a280af09be10740d04b7589821f06214838a85e3015c1788be117d20d6c5f642f196062f9c1a38bf083431f0417881a089bf1f0417884df09ea06825b4c6170a692c0e1a88b688343015c0d08bb68f832c0c5ba835d05e2137c1a28b9f0f812c0e5ba836106ba2c0c26f8345176a2e7c6574b7596060bc426f8345190a2e8465183650d16329a5a1c7530c492c0e1a9834d05e230e458184f509bd2c0e1a9834d05e20d145a18c3885e32dec5dc8bb3173a0d1426f8b7506ae2e0c58142e985e20ba2581c0af16052dd602b80af16e92ee65d98353173a0d4402b8bbd176b2e0c26f4bb3973a137c5d08c3f00ae2ed41b28c45170718ac5c14baf8bee17ac2304ba58b7e093a5cecb9d17430d1426f8b9f89ea2d0a5cecc31185e015c1a98bb0973317ec2f7846089bf137c2638a8c97271884694824a971b2e345c98355172f0d4c64d4b9399262e461b18c90971f2bdc28f42f7815e0bda5c6c05717aa2f6c1a78bd8971313b45464975885225d25c3c01b0016182419b42f7878e1062129c2f704a52bee57d8da297070d142b247e38b9e092a3c1c74d0d7a2bca26fcb830fc6015c5da84df0f052e0e3f18057176a2e0c61f8363188613ac6204b838fc6310c27687a48fc71f8c1a28b8316860d4c5c3478380c61e0a5c3cb87168a307a5c3c05b036e309a5c1c3450fc60d341aa835315de2e0c5c08c3c97072bbc5c18b8118712e0e2748b8118751f8e02b87e300be12045dc834916f62eca3f1c0571776137c3f14b75883a2eda3f1c05716ea0d245d98b7b0f0611dc3f14b7b868a2bbc5c04b7580ae0d145dc8b7515de13a45db8b8103412dd602b8bb10f8b02ac177816489bf015c26f84070f8a1e945db4b6986962f8a5a4c5010b22146254ec5f70bd611723e2c407068a02bc3e28a9d06ae2c0e20e8c48953b101c1a280af083a30fa3eec4c10eb51f161a2805f0ac91f0664887b3869a32223d2c3451685065e0ff81968f470e5c1b6479f8b4e02541ec476f8e9a1db635e824888932c0c31240798322167c28f407380ae01cc03c876f17520f045eb43ff970a2f52189c4070f45017e02f80dc82e7015c5ea835117bd0376055816480bf017c5b48b4909062dd43be405f8cc62da45a480af0156016c02c805716f618ac313805f04d609c469882b90bf60374241846109ba05cc5c081a106260c741a38bd4863b015c5e9431386ba03bc62841a183420d4c1ae8c368343015c5da8347176505ce3e087bf0f66180c31c8b6908c6181c055816116b22c3c25c858d0cbd037623e8b6880bf2da423e8b6916f618ac02b801b00162e0c02f8173066e03743e087cf06261f7206ecb6902e62d2431583ff0a420374203879e81bb006c005833700b2015c02681a117822f4c5ea80dd07be0be41a380e50eda1efc3e186e7063a11221ffc01b00160cdc02b87d10f4a0ffc0d28bd317aa0d1c3e243ff80ae1e7c189c31917a505ce2418b6880bf2d245bd8b8316d218ac231801b0016120c19b8b850f821efc3e1879f0eda02f429c80ad00b201340058019034a068c0d0805f036e0ffc2cb8a9d06262e1c6298c4d01ca08bc6a781ff02e6303a5c3c0df01ba351a54ec7f515392e161a9835d19092e0e5b48b7b0c562e0c02d8059189e03bc6124b8380b6015c5e64b818036002c19b4b258c2a09dc5924b7d8c260d0a5bdc61316f30bbc5924b75880e1e0a5b9c05908b91e963d281a50fcd2dc654a8b6f95ee09225b5c61316d52db602d805900ae2db45df80f518312db602d805701e603c45d74b6b80b210a422e47d18fa206943d04b4996922da654680af0156016426e86130862117255bc663156d2d263c2848316862d24618805900ae2f645b0c0ef18a92d263158b4896b302ac0b282a702c12d563098b2496a7169c0cd4b49801600640cc8b488f0f02b411847738f0e1dca5a6cad11b452d2602d805716922d3463081bb17912d3602d8057037206f45e74b4980b6015c5f88c7b036e31ba5a2c00b003206625a1c0af08392b1e32b8ac686ef0ddc0374b4199e200440d74b3f847a2cf6150829896770be41a481a68deb00fc68646e38dc61bd259cc0b302c92cde2d785070a652cd618183a0966305fc0d74b2f854633424e9c2df05d60a5a44ec12d012d0e3e25b838f0dd1104e23f84fb151a104a294c44f0a52146a402c5290e1d1e5e14f89d28eef1ddc3cb880501ae22723cbc0d101b2214a3bbc82910f6034c4a447738ee61dfc06c87768f0f1e5c3c380d70f191e5e06980d10f2d2cb63a687270a2d2ca631f829f0cbd2bb621487f98c3617f23d7c59d0f5d1fc63328d108fdf176412647e98a02145a3e3c5cd0b9e2b623d7c3170a96145a3d5c73f0b8d1ea61cb83d68f4f186c22b46a79a42190c3fc824a8cd31944327839107a909ce139866881ff003c07f45b7810201fc353456d8c0a2bb219cc2ef0ada0ce4309856c8673) (ReplayFast.packedGroup 6 0x1cb265bcd030fd132d606b844098eb16fc63a4ca788ca0c6421f4b2f8c7e2cba64dc5950911322e211889e990b0c6c3fa4c7b831a332263ac5cf049131c606b8b6a98d3119c4c94c6583222f3a56bc0d3105d111656b8444984b30943964c63847a1e5c15c861504ee066c1364c618c2a09dc1364c5595ee093a629c4a90bf9227e301889e987f18fc1518111187d31460c5824e989f2dbc1a0409f808a027a626c2370491311621e866a887712e4151843a974b2e942484c43986e2972620c191049d30ee2c88c3a987f0f9c2f2865e916322c42484c3d853e08f415c8298987716542c988ea9873330c0f94a6994d214da61bc467185f03645b54c2787de13ea5b5c7c716d530962c28444983f0aac1684c1983120922607c7a908852f76302871497af0de4021837c8c6318c43694bcf8c6a14042c88bc99a061462294c6350a0216442944bc58c2e17f239bc63f0e6d2f0e1778cf10201137e04084df00512efe5dd8a0108ee21825ddc47108ea211a5dcc0b305952ede2728d170c3d2ed6260832f07152ece15289a8975717fc300895e9753002c3e44ba1842e07aa147c0f9051d2e7e2338b538b2e2d4a5cec0d704952e3630386610cbd188e06b86228e2316443884b898c2e14da5c3c639157b181455e4b838b0a1cb25c0c5f70bd6115a5bdc26f029b05345b8c0c502352dae69387b78e9a1af437f87b696c3176c2204ad988c62b623b7c76f0c492d662a285c496a715143cc4b418e9a18923f1c451089a1d3469087e30c412cae2eb8760961713fc29d859715892c0e399873f0b852c0606c80d710152bb60768460958f10d42fe4a99818a118254ac7f50e990336074843501992a2e36a82d681c715340714a7f80260662534c5df0cbd26a630389a8944702c40b24a0b8b56290243dc04907b11e0e3c18cba90e33484125486f8bfe180c4a5480381ae036440147618c6a1d823cac00b0f291f4e2328467140d1f3e10b82308f9b1d3430f47c582fa087c0f547a58c6a16443d247b788821ea62ed824a8f4b14043b0479f8b2e29a23cccaeb0c491e3630789228eff14ec5b847738ca62b1a39ec54316550f462cb83d0863f0ff418f472984322d0237ec35716051b6625b87a88d2f18245764571841e15c2253c4b9094d0bc625a82f080bb054402e469595de00e2348c4c50f3d1a3e10e8ce28cff12f4580466b8b222a2a317c53b152916d625c873c826b14bc09a45b388fa2daa29fc661161512960a884a489e30acc1d1842b09bf0c0c1c544ab8bae126a253c111077510ee08883e70bf6344a206c3f9044602da178c11105e10fee302872887ab08f413643d1831e1e621e7c21903650f2e2cb8516878b17e429a43bf8bf609c21d9c6ff08810e162c785990b2e288a199c5470a7e1544532431f86a604ca18eca0d0b56283a189c5530a82282a17bc5550aa6281a178c42b07cd08162fe86710343142c014419b82fa0fea0cbc5a30a1a0e541b6417382e621bc0c7887082e7062c0c6887a82d3185c29941638b6602d42da41358bd6178c2f885f702fe037610c81b0806f0d641d9803701760f7c17c8b3b0dce35a425586fd063e11a4206408b85f20f7c045867f1ad2069a06dc1610fe2057a060c59d0a2d025e211843e8113165c2e1407394fe139a02ec4a70235002e092800a8073016422c80af0156201c26e40338b121b6200dc5ed002f17ec13a400b8342015c06d800b002e03bc0788bda802f002c00b805900ae2f041aa8c568017068406d8057002e0d1402c800b17820d4c5cf8b608017068406d80ef0016015c00b8345063a0d1c5cf8bd88017015c06d81a101de0d145cf8bd902e6002c06e8b81090e1592005c05b00ae036c0d080ef179a0d145cf8bd9012e2f1c0b580330036002c5bd833501b6068407783ab00e6030400b80ab00ae01340b08123098a00e41e883bf17522f5c05d808905fe017204bc3451702025c57780dc812f002c1a2801b066a2e04223801916a6015c06d81a101de2a440808039001600643f8819a8073016c02b80db034203bc5e68a91020201645ac81630cbd00ce02d805701b606840778bcd152204041a280ab00b200cc01d803917522f4c5e38097026a05a4102865f17b213dc0b2816385ce09ac5e882550625036e0d080570016006417b80db006600e45d48197178d036e02b82f7068a06840b18bd9002e0d1c5e982f10d2e1a445c0805700b22f0406080ab0876036c0918aef02c10bc617b805702c62f645c681a100b22f0406082f117ba13ac20387e482d302bc0b440978036002c1e7809685ef005c1a9805b05ee31d40db8b4518d10bde00b834d06aa015c0808345015e02b402d82f719162d3c63881b718c608bc1188201083a13c43f842f780ae04041a282f7170e02bc05682310832107411783c50fe10bc60a08d80802f049400b805b18e6002c00c81b703323192116c4c30f81058e1a28b9f17121e9209cc15d0ee504ce099835d06c232ba099cca306ca329a092c2ef0f0d025e2238332810f12dc1ea401780ae06845ea87c500ae005c5f584f505e2021c0ae8282810f02ac1c24017802e10ec02b843d17c20d145c0401780ae01645e180f108c602ac00b84df010e2eac04b8bc5023604cc3ad877e812f015c02c8bc301e2137c0438bab08c62a64108800b024a026404b8139045a))) (q (q (ReplayFast.packedGroup 6 0xa8c088856f0b69079624c81f303ca1e946a78a5111f6233c409860f08ea2f72528c7a50852130c4ab838b0ba2175431a830f189d07960f9849903ca1e9615187a483cb2304412847503c91266082819b14a212624abc60112ad294631b842909862c8c3008a5112d5255e0c8895708992946226818f12af190c69082490bb2339a2a7c30f074912660cd84c3020a180424c801912a223f452881910eb611ec4fe854f179d12664ab81950336130c082827b08521d6c6b3838b08f6044416689fd10ba12640318bc692af066c3048105054610a430d8a9f022229523d2c2f1022215be26d89728933063c4a8449788c61d6a1e1c47b0eb5064e0248192857b15140c683c280330a8c6b680188443153463d41f3833617fc0f98d3d173e17fc47c8a43129a153463241f3833617fc0f984670442244c694849712d108860cd81f308ce0a8c0888d13038a17fc31a85910f4a0dfc25384c7161d07ce15181111a26071447c8a43093225340c8895683370414536810514c204140f9891480330444689856f0442066c15181111a26061414c82bd0b6a136400c41f383e6041459182350c0235746c6896a83e72b9c0828b2303e618046ae896b14aa113438086b310d907ce5918d5d0546044425c8d13038a07cc4b54b238b3e16444884ae7820a29124f1c6010b3e06446208c451aed255e2a28d9f196505a62fc816883cb167c30081e5092f06446bb41e583ca125a470c4b116850f0e1e186248fc319ac3efc43d049d12662cf859111e90f0e6638ae68747126435d438f86360c644f74105871e041452e438f820a18041e189030b3e255c0c888e118c6265411b838f0746291c59143a3854618fc08884b90b6a136426d83a302050e3e08283c312ae23846318995120606442cf838f148e08dc3008b22871f238463181050786255c48181110546265411b81910b3e1f7c3f085b5071e136c05b824905761b0414d8121038a07c2470cd99020a0f0c4f1890312ae0a8c52381910b3e18042278cd1024226546d38cb28787041447088c30a02164431a8601078523860c686010a922f3a1e1c44f09620f42082c10514d6041447086630c0e18d461d83c312c218142268701149621a43598a3d1643130c6d648b1846e2e72082c3c31a7a18044708c63020a2c8469489131162268a590c6630b22345c2c88601089a34843808c8b1af608dc59081911b5535ee41a86b3131d322e47f885f146606446bd41058c02198c4b488cb12a620bc2c88d17129a11a40c68c8b179e0c6429c810512750f0e47086630c0e0a8c08884b90b6a10c459484d907620e8c1e18136987716345978c3a83e706440f94af795ee0f426d6c47d0eb535e62ac810487470e8c0098d789b57063c4654d178c261804261847d1a2e0fb41878539196d3506202807291c3366469e8d5711c2279c6a089609b4f071411e8297055633624f4c5490b8923866cc8d5711c2180469e8d3491c3180447089e9126e15246324da59a6a279a6cfc5bd15cd36762d589669b3316d426d8164953f18fc54f8220996f18d465b45bd8b7a1cba47dc6370c6a23ea20dc41b05a1365e3a085c68dab0b4c36a824a881f103c05b4d8d83222c8a627c8fb0322313a1dac383076905b606b816c9b1710144b64d8984f22c5a6c3c31b012e2e0c28f4d85844e2cc264dc2370f1d1b5e31a8c9a883719cc36b40b382ca02cc20d4d83886617f224cc709093136066bc8d7f808e04da6bec261052d25ce6898973053135ee06b824e9abb18d45394b2b87ea0e8a57ec63508a11ace06b878882db08dc680400982da00243598afc82ef05dc6ae491d88de31c2270cd39132d125e544891c876f18d469c41ef87060ed41db84e103de2cac24b4d199a32349a6bcc09b026d353615c8d4c948f18dc31a8a469a7b18d469e4d778e4616fc12485d50b9e1c526bac5d5049135ce233846b08de21126b8ca3708e227ea6afca3708ea2162560c3f90a6d1df603d808101522b020edc00b0ef9005603e80151ac9061e1218296803300640c381db016d02b60568d5e9adb01f400f82209343183c30689a083cb18dc31a894e815b02b40f24d67854605940a482988f3317fc3cc4d6585320a6c03f82429ac701f403f829a9ac302940b24d5f8546090c014810d0441090e1218245005134063028d008e471d5c3914d5d842e07926adc75d0e1232fa6acc3030745355e2c78d289aab1a8c20e47a98f5212626a7c58f0b3623ea6a6c61b07a9352e23183a49a93062c1244d4581f232fa68bc4291a2d350e07c849a9a83181469a4d3f81b2049a69ec63714a507ce302844f024207cc04181369a77062c6264d398c1e2f72645c637191534d622886d305ad34ce30789a290e321c42e485d515fd34c6664874d0bb21db25b7c5cf16dd22c60c888b09a53244c2cf8a6a9a3b1814352858b1a4212442ea824a99d306446744d1788fa0e323f7cd210fdd34560c88cd09a23186428585fc8443344c14c822103c921c62ff887099f717fc544899e99f317fc38a47218bfe1c8267bc5f9052d33ce6d58d2699d311343218ce799ca0d02071c8d70c1e038a438cbdd089a173c4384ce5861e0e2a670caf9049d337e11e82c1052d337625a842b19b701241c54cd18c0a22c2666c60508a1332e0c78b109987164454787e8997b167c2284b099612) (ReplayFast.packedGroup 6 0x205423388109a4f23dc4828469103523c623a846f11e1349631d85a31351345e21a845c96072c0c28d4cfd99fa115a245c66109160fb21f2c1df03a2006216dc07f043e02da0f3c3e505fe069a0c2c1e703c606141b6414185ce0b6c32f40518282014268ac57f1c013416283872484e716641394cf3822217ec14c4c719a46049a5d4c0d915e52a3623a8c628d2b0d3465543b7876e2ea423d8694876f0edc3c2460b88ce33ca1dbc7e51a0a31c454684c70c160eda682c6130ff531c630987fb18e21e7267dc0ab02c131c6231861b19f61e84638877a99f708dc3eb860b08c6349c3a686bd0496035c3c24a85950a1882674c48315191c66150871899cf1c940ec8cf68e4b16943924cd18c562a3263dc61318f51c5604a8714892f164424b454f8972153a3f4c5910fd11b662d186d88e7712cc39d496f896a25ba5d5c6051755331e5458da2997b180465e4aa98c022aa2659c22b016d322e2c6844c98f712041f64c759a5631966918da28e631cc43104c6381a22bfa62bc42301a611046928d2a945b163c2cc8a2c986730cc5ed80ef18ad313e573822e988b03a422e4c3b81d209c2481c8e112050b262fd8764802b0a8c03e807f014a029c16480148d5712e43554bd78846110a355c6ab07621ba40a880b6979f186429a4bbb828a0b1a4d2c9a513d52e7e014810d1ac92e7630d8d82942711d450941f1838e07c239dc4cf0e752e3e31c863513a92dbe31b8639138d2b1e30b8ac696a701f403f8d1294a302045284b4382ae0a62591c28304d92c3e15689228ff310c43fc4b0582060eea573c217043a0fc2544cc3d04fd29461818028839f073c0014a4786120e82437c60510dd278e11281b0934b275c15689a48217042c1f349898c3223842fe4957831606fa4a7c18b0849244612f845c921b0d441b28bd49207186c56348e1847e2382229c4530bf923ee1f9841691c309040144227844e06c246ac14b02c9233e08783b08df31be422c48bf898610bc1f4482b900a35cc6b84821812a2c12402ca11148a119453047e1848e19c23efc0eb0ecd1c8e25f8b8c8e2b131437046ab89720ea2186c43306191a2615d86aa8cd7169431d84bf0fe1161e2268d051a421f7a2b7cb8f0491055622e815508ad0df61be8bd719e114760e2851c8a9f04441d8451d86fe1472270c90d0322259224bc5010a35066e18d819a8823057400c438d803208860ae823283e7063445f41e58c221984245855907d9066e18c89f2820b104405b40e389860fa2056c805197d006600c8a5d003229ac0f284c3092e02b411e8220815b066c0f984c31aae0a8c6b680e3003218fc082879708521a5c0c284e108c62eec1c68325065a02b2270c6350bfe258448584910e2a062c63a41058336130c6ab80e30c6a0064214822108ea20c408288288443006411080e28337038c00c819b12c228f46388868844318d4485859519f507ce071801903e608821dbc47519e5088631a8220857b11d443442218bfe36920f2c0e3003207940f9c595121507960cd85ff12c2242c0c58d768337119c23a8852820b1f8469c40e380320414536401981c6297c00c85fb0336130c3f083b6833707cc0f280e3003208f411081e50336038c2a742218b2218d43448d15131107ce110819a83cb066c0718019047a07942c8863509c1079615e819a81c700642fd856f09861f8400c80e30ade07cc33581e5047a08d46ab86010e4616fc124819111f6161a0f2c4c30bf60a8c088874907620fd40f2466b83e615bc26180e3003217ec0828b23122235744ab456f81c6066c2b78467148515be00c823d01c607cc2b789131a7a167c68a89a28adf0064071819b0bf61d24263823d1a6633ca0f9c96901c7006411e85fb0ade208433581f30a021644071466b904215bc00c823d076e119c47c85910c6a34544c743b7904215bc00c823d046a19ac1db88d68cd7164431a866a857b006411e82bc904315bc110c019047a232c491860f04410ede2c883b68fc3118c1f442bd8b2218d430082bc8cd718046c6456f8ade066c00c85fb020a24540f9c4c303e515be082896a83e714042c886350c0233a20f2c4c3071604dc1e084f080330794483856f03ca07cc33584290032291c2618d5712ad15be33584c303e607942b78821148e240c2cf87e0904b18d46ad482183ca241c33584290b2218d40f984c312ad207e5b785188fc310a44ab46d78c2e17f40d0c509034119ae0f28a5f033607cc0f2866a8d13164431a86010322113469086430fc119ae2c886350c0228dc483844d1a42190c4f1456f8c120a8c2158111153e186c2b7454f91e211bc40a4499864e0e2a0f9c1e512b507be024868883cb079424c882508ea21aa0f2c499104a11d40f781e50c6e07cc261881d0b22118c3008191089a190c2a7866a8b0f34e446a45838b3e255a110c5010b2208820f7c499104a11d4406882b0a02164424c882508ea11c423181e50c6e18040f984c30852207c1c686d70d460c3c2c18587089a208432181ef068120960f286370932204e3008b52857b2a2449141e583e6130c24b81e50032294c15e8d57093214040c7854d0f4b238428c42bd83ca355c00c84991182253c41284750579079615181f30852079430d8609153e044469e87a50986353c4ab88fe8f4b0a8c214861b0c122a7c08889528adf)) (q (ReplayFast.packedGroup 6 0xbe417786db04be05940978297099e0b1a02ac21d1b21014610081fd0d050016002814317fe01a4356400586a602f41f58055041e01dc018868d1a161b3c0ba80650a5a2fe41e7825100ea2fcc002805080cb01dc10783eb00aa02f4032417580aa02f434686cf02e906e629081b917f208641e782310aba09dc5fe41b98a4214b44d88c0c817b02f40dc4379868e1a7a1bbcaa103d5082e1dc84188373014c5d341b38d722ff20bac5211c0901d610c81750366082c5fb40538372014c605833900ae0ddc6038379180a2ff46788011001e01d433780dd035a1be2337c72903732fe402981b886ef014c60583730d023012029cc0300a630343478bfc84ab015c05b420d80ee08346b5420b836e2ff41328bf880d30b745fe40538b5201a45f9820b18020fac1bb8c0716761bb43378d9517ee014c0b5c21917cd014e5fc82130a5a05ac0298bfd04aa0bbc3568bfe80d330340a38cf1001a01a45f7c0b517cf08c453dc2ef17f901a602b8a7b01f62fe40348bfa8d032ff434785c118190de629c83fd08c61a041bc806e8d03010c67840e587d603922b8c3b91ab10cfe6b480e485f31bbc5fa813b0d022ffa034c0690373302c0dc8d9517ed01a60378345041630041ba8c03182a14b417c833f0ae20944034434d869a2f941a98ca8869b0d1c1a68bee938718d44e148ef8b3e16744774a3588de11d451a4b71933e279c15689ce93bb32ec4cf493585422dc2447c9dd111e036449a48119022349a5e6cad710b1042e25c810a938718dc31c89c2978f2d6c01b8ad2978b2a8c0ba820696e70a0c3b241a78c0e09ec5b14005800a069a0dec1bd18d631dc0db8bde837b06f40dd81b9178d06f662f81bd17992dc614e814f052d2b5e5808ad710fd2c1626e8b05016d2d664c789c1055a277a59ac639136912761a9834717cd0ef61de849d166920962c9882496a710a45e24b1b880a139a3ddc0d91a011ee606888708673154c19c47b58f721ed41c187ba960b18f405480a5010201f45824b15853e2d4a2dbc5a50b6d14a630085288fd7169c66b41338a720d5c09943398fd60ce429c80a518f6059219cc539164a0bbc5938338962708f45a94ae980fe01f411e829c878b17bc1e24ab180fe01f43634a9180fe01f4150829a9513009421b86fb1ada0ea2543c2a103f2086c689814f016d2a0e2a68d9692bb0a844ae81d5030d257601481171ac925660ec82a101330264103495586361fa24a2c59716b1249e5528927173516f62cf81f50b7a0d023b9c7731295249e1a98b8a9187151429e895c914305243b247738636250200fc01f00fe003403d877316311db63b685d9071120160c788ae8eeb183c33b8c4c8d3325540c688c289ab012434c8336887b063c0c5890083e71764124403788c6341c6da843d08de2dcc23a80f50eea1824402806f1142249c01b877709aa104c0af80b5196618240b980d103e500de037802f0c0e05746e2828316c62aec1ba8b57006e2d42493c609146a063c4a348a180de2ac458948059a0e36d421e846f08ea03d4303860915220a0c402815d146d21de0888c3c900b36d468380f501e22a0c5488463087a11bc23a85df0bca115c0a38607050618244028877128e133c4a28b7115122a1c07e8926900b182406888a2887b03d407886070c12228421e8959100a2ba458a82ef1ae92c4e6788d9500862c4a58ac6090c0e252c51d818f15620bbc5484ab1805e36545588b1f06ea2c6c01b8b1495d3181c1418d6715d110f6303860902ba3714141843d1522252c51d8d95199522866de88a09b8b181c0ae82831aeb2d8c5a7820b1521341e6da8dc50c0e20b43048857087a219c0c785970a3e1cbc2df8d751a0d37164178db510d2063c40fc597103d36962cf8da49b8707643cb44138caa193420980b69b7b181c23780d701a621f265bc4ff1589296e2c88cb68e63183c39847d394761f4c52d4a0188d636f24fbca010fa627da6dec47114692566303846901ae256226ac5df0bca052c0a3845a8827135420948a18c0e18244a5885701a222826ddc8a101ae21f23bac6550cae182458387749b7314ec51f4b738bbe17945b94db58a9236d4303855312be035c4334db78c0e29926dac6070c1215242a98a3a9b67169428383f09b4f0ab416846dd8c120aa436e4da58322207a6cfc7f50f9936660ea829c8d0f00443434d97831e207a5a1c6370899240e481802892c7365c28f492b872e129a463c15116851b8e2188a46838f231c49581c712c50c86304863d096a197a17dc2fb067a1b8c19048bb91b2063c45d41cf839e0c0c0014c538c7e314c68940c98c1e2b8a02ec5a503b20a6c14b85f9019201741ee4d8d87f238226c1c4c3071535ee03f82231b2135ce301845094cb154c5324a85831606344af4921950a171a45cc8b91242062c46948b9831e063445c4a658a9215045324d719542078a065c14f0526032a59ac3f5166935661f78d588fc3003c3f0428d84760a326b6c151023130561f183eb18291f8601283348e47009c01287e0843f0aa42d2872282fb05f410f81ae9acf051c0b24d5b872e1bea613c4d1184e0ea2698c46f19f1207e69885cb103d34c669886209a9f15244754c7b8cc231ea557c5450b2e180455785cb0b922f2269cc5f707ce0ec41858b2a9a530fd41d048f18bf617bc22d481191e2) (ReplayFast.packedGroup 6 0x18c64a687091465170e154882c82bf057c075814911e22dca2c3c5991285051e11384630cba1d6c28482a9054a089c2318147098e036c1d18587129a21fc4a98ad71a5618c416b45878b0e2f34405885f0f5221622c3cc7b0a7218e435085c30b0e22ba350ca330d42228a06dc50905421974113846301b62dbc63d875b0a7224bc4e08587139d135e2cb8599136d036e59d822708c6036c26b80eb11e2228206dc2a901b50e8e57783a28ffb165c42a43a3844e0e8c15482a50ff920de07e80d911091ff623181468747142415482a1054a131c4f083a3134e24cc446883d0d4303f406886a0874722442118ad7135a24dc07e83a28f5303f421183a38746368a384c0fd0d411a963fe892e8cb7248c325c88301b2263a113c22705520a94325814782be051c22c464b8552135c06dc65d0cae192c32d80da8d43049c35286a11a421c243d4480181fa034442b422788f2120428482a90542089c400883701b22dac43689d718ae295241bcbe3138231d45194801929a24bc4a98c57105d089e154887f09020aa423c85090542089c45144538aa21e62113c837114a20044438453044e2bea41bc871106e2222438cabd10e2202255ecb4d0f0121c65808b6a8a132f1457782a90a1220b63728bcd01a603444a646e5901621fc06b88a28a1320b45e286e508c62d4c1508aef10de2e9c2848871105d14265778871125e253431c85091a61215e6388da2905b0aa45a982a1178a2bbc5d38abc901320246dd80d301a2252a404c8571012036441646e585422f14154873b0dca133c22c4b0f961e24ba5f5c639055a336255ec8b712d6275c522863915792f9e156828c96a70aa41508bc50c2610c439d84cf09022d4a5f1c0d117992af606c8abc942711bc5094bc585520a940b34ba7854a2e9c26782a902cd0d0e2af8342965f2cbc4b04bc18b2228ba5d3c65d0b3210c41d48ba70b2e163c5354ba7872e2e7e2cb8a26910b319469f483796d61ff641b888501ae1ff241bc0d901a220da5a9c6e508b52cee15282828d9b165c42742b78d9a0ada597ca3d188622ba1bbc5ef0bce17d42fd8376965b047c1d84af78b361712544c59d190908560a1821483eb29ec0fa40c58482031224ec35109391fe63048b528b2b0e4c544405d854201720f8c59503e11b362598c2687bf18ec366437987be0de21f5c61707d512662608498843f18ec10f42db87ee3452010c05b05b50056010801481170d1c04546ab85462e7a2f6c4310d550ffe3028d76877f16746c34015801a00521b1c63d0ff10d7e11f8d1086b312e461f42b5808e0c0c1e0833484170fbc1054215842a0ad21a6c5ed077d07f60fe834d06aa0d3c1a48be283fb07f41b1835f06b22fa21b1cca306c62f820fec1fd19490dd61ff8c9086df0dd41b78690952b18943a687270e9e17fc67286ce8f5f0c6c2338d9e8e4317fc22687210c86172c3d74543952a18920fac0190b4e2cba090c12103e907062a181a503812ab6390861f0ba22cb2555c559164d06b60d68d928e6f185c214845689f7169c39b44198b3611320fec1fd19590ade20c84fa836b06d415b8296866f0cc419b804719e929ce553874c8a3729c42d58a728a171aac1cd80b70217136c08541eb8a0e142c0f54247818e091a138c3dd06da088c2dd426f831e31541e8407584de09c41128074836b08940da40ad870602b428d46d188fa1b4254bc5991a811d1e301874694f7168c59749b18c1e21e62ff8da08b0f063c2cb86030b0d21560c78740904310c43a847418c0a113c24884b10b7e1d023d1c59f03221c9c35e874183e61462394c13f0bee356a37cc5470a8a28422b7c2390add07361fa81cc823f046408f815107511bb63328b288db70fbc1d046cf889a174428b46cd8b4a2eca35fc59d0b2629aa199c18f0a9a3382189c3330625134e269810a83d3168c3d14197804e078c0f48223032d1ae623387208d3f143c09f468d8b4a076415082068d07181466c40c5987a1e5c15c80c5154609d2340c31b018119be2e88cc88b87034466345098b9a17243a344538b9e172c52589530837063c57b824887d714242994287990631f41438c5c867f165c54142f980c62f7a136c41b0b89073618181cc844f034c06b8878843b02041fa8a9a81eb105467740f1986603c460d80f5178103c607980f11761083611383f083fb0d341ae8bea826b181c30a8b250da23184137813508a506ee2cb853b09fe170c3a08516837308dc63141b38b42021461c417f8d7e34ea0bac5a503b20f720b5c0290a1e078409fc3970d6104ee2d185a7003104be2618091065e0f5a07dc5a7104102f62fc85eb04d901de0b185bb07ee0f72029c07b0546014a032c1f9152d014e0488b9e80a30e44027c5a30ded001653d804f000a014c5d381b3155a2aac0db823300a22fda027c85517f100166018c0507be014c5d38353017a2fbc002804f14f601dc5fd823117fa086c5ff8065067e083203bc1b30f0e03ea034c17d1a5e081a002ca7b005a30340028bf90a5a300a002c52100ee302c10c83cf000a3014118855f00d20dc436840058a4201dc6058aa317f604bc6068c0300a62e9c00281b9181104be10c86cd04620a945e285a502c501de0298ba7037605ac5fc407582fe06c2034c55d14ca302a032cbff028630245ff813f17e604ec5fa80c50366))))) (q (q (q (ReplayFast.packedGroup 6 0x239c44a84c702d618cc2ea86410ba2066c2838a0d0a7624ec06c819115f209320cdcd5b0c0e0e5c35881e903be21c41fc86110b7505c61518cf30a9d05ae50285c9142220ac37c8bb6824b18d45078637104227fa06fc63713fe133c005863713fe12cc31a8a0f0f962cd450480df072e168c3a883bb0bee10dc08a86b103be041419b8d1a81bf27ec31a8a0f0c6e27fc59a85d113ea0c6c0b58661024a037c150889511ce24ec04281910b7905ae4fa85c90ba2284437c8a8f0d01045e0b582931ab503c631b89ff01e2050c08b413987f2040a078c13901e218d4507863713fe2cd402c84b7072e05ac1498ab882d7168c1cb813f070e141c3424139822e18dc4ff8139028711f4403413981e22cd431b89ff0c6a283c02c80cb8ea224ac2fb80ca80b328244fd8a0513ea107c198805881e318dc4ff84cf0c6e27fc25981170cc218d450781390856121c07841398c6e27fc08b8b35024a0a4439d412593f62cd431b89ff0cc218d450780df112a12cc3038633171a01842d289f514120cc4473831b010a027455f4117822e118c31b89ff024a201c4fd4125822e284408cc46f1091045e5088117140a0464263812513f6282431b89ff096a10ac50886410df22a52092c5c90c15046649d8a110c6e27fc59a8641023224ec08b8a110c6a283c31b89ff166a2dac06c889501be0b9c33341179422049449d811713f618dc4ff84eb100d0496508863713fe2cd4320893b022e04664fd82f1112a1ee4424411796d6035c4244059880a0162065c4b7072e04fc06583ba81e727e40cd8a0681e31d4415b40df894e0d642bc843a81ab0a8c3b440cf80160cd46ad811702d502be2fe80ab801605c2030c4b70cf5017e25b83970b461d441dd8cd50872046202cc31b16ed015e2d2865e802f07542628095002e0c1418486e0802f002c15186ab052604da005c00b0f9202ac03087850f0e005c2d9805f0a7e09dc2408b4500b2015c0f287d10f361f9c06b818f175a305c0798c208157018400b805f0f0e14fc13b81a50f6101863c28787002e16cc02f84810272228202fc01700be131c67480170f0e0edc5bc8061002e2d1400587950f86063c2d987bf03b6035c60e4061802e017c2638cd080b7174c1d9404d8a8a369200bc00b002e1f2201cc0d715f500c62c98acc802f005c0788038802f03c467d80f1006201343c380af0156005c26e8111187a1ec200bc0170f6101363c2803101e21f943fd860f0fae182c26385b50fb2188c3ce40318f0a1f5c07887fb0062013200bc78700b6016400b404d8fca11d43d8804d09ca1d1406b879c809b1e1c02d8059098e005e1a6861b0ece0b7c00b403181e21f943fd84750bfe183c65d860b0e9a1d4c3a587550dfe1abc362858909ce0f843de863904760494030804d0061018606f814304b501363b8804d08461e2404b844b019e035417e87ed0816140c6a340318ee20f842638059009a1f642668431095a1184018861700c207043f941a38b4a0fc2092c23b03460abc12c40f18f0e0bbc13588b701e21e2c0ae878681a711bc069872081e304940784485890a1d7a078c8b704d61eb43bd805900ae1e4c0788463090a30bc3d0426b80b61e1c02c82e304d5240e31b8878916f22dc128827e916f11fc3c2805900ae03c2451cb830795228602d8b6d1851223625a876a91131c9c35e81f307a1144e11b851285ab165c29d8888806700cc16a47af8b3a1eba01cc47b0071222627f8ac2869b016c02c834d0ecd0bee17d8704910f13fc29d85168cdb07643ac829b0bf208f40ab866d0e4922163008b0a90e317f414a8d708d2b151c501431f863e2fc434a8cae8d3317e42f785f50bf614d46c28168893b0db41ee82231ae10c7e18f849d17d90e9626183a4887b10f434c42f78a920bda42fc2a1052d215e30d845d153a17cc2fd8855973a240a41ec439086e00a207ac5a701e920de0ba83f70e49202e31c89d68fc7169428781d707e113a6274841e881b01fc20646b78c121ada3d4c29f052d1cc60c68daa88b710c422d4381948a11a4530422981520e6c1dd83b1045217dc1c047218636309434045a18e4228942d089088e43167c2ce88ec8e13152442a46e595a21e0235dc6370c7224a2350c6010b2e2a9a33cc60114b504760a8811c8cb718042cb8d348c63165c22645c395ce08c2289c60f1725142620285c6874717fc3f142ad88ce1e0206dc2a50552036c0b3428d8a961674390422788c61d6c415415f8b1e1e6206dc50905520e8c2e180db044e2bbc372828d055a057c289455187ee0e82113c5c30746036c28482a9044e0a36156887f12a603f433c828c8a271b4c16842c5855a1cc2113c2ad04761b5206dc5c30a120a845b782270c62275c30780db125e08dc5c98d01058a15444da42c58d46135a06dc3a30b860a841548227054a036c31889d70a1221bc162860f16de2c3c5ac89c7111608dc2118af317261eec35d844b0a262dc2162c227054218c415280db058a09ec615463185420aa457786a48b87036c15082a90a1225dc4c88883124631d4577865a82bf08ec35e86cb04960a3407e8aef02bd089e06d82a51501057e51980d912a5051e2cc8b9e81b7036c11384630a120aa4152814715de170c0af84c70c62202c451846f116d18c6318885f10b21ea441746318c6211bc52a883712d5) (q (ReplayFast.packedGroup 6 0x1f4a450ca0b14851f3631b899089e313c43e68a3a8447168c358822306d91f3618a8319144913c618b8319142d0e7650e87cc873310b425a839d165a0e6427848958b32165c51246cd8b321b3233dc63b0cf51e1631e8784910f18045e4439d804a12d41ce8b2c910318dc31c89c490e3143418f8d090b75216e1ca86b090af11bc43146e98b56299a1c0c38110d90e6e1cd86e890ab18e44e7484d8b3621262cc859711d521162fd84609057268431042b38aca0bdc41541cf8c9218f4323863b0006073c15948238aca208a3bec5a30efa02aa420c55b06ad20ae246882b193d1ae630786b8907b058c18e8ca09067185c0d0853690470bdc0ce43e1958e0f8401447fd8c76141c3fc47cd93e61014501437590821014422435586aa0dd23d9c40708062132293c049066914961ab85b48a4712ec3f8445f88be14942938c9688bf31cc2918c7886eb324c5cb8bda86cb01dc1f842238446078a1b0c31f08be01dc2868d08863f0fc41c3808101550ace1ec82b283ef02c40b0417783ee05da099c133063d0d6e1b0837506ca0d6c5e9437597be0d74647435786ae1f321a3c375068e1ecc5ec435586aa2f641a78bd486ab0d545c847cd97be32741a98c94868f2e141a38bd28e2f343c20e4361993a2f641b08c888d9f29340d0834c8bb331a44c545bd8c421d343a787270d9d137e25c81111a71066e0cd8096892f01fc03d8206841f06243ba415f846e16f2004c717092e1c4410780088143057c26f80a1106611dc237847512fa263424289948143137c43584df02be11bc52180a102be11d423b84df0bb2121450745d98c1e154c310874d0d7a1f3445440a182be11bc26f8a4302be118c05044df8bb2137c41a47fb8b221fea26fc5d902be11bc4c7815f08ea11dc2ec84630aa6137c242897e89bf264c26f86788ff718d443c47f3900e216a3b7c6350b2226c22ecc5530c6a163c4d843899046119c413415f82be1fcc4198969071224744c6438982be1fcc2a986250e9a1c9c4cd8a83031e16743b789850bb20e241878b748fe7057c4b485530c1e187c3a686bd02be29ac3f6c18f18991f9e2ff858f15f91f963e7816a8fb32e84103415f8aa618d40af47d79aae26c2224c0d708911f4620388e88f9b2bd44b442678bde099a060c4670181018631e80608cdf172433745958b2e221a06ac4b901a90176150805c893312dc2ca442d885a12623e5c605154d04d613b81348d9f180436743b780f60eda3e4c58f1605102e218840a815b164c056466f8c8219ba0dcc60f03711dae25b876a8f8716944ac456d8c7215b21acca9106b1061e6b181868a3b05ac28e87148f7f20c406888808f7b0c6418b884a8f73185c214847b02a91ec6235847710b1073600181cd08c11aae2a986250e9a1c9c3a785ff0f321b3c355419b861e066a04dc1ff01351ebe48f846712351eb6307860d13311e8608a87a1077617ec46347a1822a0ec234cc5e70d311e7651e846f10d11e2651a87888dfb130c1e146fb932e119c4c746b78b4e1ada253c609094d04ce09986fd17c20d6c5f44357921a2f641ab8c908227104c08986fa8f37183c11b80d708de2bfa3c5c4350f150b8625f86651a3d0b6616c82e0841b2a8c106479581d209d23c9c63913811e2e30d8c448e97186c214874a8f13218423388528f0f167422847858966197a355c6390d551dee2148460821710c40854185830a0e1a3b8c43109b61f7a3b4c8af12160214513475f88521d7a39bc47b0e6d1d7e23d839e8e9718242fe864907d11d16304863d085617f239dc60904760d32395c3a90caa17f2161c2c1058602da133c5fb04ce1182391c0db040d1c8611e82b916f630f237cc639197910be074842e8dc30c8c1e946d796ba2f72362c63514d51aae31a89ca8d130a8467343e188660f82342c08f066919b613f8c9e8c670c3c267c47912e9116e267845a8c170e741b6403988de00e22dac5b5142117b6504833f127516f606c8b928b6b0164504897f0b6a165c4d8419b898a066a2dac6f9141116ce2d785b1016d142e0a682748a07180456244e588c6137e1878762899b0c3c6a544ad81a20e8a253c42907c1121e27e83ca889716642cb89f082df042417e40b9977604da015cc13005602e40b744378e460cd20b5c2a902d5103667f8a4e8017002c206442f8016215a209c00b1079103e00588548453002c114440b8016142a10ec00b0439068600581a087c3002c36b40538016014a02ac00b00a90ede0058a868767002c2094359801625721a6c00b13110cde0058b04860b002c6bd41878016061a17ec00b19650bc600586aa85cf002c2f642b780162942157c00b0d110a4e00588be820b002c082429180162382135c00b081d090e005824284b7002c26f42058016081212cc00b15350936005872a817f002c05f40b7801602da014c00b005108ee005842e83cb0c6c42041db8a921ff20e0c5a71765030618d87af0b96173458480c0834b2a243e6412588de04920cdc2a9012a1c5409b837f1a8505c615384c51a4905ae2d38095040d050e33985970b8904965448b4081e3165c43c40df854219b202ec1d919ee05d202cc63713fe01640a18a090df2284431b89ff00b212d42158641100e118c54a40598c6e27fc21889fb01be282402c8125166a18d450780f10c6e27fc1cb817100ba) (ReplayFast.packedGroup 6 0x13344d34631857a183c31087570bba22446d3888a8b9f0a2c3d986310e9a188431288830b92173c23185970f761f744c746318d4225da243c30f090d0a2e15e80a10f661e34310874d0e9e1b2c35f893705162dbc30086308d7f1e34310874d0d42245a145c28b125d19fe0f081868933183c460878c867f18843a68da5197a18dc4a942bd8a8a0af2089c507019622f41cb8499009e04fc0eb8029022616ca15ec33f057a1ecc26085910ed10cfe19f82bd0cfe220c280860f0b222014664467f8ede1f1a19fc2bd0f1a1fea15ec7b3057a169c33f860909820cfc4b488b51a66268c11b86bf0dda1daa35fc609134608dc69989d50d7e1dae52f8a8d10d51afe15287f10f0a1fdc07e8a52867f0af419f86be899b165c26084cd0b7a1dac5b746bf8f6618043c686210b2e1d34553892f01962ad44a9467f867e0af44b4867f0f662534475895b0b2e032c23388e112a519fe31d87b30b4e12f433f87f10bce178c45b88ea857b0af435f87bd8b2e1ef235fc2bd0c02232c48f859b0e9a11442de8637061e1afa43acda512250af643a88cb0b3e0af243acda502bf235c47c815f10e923ae3c6892f01e318e407847c7931e1f1c23788349183369446b48bd81260cac36c40cb872e05d402e85f7019522de38c8837055d226e3a682038c02080a43fc1d91a0a16c40a747b38a8a1ecc1d1881f8312207a3d9c54d074606242c384ac8b9b15142ce83a3031212b21d1c3a30b9a289a1d1c5cd0f6616642a983a3115e216e06888688f6717344b047698c6a13363cc84cd0b7917362e685970dbf2a0c4a1466f983e1c6228ac0d9049e145460745cd8cde1ecc11e855307fe17342a9859d0b7a0c3c44687bd0dbe34f43b447bd8b7a0c3c4468da511d613922e6c59d0bfe16f4187831712761ef443c87990b9a1834231896712de1cdc3fe8953098e333c4b447bd8c6e1afe446895287ff154c1ff86be8f670ffc3d9434d8a0e0d323b4c7690f311ece2a9859d125e1afc31c84e48ed3118c3b144e58b7a13943cc46bf8b3a21fa33bc59d063616f2337c6770ed2153401b80a10f7a183c310874d0eae1af42ee87ed0cde1afc01687b305a11afe2a688bd0d7e0af2337c5ff0b0e19ba3dec33f123119de3b4803712f2183c2a689310cee1fb23b4c59d0a9a16f418d84ad150616742a680a10ed21cc436f894c8f670aac34445bd8bfe16f42e585c915891da62ff892f0f1a29cc310428d88e2167414645d99b4a241a146c28d062e1762395ca1308ea1eca0f2c7bd03c91afe2cf859d11790e8e1d185c90baa2e4a089c00f022519ae286885a893b18ec24e4113814a044a2b9c63d0e55005e03f8016822f18e444240cb822e032a291c5730f310cce0c78774857b063425640d3895a21e40c68637118100de2a98333006e034c15e8a830d7e2f0215eca270d8a297435f82bc866705745778523006e034c1ff889b143228bc06c85010b220cca291caef0ed2034a1ffc59d150500de01b80d3028e2a0a01bc0d307fe00dc52e81470a46273c31c82bd857a1e62291c7c30dbe22bc61b8a3c806f034c1ff8147116e273c31c82390a4628f43dd87991a0222bc01b866a916f034c1ff815d0dbe1da23e1c68d00f6023c0b782af106e17e4055810d0eb11b7e0ec87c3116e003c009888d074217e436f8758874305d441b83a0924b16746664827870a21e2069c96112861534413815d01a521fe4a6831b105e11bc2a140d392c2250c2a680d3104f256c41787b788ea1894319c7550b122c6a069c94310fe25842a683ff0f6e25a441780d3129a18cc33c47b790fe250c4b0882f01a62534291c6090a4505be0ec805d0d8e1a241fb816e8f67251c3d988268cdf2a9c49245238c76169429144ad8cde12b21ffc3ff0aa61cc4337884d095b17fc681866f0a32172c57243ff909a2584485818b07fe05742564769947a21a43ce87b687ff297415e83fe895b1da4457890b12c2062c4268553013a2acc2568868925336944a6491f8c4236943c6491b8636147a486cb650f3106de58f8b33036e2a92480c18f12d101d6074807491d718dc47f48458986003c05c47b781ae1eda1f0c84507c106a60d4836491cf199c36e47c781b21ede3e387b70c3d057e307815e8a13166428448e18c6e1e62090c1210d81192e32583a291b318d451748c7940a100c50f435398fe32041a98bd0916f1f0c023868c90af119c42b431f811e16cc18f450b8a162cf23d8caa31af904663d8811913f51e1633287848f6711bc0d240d381a611bc2e581a4815f18ec05743d984d60f6233ac59b108619d42cb846711e51e7e1c880b68dbf24d408d468799fe1b7a04dc54914750116022809a892b166450d4255892a095233ac597116d13c62c7879e81e713c407944438c0219d21a0c489089e161425883410bae13fc2218a3e8c171a1c338851086eb1ecc1ba41978156065c014431f863e01fc055860b005122fe1fc82708e53165c45f428b97ce1ca414548bf8b36236245bc59b12011dae187876a8e53071407c8728915318dc52a48478c0232da0a7c29705960a5c0a78d129087166c2cb890883cb210c0f28846814f143c05348718b36165c40b45d98b922ab2053c0ab014e01fc18f457d816a2ee20a1c53b028515ce4d885d8832f065c42d40a782c602ac2be8573014e21c23e9c9f71402))) (q (q (ReplayFast.packedGroup 6 0x4e459b80370a7212840cfc15d077d006e1bf81150a0e186461e80f9047a370c15c81350c76193433285fd08420c140a6801b033e128c2a984a90e9a1d4c36486af093623fc4ab8952895318943fc80528947141c31d87f9101212a4251849a895323f44a888a510ba166c0688d1d024d128e389858b0e1a3484093887d18a221ca182cc3d047a18ec28386190f2e2c5433281df1b860b6c08a813502120c1405b8b370d2e14e40e281950cca00dc1dfc8a90b4221bc1df881104d633121dfc8a90b4221bc1358cc5121223dc47683bf11f912860ca8609094104562838619047a370c61e81350c7621dc3a28115072e12a42fe8195074612864048acf04d71cc42664115886230f408a8619047a141c58a863b0bfa04c632985b30ded00d661e823d0262127c25084a3006a18642838572806b19546e1813110ee12d414f865100c204d42ae8a65032a0e8c4048c2315c200d42664131987a04c461e81450caa08f458a811b0602003c012826b0c360312266ca851211127635e86ff0939132e37f86bd0a2a35ca24ec24b0bb632d20f8c18b027b07c409e894e8233133c08c4381927610944da42478bde17ec1a3825f08c1014e029838082f305e4123449991e6062c4a444878092011c3ec428b8c7e2c4c14543b58c122ed413540ad8a02163c65f80ad0e1a1c3c32184cb079617041da41438b56050a106c605174906a655181a90419081e0e98206881f02d411843f59b7e05921f2c23b073d0eee1dd813687b3100c3e843d587e616ea1a1cb1706850c36219830d08c20fd426e43c98f9e081a1e0caa313c60a5a03ac61b052201d401443bb828a059219fc61b067d033612080cc874b18dc52543918c0618144a441bd8ac234340de436195ce0d821c4c6010f0d0dae44f85d70a0504d631f8134869b06340c7880c868321cc068881a806b18042cb844d0c8600d42708595031e1dca19fc241187500d62cb8601006a0d046dc831b14510b26075814b05921d9a09ac23d057204d2149c47b05260cb46c1432f8d360cd41cf432b8a762592194c23d0e310bc62e885d300b2329c2a388a2858b28c418d8a44857b2a8404c40358c02113c25889af006a2592159c5a30ea20e5c06940358c0200d2145c23d0d9d09f62d98a7884d718ec1a641eb83d61f145e740578c76015a07ac093065603d20f1c5fb081d061e15c83d480d3002c05085a300f618ec30e806903c60aa40c384150aca15140d384f2830f1f942d18187033200b43f141e3801608ca0c3c4c5012221ea09cc5b300a103c60868d1281a722fc1b640698a8a002c05085a30c7601ec30e827d00d21f940c480f101a61a8c1c487750df503c647382b281a7025413e80f1072e1b6406980fa81e31f943858095098a0aa409b80b902120592069c36906d6327a034c00b0c3a034c2cb827d00d2159448640698d4601a2069c06908c61f72034c0a100f60e942cb80690b2e0e94312874d0c022a0c22885c901a501a624c805f19f218e44978da511bd017e15183bb0bee04e2029c8571abd002e2a2800a806b11343f78886801701ec0ae82c501e21d34029830f0e4e1fa403d82c5098a00d4304800b0b4e0254153813701f21fdc176405380f60b1401a800b0e2a1a441f78d54801701ec0ae80350c120b1426282a7001618fc1c6813b02822ac41f285f70a1a2ed4145400b80f605740ac80350c120b1426282a70c3a2c64029830f06520cbc68685ed00be168c33d82f3085201a442085070c2e1ff4005849d14ea0f0409b40698b46131467683c9041610743a880b9016a0fcc01181e3070d017e078874d0e4e1fa443a896880a70b145ba803480730dec2b2403580f60a9c16284c5160e056401c85a7012a0cfc30e805304fe0acc17a822b00d2334c01a83d9065633c4080805f0fd615745b140f18c4a188430780f080a70a9c2628b0702b209fc159822b05fa09ac1c880fa806b00d402a8e0b01f500e6029833f00f600645c780390b22061a01cc07b003225a46998da5103223d401c88da830f061c15e86b9125223e202fca690bd214da029c33f00f60b1426282a70c3a18ec2d1805f04fe2c1c15983e50bc61434287814105e20cac02943e58b46313a1e9c5b30609017e19f83a50c4a017c3a640538a1e14342fc85a3098a1ea4029858107ad0eee1cb854e874b18744088da507130e242378475128d0c162d18a7906da0f943cf41398c7613141cb81e9125604443d0813880bf017c35088de80bf369437c892e8017168c1cb81e9027e088c2d9800b060a0044138805f07762274334433f82ba01ea162c2c5103e00da162c33f08c600dc0c4807b0b2e1e34310874d0e4e147c18783a5067e01ec0ae82c4876f009c53f433f806e062455742c58f5e0e24307872a857b17644ad428b8cfe0bc20c3c8c11245057e0ca803681e3265c37d84710d4625fa03dc54500f5033e216842b111a2ed4067407b857a02843d980f105160b146d28775031201ec3de815e80f70a840ec868d0cd601ec0498243030e15f41db42c58c1e18843a786010b2e0b1446580cb1686254a162c6210ea619cc3a687270b462bdc19f8cb90b5212dc1cb83fd03d2121c1e9428b81e202843d989231b4a235c2cb80cb0f9a139432540f1857a1ecc14585cf0a2618c407882c5099a1a92078c60f0c421d3435e8ba901e2) (ReplayFast.packedGroup 6 0xe8c02586f3008e1d7c08e820706da23ec30d834704be078423042079a521b6c12340bf87e215441ee404b885203745da800f047a07e41d182b70702036c10382e7017e1d7c037804a817f003411e861b08520cb40218447023a1e9c22e80eb04be02fc1aa42e7885203745da800f047a07e41d182b707022bbc30483c30716047402181670b4a18ec174841f0aca0d5a15bc00f070203740068aef0b4a036c25a877106420e6c17e866683f3003406d808f108a3374103840a81bb003c120823f047a17e42d280db01ba125c18682b707ba074c19c84c305ce07e405c439991aa1f7c0b2433995de0ce40b343818c3610a423e891109350ce6007823f0482036c2d280dd092e00a411e8399061a17e415b836d05be10b457786d1074622045d585a9112a0e7417b8aca861b003c11f80db0b4a037424b8aef0c3610a444683e51b060c34230816181d60582186c0db048208fc24b80290bf2115430d814b06190b7e192875e803b007408e42bf873a327206ec00f047e066200ec6250e9a1af41c0400f801e2bbc00e80af8986059a00ec01d08fa003c03acaef01b61824011c66700ad00760078aef0852038c0b3400f8c761a5c287800f0ec6293c00787630852038c2d2861b01b6182424b801d00460cb4057401d801e1e2c15f400f8c761a5c286850f0ffa186c214860905be007400780e901ba36bc03a42df88f61b44577863b0d2e143c3fe8429057e06240cc806b00922ed466e83130ac2006c27e8b6f083e04cc504844b110d0afe3688aef0ffa169430d80db0852182424b80af176a158418981b1806e0e7420f82ef193904764fe84a3127226cc4008892819b1e2c23f81670047186c21a80e908c2008c08e80cd09b2127c23f8151066e03a4120861b057e086413a411d8c3610d40748461004611fc0668151018b343c26e4023886a03a457880c5057e008c0d882df067d0316066861b086a03a42308af1018a047422d8241004609d40fb81b0850f0ce4040807f00fa0a1c3da8c9888e72b4c56a865e83c3052c0f0433b88e60cea16ac2d50d8115d62d28db306da05f42ba4577818e2b1a2bac5070afe14da2b9c06f04c514ce1778ab68a530f1c20f4353934a0d4a28ac88514e1142e54189688a0b201c45244f38856223415a83b0836f06dc43284438a8a29c20d0c0a903422b020f9c491088616fc0f944e592d2154c5a444e18552015a266c5ff080a362c2e489208953062c2b644a58b3605fa02cc05903b62822251ca09105e01640ed44a18e4e063c3b6449b9b5a1944204449588d6150a1e4c64f07910b263728af2845b003c11642078b4a081a0a4c149059102262a28088873310ac1cc40518b5e01421f0c61707c10c7e2d2831e84bb09743d840a78a0e029a1ccc0250731114e2cd8452889b0dfc13940318a0a00c20cdc6ff0d92066a220c59315b50eb62948acb075a140a149c429052510ee2cb8494827b064409e42b985720efa0cfc19f02cd0cce2a6833284df09bc2e881da887330c43158c46885f1af43f644199b3a1712209c0d111550fe62cb860115690f4e25e84fa8783006c00543bf847a142a1a6c7311216062c4b0428f869a0a3a1c8c26b18d50a5e32f85e7052d0a7e30b87b908f6345a0eec5b31a09065e14f81d105760a6a048c9690aa6330a043c10f072e168c04380fb08160244055819703ba04fa0c3c189030d066e211819a86570cac2cb89608657165c51e891d10d1061e26282a9012a061c0b5404f9186013a0bfc60502fd0c162cb818f0e1217543bf4301861e16f2147c817031620a212ac4bd097e0e8a116c01d004610ba0f0c3f9016d06de29d853d10cd067e116848c81ef1a7407b4187826e071414741398222076409c414d8826233c014410f821e10e46ad405f80be006209cc0df087504c62d2871903b217e41b241218b3634ec0c58120820f115c22c8435020d046e428840510c504563008390809f0cac4af403580360062010c6210e9e17fc43c84191091006e30d80350042370c0ca8037026a006c2ae804f053e19ec3cb81e1047a0f041798186809f00842a9829f0f2e078411e801b0782077c58a8dc3187a051412a81b68043006c6e18135004229942ae819504d62c7a010c29f0f2e078411e801b078207146e18c3d057204d431d861b04ea013c0a680210b4615dc5328697033d008614f879703c208f400d83c11a9a00d431d8020809f0a7c3cb81e1047a006c1e08d4d006a18ec1b1857700430bcc32f401b847a2c5461e801b0042194c37b81450b65008631d8dc30a0e045400d8035053e065401b804f0cf616bc30c823d0bfa30f43cb82f3030e33040104115987a08f431d85070c32046c32685fd0036193c37b8135022a22a46e182b90262053425282750a622eac421844d0e021a5c0ca842110121164231844104d6026c6114131987a08f400d864f0dee2c5408485b28237141c30c80350f2e046c29c8131165215d42994131803630f40a2823d162a04c208dc2b9187a051400d81150a0e18643cb81e1047a2c5409a863b0272053408d830104ea003c01285fd0e76194c40486f70a622b7a09cc15d187a0514283823d162a0f4c09a81150a0e1e5c0e2823d1b8618ec34b83be8037045430c80350f2e077c0e2823d162a370c61e829f026a18ec2bc801b0cbe051430480b7032a)) (q (ReplayFast.packedGroup 6 0x35742168a2d025a051451182cb1672105c0e78013060e009c03e8609022213745cc83e1029e06d40388a7108be00fa023c4c31b5a01d2020c27f1939008e00780230dfa1cdc242847b100e1ee414f80e70189008e1e184b5001e01cc011804700161d7c35188a914e20c3c44a8040808f11ec21480e308f6201c027875f064a11ec351800f0852011c0ec83a10bf217ac14e86ef08b9011e434875f009e01cc196832508f61a8c2148099008e0e8a04cc95f115a29244e6809918e9013e0398a6d001e1eb436285530d46209a011caef00e6003c06d8609009e029403d80a10986008a052c04f00e61d7c1878a710a2a21b44b585d50c6e1d7c187847b0852029416a824a814b03440718504809f01cc3af8bab065a0c9423d86a3001e10a4027895f112a2794433899d046e2fac4e680990daa3404155863706b2292204cc0d101c622b2027c04f014a02643d688611326295c11b853d1726034407188a681331eb41408098814b28844c1884f0a26034407188968133166436b8475036e21e431b87f2809f20bc4ad804f0f6e24fa039c47b001e14cc6c486510785010e01385a50a1e010a023c5a5033205ec021c1d7017d0106532803f908e29b200ec02904863662007c429001a010c007847b0ebe007430d845d0092186c0748cf1014900760218609001e1d7c30d84290819003e30484290c36003400e8043001e00fc02083130ac201ac0ce4041876e1a1a007c043007e003430d842900e6011c577804919ba01043b18bb51b06118c0b382b91386107c2b28133001d011e2148609008e186c349804280e710a400e8609008e293402180730982149c214861b001a010c023801d0d2e14bc03984c1098612d425d80c309fa062401f876308c634f404c841f070a0bdc0998a09001e1e9405e8720813312ec0574073808e182430d8043085233fc66d8198808f010c006803f0852011c31e85f10c3601ac080807304c209940e640738aca14d2023c6490f81010e021847b0d460074006861b01b610a430483c305be1d7c3a580e30cb2192419680cd092e129c04c4043807e2bbc039804301522dd402340bd8c36099417b839d017902a6021807315de00fc00e861b085201b406e80a9006e208c34b82f7073a02f420f8265193902f65d7845d09d231245f88c5901de21b2054c0a901ba06ac021806d01b600fc21486090982169c5da842d092e00a407480bd0b4e130400e8609020205043b240dd815201cc021806d007e036c00e8aef0c3610a430480470982169c5da849701ba040419f820481bb036c2d384970c36208c16c8795040902f641182e8808f0bdc0d8404380e602a401f801d15de10a430480470b1a191c32c85a70d2e29341c583e90a5213f419a830f0086118c14182f7193a0e74312874d0e4e0d5c28b8a08808f00fc5778047033e1d8a023caef015e036c30480bd0dea0ad402382530cbd011e0548047003a2bbc21486090c8a293419a809502cd02f606d807301522bbc01f800d0c12054c39182170c7e07aa059c6851b0502a601f856115de0074006861b01b610a430480a90982169c21680b30d2e1adc2888aa1030205ac0b382e905ca02f2059c03f062602ca054caef007e0074006861b08521824189841f01661a5c054860b063a360c0b18cb107460e72059c4290c920674036838a81530074006861b0c121a5c305801d0d2e003430d80db085218246c1838b0266196468680130131029631e80a5060633f2052c1011a6e000a039c565007f36b401f847d003a003430d80db0852182432c86510c92130426184b508120fb434b867101320d7c6bc8073090e0cba04cc5110d0e004415e40738c3614bc54e822d1a6e0efa01fc47d0ec50076006823d047e0074059809908f601cc023803f014901ce006823d047e007405980a9013211f423d855b06262bbc06d842901ba196466d87c1008601cc422810b0362059206ec00d047a08fc00e80b3013211ec06d84870fb2010405240b388522ed2054c01d047e08f4006809908f6003411e823f003a026423e8565078a05a40d6826680e7003411e823f003a0294024809915de11f45d58463070a2e3c1d1839d14da01cc34a896c814b0074577800d047a08fc04c847d08c62e3c214838b083e08f426184b5001e059c177856506b5026606d875b0cb2121c3b1401d95de0072025c3130ab620f200ec09902ce288c00e8b210505007600e84090132029411f804b02ce0a4c2fa80db0d6e02cc59c858d047a00340548b8f0b720374189855b193a32841ce8375063a11dc3cc40dd8482099c41940a98132012c59c8258814b02642fa801d0dba059a04cc5f501b6007435b823f047a003405286dd03ee0ddc0cc8098814b0bbc11f8241047a17d42148659014a096c08f8d0f02c205240818b98814b0bbc368804b0bea036c00e86b7047e0a4c20f8201006e159417b82be809717d406d801d0d6e2bbc6b086d10ef208f4006804b0aca0b8c1778286809711ec3bc80a9014a10a426e87a6803b10a400e847909de1e9a00ec6510c9e17d430482ed08520e62007c11d10262822006c00f047a03740fc8429176a2bbc1c082b7001a012402087630ebe118c0c4823d009604742a9801c8097107c1a3868b026500362d2800f0bf203740098429176a0adc05f81d3070208f40fc800d15de) (ReplayFast.packedGroup 6 0x3ae18c805881cb163c07340d3803e0f4a05dc32b01c5026e0c78888811701bc5d840658aa60194128860f00f618843a686bd115e2bd4434406584a201ec4b04055946e200c4ad40538a76110a026c159016d007e03285df0bce007c02686b505c60192026c01f00ca179c04d8055003e0864303826516a201345888db11aa2065455d804903da15945e38b4f06e2022c5ab404d80aa181c0c48565003e09a432b806504ca013402a8b510a622d9c5a580eb0432094416785210c0e1824329834501ca08bc37584971b820ecc10a8b5f08aa014c5ad409b85de0b8c3b2405580ca0bbc32a86570c9a181c304865316c6154c4e881610135007e03280d30016154c4b0899f041e019400f80bb009a034c005899f01921d3435e817705fa25843048a3d175222bc2f1803702d605f45c4805507ee03ea0bbc9610c1228f45d48159115d034e32a86570c9a181c304865312d62914069816190da035c23940d38c0e09fa05dc0650c0e065405d826b04fe2c4205dc00b011b154c4cf834d00db1dd44b040658d5a01942078653009a178c2e1860704f62d2c32a85e30cae178432686530142269414b817d1c022e22032c5df0bce181c118821b04322c8a02ac5e30bbe015429b404d8c0e15743038a65009a0bbc5b1404d8c0e29940d38dbf009a08cc2f185df0bce194c016806503521c945868b2280cb181c0b1851b17450136026806d1b6e042c3a986730e9a178c3298ae706ca034c0328ac915462ccc53e85670b2e25142e38161011a01b44b3408d81760f8c10987a309962494046867d0c5a16b20b0c6091481034e0368db70c12042c3a68a3914fa0cac6b9406d8c0e29942f1804d0ca62b9c1b2806d05b605845d1406d8c1a178c329804d15ce159c2ef85e501a609c45ca836d07b616a41ea8b9b1716115c17f846300da187c3738753051219cc19e83af0b8901b65c58b9b03ce0de41a2892700da2dfa0b0caa3166614b45c5404d8aa6058c5d1804d02ee2c7c0b081810b5624020c0c5ab14d505862a98163174605840bdc6e914c505862a98177163e071430481631746228432a8653014200fc3a687270e6624043f489550e220c3c515837f00ca0f5a026c55302c62e8c53e8b4702c229bc37485690c1222842a980a1007e1d343a987270ce62554515804d02f61062026c5690aa615ac050803f0e9a1c9c28c81890fd20c3c399851d071a243c02681c682f7132c45941618b5629ac2a98a7d02c105a625c85a7012a0e4c19183d680b3016449d416585d626a2086c501075902ae0478329047a0b0c3ac8837021a02aa0b0c14d0141054e1578507106d020601f874d0d7a009c212872880ff01fc04086b082a3256c4e4843b0f95011e0238522829f1904101859b11e505362cb811e82930cac3cc41458d761142099c41312b504be0ca8390823f17fc08f412d8746062435e85ff08a2161c21284d6823f2bac01f411d8c3a19b2070cb3901c1042e01f882a80e701cc01f41038bfe2d0a061c191018503be2fd897281d3166c25440e79a02176c3a340278b2e009a071c03f0e9a17fc06ec4510c6e02ca01fc0e315de038c00780dd01c6003c2a9862508ea207401f886881c7154c31280e308de0cac3ce8a83105d038e4a68a3d15c617240ed40dd94ba00fc48340cd8c12064c1cf40c5801e1232061c59f0e8102fe16b85490b2e063c55486d2816702cc52540bd81ae1272059c9530153076c053c5d10baa106a052c369083d026626285a30c760e5c351888d021e10ac09783270efa0acc253814d030604fa03ec603092101d64a0887d010a2322039c74d0bfe2ad2038c0d7146d015e04780950272042408681d903ba010c0538360809f120c299404b8016011c012804f0b3a00fc025806900ae2344472860f0a9618843a9867307b2171a02bc057009f00fc0258069009e238c46688e91a9e183c23886210eaa16241ec84e6809f011c0058024808f012c034804f146e0e3c02389ef0876152c24a404f809617b403884670a960c640274071809601a402b89ed130211c465d874d130210bc49e405780ae152c1464057809617b2027c5970a85012e025804f008f16740238a370a8a1332023c59d0636011a027c6fd00f5012e2cb80690dbd011e2a285bc807f00fc0f6834c807f154c2cf84ac804f166c462402595de059c009c42915de009430b80131ace235423040138026130c06d81590046009430b8137012a10a46c18aef1642003c05987e109e603b43bd8d8f0aca0faa012cb21001e09fc26184290046004c06d8137012a00940718d83059a2bbc590841f1082012a012c4c301b62bbc590860900ae199c2148d830046130c06d8013026e0254304805701c60b345778b21001e0bcc20f85630a49004e2148d83008e10b4009802500462bbc00786ef0c12009c30b877b02a234b421b811109ba02d459881a0804f013c01180470986004c013803f1b5a003c1158ce3035e06f2027c3b7008f00fc02384291b06130c6d68aef00460cd42b282f719b606c2023c03f0852130c6d680230c12169c5da8d0d10460bb201fc00f0046036c023803f09862bbc06d804f012a0eea027c4c308522bbc01180db01660eea01fc4c31b5a02841408aef002610b459c8a23082e051468682cb007e0d4c2da403f89861bbc5778dad0852360c18782810142)))) (q (q (ReplayFast.packedGroup 6 0xdc00540c18182028403485b70b4a0204120823f046a17ec01f874d0d7a18ec25981a5019609240c483a303c2134c18f80c4819700244b040c5855209240c483c8810301a405080c10a0e01fc04080cb018a0162065c5a301ea032c14840c5814208f406280dd001228f206ec55308d6036a040c00900d2028411e823f018203142d18235007e1d3435e85070c76088c1198397037a038c01380810496126406c8172818b030425e87da8183028411a803f0e9a1af406780c10142037400780090c3a1f4c597861d0aca01a431d81ad098a199c03485a30aa618ec30e80c5034e327a06ec23d0aa60024351878901b7002442a8148819f00244858d4912c1030604880a1047e08f42fd803f0e9a1af4004815110aa04b40608037031206640248d83019e10944db89bd08ce18ca067c7550b1200244a4893f08ce2c6a060c0a1047a002401f874d10aa04b403485a50c7618742ff866708a21b7419540bb8c76051441b8175148e0a840ba81d9036102ae283807f0162074c13e40a180d2141c0d5863b0ff202ea04dc777049d02460af823280f71084211807383f202ca036c6a3009501a6050803f0e9a00243f38a6a80c30024032403d806e0624036400b8b4a170a004c00900e6004c03d80690013151401e83ff001201ec03980a10b4a1aa400580610122033c04d8139126202cc311883a81370ffc03080090016024410089788123165c1ff800900f601cc05085a50d5201844c3860f0c421d5c2ee80911b4e26ea048c9870c1e04e448180b2807b0ffc01e40098aa6002433b80910182026c01f87570bba01844dd80ab047a19bc03940918012018404888d900c20e1408f4091807e1d3439385530d02172c2e88090818300242a9867700c200dc0308553007e1d3439380c103122d2451740c18136002401f874d0aa601841e089bb078201cc2d2863b0e4e030410189c9031209540d240ab8012154c03089db024a20fa04dc6390299024601f874d063624940484009801200f60308a188013018404d80db015608f400480b309be06aa004c09b01b602ac11e8285007e1d3439986c90e4e154c03981ed01ba1f5452185010fd20e0c220803d06220714004829d084e351206ec09b01b602ac01f874d0e4e154c5a48a42815708f40398ae90b2e00fc3a686c90e4e154c2d283c10eb202ac09c80f9005a0624059837f0956146206dc597007e1d342ff879308a1026e03085cc812707a436c8093033101a6007807280c301a4030803f01361d32014c16903ae043c01440cb882a12f41ca86e080c301a401f874f00e618740e380dd0196165c08180b301b6199c03040cb8b2e071c03480cb039604620f4c1d70d3d066e233819a81bb01a40e383c1007e03743a641c780d200fc4b486351135032e01f874d00e6032c1fc80b281bb1a844974089854e13140e340738466002c01f874d0e4e154c0398731169101ce2cb850b0b2e08cc0058553007e1d3439380dd0a3e0c3c28c84fd02be1d4c3398073016607a468d85a907fa0222039c2330016165c03940dd8466002c2cb80dd007e1d342ff890100362a9c45d4205875202ca06ec2050b5208cc0058553007e1d343d1859f0e4e17fc0af873109ca146427e81e901b90816119800b007e1d4c339855315ed080e2ce891a84030944005860f0a9a18843ab85dd04020ccc6d389368403154c30786210e9a24bc21789ce81470c5402c406d80da267a008c64704020a9c31d863f01461f640088bc2814700bc05142019b2a028a0fec9bf170e252a0fcc1110e92153c0cb821c805b0764016838683ef18143ae4139822212e40ec81390d8e08a415740218c1e119c51e8023004107d666f823083df169c25e81a483d73234643849318b5079e3028742832707f41bd8058830f061c21240e58c6a039200fc01f0325078e00f857683c3007c27041cf803e0a2a0e6c01f0f09071e00f867a837b007c1704061803e01820dcc01f14f506de00f81f4836b007c27d4141803e05020d8c01f18a506b600f87ea8357007c1b141a9803e2a7a0d3c01f05d1069600f87f08343007c176419f803e197a0a2c01f0bf9047600f85f703c5046601f874d0bfe051202fc4b70165012e0cf809900d20cc402f811d009601642a5807b014217fc08c86250e9a1d5c3a785dd0342263c4a68a191b4a16745a188f9016604e46d389c083431af4544898710a222c44a1419f813201a402580590a9601ec00984cf11de0c0208ec09900962bbc02c809900be277c23580cf0a9601a40d289da819f183c4bd40998132017c119409981320196032899e8133004c04c896080bf067c02f800b0133267c434879b1479017e57780590016047402f8bbf074a002c229890a80bf002c0cf805915de2efc4ee87550b12017c3c188310676264a02fc00b15de2efc4ee874d096a04740cf888d00be06841538d81022221343e589ce80bf2bbc0058779023a067c04c805f019e1efc2a986c50fad02660cf811d001622341878aef177e1de40d380991aae1aaa0d0c42b096a0e8c0f7838a823b04740d041a7933e22bc0dc8868823b069c005861d177e0bdc2b2811d002612320d3c15d0343067c0058553133e22bc11b860f10b62e4a0cfc61d0aca01642ab861d04fe20bc03782f88307152404d87aa815702ac34641778c5606720b0c40300b1) (q (ReplayFast.packedGroup 6 0x3bc0b440ad897e0a8c14d829903a217ec126815f0165014e006815d002a04ac06280f50c020a8c06f815f165636340ab803701360b0c18580b712e608942f780650a6e014c055810c801b0504032804b01ea1804056800d02a2051c33381e1013605340098169019e11320a3c00d02a202b40a1c197027305340a980b2801b05040258637001a00dc032838301ea18dc032860104e6004c067400d815a03d40a080650b3a003415181d905360aac0a380210d0601a2056c00d021204e408880f9028203d401b801300ca012406780ac828306dc33384c50b4e18fc0d0400d854605040888151001a0194097c095026d00360a081510222036c07a83ab037e04bc01b80ab02aa06ec1bf800d019d05060a18037025f03d409780650b4a036c27f804b0c7e2994284873f0e4e0f2c31780cf03121b743e18666825f169431f84c5036e199c0a0812e8287036c02580f502860084381801300921acc06e41558ace03d406d84ff037e02ac53287c8806318d41fd803082a7054c0aa8336837f1014025412b812a0aa42628111026d0216695812b008a0214023417795de057458e80b0820302c4299810102f205da0dcc09101a2021a0d2c211034a095a002c005041a01d20d8c60103e506be07a818f004100360068168835714e4532848b0c2a15042a48998834f053410240ad884602b202cc36700b106961a8805883470d3c02c419b86ba0162031c06300b106661a58058830f11b402c4181880e01620bec34900b105ee232805882f3155402c4175891e13720b9c48f074d05be24782c681670f9c0594169876202ca0afc4d10165055626c80b282a7136c0594111822202ca0a8c4b90165053e25a80b2829b10c405941498c7a02ca070ca2301c1051e2db8152823b17cc08e413f8b2e27a209cc5b703b903c615180f08267184c1a141318b2e258a097cab102dd04b60ae8024824b165c07a411f8a8e016208cc679006d044e18b8058821f02440c880928217100402c40f1848a03c2081ccd913bd023666c808c801300240fe40f5801229b2079c009025d038e004813280eb002403a40dd801221b206dc00914e10356004826a819f002416240cb80120d02064c00901e5031600488948183002442140bb8012202a05cc0090b4102c600488088157002428d40a18012223a04dc0091ab9026600489aa81270024476409180122502046c00913b1021e004889881030024439407f801224b203bc009120901b6004879080d300244f54065801228c2030c00913ad012e0048a60809300245224047801226e2022c00911b9010e00489be807f0024464403d801221f201dc0d7170d00de00489691aba076c536402b801213c2013c00912290086004896a803706040bd400d885602ca004c01b00122154006802700d200842ff855302161d3401b802b028e1142015c2a9098a02543f2802b0e1606640248093017100de010855302161d3435e80370d961af4013801b001a00244e7818712c100de00d8009006e06244e7842512c100ae2d2850f0fc6075c5738076804f006c00680690c76002401388550056154c2cd82330122168c03681bd008d00ae004890a804f024403485a30036002442a802b007e1d3435e8553001a18ec30e85ff046606f422880270e5219d40a7894f08922072015c233007e1d3435e803a8037006c1198195001a01a401b82f50371006e034800d0246008430e8a650aba042c3a986af00361f0c0c481d903da159c11581ff037e070c09882dd005631f200dc61d004200242ae801b079e09ec533873d133d006e034800d007a0a8c00d81d903e900f600d8232801b0024032803d019601a4004803f001a1d3435e80430746062404d404380d200f400685530042002430e87770aba30d4021828308c6006c06d404380121ddc01e80690c7618746258c350f1207bc141403d8466154c010810b0e9a1af401e803b8076024201ec5530042042c3a686bd001225843bb834d049d00ee03480090d46012c00d80cf12c208e44e740298a0e01fc05881df04f900860048081011a01a4010850702ea20dc00480810132185c011802901761b8c122803b007a0edc02283a101aa2cba01ec0c500d100ee30b847f02a900a60348507004205d415085b70012020404c863b072a00a407a81ef048621fa014c069004216dc31d861d005206b433382e502dd00a600480810132008c59740218012020404c834500d218ec01480210d4607bc4e7899f14ba28f406484670e9a1d5436485890076138c1fe803d0166066c54980fd115d00f62db8087022500ee36486ff08ce0eac2b38009098e208405984c90336025c15688af007603f417d402180d2169401482a5007a073401b80090102026442a85070c76185c21881450d3214e402184c7133e289c52e84050c1e008468c40438a0e185c31d8431028a05e4230403d80d2002404080290a0e010c0558b690a7200f2014c08100d200a40308043014202ae283817d035e16c40d140a1801202045b880690a0e03045c44061810201a431d861d00c206b433380ab00a216dc126402980d216dc00480810132141c050813f117a00a408940a1810200245b880a1018316a400489e70aa6051c13640a18c2e01a428385750103020404880a100d2020411a803f0e9a1af428380c101c6161c1248189018b) (ReplayFast.packedGroup 6 0x2072006c007005a00d429c800502ba18142998463001a005431c8037146e00e60618a9711f2004450c4037800e00b401b853308c6035c222801f01d50056003800502ba27244e0804f002900de11c823712ed00360ae8a5d000e0014016866310aa267c51e8c9b001a05b201acb55000d00c6003804f000e05640ae82a70a66198c5be841f19d6107431384c5036e0fbc0d38031026e0f3403389a8806305bc21a8a98805f2c740034011800e198c00881ac803b12f400e40158b2e03ac1788014803b001c0e0806f003900b600385330902013c4ad8181000e14cc417804f00c600b4002846312c22534075859700b21fd4378402d800e013c0bc402b80c605e45f8402780e2256a011c007001e0592010c06302f22ef200fc04f000d003e003804f0c7601bc0ce800f04220664104857100cd007600281010391003e0d2819c801b0524005c58d002d002606b80bd01ed001e0028021000e003c0304007800e04940588b86800f001c00f800d0016049400e4007800e007c0ae800d024a2e1c4e480090176039c23480dc803f003c01380e900c1002e0158042800f002c0108007014204945c38022801708cc0108605024a002c05d8d34802b05ec075801e800f04940248007004e005403080e90041001e00580690176001c03e402b81ae0372011c00f0131007e08f836a802f0a9c0a8819e8027028c0bd8096800718ac13185f10ab2184410881a304ae082c0018d531b3614da005c6ad00260174344857b0015004e015809b006e03d4300844f096214041e88020801f0054007802104de03d2007c0b1000b003c00b82f715de003c00280170302012a002caef002e001438b801f000a003c07a801700260054011802d16ea0c3c0ae83b9083a02d41f98185023100b61e38b748047004c119401f800a005c577841e800b001400780170ac900660898caa800b003c0028040802f11ec3ad814f0cba1924214876300461a8c007800500320a7c30b87b90e6e1bbc00f81e3018e0ef4283827f01aa00dc0d48c670706005a014c14b02e900960c081611435003e23e8533000a09e424d4005804a12ec002847d0a6602ba002c0250982003c05c8bab0986192430d84290052062404f801f019a1d7c23180dd0986003c0a78637098212ec24480050b1206e401780e280530094260800f0172130c5d580f5029e18dc01680f9091200a429580dd0252049c0688074805b0094260800f09860274016402f8216139a014c4c3001e1304014402d804a130400780b9098603d40168029807a00a4040402d801e03540164029810e06440a78637005100b601284c1001e02e426180f5029e18dc32e802d007e024c014c029036100b605c8bab01ea18dc016802f047a0a6461e8d13055607140d9808c805f01fc06e80d1010a348c620402d817203f4608856d00e900966d6802480530c3c3af8112804b2bbc00780c101ea186c21483c30716047c113830f005200fc0368077030200b401280450c7215bc01786f10e36016458d8001021e2ed42168291028a13f4281402f8e4e0e242ca87e9021e036c01b842d076900b601f80cb09ce1a9c38e4029804210a41c5830f01ea0f0c08f819100f21cbc2df82490baa160a00ec1af0ad9005e049809103e2011a00ac017005a003401a8015003329942ae827f01e50056016800d003a04ec00a801900520144026401d801a00b401280f5009601940c68549080a007409886fd019d00b60068220804b0034013401d8aca107c06a819518dd005631f8015037a1aa400c401784660036006815d002e042400e8a77058208c200ec00d02ba009400e871910be07140e880f5001a057400b8111005600b401b810901f2005430088250a0218043b0837f00ca041407d401d802e044400e802d8846012200ec00d002e044407c815d01ea0074386802f006e1694016837f0e0a0122017c6010b222d0a00ec021002e0a5411a811101f203d43008d21003a00dc1248825031205ac032401d9a4200340108235002e057460c85a5002a015c3464017801a18fc151801705362cfc14c824502b603b425f813703f6067c27b84ef11e1005e0068017003a13bc069401d801a005c018815d02ae0054151801d0bf60a744b981d5023900760068017006203d40ae80df006e14040158053003a03c401081c5005e12bc31b81f6806312fc1518d6f1afe13ac2768192803b00340ae801701be00ac0ab8d8d00a603d4151801d007225cc16585ef0bf208940108537006e036c055803100c900e601b8501047a073c14e80db038a00bc39a80cf0c86165200ec12d0019005e006815d004a003425f82a3025e0aac0298637001a057407a8601018a005c081800d018a014c31b815d01ea180418d808c802f00340ae80dd0556014c07a8017047a0a743ac81c5006e140401787350e721c042ee803917ae007201cc02101ae007616989de802f00340ae801d002e0a8c4b985ef048a2bb2017c44100c900760ad800c802f00340ad843300a617ec3ac800d02ba005400b80ad054618fc14e81d5097e02dc04781fb003a08ec0cf80ff09ee13e405980c906fa00bc01c40b7897e04da059c28303d502b61848172802f17ec14e81d1097e0a8c2d38095002e04146bf8cee80a7003425f8053029a02ca029c00d02ba005415184bf015a056c0af80530586))) (q (q (ReplayFast.packedGroup 6 0x6d449740138cb60092001c005000603ac4a64003905e00142cb894d0012003c001853900c6061c009806f0ae600545f24013800a25344168add06d5002e011800880030024000855e801300440048013002e002a004c0090d9a20bc00b88690236060a005c0950552131401f4009800a006400580d7001100660208019004e009200cc01300420aac11e8017054600dc0158001003a006413a4013802e004a013c92f0c72196c4b04021802e004c0088005002e256c154894d004a11a401084051286131404a803e801700140138961129a002c0168005004e04542cb895b08d2009416b86d300b634d2016c02b0071009e0138017000a09bc014c2d70da628f405e846914b9009e137801e804300cc273401d84ba00a2007c02f0051000e0108028800300140148001001e000c011806f00420cc40c940018006008c0378001001a00a4001802f035a0042007c0290006008c6768021004e041c22c8b8104ca1a3c5c440018052008c0108263000208240be8210800700f40078027006200b401b801d0032000a004c009147901066d48028806b0e140f0884c805300d401e400790d20c1441740038056117422c8029029900060008003000d00fe00083ba807b00041fa403b843e001a01cc48b000d00de0008d6080630fb4003402f8c52001a016c661000d00ae3098006804f18440034025800224da011c559000d00863158006803f00044f3400d8002003200ec0011671006600080e0802f31ec0034015835a0cc2009c00102cd00460008232801f1204003400d8d8608c2004c00113be02fc4a64001800e00340048005009e003c4298001093200443bb8012801f001c0278009000a00b40c788590003001c0bc8009000a00bc51b8181000214cc3158063001e31bc1b98bca801f001c0048005005e28dc0c0800d000214cc315819500d6004438b802a801b001c0048005005e28dc00085330c5600b4006884b142a063c2a4804f0302107c015806b18dd0036003804f000e00342a48009000a00bc51b84050a660004315841f06620062006c007001200140178a37080a0004299862b10a6013c20f806f00550026003800104ee00b400486370c72003406b801510720a9c0a88111001e04dc041881d024220d200ac009001a0014416400d800e17542e9802d15b214ca004c015000e0034016800901ae00140bb80d90a66118c02a87ff0eee0c6c2a484a100390056006802d0012035c3668015002d007638d8b1a802f002401680d710d1003e0038533000218ac0078663002e19641528001022201cc09b85fb03f6274a00ac0070012001401680d7001a005402781e4802b001c016800901ae063c2b688390a92005429984630a3e1cb42c2807b087d0056003800d000200b400480d702ee14cc3158195051e00542528817102a203c2a48405063631bc0528c6c802b001c0008277005a076c418400d805a002406b8015003a001c0028177005a198c147856d107206dc006401d801200b4002801100190056002802d01ae165c43880110eed0026003800104ee00542cd85970012234c003858d0a660004315802d08c60b24426805f0045002600380010a6618ac007858d1766118c016858f0b32165c00e82c900be00bc0038597009e002200ec007000209dc016853308c6007402f8abd0f021c1c2df824b046a266c4b882dd0e310076003800104ee260a00ac0070a66118c073802c8027001c00085330c56002e03780208013107c0128007000214cc31581791891000600380010cc604ca000c013000e0004555800b000a007460e84d5185a066c0454001800e2aac004800b005a063c0008015003a060429f800710aa00b4299846301ce03944e4843d0876296455e805f07bd00760038b270a66118c21c4015800a28f2000c02d031e000400a4009800200b400f818f002a001c016801f031e2aac0028031003a214c0378008803b001c016818f026a2aac0008005004e22e44c9801d0662260c0518c2c804f001c016818f155614cc2318663046e0b2422280a3006a10f40138a1a806b14fc0034031800e04d4018871b0d7a1bfc003802d0a66118c0028af304962d844c54031800e2aac0c0853308c6139a00fc02d002609bc00f402780be06d200fc00700262aac60e806b1762018c4344013800a00040168777014e004a00ac0050eed004e0028001005a00360ed87768017001c29984f500021c5a004c06317610006003801f0cc6057400081b7006200140048863118e009c6184009800e00040ae80050a66007c004866316fa14e40db802d08c60604273871b0e3e1bfc339800b0a122862005c6b300262142004c15d001210440a88111028500261538151022204e415d81df053500060038015005a18142998463000220e431c8a9710a205c4008886b103a04f44344001800e0054002802d0a66118c33180011382035c05e80e50e36275458d80891375000600a800d0016001c31c8b250a72001401686050a66118c01c8007005a08e431c86050a66118c33180d700121e3c6d18001002e3484645400b800e00b411c80050a66118c3318a3d007600243c7800a802b001c002815d005a14cc2318a37139208e443180d7088a013c0758a5c80170004005400d800e057401686050a66118c0068839106a218c31c8a9710a205c40088d5702fe) (ReplayFast.packedGroup 2 0x5e00781ad06de0ac2006c12300190056009890b000a004c001818b10d228f400f80d71516093a007c00f0011004e18280028023157c004400392c2004400980090006008c01289670b2a1cbc39385dd0e7e04fc2d485ab12d20b441558689022e24ba009c0050012003c4a6831b1286004c31b863900be)) (q (ReplayFast.packedGroup 1 0x1453380a900050016009801f000a000c0098007005201040068003002a004c457800f04a2148425f803b0d8a002400881ab02c6006c00b803503cd) (ReplayFast.packedGroup 0 0x10016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24491 : (runProg 6 (evenMask 217) (s24491,get4 s24491 0) p24491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h88 h90 h99 h107 h114 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24491 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4743 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1115 88),(R Z5687 u114 114),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2041,(R Z6893 u74 74),Z2041,Z2041⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4960 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5960 u74 74),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2274 107),(R Z7736 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3378⟩,⟨⟨Z618,(R Z5292 u114 114),Z618,Z618⟩,⟨(R u1 Z1674 1),Z6264,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2512 57),Z3710⟩,⟨⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6628,Z1876,Z1876⟩,Z2764,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4788 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),(R Z5738 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z7091 u74 74),Z2083,Z2083⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1535 126),Z6016,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2328,(R Z7768 u28 28),Z2328,Z2328⟩,Z3451⟩,⟨⟨Z651,(R (R Z5321 u90 90) u114 114),Z651,Z651⟩,⟨Z1735,Z6400,Z1735,Z1735⟩,Z2613,Z3762⟩,⟨⟨(R u20 Z919 20),(R (R Z5502 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1919,Z6708,Z1919,Z1919⟩,(R u62 Z2792 62),Z4330⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4838 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R (R Z5782 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),(R (R Z7154 u74 74) u99 99),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u1 Z389 1),(R Z5200 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1590,(R Z6076 u99 99),Z1590,Z1590⟩,(R u126 Z2391 126),Z3568⟩,⟨⟨(R u7 Z723 7),(R Z5371 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),Z6476,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 (R u20 Z2673 20) 56),Z3828⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R (R Z5550 u63 63) u127 127),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1957,(R Z6754 u28 28),Z1957,Z1957⟩,(R u56 Z2884 56),Z4486⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4883 u76 76) u114 114),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1372,(R (R Z5852 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u107 (R Z2241 u99 99) 107),Z7496,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,(R u126 Z3302 126)⟩,⟨⟨Z514,(R (R Z5246 u63 63) u127 127),Z514,Z514⟩,⟨Z1639,(R Z6163 u74 74),Z1639,Z1639⟩,Z2459,Z3633⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1834,(R Z6560 u28 28),Z1834,Z1834⟩,(R (R Z2716 u84 84) u114 114),Z3875⟩,⟨⟨Z1067,(R (R Z5631 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R Z6856 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2950 121),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4749 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1129,Z1129⟩,⟨Z2048,(R Z6898 u74 74),Z2048,Z2048⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,Z4977,Z269,Z269⟩,⟨Z1464,Z5968,Z1464,Z1464⟩,⟨Z2282,(R Z7743 u28 28),Z2282,Z2282⟩,Z3385⟩,⟨⟨Z628,(R Z5301 u114 114),Z628,Z628⟩,⟨(R u65 Z1703 65),Z6280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2547 121),Z3733⟩,⟨⟨Z864,Z5466,Z864,Z864⟩,⟨Z1894,(R Z6644 u99 99),Z1894,Z1894⟩,Z2770,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),Z5745,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7103 u74 74),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3115⟩,⟨⟨(R u71 Z326 71),Z5038,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1546 126),Z6028,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z7808,Z2339,Z2339⟩,Z3458⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5332 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1749,(R Z6424 u99 99),Z1749,Z1749⟩,Z2625,Z3778⟩,⟨⟨Z954,Z5517,Z954,Z954⟩,⟨Z1923,(R Z6721 u28 28),Z1923,Z1923⟩,Z2825,Z4352⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5826 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2183,(R Z7165 u74 74),Z2183,Z2183⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z430 65),(R Z5206 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1603 u127 127),Z6094,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2403,Z3589⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5376 u90 90) u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1820,Z6492,Z1820,Z1820⟩,(R u56 (R u20 Z2679 20) 56),Z3854⟩,⟨⟨Z1044,(R (R Z5571 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1963,Z6801,Z1963,Z1963⟩,(R u57 Z2938 57),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1384,(R Z5858 u114 114),Z1384,Z1384⟩,⟨Z2255,(R Z7526 u28 28),Z2255,Z2255⟩,Z3319⟩,⟨⟨(R u107 Z535 107),Z5261,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u88 Z1643 88),(R Z6194 u28 28),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2485,Z3645⟩,⟨⟨Z811,(R (R (R Z5414 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨Z1855,Z6572,Z1855,Z1855⟩,Z2723,Z3879⟩,⟨⟨Z1074,(R (R Z5649 u63 63) u127 127),Z1074,Z1074⟩,⟨(R u7 Z1995 7),(R Z6864 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2954 121),(R Z4676 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4774 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z6918,Z2058,Z2058⟩,(R u121 Z3046 121)⟩,⟨⟨Z291,(R (R Z4990 u63 63) u127 127),Z291,Z291⟩,⟨Z1476,(R Z5990 u28 28),Z1476,Z1476⟩,⟨Z2308,(R (R Z7749 u28 28) u99 99),Z2308,Z2308⟩,Z3413⟩,⟨⟨Z635,Z5308,Z635,Z635⟩,⟨Z1718,(R Z6362 u28 28),Z1718,Z1718⟩,(R Z2556 u114 114),Z3739⟩,⟨⟨Z882,(R (R Z5487 u63 63) u127 127),Z882,Z882⟩,⟨Z1900,Z6660,Z1900,Z1900⟩,(R u62 Z2777 62),Z4248⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4807 u76 76) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R Z5752 u63 63) u127 127),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7132 u28 28) u74 74),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3120⟩,⟨⟨(R u71 Z330 71),Z5047,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1574,Z6046,Z1574,Z1574⟩,⟨Z2346,Z7848,Z2346,Z2346⟩,Z3519⟩,⟨⟨(R u80 Z682 80),(R Z5341 u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1759 u114 114),Z6440,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2646,Z3801⟩,⟨⟨(R Z966 u84 84),Z5527,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R (R Z6738 u28 28) u74 74),Z1928,Z1928⟩,Z2864,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,Z5833,Z1341,Z1341⟩,⟨(R Z2188 u74 74),(R Z7249 u28 28),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u126 Z3202 126)⟩,⟨⟨Z452,Z5215,Z452,Z452⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6124 u74 74),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2429,Z3614⟩,⟨⟨(R u71 Z746 71),(R Z5395 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R (R Z6542 u28 28) u99 99),Z1824,Z1824⟩,(R u56 Z2683 56),Z3861⟩,⟨⟨Z1051,Z5577,Z1051,Z1051⟩,⟨Z1969,(R Z6839 u28 28),Z1969,Z1969⟩,(R u57 Z2942 57),Z4570⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4931 u114 114),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1391,(R (R Z5868 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2259,(R Z7589 u28 28),Z2259,Z2259⟩,Z3328⟩,⟨⟨Z550,Z5270,Z550,Z550⟩,⟨(R u88 Z1650 88),Z6212,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2491,Z3653⟩,⟨⟨(R u1 Z828 1),(R Z5425 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1861,Z6592,Z1861,Z1861⟩,Z2744,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z5657 u114 114),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u71 Z2012 71),Z6876,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2958 121),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4780 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5716 u63 63) u127 127),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z7040 u74 74),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z295 u72 72),Z5010,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1496,(R Z6002 u99 99),Z1496,Z1496⟩,⟨(R Z2318 u46 46),(R Z7757 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3425⟩,⟨⟨Z646,(R Z5316 u90 90),Z646,Z646⟩,⟨Z1726,Z6380,Z1726,Z1726⟩,Z2582,Z3756⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5494 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1908,Z6680,Z1908,Z1908⟩,(R u62 (R u56 Z2786 56) 62),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),(R Z5774 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z7147 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z335 7),(R Z5193 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1580,Z6056,Z1580,Z1580⟩,(R u126 Z2384 126),Z3534⟩,⟨⟨(R u7 Z716 7),(R Z5361 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),Z6460,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2666,Z3809⟩,⟨⟨(R u20 Z974 20),Z5540,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1951,(R Z6744 u74 74),Z1951,Z1951⟩,(R (R Z2875 u120 120) u127 127),Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5839 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z7285,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z459,(R Z5229 u114 114),Z459,Z459⟩,⟨Z1633,(R (R Z6144 u74 74) u99 99),Z1633,Z1633⟩,(R u107 Z2438 107),Z3618⟩,⟨⟨(R u80 Z787 80),(R Z5401 u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1829,(R Z6552 u28 28),Z1829,Z1829⟩,Z2700,Z3866⟩,⟨⟨Z1058,Z5606,Z1058,Z1058⟩,⟨Z1976,(R Z6843 u28 28),Z1976,Z1976⟩,(R u57 Z2946 57),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5918,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2269 107),(R Z7596 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3341⟩,⟨⟨Z599,(R (R Z5276 u63 63) u127 127),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u80 Z2500 80),Z3677⟩,⟨⟨(R u65 Z845 65),Z5432,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u99 99),Z6612,(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2755,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u88 Z1105 88),Z5670,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2023 71),(R Z6888 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121),(R (R Z4720 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4744 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,Z5691,Z1119,Z1119⟩,⟨(R u56 Z2042 56),(R (R Z6894 u74 74) u99 99),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z247,(R (R Z4965 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5962,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2276 107),(R Z7739 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3380⟩,⟨⟨Z620,Z5294,Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z6268 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2516 57),Z3712⟩,⟨⟨(R u65 Z854 65),(R Z5458 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z6632 u99 99),Z1879,Z1879⟩,Z2766,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4789 u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),(R Z5739 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z7093 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z5020 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1536 126),Z6020,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2330,(R Z7798 u99 99),Z2330,Z2330⟩,Z3452⟩,⟨⟨Z652,(R (R (R Z5326 u63 63) u90 90) u127 127),Z652,Z652⟩,⟨Z1739,Z6404,Z1739,Z1739⟩,Z2619,Z3763⟩,⟨⟨(R u20 Z922 20),(R (R Z5505 u63 63) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1920,Z6710,Z1920,Z1920⟩,(R u126 Z2806 126),Z4342⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4839 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),(R (R Z5785 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R (R Z7155 u74 74) u99 99),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5201 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,Z6080,Z1591,Z1591⟩,(R u126 Z2393 126),Z3570⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z6480,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u20 Z2675 20),Z3829⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z5562,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1960,(R Z6757 u99 99),Z1960,Z1960⟩,(R (R u56 Z2899 56) u64 64),(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1373,(R Z5853 u114 114),Z1373,Z1373⟩,⟨Z2242,(R Z7523 u28 28),Z2242,Z2242⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z515 u43 43),Z5247,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6168 u74 74),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R (R Z2475 u46 46) u64 64),Z3635⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z5408 u90 90),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1836,(R Z6562 u28 28),Z1836,Z1836⟩,(R (R Z2717 u84 84) u120 120),Z3876⟩,⟨⟨Z1070,Z5634,Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2951 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z5700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2050 56),(R Z6899 u74 74),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3018⟩,⟨⟨Z270,(R (R Z4978 u63 63) u127 127),Z270,Z270⟩,⟨(R Z1469 u30 30),Z5976,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,(R Z7744 u28 28),Z2285,Z2285⟩,Z3386⟩,⟨⟨Z629,(R (R (R Z5302 u63 63) u114 114) u127 127),Z629,Z629⟩,⟨(R u65 Z1704 65),Z6284,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2548 121),Z3735⟩,⟨⟨(R u20 Z875 20),(R Z5467 u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1895,(R Z6646 u99 99),Z1895,Z1895⟩,Z2771,Z4062⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4795 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1210 88),(R (R Z5746 u63 63) u127 127),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2115 121),(R (R Z7128 u28 28) u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3117⟩,⟨⟨(R u71 Z327 71),Z5040,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,(R Z6030 u74 74),Z1553,Z1553⟩,⟨Z2342,Z7810,Z2342,Z2342⟩,Z3501⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5335 u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1751,Z6428,Z1751,Z1751⟩,Z2630,Z3780⟩,⟨⟨Z958,Z5519,Z958,Z958⟩,⟨Z1924,(R Z6724 u99 99),Z1924,Z1924⟩,(R u56 Z2826 56),Z4356⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4849 u76 76),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5827 u63 63) u114 114) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2185 u74 74),(R Z7168 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u127 127),Z6100,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2423 u43 43),Z3591⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5380 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1821,(R Z6534 u28 28),Z1821,Z1821⟩,Z2680,Z3858⟩,⟨⟨Z1046,(R Z5573 u114 114),Z1046,Z1046⟩,⟨Z1965,Z6804,Z1965,Z1965⟩,(R u57 Z2939 57),(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4900 u63 63) u76 76) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1388,Z1388⟩,⟨Z2256,(R Z7529 u28 28),Z2256,Z2256⟩,Z3321⟩,⟨⟨(R u107 Z538 107),(R Z5262 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u80 Z1644 80),(R Z6196 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u80 Z2487 80),Z3647⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1856,(R Z6576 u99 99),Z1856,Z1856⟩,Z2732,Z3881⟩,⟨⟨Z1075,(R (R Z5652 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u7 Z1996 7),(R Z6865 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2955 121),(R Z4688 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4776 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z5710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z6999 u28 28),Z2061,Z2061⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z292,Z5000,Z292,Z292⟩,⟨Z1487,(R Z5992 u28 28),Z1487,Z1487⟩,⟨Z2310,(R (R Z7750 u28 28) u99 99),Z2310,Z2310⟩,Z3415⟩,⟨⟨Z638,(R (R Z5309 u63 63) u127 127),Z638,Z638⟩,⟨Z1720,Z6370,Z1720,Z1720⟩,Z2561,Z3741⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5488 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,Z6664,Z1902,Z1902⟩,(R u62 Z2780 62),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4809 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R Z5767 u63 63) u127 127),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7133 u28 28) u74 74),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3124⟩,⟨⟨(R u71 Z331 71),(R (R Z5050 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1577 u63 63),Z6047,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2377 126),Z3521⟩,⟨⟨Z687,(R Z5342 u90 90),Z687,Z687⟩,⟨Z1760,Z6442,Z1760,Z1760⟩,(R Z2660 u99 99),Z3803⟩,⟨⟨(R Z968 u84 84),Z5530,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z6740 u74 74),Z1937,Z1937⟩,(R (R Z2872 u120 120) u127 127),Z4374⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4862 u76 76) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1352,(R (R Z5834 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u107 Z2219 107),(R (R Z7250 u28 28) u99 99),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u126 Z3204 126)⟩,⟨⟨Z453,(R Z5216 u114 114),Z453,Z453⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z6130 u28 28) u74 74),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2431,Z3615⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R (R Z6544 u28 28) u99 99),Z1825,Z1825⟩,(R u56 (R u20 Z2684 20) 56),Z3862⟩,⟨⟨Z1053,(R (R Z5580 u63 63) u127 127),Z1053,Z1053⟩,⟨Z1971,(R Z6840 u28 28),Z1971,Z1971⟩,(R u57 Z2943 57),Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1392,(R (R Z5871 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2260,(R (R Z7590 u28 28) u99 99),Z2260,Z2260⟩,Z3335⟩,⟨⟨Z555,(R Z5271 u114 114),Z555,Z555⟩,⟨(R u80 Z1651 80),Z6224,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u80 Z2495 80),Z3663⟩,⟨⟨(R u1 Z830 1),Z5426,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1862,Z6600,Z1862,Z1862⟩,Z2746,(R Z3974 u76 76)⟩,⟨⟨(R Z1101 u30 30),Z5661,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6884 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2959 121),(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4782 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5732 u114 114),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z7043 u28 28) u74 74),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z296 u72 72),(R (R Z5011 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1497,(R Z6004 u99 99),Z1497,Z1497⟩,⟨(R Z2320 u46 46),(R Z7759 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3427⟩,⟨⟨Z647,(R Z5317 u90 90),Z647,Z647⟩,⟨Z1729,Z6382,Z1729,Z1729⟩,Z2584,Z3759⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5495 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1911,Z6682,Z1911,Z1911⟩,(R u62 (R u56 Z2787 56) 62),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4827 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),(R Z5777 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z7148 u74 74),Z2136,Z2136⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z338 7),(R Z5194 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1581,(R Z6062 u28 28),Z1581,Z1581⟩,(R u126 Z2386 126),Z3563⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u114 114),Z6464,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u56 Z2667 56),Z3818⟩,⟨⟨(R u20 Z980 20),(R (R Z5541 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1954,(R Z6745 u74 74),Z1954,Z1954⟩,(R (R Z2876 u120 120) u127 127),Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4877 u76 76) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5841 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2238 107),(R Z7354 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3208 126)⟩,⟨⟨Z462,Z5231,Z462,Z462⟩,⟨(R u80 Z1635 80),(R Z6148 u74 74),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u107 Z2440 107),Z3619⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1830,(R Z6554 u28 28),Z1830,Z1830⟩,(R (R Z2713 u114 114) u120 120),Z3868⟩,⟨⟨Z1060,(R (R Z5607 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1977,(R Z6844 u28 28),Z1977,Z1977⟩,(R u57 Z2947 57),(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4946 u90 90) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5930,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2270 107),Z7625,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3351⟩,⟨⟨Z606,Z5288,Z606,Z606⟩,⟨(R u1 Z1666 1),Z6248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2501,Z3689⟩,⟨⟨(R u65 Z847 65),(R (R Z5442 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u99 99),Z6616,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2757,(R Z3990 u76 76)⟩,⟨⟨Z1112,(R (R Z5671 u63 63) u127 127),Z1112,Z1112⟩,⟨(R Z2024 u99 99),(R Z6889 u74 74),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u121 Z2963 121),(R (R Z4730 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4745 u76 76) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,(R (R Z5692 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R Z6896 u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z267,Z4969,Z267,Z267⟩,⟨Z1447,Z5964,Z1447,Z1447⟩,⟨Z2279,(R (R Z7741 u28 28) u99 99),Z2279,Z2279⟩,Z3382⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨(R u65 Z1694 65),Z6272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2518 57),Z3713⟩,⟨⟨(R u65 Z856 65),Z5460,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z6636 u99 99),Z1888,Z1888⟩,Z2767,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4791 u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),(R Z5741 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z324 71),Z5034,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1541 126),Z6022,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,(R Z7799 u99 99),Z2334,Z2334⟩,Z3454⟩,⟨⟨Z657,(R Z5329 u90 90),Z657,Z657⟩,⟨Z1740,(R Z6412 u28 28),Z1740,Z1740⟩,Z2620,Z3775⟩,⟨⟨(R u20 Z926 20),(R (R Z5508 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1921,Z6712,Z1921,Z1921⟩,(R u126 Z2807 126),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4842 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),(R (R Z5788 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R (R Z7156 u74 74) u99 99),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5202 u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1601 u127 127),Z6084,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u126 Z2394 126),Z3572⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5374 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,(R u56 Z2677 56),Z3830⟩,⟨⟨Z1023,Z5564,Z1023,Z1023⟩,⟨Z1961,(R Z6772 u99 99),Z1961,Z1961⟩,(R (R u56 (R Z2900 u24 24) 56) u64 64),Z4494⟩⟩,⟨⟨⟨Z163,(R (R Z4889 u76 76) u114 114),Z163,Z163⟩,⟨Z1375,(R Z5855 u114 114),Z1375,Z1375⟩,⟨Z2253,(R (R Z7524 u28 28) u99 99),Z2253,Z2253⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z519 u43 43),Z5251,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u88 Z1641 88),Z6172,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3642⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R Z5410 u90 90),(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1837,(R Z6563 u28 28),Z1837,Z1837⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z3877⟩,⟨⟨Z1072,(R Z5641 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z6859,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2952 121),(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4768 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z6900 u74 74),Z2052,Z2052⟩,(R u57 Z3020 57)⟩,⟨⟨Z271,Z4981,Z271,Z271⟩,⟨(R Z1470 u30 30),Z5980,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2294 u76 76),(R Z7745 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3390⟩,⟨⟨Z631,Z5305,Z631,Z631⟩,⟨(R Z1706 u99 99),Z6288,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2550 121),Z3737⟩,⟨⟨(R u20 Z877 20),Z5469,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,(R Z6652 u99 99),Z1897,Z1897⟩,Z2772,Z4082⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4797 u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z5748,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R u121 Z2117 121),(R (R Z7129 u28 28) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3118⟩,⟨⟨(R u71 Z328 71),(R Z5045 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1554,(R Z6032 u74 74),Z1554,Z1554⟩,⟨Z2344,(R Z7823 u99 99),Z2344,Z2344⟩,Z3505⟩,⟨⟨(R u80 Z680 80),(R Z5338 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1753,Z6432,Z1753,Z1753⟩,Z2632,Z3782⟩,⟨⟨Z961,(R (R Z5520 u63 63) u127 127),Z961,Z961⟩,⟨Z1925,(R Z6734 u74 74),Z1925,Z1925⟩,(R Z2851 u63 63),Z4362⟩⟩,⟨⟨⟨Z88,(R Z4852 u76 76),Z88,Z88⟩,⟨(R Z1312 u28 28),Z5828,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2186 u74 74),(R Z7205 u28 28),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z436 u74 74),Z5211,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1605 u127 127),(R Z6108 u74 74),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2427 u43 43) u63 63),Z3610⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z6536 u28 28),Z1822,Z1822⟩,(R u20 Z2681 20),Z3859⟩,⟨⟨Z1047,(R Z5575 u114 114),Z1047,Z1047⟩,⟨Z1966,(R Z6808 u28 28),Z1966,Z1966⟩,(R u57 Z2940 57),Z4558⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1389,Z1389⟩,⟨Z2257,Z7544,Z2257,Z2257⟩,Z3322⟩,⟨⟨(R Z540 u76 76),Z5266,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6200,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u80 Z2489 80),Z3649⟩,⟨⟨(R u1 Z817 1),Z5420,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z6580,Z1859,Z1859⟩,Z2735,Z3927⟩,⟨⟨Z1076,Z5653,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z6867 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2956 121),(R (R (R Z4690 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4777 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1149 7),(R Z5711 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,(R Z7017 u99 99),Z2067,Z2067⟩,(R u121 Z3048 121)⟩,⟨⟨Z293,(R (R Z5001 u63 63) u127 127),Z293,Z293⟩,⟨Z1490,Z5996,Z1490,Z1490⟩,⟨Z2313,(R (R Z7752 u28 28) u99 99),Z2313,Z2313⟩,Z3422⟩,⟨⟨Z641,(R (R Z5312 u63 63) u127 127),Z641,Z641⟩,⟨Z1723,(R Z6374 u99 99),Z1723,Z1723⟩,Z2579,Z3752⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5490,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1903,Z6666,Z1903,Z1903⟩,(R u62 Z2781 62),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z5768 u114 114),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7135 u28 28) u74 74),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z5053 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1578 u63 63),Z6048,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u126 Z2380 126),Z3524⟩,⟨⟨(R u80 Z692 80),(R Z5350 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1761 u114 114),Z6448,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R Z2663 u99 99),Z3805⟩,⟨⟨Z969,(R (R Z5531 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1945 u46 46),(R (R Z6741 u74 74) u99 99),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z2873 u120 120) u127 127),Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,(R (R Z5837 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2222 107),(R Z7252 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z455,Z5218,Z455,Z455⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z6132 u28 28) u74 74),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u107 Z2432 107),Z3616⟩,⟨⟨(R u71 Z749 71),(R (R Z5397 u90 90) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,(R Z6548 u28 28),Z1827,Z1827⟩,(R u56 (R u20 Z2685 20) 56),Z3863⟩,⟨⟨Z1054,(R (R Z5583 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1974,(R (R Z6841 u28 28) u99 99),Z1974,Z1974⟩,(R u57 Z2944 57),(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4936 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1393,Z5890,Z1393,Z1393⟩,⟨Z2261,(R Z7592 u28 28),Z2261,Z2261⟩,Z3337⟩,⟨⟨Z561,Z5273,Z561,Z561⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6232,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R u80 Z2498 80),Z3665⟩,⟨⟨(R u65 Z840 65),Z5427,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1863,(R Z6604 u99 99),Z1863,Z1863⟩,Z2749,(R Z3976 u76 76)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R (R Z5662 u63 63) u127 127),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u71 Z2018 71),(R Z6885 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2960 121),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5736,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z7085 u28 28) u74 74),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3071⟩,⟨⟨(R Z297 u72 72),(R Z5015 u114 114),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1498,Z6008,Z1498,Z1498⟩,⟨Z2323,(R Z7761 u28 28),Z2323,Z2323⟩,Z3433⟩,⟨⟨Z649,(R Z5319 u90 90),Z649,Z649⟩,⟨Z1732,Z6392,Z1732,Z1732⟩,Z2585,Z3760⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5497 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1914,Z6688,Z1914,Z1914⟩,(R u62 Z2789 62),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4828 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z7149 u74 74),Z2151,Z2151⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z5197 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1582,Z6068,Z1582,Z1582⟩,(R u126 Z2388 126),Z3564⟩,⟨⟨(R u7 Z720 7),(R Z5363 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),(R Z6468 u99 99),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u56 Z2671 56),Z3823⟩,⟨⟨(R u20 Z986 20),(R Z5545 u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,(R Z6746 u74 74),Z1955,Z1955⟩,(R Z2877 u127 127),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4881 u76 76),Z141,Z141⟩,⟨Z1369,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1369,Z1369⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z7360 u28 28),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,(R u126 Z3209 126)⟩,⟨⟨Z496,Z5233,Z496,Z496⟩,⟨(R u88 Z1637 88),(R Z6155 u74 74),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R Z2451 u127 127),Z3620⟩,⟨⟨(R u80 Z800 80),(R (R Z5403 u90 90) u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1831,(R Z6555 u28 28),Z1831,Z1831⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z3873⟩,⟨⟨Z1062,Z5615,Z1062,Z1062⟩,⟨(R u7 Z1981 7),(R Z6845 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2948 57),(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5947,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2271 107),(R Z7650 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3372⟩,⟨⟨Z609,Z5290,Z609,Z609⟩,⟨(R u1 Z1669 1),(R Z6256 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2507,Z3691⟩,⟨⟨(R u65 Z849 65),Z5450,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1869 u99 99),Z6620,(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2758,(R Z4002 u76 76)⟩,⟨⟨(R u88 Z1113 88),Z5685,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2030,(R (R Z6891 u28 28) u74 74),Z2030,Z2030⟩,(R u121 Z2964 121),(R Z4737 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4747 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1127,(R Z5696 u114 114),Z1127,Z1127⟩,⟨(R u56 Z2047 56),(R Z6897 u74 74),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z268,Z4971,Z268,Z268⟩,⟨Z1461,Z5966,Z1461,Z1461⟩,⟨Z2280,(R Z7742 u28 28),Z2280,Z2280⟩,Z3384⟩,⟨⟨Z625,(R (R Z5297 u63 63) u127 127),Z625,Z625⟩,⟨(R u65 Z1695 65),Z6276,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2544 121),Z3715⟩,⟨⟨Z859,(R (R Z5463 u63 63) u127 127),Z859,Z859⟩,⟨Z1893,(R Z6640 u99 99),Z1893,Z1893⟩,Z2769,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4792 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R Z7102 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3105⟩,⟨⟨(R u71 Z325 71),(R Z5036 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1542 126),Z6024,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2336,(R Z7801 u99 99),Z2336,Z2336⟩,Z3456⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5330 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1743,Z6416,Z1743,Z1743⟩,Z2623,Z3776⟩,⟨⟨Z943,Z5511,Z943,Z943⟩,⟨Z1922,(R Z6713 u74 74),Z1922,Z1922⟩,(R u126 Z2818 126),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4843 u76 76) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1282 u90 90),Z5819,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2173,(R Z7163 u74 74),Z2173,Z2173⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z427 65),(R Z5203 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1602 u127 127),Z6092,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2401,Z3579⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5375 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1819,Z6486,Z1819,Z1819⟩,(R u56 Z2678 56),Z3833⟩,⟨⟨Z1032,(R (R Z5565 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1962,(R Z6796 u28 28),Z1962,Z1962⟩,(R (R u56 (R Z2904 u24 24) 56) u64 64),Z4496⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4892 u76 76) u114 114),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1381,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1381,Z1381⟩,⟨Z2254,(R Z7525 u28 28),Z2254,Z2254⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u107 Z532 107),(R (R Z5257 u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u80 Z1642 80),Z6188,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3644⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1844,(R Z6566 u28 28),Z1844,Z1844⟩,Z2719,Z3878⟩,⟨⟨Z1073,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z6861,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2953 121),(R Z4674 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4773 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),(R (R Z5704 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,(R Z6907 u28 28),Z2057,Z2057⟩,(R u57 Z3022 57)⟩,⟨⟨Z290,Z4989,Z290,Z290⟩,⟨(R Z1472 u30 30),Z5984,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z7746 u28 28),Z2295,Z2295⟩,Z3412⟩,⟨⟨Z632,(R (R Z5306 u63 63) u127 127),Z632,Z632⟩,⟨Z1712,Z6292,Z1712,Z1712⟩,(R u121 Z2551 121),Z3738⟩,⟨⟨(R u20 Z879 20),(R (R Z5472 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1899,Z6656,Z1899,Z1899⟩,(R u62 (R u56 Z2774 56) 62),Z4084⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R Z5749 u63 63) u127 127),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R u121 Z2119 121),(R (R (R Z7130 u28 28) u74 74) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3119⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1564,Z6040,Z1564,Z1564⟩,⟨Z2345,(R Z7825 u99 99),Z2345,Z2345⟩,Z3512⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1756,Z6436,Z1756,Z1756⟩,Z2643,Z3783⟩,⟨⟨(R Z964 u84 84),Z5524,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1927,(R Z6735 u74 74),Z1927,Z1927⟩,Z2863,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4853 u76 76) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5831 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2187 u74 74),(R Z7217 u28 28),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u126 Z3201 126)⟩,⟨⟨Z444,Z5214,Z444,Z444⟩,⟨Z1606,(R Z6114 u74 74),Z1606,Z1606⟩,(R u107 Z2428 107),Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5393 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z6538 u28 28),Z1823,Z1823⟩,(R u20 Z2682 20),Z3860⟩,⟨⟨Z1049,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1049,Z1049⟩,⟨Z1968,Z6813,Z1968,Z1968⟩,(R u57 Z2941 57),Z4562⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4921 u90 90),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1390,(R (R Z5865 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2258,Z7559,Z2258,Z2258⟩,Z3326⟩,⟨⟨Z548,(R (R Z5267 u63 63) u127 127),Z548,Z548⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6208 u99 99),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u80 Z2490 80),Z3651⟩,⟨⟨(R u1 Z823 1),Z5423,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,Z6584,Z1860,Z1860⟩,Z2740,Z3931⟩,⟨⟨Z1082,Z5656,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6874,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2957 121),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4778 u76 76) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5715,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2078 u72 72),(R Z7039 u74 74),(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z294 u72 72),(R Z5006 u114 114),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1495,Z6000,Z1495,Z1495⟩,⟨(R Z2316 u46 46),(R (R Z7753 u28 28) u99 99),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3424⟩,⟨⟨Z644,(R Z5313 u90 90),Z644,Z644⟩,⟨Z1724,(R Z6376 u99 99),Z1724,Z1724⟩,Z2581,Z3754⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5493 u63 63) u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1905,Z6672,Z1905,Z1905⟩,(R u62 (R u56 Z2783 56) 62),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4816 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),(R (R Z5773 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z7145 u74 74) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5056 u63 63) u127 127),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1579 u63 63),Z6052,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2382 126),Z3531⟩,⟨⟨(R Z703 u74 74),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R Z1762 u114 114),(R Z6456 u28 28),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R Z2665 u99 99),Z3806⟩,⟨⟨(R u20 Z973 20),(R Z5536 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1949 u46 46),(R Z6743 u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2874 u120 120),Z4382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1359,(R Z5838 u114 114),Z1359,Z1359⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z7253 u28 28),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,(R u126 Z3206 126)⟩,⟨⟨Z456,(R (R Z5221 u63 63) u127 127),Z456,Z456⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z6136 u74 74),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R u107 Z2434 107),Z3617⟩,⟨⟨(R u71 Z751 71),(R Z5399 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R Z6550 u28 28),Z1828,Z1828⟩,(R u20 Z2686 20),Z3864⟩,⟨⟨Z1056,(R (R Z5586 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1975,(R Z6842 u28 28),Z1975,Z1975⟩,(R u57 Z2945 57),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4942 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1427,Z5902,Z1427,Z1427⟩,⟨Z2262,(R Z7595 u28 28),Z2262,Z2262⟩,Z3339⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5275,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1659,Z6240,Z1659,Z1659⟩,(R u80 Z2499 80),Z3675⟩,⟨⟨(R u65 Z843 65),(R (R Z5430 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1864,Z6611,Z1864,Z1864⟩,Z2752,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u88 Z1103 88),(R Z5666 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u71 Z2019 71),(R Z6887 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121),(R (R Z4718 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4787 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),(R (R Z5737 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7090 u74 74),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R Z3092 u64 64)⟩,⟨⟨Z298,Z5017,Z298,Z298⟩,⟨(R u126 Z1530 126),Z6012,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2325,(R Z7764 u28 28),Z2325,Z2325⟩,Z3443⟩,⟨⟨Z650,(R Z5320 u90 90),Z650,Z650⟩,⟨Z1734,Z6394,Z1734,Z1734⟩,Z2586,Z3761⟩,⟨⟨Z917,(R (R (R Z5498 u63 63) u114 114) u127 127),Z917,Z917⟩,⟨Z1918,Z6700,Z1918,Z1918⟩,(R u62 Z2790 62),Z4322⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),Z5781,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u46 46),(R (R Z7153 u74 74) u99 99),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z387,(R Z5198 u90 90),Z387,Z387⟩,⟨Z1584,Z6071,Z1584,Z1584⟩,(R u126 Z2390 126),Z3566⟩,⟨⟨(R u7 Z722 7),(R (R Z5367 u90 90) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6472,Z1788,Z1788⟩,(R u56 Z2672 56),Z3827⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5549,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1956,Z6751,Z1956,Z1956⟩,(R u56 Z2881 56),Z4474⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1370,(R (R Z5849 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z7491 u28 28),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,(R u126 Z3210 126)⟩,⟨⟨Z499,(R (R Z5234 u63 63) u127 127),Z499,Z499⟩,⟨(R u80 Z1638 80),(R Z6162 u74 74),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2454,Z3632⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R Z5406 u90 90) u114 114),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨Z1833,(R Z6558 u28 28),Z1833,Z1833⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z3874⟩,⟨⟨Z1064,(R (R Z5616 u63 63) u127 127),Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R Z6846 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2949 121),Z4658⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5956,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2273 107),(R (R Z7734 u28 28) u99 99),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3375⟩,⟨⟨Z615,(R (R Z5291 u63 63) u127 127),Z615,Z615⟩,⟨(R u1 Z1672 1),Z6260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2509 57),Z3708⟩,⟨⟨(R u65 Z851 65),(R (R Z5453 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,Z2761,(R Z4010 u76 76)⟩,⟨⟨(R u88 Z1114 88),(R (R Z5686 u63 63) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u56 Z2038 56),(R Z6892 u74 74),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4740 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24491 ok24491)
