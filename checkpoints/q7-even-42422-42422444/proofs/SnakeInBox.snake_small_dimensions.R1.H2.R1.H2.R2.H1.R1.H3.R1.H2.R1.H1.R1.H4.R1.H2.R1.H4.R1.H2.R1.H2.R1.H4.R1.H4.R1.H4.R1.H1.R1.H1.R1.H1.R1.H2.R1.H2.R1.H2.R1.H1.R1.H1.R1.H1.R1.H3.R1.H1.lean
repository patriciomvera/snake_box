import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 127555698294832) (lf 57349)) (node (lf 123156108132508) (lf 954875276826345496) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027736546106338197510) (lf 1035947767908483136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659657) (lf 7453151215494289850380) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 106507) (lf 4295163915) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 8634031075386093895708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472298815690) (lf 9150639022727563657306) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 2007251) (lf 720657310145576980) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 918834384642424884) (lf 1450033) (lf 1450033)) (node (lf 134155184283796) (lf 1103496269055787046) (lf 134155184283796) (lf 134155184283796)) (node (lf 3178761) (lf 720660607338283034) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1053968765970890854) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 9150485880549023481910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 675614716802023432) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 1044928583044513828) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335429) (lf 3539301) (lf 909831590682116158) (lf 1335429)) (node (lf 15235080355) (lf 128657893703704) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 9150503904843137646664) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245347) (lf 720652910756888588) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552835717) (lf 85766202163211) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 123156845461548) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 134699301765128) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 792714904183635988) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 15032909835) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 15032909876) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248486395928) (lf 134705745100848) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3326223) (lf 909828290133966874) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230805) (lf 954857684640038936) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1044925282630533128) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 828755801064947750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 130857454469230) (lf 4630585349)) (node (lf 94569074278532) (lf 954848888547082268) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 999900281742016524) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 1053936877918584843) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 123156845559852) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396576851988690042896) (lf 1103473178103300116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007261) (lf 7453178242589612261398) (lf 2007261) (lf 2007261))) (node (node (lf 819742003734659206) (lf 981901273039798283) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 1117004865827602484) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 134705745281094) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 828753601639006240) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 136347495333912) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 9150485882748046737466) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603345245797105732) (lf 909828288926007304) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3227973) (lf 127555698212902) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3391869) (lf 130857453862980) (lf 581639)) (node (lf 1035927981531652230) (lf 900805692213428252) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 1008926177526235220) (lf 1679437) (lf 1679437)) (node (lf 7449747505) (lf 5903651739295679725588) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473613) (lf 126450682724363) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8634031084182186917932) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1103473179177041956) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 792716003695263766) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1053962166686400523) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552530070) (lf 1117018059967332404) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8265136760400524181660) (lf 5682263782215928414216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227943) (lf 891800693055733792) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1053944574500093976) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 981894675969933376) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012120989734) (lf 8781559980984648679432) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 1044931881982099498) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548869) (lf 3539291) (lf 909823886718697520) (lf 548869)) (node (lf 1335331) (lf 981901273039798296) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 128657893703744) (lf 15503777987) (lf 15503777987)) (node (lf 136355080093924) (lf 1044916486805815308) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155211) (lf 116557561364504) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 9150566931048665137180) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062970472097464460) (lf 1053968771675144294) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 7453223277486374420500) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1026922976333217803) (lf 14161240211) (lf 14161240211)) (node (lf 3288702993) (lf 1026920777309929524) (lf 3288702993) (lf 3288702993)) (node (lf 14966907031) (lf 909820591069544490) (lf 14966907031) (lf 14966907031)) (node (lf 3326217) (lf 6272640667264605274138) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 85766202163224) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1008922876978036790) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490641) (lf 6051252706886319079432) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 7674638258362913259556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3539303) (lf 15570763844) (lf 1597575)) (node (lf 1351717) (lf 1117021358502264856) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 8486457146985404858440) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962059) (lf 1044925282898968588) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918828891447050372) (lf 1116978477548142603) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1351106279510458404) (lf 7822239236948668891180) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 134699301928968) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 936849887495585812) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 116558702747794) (lf 918844284475113544) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550856883) (lf 918844280247222324) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 134704134553680) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 127553684144154) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 1053936877918584856) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732417495893935505438) (lf 954865381221597242) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181459491) (lf 7453232278088559411208) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 7453277330577507614758) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 7674755366246876266558) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1053928081825628188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509478091) (lf 9150620998433449492552) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960551) (lf 7453376395475658784780) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 109955995041799) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 8043681230626878980140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 1103472078725873686) (lf 123709085556937) (lf 123709085556937)) (node (lf 1810621) (lf 720658409657204758) (lf 1810621) (lf 1810621))) (node (node (lf 18143619768329) (lf 123159530078219) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 1035944469373550644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 134705745363024) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 7453250305681208459296) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 981884780365135896) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150539925943575281722) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 7453340364479616499720) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211591) (lf 909818389160558630) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3506557) (lf 127556637098054) (lf 1630343)) (node (lf 3288653833) (lf 1116978477548437532) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 1026943874570682452) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696717360) (lf 7305604288900155785236) (lf 24696717360) (lf 24696717360))) (node (node (lf 5435957257) (lf 128652189450292) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 8486484153190006341676) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1103490771363348516) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 127555698081814) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 125359358771211) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644513974) (lf 7379535399074901999670) (lf 16644513974) (lf 16644513974)) (node (lf 1576312102422429726) (lf 6493920521460625080328) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3408169) (lf 1044946174962384928) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 119852807749656) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1053952271081603136) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 1071984263790706696) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260753) (lf 909820588183814186) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 1044943977012838448) (lf 548875)) (node (lf 2886000675) (lf 1117009263874179096) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 1117019159478976576) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080077512) (lf 6125012663782550487052) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155085) (lf 125353386082328) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8486529180390187106332) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 1103458883646619656) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 7453232284685629177876) (lf 958565) (lf 958565))) (node (node (lf 29139004497941) (lf 109960491499584) (lf 29139004497941) (lf 29139004497941)) (node (lf 532529) (lf 900822184887795764) (lf 532529) (lf 532529)) (node (lf 14899789974) (lf 1103486374122078256) (lf 14899789974) (lf 14899789974)) (node (lf 3260685) (lf 828755800259641370) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 981870486713761816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855787295844221082) (lf 1008926175512969270) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345375905) (lf 7453205256490795139080) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506485) (lf 127555698196516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3457387) (lf 936859785516154954) (lf 1335443)) (node (lf 3557138469) (lf 1008900885000323100) (lf 3557138469) (lf 3557138469)) (node (lf 1044949476249747592) (lf 8412697192288196706376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071986469458690250) (lf 7453250294686092181516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 139271) (lf 94562295316491) (lf 139271) (lf 139271)) (node (lf 1351106279510409228) (lf 9150404810258172526636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410180968632) (lf 909808493555908628) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 123158725189704) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1026930672914726964) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 1103492972131467326) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 1044946174559731738) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 109955995041816) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 1116994970222854202) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 7453250292487068925960) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 8781442903887011250214) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 8781560010671462629438) (lf 10000343173)) (node (lf 6912663591) (lf 7822239228152575868956) (lf 6912663591) (lf 6912663591)) (node (lf 129206509461699) (lf 9150539935839179931724) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449927727) (lf 1044946173620207628) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433735) (lf 116553870114827) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 8633977040986658373676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 1103475377529241626) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248805055) (lf 738672808166719510) (lf 17248805055) (lf 17248805055))) (node (node (lf 48930482233365) (lf 1117009263874179079) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091751) (lf 1026940568519524404) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 134705745477726) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 891813892027105312) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1116992771199516696) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1026943872825851962) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 7453376393276635529224) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 7674755353052736733222) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899086345) (lf 85763786211339) (lf 4899086345) (lf 4899086345)) (node (lf 1400875) (lf 1008916278163341340) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 9150611997831264501844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 6272613642368306118676) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 954863185889493046) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1053965469650599980) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623812) (lf 1103512761596231716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 128657893703691) (lf 120407060603027) (lf 120407060603027)) (node (lf 2031801) (lf 981884780365217846) (lf 2031801) (lf 2031801)) (node (lf 15101321435) (lf 666607517547266056) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 828753601907441700) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732825) (lf 136347495432216) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115941660810297348) (lf 981901273039798336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 909820589123387434) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 1044946176036126768) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1053962166686400536) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1008918480139419720) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 7305604284502109274124) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 85765396856843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 94562295382060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 828759098391920660) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 119855827861568) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879694508) (lf 1116994970222805044) (lf 11879694508) (lf 11879694508)) (node (lf 66526426865689) (lf 1103492971191943216) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7674611231267590848538) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 1116978477548142616) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107373) (lf 1026943872557416502) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005126304) (lf 7305649318299359805448) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522871) (lf 7674755351953225105444) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3342703) (lf 114361558040656) (lf 1089541)) (node (lf 55528894341157) (lf 819740897712701468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1026943873765376072) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 101164465553420) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 123156845395979) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 9150422824656682041388) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 134702523580428) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105581) (lf 909808494495481876) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856673923078) (lf 1026932871938015243) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11363716796102272647188) (lf 981896874993221684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733373595) (lf 134704133701700) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 7453223284083444187168) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939732) (lf 15032811544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 1008916280176607290) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 7453277314084833198088) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 111056580591684) (lf 11074183301)) (node (lf 127005875364007) (lf 7379535384781250838556) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 1035951073288568908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 6124994653782087483412) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 15033491508) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8043735273822407524396) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 1103472079396962336) (lf 6107586579) (lf 6107586579)) (node (lf 17181687998) (lf 747680007421476886) (lf 17181687998) (lf 17181687998))) (node (node (lf 10330573015638421438472) (lf 1026940568519524363) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015642841239) (lf 125359358771252) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 5903588682303826657288) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 127555698163744) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 981886979388424216) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7674755336560062316552) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 8781559997477323096102) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960357789828) (lf 9328558104) (lf 109960357789828) (lf 109960357789828)) (node (lf 58827831861283) (lf 9150503880653881835548) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849485) (lf 1053965472737607770) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 720657308803399700) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1035927979182309430) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 9150638997438796218412) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486509076) (lf 134702523793446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3482023) (lf 936831191771381782) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 1035953265466703883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 7822320307239519846454) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 747687704002871332) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 1026930672914726936) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027628456416746422278) (lf 1053958868151468096) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071984270166999206) (lf 828743704692031500) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3227993) (lf 101166881472560) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7453340386469849055280) (lf 90117)) (node (lf 123156108132508) (lf 981896874993221656) (lf 123156108132508) (lf 123156108132508)) (node (lf 13490512067) (lf 1117012562409111616) (lf 13490512067) (lf 13490512067)) (node (lf 136904835915977) (lf 7674512144379207122956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 109960223064088) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 9150539909450900865052) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769868) (lf 1035953273654001764) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007219) (lf 1044923084412551188) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 123157785034759) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 954863182198259764) (lf 4362477615) (lf 4362477615)) (node (lf 14967005383) (lf 134701315194918) (lf 14967005383) (lf 14967005383)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 1117021358502264843) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 1008918478931460150) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827023) (lf 5903651732698609958920) (lf 1827023) (lf 1827023)) (node (lf 3457325) (lf 828759099465662500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3359079) (lf 111063023042628) (lf 1597573)) (node (lf 12013887651) (lf 136354475212824) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 8043735289215570313288) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245323) (lf 7305631306099873546252) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552966797) (lf 954848888546885643) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 1035922479140732972) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1103490769484300296) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1044931880505704468) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 125351036977163) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 125351036977204) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601361141784) (lf 1103512762401538096) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178773) (lf 127555698114586) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 981879282806915096) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 9150611981338590085174) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 828753600028393480) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7453250308979743342630) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 909831583300091966) (lf 1409392645)) (node (lf 125355869642914) (lf 981870486713958428) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 8634103157169387765832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 127555697999884) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 1116987273641295883) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 1026915279751872556) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 1103478675661520916) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007229) (lf 828750302432985110) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 981901276328181844) (lf 18143619768341) (lf 18143619768341)) (node (lf 65425170161703) (lf 981901273039798324) (lf 65425170161703) (lf 65425170161703)) (node (lf 999920078253867210) (lf 1103512763877933126) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7453232291282698944544) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 900819985864507416) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 1008918479199895610) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603345245797105700) (lf 936849886690279432) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3260741) (lf 1071957877524906022) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3416479) (lf 909835982286176326) (lf 1122439)) (node (lf 8486322024707295297670) (lf 954848888547180572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8412697198885266473044) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696963152) (lf 6272586620770541846548) (lf 24696963152) (lf 24696963152))) (node (node (lf 5435957261) (lf 126453166161972) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 1103478676735262756) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 909828289865531414) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 1117012562409111563) (lf 50031738707987) (lf 50031738707987)) (node (lf 828762948696850582) (lf 1053968763756265524) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7674755349754201849888) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 1116994970222805016) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 123158724673600) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 936823495189987336) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178833) (lf 909828291207708714) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155655) (lf 3162463) (lf 96762929381424) (lf 155655)) (node (lf 2617548835) (lf 123159530078232) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 136354475212864) (lf 15503843527) (lf 15503843527)) (node (lf 128108541542600) (lf 8781316788803793485836) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1269899) (lf 119852807421963) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 1026943870812586012) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472298815628) (lf 1117019166458445926) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 134155586912434) (lf 7674584206371291693076) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7748434236364146507923) (lf 1035930175722176523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401453) (lf 1035927976698888244) (lf 401453) (lf 401453)) (node (lf 14899888326) (lf 1103492970789290026) (lf 14899888326) (lf 14899888326)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 900805692213133336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025113761) (lf 6125039683181291503624) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391797) (lf 792723700276658212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3359083) (lf 130854232637508) (lf 1204363)) (node (lf 3557072931) (lf 774704901304713244) (lf 3557072931) (lf 3557072931)) (node (lf 128106595147913) (lf 8634031099575349706824) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962027) (lf 828753600296828940) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918828892453707914) (lf 1116978478823964700) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11068262641749675245580) (lf 8043600165833586163756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893198023) (lf 134705744773128) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 101165002588180) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 116558232961156) (lf 954873077803057159) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388643) (lf 954873077803057204) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 16443179096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326229) (lf 7674737332057157451802) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682645) (lf 1116987273641295896) (lf 121506840682645) (lf 121506840682645)) (node (lf 11732417495893667069982) (lf 981886979388473402) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 7674593206973476683784) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7674638259462424887334) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 909831584239665214) (lf 4630683653)) (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 9150639012831959007304) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960527) (lf 7674737324360576057356) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 109955995041803) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 1008916279237083180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791199944) (lf 1103478675795738646) (lf 114912791199944) (lf 114912791199944)) (node (lf 1153055660864929980) (lf 1044923084546768918) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 48930482233367) (lf 1026937269984591883) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091763) (lf 1053958868151468084) (lf 105015777091763) (lf 105015777091763)) (node (lf 999919527894007962) (lf 1103512764549021776) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 7453277327278972731424) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 123157516566552) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1008926175781404730) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 891787497708224520) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 91265371242534) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1071967769371279434) (lf 1122313)) (node (lf 3288637449) (lf 7527172387765978988572) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920104516) (lf 1035951073825439828) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974965) (lf 7453178241490100633620) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 136347495333899) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1103492970386636836) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7453340372176197894166) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 126458870685798) (lf 102815008792731) (lf 102815008792731)) (node (lf 16644513974) (lf 7822257256844736544822) (lf 16644513974) (lf 16644513974)) (node (lf 192420910841886) (lf 828743704423596040) (lf 192420910841886) (lf 192420910841886)) (node (lf 3424553) (lf 8781559994178788212768) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104918) (lf 15032909848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505150469) (lf 1117002666804314176) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777063) (lf 5534689831825006821388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 127554757885994) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 7674755358550294872112) (lf 286739)) (node (lf 3422871587) (lf 123159932780568) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 1117021358502264896) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 128649974185995) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 9150611967044938924060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 1103463281693196296) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 7674593213570546450452) (lf 958549) (lf 958549))) (node (node (lf 46731190542357) (lf 112155286831115) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477585) (lf 954865381221548084) (lf 4362477585) (lf 4362477585)) (node (lf 122059885166742) (lf 134701986119728) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293453) (lf 765696603612069914) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 123155771523096) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855787295844155546) (lf 8412697182392592056374) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1153045214564942032) (lf 7674566185375712411656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 7453340379872779288612) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3506539) (lf 111063023157322) (lf 1597587)) (node (lf 6778363941) (lf 8412490002516081475612) (lf 6778363941) (lf 6778363941)) (node (lf 127556839325832) (lf 8486484168583169130568) (lf 127556839325832) (lf 127556839325832)) (node (lf 1071986469458690218) (lf 1044928581433901068) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253969) (lf 918828887084204043) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 7379535393577343860780) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1103473177566429196) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 936830091722784788) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84022336846697872777953286) (lf 123158724673547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 837769598262853778) (lf 1035937872303685684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765570287405265141786) (lf 1103496270666399806) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 6125057710773940551712) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 112155286732824) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325111) (lf 7527172404258653405242) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 855785095410728998) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 936857579513495620) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1008926176989364300) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503516619794991923246) (lf 8781559983183671934988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 116557561364532) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 9150485875051465343020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 909811794976522266) (lf 1728595) (lf 1728595)) (node (lf 16040845503) (lf 828753600967917590) (lf 16040845503) (lf 16040845503))) (node (node (lf 48929945329673) (lf 1117009263874179083) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 1035947767908483124) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 134706148212846) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 909828290536620064) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 900822184887795736) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1035951072080609338) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 7674737322161552801800) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408201) (lf 909818390100131878) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899151881) (lf 85771235328024) (lf 4899151881) (lf 4899151881)) (node (lf 32438613270563) (lf 8412616103305648078876) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301387) (lf 9150639019429028773972) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 981884780365135883) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1117015864433901612) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623764) (lf 792724801734443046) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3350935) (lf 909809594007109654) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 136354475335800) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1035927976698970166) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1044916486537379848) (lf 1843423) (lf 1843423)) (node (lf 3195179) (lf 7305658340891777351716) (lf 3195179) (lf 3195179))) (node (node (lf 35736342700049) (lf 954873077803057176) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926681115943860034904068) (lf 123159530078272) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 8191264189316566958122) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 8781560002974881234992) (lf 1106053)) (node (lf 15235063971) (lf 1117012562409111576) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 8412634141893413404744) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 7453178237092054122508) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017453136196747268) (lf 85771235524636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913991695749628042) (lf 900814488306352172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 1103475376321282056) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 792714902841458708) (lf 2007253) (lf 2007253))) (node (node (lf 83417800140907063963435012) (lf 119852807749643) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450158) (lf 109955995140148) (lf 1450158) (lf 1450158)) (node (lf 66526426767385) (lf 1103496269726875696) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 765696604954247194) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682651) (lf 94561490010136) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107357) (lf 1035951071812173878) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564843680) (lf 7453223270889304653832) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359035) (lf 936838888352776228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3375473) (lf 127557308973136) (lf 872488965)) (node (lf 55528894275589) (lf 85766202359836) (lf 55528894275589) (lf 55528894275589)) (node (lf 50033081294923) (lf 1035951073020133448) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726117) (lf 909828289194442764) (lf 15906726117) (lf 15906726117))) (node (node (lf 385035) (lf 1026915279751708683) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 900814488306450476) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448841) (lf 1103492968776024076) (lf 5436448841) (lf 5436448841)) (node (lf 2105565) (lf 8191264177221939052564) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856606773254) (lf 1053954470104891403) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 123158993141812) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 16443572292) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 7674584212968361459744) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 125351036878872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 8412616119798322495546) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 7674638242969750470664) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3187075) (lf 127556905418820) (lf 73735)) (node (lf 819750800901554310) (lf 1008908581581832220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 1053965471798083660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911055) (lf 828744804740546580) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837191354269830) (lf 15032811531) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 4228259887) (lf 1008922876306948140) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 1103478676466827296) (lf 1745107) (lf 1745107)) (node (lf 15973728446) (lf 7453250300183650320406) (lf 15973728446) (lf 15973728446))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 126458870415412) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 828739306377019400) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 7453340377673756033056) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 123157785034776) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 9150639005135377612858) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 909801897425715208) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 936839987864404006) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109960357789828) (lf 100064886702104) (lf 109960357789828) (lf 109960357789828)) (node (lf 90067113590792198824411146) (lf 8043735265026314502172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 1117015867520909402) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 7305631310497920057364) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 102258876825611) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 837769590141796404) (lf 16040452263) (lf 16040452263)) (node (lf 134155184283858) (lf 134701315031078) (lf 134155184283858) (lf 134155184283858)) (node (lf 3514795) (lf 127553415872534) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 1053967664244621323) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629418) (lf 8043681236124437119030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1827035) (lf 6493929528659879837704) (lf 1827035) (lf 1827035)) (node (lf 3326251) (lf 1044926384021225508) (lf 3326251) (lf 3326251))) (node (node (lf 10625612834976808763408) (lf 1035937872303685656) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217785703672605851654) (lf 1117009263874179136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1044962122311188646) (lf 7010429357724455305228) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3277145) (lf 909828291610361904) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7674701315354766327856) (lf 155653)) (node (lf 15033704606) (lf 123158993141784) (lf 15033704606) (lf 15033704606)) (node (lf 13893181639) (lf 125359358771264) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 666609716570521612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 352267) (lf 112155286503435) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 1008926173768138780) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062963875027697804) (lf 1053967672163516516) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 6125057704176870785044) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 123157785665594) (lf 14161207443) (lf 14161207443)) (node (lf 4362477615) (lf 981884780365135924) (lf 4362477615) (lf 4362477615)) (node (lf 14967005335) (lf 134705745018918) (lf 14967005335) (lf 14967005335)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 774704900767711256) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 9150503894947532996662) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826975) (lf 6272586614173472079880) (lf 1826975) (lf 1826975)) (node (lf 3506477) (lf 7305703376888051138596) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204359) (lf 3408231) (lf 114361557975108) (lf 1204359)) (node (lf 15235113123) (lf 1053967664244621336) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 1008922878185996360) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407546245291) (lf 7453205258689818394636) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 1116987273641361452) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1103492968507588616) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 855785094202769428) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85771907383428) (lf 128649974513675) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557187603) (lf 126450682822708) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 16443179076) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7453340374375221149722) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230797) (lf 123156845395992) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244527) (lf 9150639002936354357302) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 747672309497905160) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 828759099599880230) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 127556100063294) (lf 2483134469)) (node (lf 1026915284114751620) (lf 123155771719708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 9150611991234194735176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 7453340366678639755276) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 1116987274916986924) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 1116987273641459756) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 134702523645972) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941725) (lf 7453205264187376533526) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 123159530078215) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 123159530078260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 936859781019861066) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 7674593220167616217120) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 918834384642424856) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 9150503897146556252218) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604253569890156580) (lf 101164197281800) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342661) (lf 7453340380972290916390) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3441021) (lf 936857580050448454) (lf 1237127)) (node (lf 3288653861) (lf 123155771818012) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921869) (lf 8486484175180238897236) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696963120) (lf 828747003763834900) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214731785) (lf 128651921014836) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1008926174841880620) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 134702523777060) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 936849887629803542) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 1117019159478976564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 192420910940238) (lf 6051198663690790535176) (lf 192420910940238) (lf 192420910940238)) (node (lf 3309863) (lf 909815091565248544) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 109955995140120) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 1026930672914726976) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 1044949471886704648) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211601) (lf 127555698245674) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3211615) (lf 7453376415266868084784) (lf 155659)) (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1035953265466703936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 6272568601973985820684) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 119856096296984) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 1053965468576858140) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 1117021365481701482) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 6494001592850987663380) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1035930178205564986) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 1116992771199516724) (lf 4362477613) (lf 4362477613)) (node (lf 14899888278) (lf 101166881873968) (lf 14899888278) (lf 14899888278)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 918820090991050776) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 8634031089679745056822) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490593) (lf 6493974564656153624584) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424565) (lf 1044931881579446308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3391851) (lf 909835988728627270) (lf 1335435)) (node (lf 29140078338083) (lf 6715389547731715719196) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035209) (lf 9150539933640156676168) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 7453232280287582666764) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 94561490010123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 1008906383632285740) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1103512759717183496) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185273) (lf 127555698065428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848892909928580) (lf 954873077803057163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 981894675969933364) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 16443572408) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 7674755346455666966554) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638221) (lf 100059182432280) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732412989545260630046) (lf 123157785083962) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 747672310840082440) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 792724799788285990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 8191264200311683235902) (lf 4630814725)) (node (lf 1368103) (lf 6863008536317934354460) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 8043735291414593568844) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960495) (lf 7674755338759085572108) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695883) (lf 109960491499572) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 8412616112101741101100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329751244) (lf 1103492969447112726) (lf 123159329751244) (lf 123159329751244)) (node (lf 17248936159) (lf 7453223278585886048278) (lf 17248936159) (lf 17248936159))) (node (node (lf 48929945346057) (lf 1035944469373550603) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 1117009263874179124) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 16443572312) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 855785095008075808) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 1035927976698888216) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8412697184591615311930) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 936823494653018120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 7453376409769309945894) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 127557308186704) (lf 1677860873)) (node (lf 162730942447652) (lf 7822320292945868685340) (lf 162730942447652) (lf 162730942447652)) (node (lf 12248998395249496195084) (lf 1053965472334954580) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958563) (lf 6051252713483388846100) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 136348770959412) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1026943871886327852) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 134701180977188) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 909809593067536406) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 126458870415371) (lf 120407194837147) (lf 120407194837147)) (node (lf 16644513974) (lf 900819985864589366) (lf 16644513974) (lf 16644513974)) (node (lf 1576312102422429726) (lf 7453151213295266594824) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3457321) (lf 936836689329520672) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 125351036977176) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 123158993141824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 7453376411968333201450) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 909823887658270768) (lf 548883)) (node (lf 11208532131) (lf 1026940568519524376) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 7822338331533634011208) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 828747003226963980) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 136348770959384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 9150638988642703196188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 720650715021967368) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 1044926382947483668) (lf 958517) (lf 958517))) (node (node (lf 46732801155093) (lf 116553870213131) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879694508) (lf 123157785034804) (lf 11879694508) (lf 11879694508)) (node (lf 66526426865737) (lf 1103490772168654896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 7305676349792728727578) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 1026906483658555416) (lf 88521223397525) (lf 88521223397525)) (node (lf 846779546229620890) (lf 8486484158687564480566) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1013431976714698912) (lf 720650713075810312) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359031) (lf 7674701308757696561188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3285391) (lf 999910180299456586) (lf 1597603)) (node (lf 6778429477) (lf 8486276978811053899804) (lf 6778429477) (lf 6778429477)) (node (lf 1044949476249747592) (lf 8634058121173113978952) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071986469458493610) (lf 7453277316283856453644) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385041) (lf 954857684640038923) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1008908582655574060) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 765688910319009804) (lf 16040845519) (lf 16040845519)) (node (lf 3113076) (lf 7453376399873705295892) (lf 3113076) (lf 3113076))) (node (node (lf 10256524826167014998022) (lf 1026930675532202056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1387172460461703204) (lf 1117002666804314164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610379350219) (lf 134705745215550) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 6493992592248802672672) (lf 3293463) (lf 3293463))) (node (node (lf 6936696433977169445004) (lf 116553870114840) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325103) (lf 7822320309438543102010) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 792708305771692040) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 101166210383910) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 108857557303364) (lf 10000375941)) (node (lf 100617059360931) (lf 8486322014807327686684) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314768067) (lf 8486484170782192386124) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 5682272796012252938260) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 119852807651339) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1008918478260371500) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1103492969715548186) (lf 6107603027) (lf 6107603027)) (node (lf 17181819102) (lf 7453232285785140805654) (lf 17181819102) (lf 17181819102))) (node (node (lf 48930482233353) (lf 123159932780551) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 1053962166686400564) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 5460866824533992112136) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 936849888300892192) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 918836583665713176) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1053965470590124090) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 891787498916200456) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162443) (lf 8191264187117543702566) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760533807327459983364) (lf 94560952975371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 8486403079600620503068) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 1026943874973335642) (lf 130306155323595) (lf 130306155323595)) (node (lf 974899) (lf 828750302298767380) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 123157517230134) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 1103478676869480486) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3416479) (lf 8191264178321450680342) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 136354475212811) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 1053942375476887606) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321375) (lf 5903633718300100444168) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 7453232293481722200100) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 981894675969933336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1630279) (lf 1026937269984591936) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 1044946175633473578) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 936845485422542896) (lf 1138821)) (node (lf 11476983971) (lf 125359358771224) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 8486421118188385828936) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 6272613637970259607564) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 819740897712504843) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 954857684640104492) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103478674856214536) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 7453277320681902964756) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 119856096297024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450156) (lf 116553870213172) (lf 1450156) (lf 1450156)) (node (lf 1549287205720621080) (lf 134701986283568) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260687) (lf 7453277323980437848090) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 94562295316504) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 1053965470321688630) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214430625952) (lf 7674584199774221926408) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3391803) (lf 1044949473765752868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 15570763864) (lf 1409359877)) (node (lf 125905692565667) (lf 900805692213329948) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1053965471529648200) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 936849886958714892) (lf 15906726093) (lf 15906726093))) (node (node (lf 647179) (lf 1035922479140667403) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 954857684640202796) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 1103512759985618956) (lf 5436448785) (lf 5436448785)) (node (lf 2105533) (lf 8781559987581718446100) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 1117004865827602439) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1035940071326974004) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 134706147213380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 738678305724858400) (lf 3162395) (lf 3162395))) (node (node (lf 8117414155484147122316) (lf 126450682724376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 860289795624386718) (lf 8486403096093294919738) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 792708307113869320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178821) (lf 101166210547750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3219847) (lf 114355115524164) (lf 188423)) (node (lf 1035923583015338118) (lf 8412553052910864777244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1117015866581385292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 7453160227091591118868) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 15033524276) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 101165808132128) (lf 14698586323) (lf 14698586323)) (node (lf 2105593) (lf 7453277321781414592534) (lf 2105593) (lf 2105593))) (node (node (lf 50029725442067) (lf 1035947767908483083) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642742935) (lf 128657893703732) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 7453115184498247565320) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 909815090625675296) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 1026922976333217816) (lf 14966595743) (lf 14966595743)) (node (lf 1017928978064261315) (lf 918844280247222336) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61029808136231) (lf 8191264170624869285896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 7453277332776530870314) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13422895238) (lf 102263909990424) (lf 13422895238) (lf 13422895238)) (node (lf 90068884478223274941366282) (lf 1008922875233206300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 8486529214475047567450) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 7453205263087864905748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013707411) (lf 900822189384204346) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 100059853537332) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497172) (lf 1103490771497566246) (lf 134154714497172) (lf 134154714497172)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 1117018059967332363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629402) (lf 1008916279908171830) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 828744803935240200) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 6494019616045590200356) (lf 3375405) (lf 3375405))) (node (node (lf 123705863954589) (lf 1053952271081603096) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736542807803314182) (lf 123159932780608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071983720075411622) (lf 666609715228344332) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342681) (lf 936849889374634032) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 891809487940780080) (lf 286725)) (node (lf 15033704604) (lf 1117004865827602456) (lf 15033704604) (lf 15033704604)) (node (lf 15503794375) (lf 126458870415424) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 8191020978444014092300) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 116553869885451) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 8412697168098940895260) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 1117018066946818148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 123157785034763) (lf 12013756563) (lf 12013756563)) (node (lf 4362477613) (lf 123157516566580) (lf 4362477613) (lf 4362477613)) (node (lf 14161600663) (lf 1103478677137915946) (lf 14161600663) (lf 14161600663)) (node (lf 3260681) (lf 7453223280784909303834) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 819740897712504856) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 8043735279319965663286) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212113) (lf 7453178234893030866952) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 7453277329477995986980) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3424615) (lf 12348751940) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1117018059967332376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 8412670170690432434248) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900137643) (lf 7453223273088327909388) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 918820095354028164) (lf 981870486713761803) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11068262641749675245580) (lf 7379517379178834346028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 1103496267042521096) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 909828289731313684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954848892909928580) (lf 136347495432203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 136347495432244) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 134703463465030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 909811792090791962) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 1026915279751708696) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 900822184887844922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181459523) (lf 7305658325498614562824) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 7305703377987562766374) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 7453376422963449479230) (lf 4630618117)) (node (lf 125355399856260) (lf 1026906483658752028) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 8634112164368642523208) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 909804095509397516) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 4295393291) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1103492969312894996) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941693) (lf 7674566193072293806102) (lf 1941693) (lf 1941693))) (node (node (lf 48929945346069) (lf 123159530496084) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 1026937269984591924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 134705745313866) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 747685504979615776) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 954863182198259736) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 1008922877246472250) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245796859940) (lf 127555697967112) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3162439) (lf 891803990382641190) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3473789) (lf 1044949476047454278) (lf 1368199)) (node (lf 2617548809) (lf 1026906483658850332) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522141232) (lf 693635711039127572) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3288473609) (lf 128649974415371) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 8412697176895033917484) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 134701180813348) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 101165136805910) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 125359359058020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515702) (lf 1117021358502264884) (lf 1515702) (lf 1515702)) (node (lf 1576312102422429726) (lf 6124985639985762959368) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326247) (lf 8191264183819008819232) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 116553870213144) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 1035937872303685696) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 127552476348424) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244369) (lf 7453340383171314171946) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 891809489148756016) (lf 286731)) (node (lf 3422855203) (lf 1053958868151468056) (lf 3422855203) (lf 3422855203)) (node (lf 1646665) (lf 1117018059967332416) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 7453160222693544607756) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1663115) (lf 15033491480) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 1117015863360159772) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465227) (lf 9150639028225121796196) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 828753600833699860) (lf 991349) (lf 991349))) (node (node (lf 29139004465171) (lf 1116994970222805003) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477585) (lf 102258876825652) (lf 4362477585) (lf 4362477585)) (node (lf 14094483606) (lf 134702523875376) (lf 14094483606) (lf 14094483606)) (node (lf 3244301) (lf 6494019610548032061466) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 954848888546885656) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844221098) (lf 9150539923744552026166) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709890896033) (lf 828750301493461000) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473717) (lf 909828290805055524) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3441003) (lf 127556637884486) (lf 1597579)) (node (lf 55528894275619) (lf 7822194192156302082076) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699792520) (lf 1008926176720928840) (lf 114362699792520) (lf 114362699792520)) (node (lf 129207851638955) (lf 828755799320117260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139275) (lf 837764092583575563) (lf 139275) (lf 139275)) (node (lf 1351104630041640972) (lf 8412535047308448284716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 666609718516678668) (lf 16040714443) (lf 16040714443)) (node (lf 140754200461544) (lf 7453340371076686266388) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 116558702747780) (lf 123158724673543) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824099) (lf 123158724673588) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 134706147819630) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 909811793030365210) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 4295393304) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309487) (lf 1035930175722225722) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 1044926382142177288) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 1044931881713664038) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 1044946176975650878) (lf 9463472261)) (node (lf 6912598055) (lf 7379517370382741323804) (lf 6912598055) (lf 6912598055)) (node (lf 129207314784459) (lf 1008922878454431820) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449927759) (lf 909804096448970764) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302663) (lf 112155286732811) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 8486403088396713525292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329751240) (lf 1103496267982045206) (lf 123159329751240) (lf 123159329751240)) (node (lf 17248936127) (lf 7674584207470803320854) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143619751945) (lf 1053958868151468043) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 123159932780596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 134706147213400) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 101165807730720) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 1053942375476805656) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150566947541339553850) (lf 5033746499) (lf 5033746499)) (node (lf 1099008067021611234) (lf 74772696825864) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3293511) (lf 891803991590617126) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 85771235328007) (lf 40133852274697) (lf 40133852274697)) (node (lf 162730942431240) (lf 8043681221830785957916) (lf 162730942431240) (lf 162730942431240)) (node (lf 1495239061920104460) (lf 1117015867118256212) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958547) (lf 6125039689778361270292) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1035951071141085228) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 134705745002532) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 891795195497594902) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 128657893941354) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513974) (lf 954863182198341686) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 7674512142180183867400) (lf 15101321435) (lf 15101321435)) (node (lf 3522857) (lf 127554086961184) (lf 3522857) (lf 3522857))) (node (node (lf 35736342749213) (lf 128649974513688) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681079912863791333380) (lf 1117004865827602496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 7674755355251759988778) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 8191264192615101841456) (lf 548899)) (node (lf 11476967587) (lf 1035947767908483096) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 8043699260418551283784) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 693631312992616460) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 819749693805723692) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7453250299084138692628) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 116557561364544) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879694508) (lf 1035930175722176564) (lf 11879694508) (lf 11879694508)) (node (lf 48933972287513) (lf 909823889604427824) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 7453250302382673575962) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 1053928081825431576) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 9150566945342316298294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 828752500516749320) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408183) (lf 936838887815807012) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 127556906319946) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 9150359765465805717532) (lf 29140078338053) (lf 29140078338053)) (node (lf 127557309112456) (lf 9150566955237920948296) (lf 127557309112456) (lf 127557309112456)) (node (lf 1062978719843958954) (lf 1044931879968833548) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647185) (lf 981879282806915083) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 8486340038001930223660) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103478675124649996) (lf 1712209) (lf 1712209)) (node (lf 2105589) (lf 7674755343157132083220) (lf 2105589) (lf 2105589))) (node (node (lf 10256632912558071889926) (lf 1117002668079775816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1387172460461703188) (lf 954875276826345524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350171) (lf 134703462531140) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 828752502127362080) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 119852807651352) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 7305703361494888349704) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 127556636950596) (lf 11074117765)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 5903633724897170210836) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 15032811527) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 134705744920602) (lf 6107586627) (lf 6107586627)) (node (lf 17181819070) (lf 7674593214670058078230) (lf 17181819070) (lf 17181819070))) (node (node (lf 10330573015638421454868) (lf 123159932780555) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642841255) (lf 1117012562409111604) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 5682227753418909384712) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 101165807894560) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 954865381221548056) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 1117015865373425722) (lf 15235342531) (lf 15235342531)) (node (lf 1099008067021611172) (lf 1044943974328483848) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195211) (lf 1044946175365038118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9195012228) (lf 9060122648) (lf 9195012228) (lf 9195012228)) (node (lf 58827831894059) (lf 9150485866255372320796) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 1035951074228093018) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7010483405318030360596) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 123157516566539) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 101166210785318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3449251) (lf 8781559988681230073878) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 136354475368568) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1116992771199598646) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 6051207670890045292552) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 7674593222366639472676) (lf 3260715) (lf 3260715))) (node (node (lf 10625473221738958618640) (lf 123158724673560) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 43435608825923) (lf 1035944469373550656) (lf 43435608825923) (lf 43435608825923)) (node (lf 1071984270166999238) (lf 6493920523659648335884) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3178841) (lf 8781559999676346351658) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1071984266475061296) (lf 1204357)) (node (lf 12013854883) (lf 126458870415384) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 8633995070778330677320) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 828750301761896460) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112710479093893) (lf 837755296490422283) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 981879282806980652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7674638249566820237332) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 15033491520) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 119852807749684) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 127555160940592) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293455) (lf 7674638252865355120666) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186389) (lf 900814488306286616) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 1117015865104990262) (lf 103916332482716) (lf 103916332482716)) (node (lf 1859683) (lf 738665111585325064) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1071984265669754916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 127558248497246) (lf 2483101701)) (node (lf 125905692565637) (lf 918820090991247388) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1117015866312949832) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 101164465717260) (lf 15906726061) (lf 15906726061))) (node (node (lf 385031) (lf 1035922481624170540) (lf 385031) (lf 385031)) (node (lf 130304007577765) (lf 981879282807078956) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416017) (lf 1103472078591655956) (lf 5436416017) (lf 5436416017)) (node (lf 2007277) (lf 936830092259754004) (lf 2007277) (lf 2007277))) (node (node (lf 12282224791) (lf 1117004865827602443) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 1053954470104891444) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245001371) (lf 1103496271203270726) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 6494001599448057430048) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615890572) (lf 128649974415384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 8633977048683239768122) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1044931879700398088) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 999900283486847014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3375485) (lf 127558247759940) (lf 319495)) (node (lf 1035927981061849222) (lf 9150422815860589019164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 9150611993433217990732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 675621313871790100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 125351036878859) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8486457131592242069548) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1103492970118201376) (lf 14295916739) (lf 14295916739)) (node (lf 2105569) (lf 7674638250666331865110) (lf 2105569) (lf 2105569))) (node (node (lf 50031738724379) (lf 1035947770391609434) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552530086) (lf 136354475212852) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 7453376406470775062560) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 1035930175722176536) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 954873077803057216) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219110) (lf 1044946173351772168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457357) (lf 7674638261661448142890) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 9060220952) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 8412670146501176623132) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 9150612001129799385178) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7674566191972782178324) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 900819985864507444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364884) (lf 1103492970520854566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1053968763756265483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814563866) (lf 8486403093894271664182) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967070927) (lf 7453160220494521352200) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 7453250307880231714852) (lf 3391789) (lf 3391789))) (node (node (lf 10805821596) (lf 1117002666804314136) (lf 10805821596) (lf 10805821596)) (node (lf 12027736546106405347334) (lf 1026940568519524416) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835916005) (lf 7305577262904345001996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 101166881636400) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143a063c0c70e3a20d44078566a2e345c4140508d811a423203dc06300a601ea294c529212147de02790b4a3eb1c7406351f380a642d28f8c18102c946e602f91b8a3df10ac03d51ed894a036a8f5c4a701b547a60a0801f00ed479e178831a8e5320d439451e5877e07d28f1c3cf226147860429140a3bf1f1c38051dd908a1eec3dc83c6a3b706040ff519188c2132a3ebd19103f51f2e3e4871b90ba1f5a38bc08d05d6036a22dc08f08b5002606387170e36216c42587010f9601d400483f888bf023c22f51d980ce0bb406d51d7883e13028ead16b03f547460e6808323a1474e06c8316a3a303dc1a09140a39f0a040098164a39b00ec04c51cb857a44fa377c05b007e083437782808e431c8406351c980b6052409a51c781aa0c5a8e2c61508890dd61ba9090a3871c143f351938292464a8e0c717018d1b9602d80750dca1c023d4c8350f5146fe06a831aa37b0a7418a51bb857a0c728dcc0f7039602141bb834102ca466c8dbd1470e8146d61e58491225f0064063912f0dcd46ce4088778a267023489951b181b2133a8d4c1cd010646a28d7c84b0f8146b610b82cea35703e48b947d18f5a1f428d4c3a702ca1eac4088744a34f015c15b91a5842e090238cc719018d468e54083c6a343085489e519f80b6037404a8075233b1c14387519b81ee04ca13dc37704f54666042827aa32f09b43b68854a32b0c1c1e3479d90c61e728c9c05b01ca07140fa81332323451c3ac518f906a1dda8c6c27d231702548c4c77910221c4a8c3c2bd06294616176831aa307022415e915e950321443d94a0f941e044408a8a80941f283c08b89968ddf1de400c88110ddd460635388618d6a213c4318860a2ff1e3c3b6c8430ed945f6067914c8d531a3c26a85190d51449e89387749003218c400517ba28e1dd28bcc3110781214642988508e3f1c7c06347ed90c61fb23cdc69506460cda37fc3c10dfe1e6a8bbc32306691c96392885d0e0545d625480daa2e701940f28353028145c6063912f0ee51dc642d8770a2df08442ee8252a2db212c3b0516b8eb21c164258704a2d30cf48a0516780ba04d28a0c05d22814596436879aa2c71a5419a91070d4d458602890a88e1b217438650918cfa1ad48488846a23b19f488e8816a2bf015c052515d90ba1dca8adc1c3030a031c04b871710b61c2a8acc089009e02928abc04f00a206f2379c7d1018e1bcc39051558e36031a8a9c0c707f61c6c8a8c84b0f951d963b288110f9d453e02990b0a29b014403b514b811e452625180daa28b45140635143a286031a8a3c84b0e614516398884b0e35450e38e90cd02654506063871b0dd71bac398813aa27f015c12051178112069c88b472d90b61cb2895c05d2255446606391190e0144f617c806706a2096a89dc8350e8544e60e58132a26f0be41b146e58dca1cb409a513590ba1cfa899c21705351f1e42d87c6a263031c38d86eb0f960fe2897c85d0e3144b63aa81f682f7022c0bd512b81ee44a6063871b224f1bac3988134a24b03e40a047338e6620d43b151238e5a216c38051218eae447e42e8724a23b21b4423424b811a092a85ec08f21791bc63788764a237013c03b482d90c620b2125c2f5052d090e1218021049505fe045810102fd446642d8716a22f0154052511580ce0be410a825c9083199437cc6f91081444e177831aa223008c01a824090bf217c35a510f811605fa3ccc69b0ab613ea37ec6fd0f314406880879a8d671a6c359510d843e088434546fb8d2e180c35746a989e61fcc35486fb10ad442e34e86a4a213057c0c65107909e1e2e431878a8def214437b87b30781441618083c08f5f42fc01b46ff8dfe1eba881c7af0f2b21b43ca478d8f1a0f0c37b87b2a20321b43c450ff866e430635a90c10f1943f61e190fb8f621bd637a88610d6943e6190825106892126424867c8fdf214c3f747ff8ffe21b43a450f7820e1a2a39dc6fb0e7543d602c8244a1e721b43ff50f18ffe21b442650ef87220e4c1978294a1db1d34875c8530f1943a601880330b79439e11282f70529439617a8292a1c70bcc14a50e18ab6190424050df89aa13641f680190f7a216c37142198432085c1ca50dd87220e54046821705ea0a5286dc5090a06042a86cc0fd024942961e990a4a1af023c25583d308bd435607c8124a1a704940188246a1a30e641ca4dd7882e375a000c009000a0004248841707f204d4867c7cd219b20d439950cb881a43262f2868aa18f03340698036a18b1a442e390c38d6a206c860c85310c942fe10c821b0d1542f6256845ea17707640ff50b9896a036a85bc6850a1942d603180769017216c40550b381f2049a858c063085a01ea857c6970d6542b625384cea1570c6c06a8202a153018c03d50a789821f1c42d87e2a14b023c2558456a14716442c786ca8b1316242c386caa14307740ff509f894a10a4267509d8d6a0f0443088630f61426e2af839d0d9542662af86caa12f10f484ac52b21271ad43ff909190da217a847c625211b0bdc14b508b843a0a4a844c43d0c35421e34786a70b864216427881990c62062841c2a921031ad43c1884310cd41fe21e8530898f131c06d507d821205e283dc4df09c200da83cc30d0cd141de19383a306f541d610e82f304c541ce18682a8a0e3094413646a58d1e1a92837c4bb18b9) (ReplayFast.packedGroup 6 0x204441b480f906a203a3fdc8350ff51d6e41a875a8dcf217437347bf90ba1efa35ac86b0d69219643486b4908f219c35a46ed90ca1ad233ec8470cf9006637680188dd31ba400c46e78dce0062371c6e3003148361bb81cd05c20e9a89cc0f700ba44e28c6c059024945de0e19240a1cf1a548bb50e583b607fa871c08d21cd436604690e2a11f0234872508b80b2436222bc08f08ad02b604480ac8153022405445d18d32174212dc06704b51166047845888bb023c22e426380ce098a12fc06704bd0976033825c84c3019c130429b811a0a6a149c08d05250a560468294852f023414b507d811a422a14cc08d05311abe34b86aea0eb0234847440d80d210320a0c065028101f6031807c814f022405340a581120292055c0890155173e34c85ce8baf1a642eb45d38d32174a2eac6990ba9140634d850089fb1a6c27e44fb8d3613ea27fc69b09fd1ac634b86b08ef3022c83e4179811605e20bbc08b02ed05f6045817c8ee7019c83a473f8dbe1b2a09ac2fd22e901de09a80771f8a400c7928fe705b2020c10887731eb603ac39f8e450542061413e877910221c4c04a9043808e410a3b9cfe704223c94041900305b24854757873f1c8a03841508043030e463239fd18b241909260a9904a80f31a848484077826a01dc39f82491e3a36e47d48fdd1c6a020c0e682e506ee084406e82810ee61de442e88110eae1d1403c81b71e960614921524782aa07da124d24724920924909821104d248b616d8d91245a3572124c08305b63e8c6d48f431c5a0ddc073818500760a841245247a47a491c924d2351e19491e90a81d905b601940e68377247e050416d821101e2481c13492459ada061c6ae523f810a38b474882a101ea061c13f918f02c948560ec912580ca449239fc077026a1cfc78e8db91f523f7404181cd06ee0b9410882810ee61de442e88110eae1d1491f8f4b24823a7407c80e5242a0604921c1f702aa4052920c08301ea060c0b2523f80ca07640a080f124611cfe03b873f247b484c7d1523b8b7200da91cc1551fe148be0a98ff085ff196417f51f18f1e1e0e42187828e7f01dc917873f23e248d290ec1551e5d47c6108808505b60ddc140877310ba1e9413481cd05b648746c8473f810a0b6c7868f43039a0ddc1df923910ba1cfc3b9828122be004c8f852398f4a0ea291bc14f0306473c0fa522f80ee04d4917821103b20b6c032814101e248c491ac2691b0d48ce23f90a2a463476c903522f826a3c340ec8065245e05023a1c1d9010a07fc0c081650e8620d43bb830704fd48be0788377039a021416d81ff030205943a188350eee0c2c13f517d82a63f4a03bc13500ca01dc78e8fa91fba020c0e6837705ca0844140877910221d148c58e3500f206dc7a58185240e03d48be8e9c836f01940ec814080f3020c07880f902ca061c74e4077826a01e403b922f0f8106d60db86c9036948be02982651efd45f68be81409fdb124c24e8fef08523fb2915c645059501de03291e9231648ac1328f0700a601da916c0e10542061490b522b85b60844915806504ca05048be80772452014c90380f51d1148ae07880f9240e48a6914818503063802914ce25030e39f290bc08506ee0a043bc88110e26481c0028094a3d301940ec91e8a41f0a8414f8e26a40f02140e68377240e059203cc2db1f463c3404281cd06ee01e47a180eb231638b4150818504fe1de440887130e8a483a8e7c0850eb61d5c41a885d0eee1cfc8e7518b809e1f06032807680f3021403281d9028200c4015801f01e203e474880791c5a03841508043030e09268c5827e80f3019403c90bb081e02140c081650e821d0c42588350f821ddc140827f002e001c106829d1eea02a423082490b7e0fbc7e44135826a485c7e29003244f099490cd1f31f25485e90c8f1d1f523f7476e8083039a0ddc07b805f05ca08441a09216a43347dc3d59219244b0994911d1f31efd48668cd83671dc5483e04a800502c9466e8938265227f42d40298f06a24f0d040e88211010a017c16d837724311eae16d80631f463c3476a8e2d010a07341bb80f7054209fc3bc88110e8a05940c3914d1d211cc60e6805f0682466a375c05d224d04d690786eb0f563ea47d18da91e1a3b540428377039a03dc89f81650302016c16d915f0eea212c3988134a2bf0214044828104fe083414e915f1ee944fe1bb808505b61d0c41a8777050209fc104820d053a44fc7ba522181ee073402d837705b6487e09d87350f4e0eb290ec3bf0751486e0418181034e059407a8e5ca42b015409247ab86ce480a375d20f0dd61eac7d48fa31b523c3476a8e2d05b602141bb81cd01ee0a8413f877510961cc402d8135826a48260a68fd28dd748249078083039a48547d48fa31b523b5471682db06ee016c07b82a10dd609fa90ac1cd0106017c17292151fba3b741bb8211243303dc90bc2810dd71bac3ba521585ca017c0e6808324260ddc10882810eea212c39882691afe03dc09d521384d236c2908c14d1fe1483e7e2920da006482e1348dc8a4133c346c382691e39481e8c78280a40b0e641c9518fa31e1d0a3d5c3411dba09a46bf47a790221eaa3b0c76110961e9a901cffb240309a46e047db8f5a1f6a39ec85b0e7947fe11a9086a3fb019c0ec8355028147ee0ec80daa3f30854123471d880e)) (q (ReplayFast.packedGroup 6 0x9cc3ac87550dc61c143938075023a0f7c7e4520b9f723dd4928920b1d2246ac76a81c3246e44b2905cf7524a2482c7e95253a1e614aa905d20b007a03d403a8703223e04742778fc8a4a33ee40c081831d2246ac76a80f71fa648dc3809251000e09f43ba8849a28e2122928d25100ea108c7e8525180ae33fc05280a7058e0b1423e8fc90d961084356807506d21c0419e872d2271493e42d908b024a172c926c0ff0d15484e16b80eb23ee38b41508185242e484a925c373077949260758e2d054206140e18e910086490e04a871124831d6c0fb523f9d2205248d58ed4a46f03dc3968848a45b108c7e9521f8c7e0b3a90bc045041a462604a918904f91bae375827ca3df0b5c03b91ef1c5a0a8407092171b52487c7dc5227830e02543879221a28e459a90fce2d0076076c90f91ab1daa0d9c19e8fd3029a44e4397870d23b6025290fce2d00763a440c380950e1e451c1b3833d06a63b540a29138a42f410c748818700860254385877104fa0834909d1f31ee947be03b81db23de46a47488fb9067a0d4c8fb8ed51b520514073803d2272433438380751fa6482e2108fc89353015c16380a90c7a26a418689eea40f073c3ea51ef80ee076c67f91f71b5209ac7ba8fb91fae46a490381ad035e47bc7e98e9100ae0b1c054863d1f92140418584ef15c1481e02b81db014a029c10182c7058a155c8f7c6cb23db1ab41b450038dba42ba1d5d17302060e541de82fd04ff1b7c2b986d480ef01dc19e827f0756400c78e8fdd05c20ddc0e6821123930a043bb87a907594536365829d0b9a090a893c059211643541b2504380a242d23d2c1870ec90eae13f91d7224e09fc16c87a500ee0cf410891c90eee1ea482183ab1e49410e13f8077067a084416c87a5239209a413291b30e261ddc3d49127229a410c7a991ed204145369168dc8a08747bc07082a1229a3d6c0c290430129453607082a1241a45341df818124523da479c805110b60dc430290a8a3df389472291ed877e48328e4c27d23920a8470d512784fe449c8ebc26504d23dfc8f98db0a3a31f8443251cd89aa0f8c278519b8ec6433409d512784fe1e9403b833d224e466c13282691e0e47cc6c3519b84220b648e487770f520994134919b243237228cdc26904ca08449068307061e466c6ae8d9b229a0604922918d81f246328cdd0bb216a0604029914d1c4d449e13f87a500ee0cf48938f251d82466c91a512784220b648e48775228e09a489392271b91449e1348265039a449c8af8d7ea24f47cc8938ecca3930a0413e8377054239123d2c27f00ee0cf48fb87a520063c747ee8d191b720b841bb821105021dd43bb91472276099c7fd8f872032015c8e48f4b22ee3a748e68edd01f204ac09283710aba06c435686cb0b9a0b1c12151cd829244e28e4c33d1fba084480182e11e3a47240ec91a91d3a03d491851c9839a3f741bb82e104220a043ba914722be3b723d2d1f704fe1e9490951c5899e48cc26551a9834e07fa3d2c27f23ee01dc8d4920b04220b6419e82691b22361c1df8377241a0a048ae87a487573c141df81c7075546a6905821105b20cf48d481d904d2361c0ff81a7246203d46b651c182a63cba8d4c21105b209a46c38d7f06ee073407b919f85021dd43d5d14702751d9607a8dd68e871d941fd427f80ee0cf47868fc51f463ea41bb82e1039a1d0c716923f0542038413f87750eee46cc8a387a90e2648341df8f430f5636a401d80950302457c76a80f9231a09ac7ba515f81ee04ea3d5ce2d01c23e8c1508f0d0f5647cc85d8f75030208348a647439e1a3f140e68fa305c20ddc7d48077067a47dc6d487431e860efc1d387a522ba0a0400991a90302457a3a1cf0d24423b540ec81ff0e86069c74847439e1a488476a81d903fe3c3407a92211daa0734170837703021d0c8d4516f83aa487a8adc1c3246d45361709216a1bf037c8ad50d389ae437a865c06921951bbe04286ee9baf0b84903427b810a09ea436c0e923ad21ae04391c490d312842b6486785ca4742431c06122dd2176040919e90b70164869485380d247ba425c06923d921260e291c8908702048e6483980b2090241bc4231bad01d602d80748b8b1a442e241658106059204cc0810131026e040809a84fb021413e41678106059a0b4c08302d10ff603083fc87f701841fd409581020252221c08708850fe603083f88803018420043ff80c20ffa129c05f04a504ee02e813a826f017409b413980ba04e2099c05d026511060438440812f020404b43398d2a0ce219bc695066d0cee34a833a89eb1a4c27a44f98d2613e227bc69309ed13ce34984f2866b1a5419a4281810a0a02222c08708891a9e34786a68d571a3c35544f18d2613c213fc08504fd171e34885c68b831a442e045c38d22170a41ac0652299209e42988489037214c413476b90a61daa40ac85310351dfe431877e8e97218c3a546e990961ba23fcc84b0ff11c9e42587268fab216c8e046e390b61b8a3ddc85b0fa91ee63dd87b88f471eec3d147938f761e4a3c3c7bb0f0d1dbe3dd876e8ea71eec3a94807902a201a3f9c8150fe51f8640a87e08ea320543a84831908620c23efc8430fbd2076421881c8cfb21b433e482b90da20aa411c86d10451eb63d6883890271eb440947fd8f5a1ff23f5c7ad0fd51f163d687c49023) (q (ReplayFast.packedGroup 6 0x600080771ff504d60f2806502692b860fb80970e1a1d5a03bc00100ee3f8a184c3590d150b1e17e90b884e716b431b42458e4e1c3a03bc0011e4209cc10882d900ee000418491d7008e408a03bc0011c7609cc00091f72401000603b83a1058e00047d48f1d1fba345c71a82451e96070c0c280df15c236e48f6803b201240542108d1900e9374639e81669a33037c383875b213a07d2570ce351f520b7c78e8f4b030a037c37291f31f0d1b961519216848b3f7478e8e3515c236e41228e9d04220b7c68c82671f0e406402c8371249e1ab40c081a9035645347ae4245848a054c80a424585be08440c38f5d053a017c1338f87203234643728edd06a606dc018801f020a040c12285cb0d151b960c380f50106072c80a803b01ba48843879155012e123423086e52026374426546e588461b927aec03b01ba4622570c1db1fba084416f805f1c6a47cc87282051f0e0b240c08559008a0a8c13e877523661c4c04d9043202a402478e80831d3a06f428080f509de1b1c3748ae10c6e0f842d68adc80030b1c03b8273202e000491a82d91e2e386c1088f5d1ed3410c7354f5d81d60624021901a800309a40004eb186460dea727ce9702a23fc23e0d173003e1f02000c001244a36c2375c469012d000600086eb1c9e3d7402180471d6246ac7764e4f8dd6052c727804720b11bae10882d923ae1bac7aece0f23563804723c1511c9d1bae16c821123ae052c72740018422070c07582d900be09948da80010dd60a840c28f5d04f91bae70791ab1c02012c723400180be0b641088265236a00140e18f6900020a8437540018072070c7288e27229e3934854842b1c9e000472452038ab613fa8dac1c3010603ac8eb8d5d1ca2389c029914f1c9a480c7079173215203c48da5203a29e393402981c3010603dc85491b58856391c8da8e489ed303ac6ae82a1030a3da413e51d781d6061480dc2a12311405e13982d9058e01dc80b8f171c363c1415080e1246a47cc8728f070302485a80bc2730612475a806d22f1d2d3f2638083df8e5a48da139cf0d04e63e8a163c077074202248fb82c71f523c747ee8db900be084416f808307be3d2c0e180e523da099c7e492031dba01940f291ab1d3a03d40c1918f06f248f43ea848d01b60bf480d84a1093e405c284900ca40703dc8f680e503861b949019014a47b1c8c3aa811b03ea48ce19a920f8f161ec41e05203884240228f6c14f02923a748d58edc9f9301048044ddfa17e091a1efcf1d01063f7416f821100be34640ed830f24163b7474e81cb01ee051401e83df04ce3e1c80c80571f9248cc0c0918f06e637448e280d9094a12a41de900d20360cf42ee91670e66094a6e8c427201a40241e59167219a00621efc2df00be022480980e907be01d438087d524061244034900c87bf404c2119014858f47dc163923c861f076c10281ff035a0eaa163d1f700ee0b5c907821107be09941348d9b1b0e377c02b830901d60c3c8d58d7f13520c2c13e8dd11b0e46ac6bf8057194a1dd48a39139067a47b416280a503023da2162c2c7058a1b2a4d4c1b308fa029a187cd6d061e0b5c6c38d6d030603ac7b489a88b1b459442f43dfa41e084402f82d7010a47dc044807704d2361c6ec8309038603bc1ef858ca42705540a48ef29d73055475c520f84e63c32901c493240607a480b5203891a125406d82fd203547be3ea912ca36f13bc08e4de1843209026e8c14b1bb50f7e2468493092212546ee8dd11bc207a403483dea2d3459c8db81669ed3070c7aed2410eed337e2468eb70926125475d8ebd03d20f7a187c1511bb50c26139821105ae01dc132826906120c3c66f8e251b223ce47b482a101c2014c13e91b30e260b349278181012a011c7ae430f84d2099410882d7061e410c901916923560d9c13e8d7f067a1dd40e580f70f550c3e16b916904fa46cc38991ef01de03841878d5d1c4e453c72851efa42642d48f990e50072498471351698542483c8f98d5c861f37648f98f98861309a48f7826903b60c3c18491f703fe08140d381ad24ae35b24f7d2551afd163638f91b313510c3e8fb92028613076c134830923521632184c1db061e0c2407791f703fe08144f7899d194a37640d6863f2145163613482650b1926a6185827c8b1b076c16b808523ee07fc1028ca51b3635b40d681af249226a407a83ab1bb21b2c6bf858d0dc2072c6ee836f092645a2932d1ab1c1e05347275263901e15aa930c18101293d960a98f64a31f05948c78280a4bb497492fc14502a63bca92ece5d24b7053475c436b8dbe1b2c34b836aa4b30ef417e86d4a4af49546bf83ab86a60eaa92ac1471bb549461e583faa467029c9198202a4933f244d49245a146081223fc47f015148fe31f82ca859b389491482cd1cf948de0e580f722cd484e6ae92451ada0b36021809485930b3436382c8a417076c8d451efa3ee36428c9c241043618da8adc7e309813f2602b82c5035a0292424c63d0d950f7e17e80da84e701dc8f78f43242636a47dc8273029e48fa139d2131b523ee407582731c5a49241508185007646ac04a8ed50e1e03dc4244273a42636a47eb8fb904d63dd40758cff05ae015c905829d060e09cc74891ab1daa090c07b85cd014a06040d881b323261b2c19e91ec84e7016c0e18085030603d401e915b03ea) (ReplayFast.packedGroup 6 0x49c90b8e1b00760b7c10892191e4e1084797521980ea1c043b891cf04f9485e13391bb1e0d47b636f85730db1449e01d841f08d23bb603a8e53a33a025a002c3f7024e0b7c108800104ce00140e691891ca63e4c85d91bb030247b4722400587ee049c13382df042200040028eed1f26408472292011d5e0d9c893818123d948060c391ed9eba473e14e831c9ddb000409383f704ce001416f821106ee0a043ba8777228e44ec3ad87311dda47b49009217239e48640fb8f52a433016407c918d02560d9c2ae834f03760e5c36382bb2326278290bc181231a389c0c28f38a403383c76291fb830a07da8f6d229202e03d40fb8e7c9ddb049c16f821106ee0a043ba91470e621ddc3d4870500020fdc133800523da3bb4779d01524293bb6707803b00ea3bcc2108eeca3db472c0ec91d7217647ae102855923b706f415d831ca29b453471d51d79c4e1e9474451cb9c1e1e9472e4005800a331e8dd8f92800b0b7c108808500be0ddc14087750eee4574382914722761d6c38c87312396001466391bb239f07dc79c51c583ce0502663c18123063ce40c18e8900aa029416182c10726278418d82f10c690016032848d0112076406d82f1217606040d69017000a03d403a840f034e12346638ebd092a471475b51cba3763b328dac63d0c6d46a688183c0a29b1e9475343f78002444c1fb513f8cae1b5289ccd7f1b8246ac80c8d6d06e603d48c7512d83ca46ac80c8d6d06e60a043bb913b22ee364410281ff07570e6c1d54f25a3b63c92828c72d225911f623e8718a08f16b42e7501983ca0bbc1a983bc9f9b070c0e58ec49ed347dc7074f2583b60bbc16f8211039603dc8c78373077a0cf489c872f08fb0c548ae829d04f90fde09382df07ee3c946c38f691e0a47dc70d847d1d823f340c488351cd511f61a091f71c363da478281c708f93da616f8f69030247dc70d8fcd8dca44fa7b4d1f71c363da485d8ec09ed30d040e8847d9ed20b7c10880f302661cbc8ae827d054644fa1fbc12705be11f47e6918920320fdc16f86e524320b7c37282110f4a46e4823883523e63a22823d1f31d99406604882df042206149148d911eb60ddc1408775228e1cc441a8ec49f9b0b7c1088f631f9a37241bb81cd0f4a46e41408d6d1afe1ddc90a87a9202b0cf41d64fcd85be1b947e69218a0270bc418b4fcd84221e948f990431d113d8e16f82110302061c7b18dc906ee0a043ba91470e6242ec6bf4f639ec6410c7574f6385be08441bb82810eea451c39890bb2086397223ec12705be11f47e691891ec60fde6e48d9106ee0fda7e6c47d024e08447e68dc91aba375c8dc80f51afe35b47ecc1d923513f3623e8f63824e08448fb8e451bae46e407a8e0f106a38025eacdd701ea3a9a23ec001024e0b7c108808500be06045ea8f6323123f346528dc91aba36441bb80892026060c14082c1058635b43ba915d072601548a38719014e1cc42468d7f00ca036c0f38ddd0926376423e86cb0dbe276a7e6c2df042247dc80a8e449ec72f540c0812705be0844042805f1ec637246ae8377039a0224140877522ba451c38c8731091a35fc03291fa9ec7049c16f821123ee39141bb82810eea451c39890bb1c1d394e0e681cb1dd52f560c0812700020bc47eb8bd51b9235741bb90131c930b04161839322992f568c482f105be0844042805f1ec62f547228e5324520ddc028828122ba1c6424f8e491f5310a48544bd5a3120bc40c0808522b23f6414e82c10586427c13e83930c6a457438c8bd506ee414424f90469ec70bc416f821100be3d8c7d48e4c9ec74624178818105be0844042805f22b20a7416082c304fa0e4c31a877522ba451c38c8f631f9a40628c4c1cd03863d6a80cc49520a20ddc5ea4f63a0923d8c39881831de220d475b5015a4520ddc41a82811c1e1dd48a38730a02706048ac80a51b2201540c18d6c9fb3013c85484c9014d3f5e06a81fe9f9b456402782c3014e155c2404fa9810a39147298377039a12548b841278002444c09349d985c64552093d0131b523e8c7e281271c5a03744ec803b1e1a406c38080750e16025c04a829d245a3f4420784610002474c26549d99e1a049c7168001030206147a186efa37e07fa0aec58b0405049e00091131e1a3e8c0ae8f431f8a0b8409390131b5203941bb81c307ef473c0fb415d824e00047d18f0d202a069c7488fa901ea40646eb41278002444c00081811e1a40547a181831d22015405282c305820a7405390131b5203940e191831eea3f5c01f8fa3041a022402d80831f8a0e4c170837704f61dd48ae87050e3201d4246840f1fb20fdc07880f702ba3b5403280db024e27640f3855b0a8d0fde207848d1f461bbc1e483f71f9a10342f4914d8c6a27827ecc48d19fe0bc47ec849509423f447ea8589099d40568098da900023e8c7868cff21563f440748fa923063dd410682e106ee0a043ba8705202942ae855831d0b22163c16082c30d9540568c18f75007e01d480a922d1fa142e60f483bca0b3156c365501b86ee0b8439e8771202e004c1405019841208348e58f74a02f0ddc0e68164a02b103c67f831b063a036416091c4a0273c3400091f720863a447168fa323e63dd410690098f4a3ea68898fc49e970bbc76ec1e923d53a760f482c69b7316cc31b4d1989b61e6203bc3cb07f1)))) (q (q (ReplayFast.packedGroup 6 0x35fc3bb87a919bd35762ae86ca99bf0b7c07c831b01aa40540a04ca5a2263722389c21105be0ddc14087770f5203dc1a08dd703e24832295cd91038635b4295814322721d92166c12705be0004166871320863292389d04323e60b7c108871323e6018c88d90b500fa48a400e842919fe36a43e08f4b0a210b360008005024e410c1664cbba04240c481684910e610b3616f82cd194b47cc7828e6b1e0e47dc70d81890dc90b368f982df0422017c1668713a3ee48a472842cda3e6018c042911b216a48a400e803919fe36a417787c1062a3f3414e827d22ba46cc38c871319be0b3404a81431c1d27be09382df000a000465d89ef2086361c6528d5d05be017c0ed81d903ba37246bf8ddd1bb70ddc6ecc0f7068245ba4f7c2df042237646c38d6d13de06043b281db040a162c6ed8ddd028e073c89c49efa17627ba6ecc2df23e638b48f982df0422389a6cdc4c92151331e8fb917a9977000409382df0422017c65d90431b0e32946ec8cc71abb07fc1028181034e06ac0d48d5d0dca366c6e08e9186e21b8436582bf0639394671d86e51f1d39362b98592997700040938005197637040008005024e32ec7908001000a049c65d8e4d23ee45ec17781db1ec539368fb90e522f532ee16f8cbb1b0e47cc716d1f70dde3c1c70d81810dc932ee65d82df0422017c7168d6d198e07fc0c08765225a27ba23ec49308f9331e0e081db03ba37246638ddc9c5b47cc713d1f722261bbc0c08cff1b5339143728f9299ff375c8eb80f50dca380265dc2111bb23cb475b91f7222639343d29048824f00140938da919763d0c0aa8fd299d70d3c1eac3d707aa1a2a65dc1271b5233fc002800119d603a406e8fd11c5a45f47489117034e0b0c65d4ceb9f72000400281271b5245f4748805b1e1a33ac716803b1ca206047668fc52356389a766d01b0e16473c04a4e51a176389e9048ed499d733fc88b81a724160b0c16082bd214207fc1038fc521463dd47ea81c11fa20834663c4930e610eae1d59018824f410c0934731810a0b841bb9170824f00048f98f751d223c3410691f7201238b2002c001024e00143988cc71b62039407480dd1e923fbc7188d0b04ce3dfc8c1805708fe4892663c0050e6247dc71880e31fde278603e842d1fe91cc600281270002278406e8731242e386a65dc2c12146081a398c00513c2037407280b5024e00046638e2519d61cc47228e3b03b646ac7928e0e8e6332ec108837705021dd48a387311c1e099c7138e51245a38ea675ce0101ea33ac8898e4499d708441bb8dd7050206043ba91470e6242ec8e54cc7800a278407480e5024e000466382671d9a445c0d382bd19d642ac7cc4cc78002444c6634ecda3763ce2663c00513c203940938211016602d40008cc71eb639f41bb80f5231e06048c182671e71331e4f08127000a02d40008267244e03d4663821106ee0a043ba91470e62375c0c0918321763b32913d1bb1d1148960d690a306360c7406c80a3099946e6252840c93c300144f08f319b0e47dc70d80e31e5a01f42168f3093c3000488989e0a32704ac2ae81ba9fe3136c27d447f858611fa7b1c2050ab239260de8a01873a0c524f0c0051ec6278450090431aba037c6c84a01800247dc6e4837706360c741788e4893c33d8c0008127000a02d450089e09d2f410c6e049e1816a410c6528dc91aba3a5c1bb80e3217607646ec81a9040a0e4c851922513c1280604881a714013d8e0938211000a02d47b187651fe247dc8c6d18d01ea375c72280df1eb5463673e80df1c0145ee810821122993fc609382110002001405a8f630eca3fc48fb86ef03b208142ac904f837a0e7418e47659b921d946b64ff1816a3a5c8fb807d1fe2038c8bd9049085a413a8bdc2112372472a7f8ce452372383a7b1cf63245247dc2954f6383023d8c500c21121763a5c8fb8e451402383a74bc2111b9235fc500c3770e6245ec140452b9ada060c6c840058002444c00244b989aa14aa002c0051fc6001478b8fe7039a049c1728a010106342c02f800104ce3dfc7fa91bb1c623a5c02c922709721cc476d80f9231a04ac2ae922d03761b1c15d919304860dc430289fd1fd210847f8522da31a016407c812b0aba06a41b886ad09b61b2c85f82bf107112e601d872f219a1c3438391f5012e01d42468461081e12e42658feea44f0604913908b23d70d941b34e979efe46ec7188f17039a3a5c07a8187245a1cc476d8f171efe46ec7188e97030e47ac7a491cf0076490a8f5c1d923d607fa916c03b0e5e4334386911f0e0e025c08e807507c63fa2913c181030a42ec7a44a01800a3c5c0008db114023f8c17787c1208647dc18a8edb1d2e38c414e81cb01ee010c9135223830e410c74b4a01800200146d881271fce3c5c0e68301208647dc74b8e3101ea010c0c38a0124461c3488f9135245a025408d816521ce47c41545223839a0b94031808300be1cbc38c8731091a3b6c85a807d003a3fb406d81e71fe5280678b91f71c62410c74b818701ea073406a92231c62410c74b8ff514023d24916875703ed48b6021870d223e0254118811a940338c48218e9703fe081403e85591fd210b47f784831fe2140423484ef1401489631f831c800b00048898004a37b46f47ae521989261f52793c06503ca036a1fbc58b040900161fb80050002) (ReplayFast.packedGroup 6 0x20144188783100e23844bf8cff12f21a343218e5d11792536485880712da15544a6869310c92386485880510121e8c3c188070d1a397431f88bc8d1b0204042868d0d96238472788bc91c3020c042839911c1397648588050f06394604080851c9f0c2c1564e2d87321b2a540ca810785376e0fe80da9bb30c34156495d85fa197a485c96d1bb2376c4ae890b129a1a4c4b685710daa191c7164e49822e0642716c6f5107a198c713c4b70b25383e17e86d89bbb20c4423490b92da15c426e85450a861a6c0418081010a1b6436a83a103c20bf4257865f0c52188c316868b0d960e24083890b02ee0dfc0d187a3196a1ad26edc96d1bb2020c0438cbb0a62253426984fa9bb3020c043854d0aaa257465d894c9baf0e841e14dc9a2ca1d226e0c28b0c6536c63a986b49b531a5442f832322ca0e026c8c57b0db135fe145838e8d1b1a3443248e1921623846b6c323070134c610b829499ff021c0428ccc99bf21444174cd590c21a92666c5a30c39331e257865e997713542984ca5810e126c3ea4a018112036a4f0c01f04811e9636386c909011d962a885488e270ddc1d646ef80b2091a04ac18901290e9e16d83bf074d1b9634c82468b3716cc31845958ab206fa295c041082a0fec23ed1df00e90eae1d5900f0842401a1d5c4150836402a1d4c04f014d0c6608081b6861f138c2a142cd83be04040bb42c38c8a1222139c53d0ef109262cd86bb0b2907ce0ef8140824f038c02384690131001631d82728003000400281271f4607cc6d8824924723d22124cfe303e636c4685824904ce3dfc7fa922d24223b6a124c1f3201a36c20f9c1f31e92410c72741f380c627847f781f301c6446c71841f39e2e3fbc031808300be47dc85a8e312226007401c922300fa3f9c7f482e5039a11a404b870b0faa12347f684951fe63fdc0d5c1dd0631049e00281ab00da06ac16181271b0e3c1403180df2236386a093c2c30356049c0028001059a3a5c05982df0422410c6c881f3061e35fc8d582491b910c3e821871319490b3616f82110a56018c88d922922264632161c2c3059a3a5a161c2cd1e420b34093800500020b0c0ec83a903fe08142ac83ab061e06f21d5c2ef14010ea66638dc0861f47dc6e042cd835602cc09382df04223cc4166830f242a46ac821833d07563722187c001024e0b7c10882cd03b242ec10281810ab20c3c3b291f7209d0c3e3e0912c859b06ac05981270422001400082cd208635fc88980f7061d0b361d48e5d059a444c3d28eea875303dc23e8dd722260ea223ec1810ddd0ea6757814720950c3e16f82111b920ddc1a0919e859b3da46bf42c3a0663a9c0a38ee28357001416681ab0586487478242c38002444c0008005024e0b340d582c3061e46fc8c483a901f2050419e86e502aa11f25ead0bf107111f623e904a8dcb4624108805f1eb63d9c39884a10dc90ea61d4921306ee0b7c02f8ec51bb23d9a187c1ab00020014093830f059927be2dd923a861f4624108805f061e14244f781552096418c398849f23ce41aa4f7d1890422017c7ad8f5f0e62127c372d1e71ed50c3e8c483a92426084416f837705021dd48a3830f1d8911f616f821107570ddc8e443a99eb6052477542c38586053c7b2431985e2036a161ceb91cf909261bb82810eee1ea41d441ab859a049c16f8005000209248e08e6b03560764760814d1e5d06ae7908cd503fe08140c081a7035606a47488e1b0dca3c1a124c0012226000412491bf040a162c2c886d8849300040028127059a092416f82110586076c0ff81a70632076c0ff818105de46f471d43198492076c17782df03fe06040d38211237a4992161c2c3075607040ec81dd063240821d5c1ff03024084108805f039a1cc46eb80f7206232ec77184930a1240d2161c2df0422017c04282c301aa07040ec81dd0632412423e904c86330b7c108805f06ee1cc41408775228e3774187c0f7068204ea161c2df03fe08140c081a7035606a41618d311d2236a2161c2df0422017c1bb81cd0e62375c14080f70eee1ea48f382df1de63bc424a8ef68493444c1d5830f03b20b0c12482df0422017c8108377039a1cc4140848d0eee44ec18c8d6d22990eae12489ef03b607fc10283ab24b927be108805f06322f540ff820513de163c0448e4897ab07640ee925f05be017c7578e5d1bb63aea4f7c31903fe081442581810b1627bc7578ebb1d6a073424e87308633035417881ff040a06042c5831913df03d40a98dd720950c667578ebd1d76073425087308493444c124430f85863b8a124c249042240848a6821105be0924810837705021ddc89d81cd05860c3c06a81d919be486c8c1430f8492408410881ff03022f52161c1451d4d092612482ef03b607fc10285591c9209240ed820505de07fc36f8559061e06b418c8ccd0585092616f8211049227bc75792011c8927be18c91cb03b242ec10281810ab2476c67f4319828a496a124c2df0422017c4f7918719be0922161c6cb05860c6266fc2df0422017c1bb81cd0e620a0424687772276337c6b681d903ba377677884931de935b604481ff01b6019490d4cdf828a099c74449ef81aa0bc44f7824984923aba4f7c1cd0e6248c407a8eb7092a3af2166c12705be0844002800113de0b346c38d910a56361c65282df038608441bb87130502)) (q (ReplayFast.packedGroup 6 0x33c1028f470036009c12380d100ca018c01292ff25ee04ac18d93011aca051c6bb530184d2054c74352ff81a2019403180250036099c13292f702560c6c97ccd7b028e35a27a3c01b004a3b6497e92f89db3019c03280631b5a3b640a48f46a5fb4bdc09552f381a64bca97dc87700ce006c0138247112208d47bc52f980ce019403192f91af2054c72c52f980ce018c0a681471acd4bde034806509b6143a97ac9470a2e24c2979c605099d4bc61338f8aa5df1efc1f652ed91ea09444b54d7d9b8a052c6be52eb828635f272dd2eb0292053c72d52eb9cea0514761519ba336094a6dfc2651b7d3d7e1ce8f5ea5d31b7435752e781a20c6a972c5530d954b8e918879aa5c3019c03283b306520d9296fc0731b1d4b7613482671f054b6e32185d6a5b342d4010825a874f071c1d35123a24604e296bc32925ab0e641c852d38796104c1fc52d1825604942ae84faa59f013c85452cd804600a4017803520f613f2965d1af0fb14b26259840ca58f16cc31c453d8a7a443a84cc39b21314b162938168a2bf072c8af52c389ca0f6c34552c18042049295fc53f21494af616f8252a577074409d52b980b21752540ca810d55131e2c98ff3098d4ade257862907b61162953cddb254d4ad642388310c2d4ace418880494ff20ac3c44a0da56628344ca811514fd2836088811714194ace4dd8a4702262d1a958c06704ba00b406d52af909e20642e04e918ffe063a3f8c4db0d15171630586ae89eb0f9c3f884f50cee19ec2e29257066d1fc63f887f5103a1e4c74852ad8cf20ce2955c3e72553168c2e052358ce619d491a52a78ab21662952c4e30a863c9428952a387ca1702883d2a3103a170c33886790d4e441c19c52a38f1e215419c92a18cea1a9a94fc1db1fa94a7641e8668a5371b1c36281bb037201540545299889e122294bc5ab24fd4a562d682850c654a4e32485a50c2d4a461ce864501460b3a6dcc08f011a36e2947c22924771a5491d528d9b463ed420a8fb6a5173e847dc86151f854a2640a883ea50f16ac942c4070bf54a0e3478860a5033f9472182a1200149fe30085cea4fb1a842d29090a4f70e8436b52798466171a93bc3a122f949d625d8662a4e7197c36a5271811e022c2a98546a4df023c044863d091149b61f485c0a4d71fcc2785269811200ac00e808b025606f2243c55f090d499e73a8e65030a37e2469c54d11a549963c5879aa4c30e848f6525f8f262164352525d8c8e1b5a92dc69f210d495e40e878ea4ab0c840888336a49f0c8419b52498d3e1a9a920c32122c548f62aa850091f31a7c34e88f8a477430487348d3811e022c2b88546914b0c8444dc3370d2a4302444c4d509e521ce439889b10f2045c444489b82260444469487390e6226c08a88a4a47310f430e523589e60cdc918c7930fe9464e044802b003a022c8c981b4a45f00740168240a45b430419a52298ac614b2913c31b0591488e2f1868aa443211c37c866290832104423521d908e20742e0521b9062186290bc2cf2427032c18d52118b561a2a905c01d005a091a904cddd0c31463e047808b231d48062d185c2a3bf0e8436c51db8dfa21628ebc5730b2d47462678486a1ff0c8c87f519d807601d48ce8842a39f0e8c87e51cb81960c5a8e4c6f9108d397672e86eca3833bac27851bd8d1e33528ddc69f233d46de3c988590d4d467e3479180a31f138c2bd854aa31b0bcc10e825ca3130bb48b751878962432a8bec27522f7217c8b2837aa2e3088c112868aa2df085412e514d89360f3c2ee8400a28b17741ff513988b2117c2a888bca25b021c24c87d4a2530b940ea9154a2370ad4054511783b6036a872c1dd01b5409e813841f207142ae1758316a10b1294265506b842e0a4a831c4d50a59413e2e390850d4d3fce0328ff2a09b168c2e2504b9faa036c0458394a09311942318dfca01340241b75035861a4272819ccdf0c3140b633290218df22152804c1db201111f623e83f8a02b38140a68deaa01b18e431e8456a01308143708ff786ce42ba7f9c0690a213fbe25986d49fdb149c2204fe980b204aa7f3c61508853f8e02591b69fab023417a80da9fa7435c8528fd18c7a18ca392c42109de1c9403a4fcd820e0e242bd910e9f8b03cc07b8dec8e4b1c9408e4f99820e443a7c9c05d22513dfe0e592210e8205927bac6df0da93dae16b820d053e09f27b4c0d904ba00848544f2589563c927b3c1c5228a04e27b2c1e107160bd41de4f63a1d61eca7afc55f014606fa7adc5a10b8504be2aa84fa825304bc00f81289e931a444324f438c0a1aba79cc4fb0d0a173a798c6b50f460dfa797c4dd09f53cb634988469e4b0f4c206446d87ca11b2782c815105d3a4619c86790b8911b625d8cff1d2211b277bc695108d3bd64238ef38df219a2778c3210f260cd2775c7f310c93b562a78ed49dc71fb440c85c10cee13c276ac4dd09fd3b3604080851bb13b1642f882b0c353b0626d84fc9d7b211c418861c8f3f1e7c875879a9d770a2c8684eb99cd613ca75ac5ad0c613abe2a8844f0a853a5e2a98e889d2320ac3ee4e8982e6151273ec31f066d39ae3f988570d4939763f784f29c9f0c44334497f8ce217024bcc12309fd25b62d885af006d1a3634686df12d9253634786f49217474423748e182e622f627185448d1b253448588090f46) (q (ReplayFast.packedGroup 6 0x96a459c6951bb91f7634a8087010a3b140438081010a42041568661121514ce34a8081010a14cc321864111661f74467d08105591f7618689128a6714cc34a8081010a24e432288bb21020ab418689228a67233c3ee863f0c8a14cc49d48cf810a020411c82af11971e1c419c6950d691f76459863d118214ce67f85a3105e205423644c986520d7a236c2350b850aae15588330992232c04380810c8618fc32288df11ce11b446744c9855613244678645106513262648f7d11be0aac043808108de1f744158cff11ce18fc41944c991b612dc26486c50d7214ca7bec2ab0c8620ce18588ac8a6715bc2c944c98556021c040808511aa13244678833100a1f7c23786610a6620c49b045338d2214cc432483391aa236c7c388d10106021c29884d3025d14ce26488cf0d8a021c04087e1100e3df423844c991b623547c388d10d8a1ae404180870c8218f43cc84c911be239c269859319fe158c41988070a653e1e0418087197620144188f870106021c65d880510621f7c1558081010a11c423783e90cc24d8646f90890c76239a7c3c8cf0c8218f446f8cff11cd3df6041808707d223449b284fa85571ae47be88eb1f0e239c31f863b0c7a0aac45688df119e1e0411988151eb6171c9b1868c9f0f4d847c3868ca6c34d84416883d0c9219929b2c4d309ba14c446a4f87a6c220bc40a8f7d11d61ae47c388ad0c86191446f88cf0b4617049b1c3e50df6232a9b0ccff11be190c7c388ac8557020404282aa9fbb137409742ab8c7e18ec45688df04660aaa7bec6b90106021c7be88e71fba20bc419882d10a2201c41e86a70cca19cc32386d50af6158c29988d49fbb021c040808519fe187446f86710c861a9c456884f0efe0ab27c3c6b90102021446382ad1fba1e0c3da927b07813df604380850c7e18ec18e88ad11be090c1198f7d0c4e3e1a7eec087010202143239361115a0ab43be882b0c36239c3128623063a3f729b0c6430c7e237c4738cff105a20f4332535f84663d6a9aec2ed04c1047e277811e88fb00c400f824680130024001801108f94d6e1a6825ea6b3085412f535787aa46e266fccdf0d4940368068632a04319a481086aaa6ab1a241b1535387960ff29a8c4af05ee18b432f52bd84224af29a7c4e30af6142a9a6c57b11794d2e36f86d8825b0164096506da06e410430a8fe4a0cf155427f4de7872a0acc86e4837a0ce379441b8de6a0cf41b48335349a512199229ec1090a790b1e03182c6a68f013c858534589ba15129a1c5b7006d4d061e6846308814cfe2f492c8a1b3087486c4f85821215048874f6f9ede09a47c2533d820245ca523ca47145608d45194a47846208cc523533b80464b4299cc28b05954cde33f8685266b4434999c2ed04b9429e20e846901c6124485392d28de7020c03081cf0de64b4a957c69d0b424abc35353318abe06fa997c197014d13c626a84f0a65b14fc0bc532b84821752994c6df0b39393636f8e4ca64f1a241b25325838a4c8e0799166a643074c8b341ad835a1b2a98fc571221d4c762b884ce9f0b099c7c2531b8312037c04b53198aba140298bc7270e81091602180df04894c5634284fea6270a9404c53118b56173a987c8550d554c362b388130e6d4c2e3dc83c0a613498c3e6530780d201943428512a60b0e6c0bc53038f260cea97fd1670e6e204c2b552fb8d12144a836c41b083241b297bc4131b6d497e26d812ea36f46dc9274947928e15cc7f94f03a4be1e6a4a3d2f71e06006c4b9840f01a6018c4a3851525fe373c20892faa5ff006c4b989470a2a3c0c20a8419081e034c267905c9e07006c4b9840f01a601a403192f7128e14546ea9055083e3c0a834c675066d419e833842320d14bf63e69151219a45540069166a5f7133c6f152f58b5617426dfc6850a1d36be6df8daea5e3184430785ab0ba9437e04190dea25716842e04f03899e4192711c78b067509160c482449c33386478181871c4538660c481831c313d861c483329e7b136c9014eef889e18c276cc6450146122a763c6f308013a0e1e784409b27072c8954d83909e35863c583349ab308d48734d579aae358c6aa81851ac1355e6ab8d59030e360a6abc1890306355a447c2390b8d091604b824502391e363c6879a91071c043e383f890ff190c36540cf86ce400a00dcd93111e3b1c97480d10036009c067888310fe181418d824725f60c4497840cf819e081400d80271db2099c79e82470c0a24c26c9c88f1d8e034403380630036009c6d686dd0d5e24c4302831b1d05223e7638d93019e0814777888f019e08140318d9500ca3604012801b02864bf46b84eef911e01a403284191dde05247b04ec79b263b1c25b806900c610ba919c32124654bce3c587b11ee70c441e3452b879614aa7b7cf7304d63e9a7b6c3211df308d477c4f47a1863d6a77dc26504ce36f277ccf5b1d97495c19a4ec7911e4bdc97a4d939b26223a741cdbd048e09946cf4d93819e08140328063004a006c7a38ef91d8e364c0a5815125fa357a6c9cec700ca018c012801b1b2635d4979814725fa3a0a763c065029a055476392f31d953be697f8ef91eda4bcc7b74ef980ca052477c92f31df54bfe0318de325e6379a7a3c0cf040a0344031801b004e091c7a392ff1e7a099c132831b1b793cf603280631da2367c0a48f3ca5ff) (ReplayFast.packedGroup 6 0x1a1434490dd0baa190448d50ef8c8e199273ec39b0d2a023c21c8c6d18f22bc4604830d10be1bd487987b11976056c73e845b01b24fcc8774e7d8d2a1bd43d886ed21d630241cd855f078e42740f683a1037239f41c85461a8c23cbe2a78f2ea6230a9419d523395e232346428c090dba1b6411c830d27d60e849198b9c998f4c4466354638dba1b52663c6dd0db21b541da8cc6a8c3435c827c4db0a153586843884f0cf23582447c239209e223ca2fc6751d954e469c886aaa8bb0434280545b821a3b52a2cc6951b61515e92b8f5aa8ab08c483854538b6e1a2aa28c07302b1513e86c838ea8971a14a25544d872a0e4417a8294a897095c2fe54498d0e0e3aa23c329266d511633a8d82a8870ca41d7838e9cfb043473e54418a9e1374a1fc05909fd50f634a8ef0a8771a5c194868aa6ef4ddc14a54398d2a1bd237bc6f70d4d50de1948396a8270c04a09526b860e48ca40fd2a924d6207aa1ac3d90a1550ce86192a8902320443e7543187d20f9c60f44f3822a13ca9bbc5b126ed50a63c99428a85f1a4c849542d83da0922771c3e91dc550ae87594298cea0cd2a13c1152469509611c93e0924b0c7c1ca491b8d8a246c49284af122513d628b84f4a8470edc36c5421904621321c2d34d070a1b626ebc1ed1bad2c2e34e8b0aa83f1a9ca0ec69d16b544161d09104a837495c19d54198f724652a0bc5410d15470634991c0a8172e7ca058af2931704544c54f639ec60ceaa0ac3012139504e0f683c6a82307c44dc540f8d224602a06c69d0d4d502e11c940986420cd2826c4ef2099242e2a9839b12154c0e98186b4a80f08e419d54058c8e17daa01c6810d953bc677886b4855f42041575401822e48d29ffc057014d4ff619093f0a6c70c041655235a46a4d8a9fdc3e9022e4fe643290c1066e1fcc9fbc67b09ed4fd634e91b6a7e70e841e053f184520cd29f7c2351eb54fb62518458a7d70ecc36c53e98d2a33529f3c3d3095611629f2c64725694f8e868838f03c205e29f0c5a327bf430c2e152b58b464ad29eec55b094613ec26f84dd08bd4f6e25184cea7b307c450e53d7a7221a929eac45f0946122a9e9cc390a362872878d0f10a614f46019845e92f3156c4bc53cf8d1e1a445b053cd8dba1b629e5d2f10bad4f2606b8140a78f0bac14d53af81aa035c9d753c58066008c09553c3822a0cda9ddc02927754f0634b86e10d954efe2728036a347468c35246a9822a1aa29dec82b10754eee069845ea7730f6c22f53b787661b6a9dac5ab0bf944068808eb0a1ff1a5487f4923895e0bdc9d7466d924619b4337861d27674acc298492390be3af48798922a5434a841c053b1a12632ea93dc64724f54ebe14d803508bd337e34e8cdf25254eb628a8c3ca757077c9d4c10102f14d8e352884f0f161fb49b14d839b061aaa9d3c84f0d554e9637a86ed109e43ac834d0690d4d4e8e25793a1a586117a9cfcdb103254e762d0921ca62317fc988539b9dd613da417c6a1105d4e662d1846ca72f43ac19d53958b4a3af29c9c1410a254e46711884ea71f00dc198938d89ce1a2a9c5c4e7027a144a9c4cee3109d4e1e08b811513114e1609e810b89ce042a9c1d24f27033d8c1e35027a04e37129bfd0eb10054df60118246a6f7101c9a75379864249f29bbc2170ba94dd60688036a6e708fc2ea482f904e20ba9b8c68f0d262d329b7c1d701b54db611a90c49ecf01747b3536b822a045c4c9536986223bd29b3c2eb06354d863489360a6cb0874179829a8407075c101536389e619ec19b53618b463af29adc8610d55490e06f92428e630734398411f8096047a379c49d0de544a602f9128a48f03949235341892615aa389c2e10e250b1e04482c6a67318fc99c5313808a4c4a962c1cf25894a662a89298a66f1a6c3f85145893e4512375c0e30dd54cb61779116a3af1b7c8eb4f7f81ee3dfa04ac0430129449e071912684f70b8413d486b893621aa434c1d510d1218e171886290bb00ec42e531b843e4d6a94ac48f268149be0f1932ca1c7010c98d4ed98abe3b6283ec63f25293f762ab926e91c3154c47041f3820207ca0aec1dd02b9210e06e88429d6b18ec75a453d83c614f27c3c5e7266d3df637090ae9d13078c13949a980aa26a26eec62b21c524ee36e86d692730bcc83e492588b6116401a83d91d120a62491c6770a61246e36386c5121705cc460c545116f1a241ca48b3810602146b647dd896a14ce17b80da85570aac49187dd0ac614cc34a8083010e020445b863f1216211c42f87df21e611c429788b307d225847ee894e9177232c76648b791821f742b185330d2a020c043808111963b3445d884710be1f7c87984710a5e22cc1f488b71fba22d2460c7dd0ac6020c04389250c7e18ec460877d21e614bc48d85711165248e49c82aa9183020404288b11182248a49cc7dd116614cc34a86c50d72021c04088470fbe389c23749138d721b52460c239055d22ee48588bb0c762302485c6430c7e25ea459c5330d8a021c040808512e218fc31d88b912d208e415787810efa1e1487590f30fc211c41f48949116613fc086833a9167020c04384d309ba14c44ab47dd8a661f7434a86b9010e02144598cff0c36187432386770daa242c2b1909712b215c44b4490b8d721b542b18643212e22dc2b888b891cf17fc35748db842a))))) (q (q (q (ReplayFast.packedGroup 6 0xca41d9947321ba4fac49d8ddd16e5208e411883a92930c2c56a494595e2316c18586051dea12ec61e48b786160c4456046e3822a226a33ec1150675199e30085f88b53138c3454165895a116208cc0d3004f05945a7816516be009c0b2944526e216a408c43498b560d222d4d44507362d1426a8b5d167610f4432885f212e201c41585632912056ca2692330b5219f43718b5a82cb009c08c81650cce1a5457586ed21d622dc6448b96916f1a5457588470f060e6c86e8c0304e222da497c2fb04b510d620384348ccf51143338c8d09aa1a54432880707363174935909702b6158c91986e326f1199ea228c6e82cb05943334925841a1ba43ba919891c31ae42eb4667a88a318450983f18a32509a0b2c027023205941f845a78b56174a0b2c66709aa1a541cd886510be201c41585a7087a425c83f856302b6513491985a90cfa05943718aee8b5319c434f869d0c2e2e6c32386010693101c2fb41658d2a219440384d520fe020c0ad90970ac610f437690eb10be1e541cd818106e61aa47bf867d11c20c84848833511360d242d4823700be0592470c6e3173519f62d293950cfa09c449245a78d2a1bb487588470f062b542d38ad5073643741388bed116f08c483946678d2a316c43288470dda201c3c186f910a2199c9248b9c911f14b4413c5630db1199e57884d5073648cc86e815b04e232ec296856318120c349db82ad0c8e119433346e3a89a180420385fb0a16436445b45a799122e0a278c407280913662d586012509135e19094a487e3511434a840f073606042df83731292251456d8c6d189e10f443286ed0fc2201c87584f117120c8434f8337066a08dc11681650cee135c26c8ebd0dc60a8c3de83f108e1059684b882720fe073c2d380f502c913c691990dd02b609c44704119804e0464a22888f292a2cec5978b0716be2d142788b4e8233223c01383730302511408c8cd489e30f8c34f84f08233484434a86b50f2621944038a8d0a2a4eb4a498c19185e2b2c4978933087a0c8434f84d51976226c19a9097212203d408c822d039e169c0b24cd5a88a1a546378b890d3e4602278ce6b09e105960b2913b00312a3634a88650fe62a345c18b7d239a2e42447c02719aa5114a4a937106520e6c91990dd02b64c1c2b18b4520c62d5c430888ea0c7424c831488f96722cb41f1910b2382223c5a94cd5804e3354a228695073648cc0ad8865100e49aa983d3eb276e1ae417b9376a4d73174a4b8c7b20fe3232916c0a90379484662e8c3f191a0f8ca335163a8c2437266accd50d2a52bc9ad4cd5a88a48b25b9c5050d1523866278c6118da10f4336488f89a60f1634c9210851b1ad43c983350cea3352013c02701a715ec47040278c82034c99593e90736157ca2294a727aa022414690dd260e17541148de1048252740ad816b004e0e841da80db0986120421c83c516be52b493543c58c82034c2af93e92656529c9ea8089051a4c1c2ea8241004e0e6c6f0816b293a0ed406d84c309021b3c368832f033a056c86e93f3045251143479163078a2184a0f43c58d1e10e41b4831d111e51fc1e284ef10be226c4159468878b360c3558321109e2144400882d19762dcc1e28aaaa8ff40947fc86612055458e5c5916316894c1e1cd86870b620e3ca3f86d1260d458e2ea8229276a458a069c55f01a64d34a53839b0c8251346f085d4a947528c51154af8a2a526628c89f6a06740cc353522da76a1a3ca4c922ca76b19d48cf40d382e619042af80d3276952b634986ed10be43ac8798cbb28122e5a5c5c69f0d3a2e2a9dac173294e19049da85cf0bae16c412053b582e6529c0b5839b27d2190430792f1048252741978215076a1b3c9da840b209552ae86b850aa953157c320809f0915529e2af86410046027c9ea53798d2a2e7c645949726f23232a52c2312459528e28b8c3ea9430c2c77a549f86160aa2a4ed1a504820cbc1c7549b86421a7c1a2544d8d0e16c4a26549984622b6a935cb8f17f649ac571549798f61354637549596be2cbc28a8b44a9272e2428a8b7ca3a3022404780cd23a14eeea3e838e9de73bcc42a40d381a64eec2678480851b4ddc068828d28fd4cae01a80230b5e4caaa48c51b165d523e22d948d895a12bca31548b8b4a192430c5489969e2cec83f8b5ca90f0e6ca3c839103b606e2a42c68f26b5520e1c88393011a51f2a40c08b011a0e4a8c9c0c9040a464aa3fc39b28fa00dc0b7944ca8cf519c63d547d865e0cc401b4b75811602240de4b7396ea4a4c5b9547b840a06ea9e4d0d708b64f242895479840a06e29ead3d5091151de18683c0a8eb0bdc36b547386520ecca278364a8e31ae436b546f871e3774345546d823a44840fb546b90be43cc83f54698cf20c8430b86491735519e34a8c5d187e211c21e87df097611aaa32c231066951860ad82710cd951162ae8ff0a7e7190494b53e98d32190484c47b3a7e217521e2c30d07361e043d99073056209c4048838f037e0e840f683c49237045c981488f92365184447523386520ecc1c8510784e2437619483b3071d223e6368af12466321411c888f220e13bc663d445237932261189408951b1a7c9f4491ba8c2246c6368a8d022e32249f3934f286a1172644c6950c82331c6469235275a4a5c6448e7d8d3a460248dd461073639f42a981730a8a) (ReplayFast.packedGroup 6 0x922ab4c3a122f1383e70786d4aacf197436b556586223bce77986a6aac70c4484e5561822e1e6aaafd1092abb43b43cd555b8dae0bdc92d8393020e05e2aacd1ed2aaf0e8487e55558c66554e49c85fcaaa354bc18b547b81160224a3d554f8112023c244554d9e4a46e4240554b827a143ca90850caa9304f41b15547aa224e32aa2c68906c14dd60659374aa8744d43815493a9262e7aaa0c5b1047a1742a9fc1d7221d54f60df81bb01f63fa2975c32d221d396e0ed81b4855309d415448bd8ade22f26b5ce5b1b1e4bac6b54a7f84ea546453f8618aa77137c27f553989b625e2a9bc2711d6154d6045808d072951ee064947aaa670dc41af5531aa2216a2a71c17129c554be17582f10c651bae02386ea8533085c14c4ec983c2443a4f0c03113c1397e22b84ad0a2136565dc8515178d360623290de9ae336047408d710292397a6c0c1451b02053c7644145828605146ca552d85ea0a6aa89d513154954ae30a827caa530f6422b54d58d121a1ca6a55279b8a3ffc1348fbca6e31a549b85525964e08c4562552385f20972a90c4b1081953d62a984eb02e253d40b28548a9eb154ca7a854508b205c4863551f82da1512a80d5110d154b7601e80749b2f54046cb92dd1ee15476191917caa3708c413655198462439aa8bc1050d1554561a7850eaa272c6413a8b66aa230caca88550d89c653d2a80d50d2a0154461968036aa1f0bec12e5499a9323092a7cd4f928f1528ea518c6eaa1b09ac1328da2aa17371c80082691f815426273832d0d15541e2ae907b006e048427f55058d120d7aa81cc0b17e614545f155019f4a4b746d9400980c20022a7fc5592781493607e924ca9fb035c10254fb8abe122aa7cc1dd037153de2af82c2a9eb154c2a154f389ca0f720f5c13f03d53c7e1bb8f1ea9e3084439854ef862253b625d8ef4a9d7094464554e389d61512a6ec13f0a252306711883c80530e742d6863f051618cc01481730aa623043698392805316b431f828b0c6618dc25794e308ae00a4047839d29b953a634a8840a9cf18fc1ce94e0a9cb0c4459354e38b5a18fc145863323ce4a42a70c5590e7d537e3b887548aeb15d412454dd8cb2036c1db816b0725536e4da851b16552b1e56385150a32267a563cac70a3626826edc0270ab23fc40138559073615cc8f68ff3076e0ed49348dda88eb11d436554d98a1e471428554d782e615226edc6df0ab213142c9859d0aee376aa6ac3dd28f9534e2d18616a9a3009ca63c3b323d952f61199072a7930fa49e454ad8c8e09faa12c6e10ae650948f65475887a4f9634893e504fd517e1199348a84b15647be90090b2d2bc6578885ea8171b8437d540787360edc0b58390a7930f9c610527987ce49e29a1c3e524f14ace1f483e7182d496e1da9475071d131626280daa0d3157427f504da56641fa642cf7f2791302630b92b30a5d2a36a2f85c28d5316d49a14027a88a009a146c09108e1009e1468027151a31a45ac8c850d1e0e6c0698c7509aa30245cc83b3246643740ad8271143a531c33886a89813009c34784d715d92a361468027151a321a146d25b28161a441468aa10dea1bb442790eb20d204544d2428da4b6502c0698691073630248268b5d04720a3428c8a20a09b168c34886f50dda213c8758815209a2d3c26a94d324922c1a604cc09074252f2826c6910472501c826828c98131a4460494251641496e6368adb28160e6c5f98b450472496c5c490dd04e252b4839540b81a62a3463d949729a22a34646839b16be168c34886ed21d6502ca69d23321ba056c13894c790ca217c403882b0a5a531c30c54d1951a1a441d98b5f2182502aa67c69126b53d264038f48a99b08d4a0454cb8f761c2a987c81d261d53262c186d4a4b7168c92d54c78ac6191c36d5231a46213daa62caf10f11530e1f483e71831494e9298816a983517444d44f5822a13d2a27c329289e13229a4c31126924802a5fc82110321ee441e926ba4d60f02a5ec69120694f0e19093c2a977056c0dc54b9874240d2a5bc3110cc952d608a9302a9671ec48ca54b18b461862a52c235294952b690087871041233e18688cea94b502492b9200a93b1a549424ecb9d964802a44c695047251fe37690eb102a51ce19a86790b8547768ee8668a8d34a2433454678dea43be1d0883d21dd518617b893aa437211c2d1921aa8ab16943508649289b09442ef54278dba24eca0fc4b50db1506601080310255130e26180daa80b1a44a1953f1887a11aa9f4c6930dda205495553e187d24aa29cac11511492a3636e8697151a3fda9bcc69128494cae34893e0903f0fa440f51cd80aa04aa013c0d3004d046630292e8804f04649f486dd004d22de37c87b48233511445b811916ba2d3c59d8b4509aa1a4c8e653078a2e2cba8e6caa10dba2c8418691cca50b1bd441e830d213a49ae1d090efa1de24ea908c6470ac6518a8efc3112041473637a90970f62158c8ef83c0a333081406b84cca217191c1d0893aa1270c4455d5091a8321ad27bfc4ad08b539ae185866499ab13943454c5b8946116a62cd11f0f912e0e186884095e343cc2964949863e4fc24a2c30d0cc922de08c92e90d322a3436e93e90d2a18142ff89450dea1da44a488b70dea20f477a86650976192461d494995aa2e0c4a4945518b12a3636e839b1077)) (q (ReplayFast.packedGroup 6 0x17e62fc85fd080e1842a26c63f275316cc31953638d425132819c5a50c9240ca907d17f2a3548062bd93a89b0716cc32a863294430e8c83b83c104e24d8a278c4f106ce57b24f5c30100c9205e34d839d1ab913c62788a1d1b0626e4af68817144219544f58371062224ec1d0920f2bc5205e2788a1d2bda168c9008817104220ac3c990e713b60eccafa90dd04e21864323893b06e157d6af68399134a27ac1b8830d297d578e1d995e2abdb57b48018a22abe756842fe55f184664802af7d24d006d57b64dc84f1140a2872aeec2391519576eaed85152bb957ae34585fd06af44341ab55e9850e4342af3c6472441577e32a85f686af0be41ab825a9b0708d44dc4a05846a2a32278c4f11b0616ac32085ce89e357a45118a052bce360c2d5868f0dea20f42788664940b28144fb84bb2bce577c33455e99b064ba2af3c5ab1b060c2c4d295e58c86173aaf1d0e713b5578632185d0a3bf1b744734d83abc217fc51186012bc61aac42a86f913ee360c5029021897619a26c1c9eb1b0617fc51186012042578c35588590f72213c3c589b906e2136c50595e51ffe0c8c190831d13b6272c1cc90dd05664bc26c1c5ff144616ac30095e30d321a2c18f91df140a26e46c182292a815796a3283c7134a0cdc0f6810d1ebe4daa8efc5ff14461804af189f70976477c4f555e393ee52bcaed8a0b0f32281425d95df0cd2578618889eaabbf1be477b89b8a04327dc36286430c822694502830b09764084a5795db2bbb13ec5055547aa8e00da0d5c4b50355576e28a84db1415576632a9462a8d351a42e355d78b0a1b627d7c4b5095a166a7bdc6550bf136be2719528868b09441a24da19ef636bc6d04f7b9ef609a41338f8c9ef73dec1358faeabab085437755d38d36153c365546d81e60714a3655d18a9a15640bc55cf8d8a1b24167558b8aba562a965c3cd08864b2c1f755cb809e02a2929c4d50b460fa42e0843d24a5505ea0b8394ab8b18fc1458393071e1a1c083926f0c6d3b9eae58ee72b89573632085d6ab970624ae24e118312060c70855c9838e03b4390541fa83e197aae3c2f705350346350825101a11bfe83b83a30dfd3c067c8900104ca3f02710c6930de9385e70b81870306388270bce1703123c02734cdff1cf6061473455c59c3e060c70a4ee7830e3bfa584c23104662d82557cee7161208c45574ee7846a08cc54b4d7d9afa05540a48ee69dc327840924d7b9af605540a48ee09af7571c6bd4973ab8a05544b955c7829636f2ae2cd9f029635daae1d10d04b957060188124ab7f493409255bda17e1bbaaddd171052556e610e85eb04b956de2928178ab6b45c484755b38e0e1fec28e55b1879e125c1fd55af807601d2ad6c0d7099556ae0f18176ab5302140418e129c97125424f8e4a8faf07143eb8132ab4f1f1438a55a5873a18fca7f54d5a9aa0e3a2cec6e10b39568e07681f6ab430874179825aa8f351e40ec81b8a1ab014486a412b80a204aaacfc4db0a193e1e7c391890ba9567620b84c09da318ec7684765889e1d92acdc2fb04c1566628c91bca1db43b48844d618a9e4d32546cd610ce22a326b0cd610d4d565e34285450a920f6c0b255958af6564e2568456ab231a24286558f934a146456d558d8ace059c89a880cab1741ec27d558988aa150aac3c4e70a1d08de11b90e680cb168c40e883100ca170aa55d0bd2955561623b84ccab071b8435755818af6543290dc691243540be2ee902eaaff0a3c1418026a293075c0459148835b06bc0d6557d8c8a0c7200cc3cd009a0062abdc50322e155e60ce8178aa8700f407a818301ca059caa18074aaef074c9915575893a4b4aab9c49125a53b760318edca963125c1e783f8a89303d40e181669ddb10842338eeca68b0a5c14982250c61491e0e49246a5db04049374725807a1c92970c1d3027547fe1e58413202313bc1f64ed18b5a18ca6bfc54f26891f4e3f687d292e7052476848278742209a4b7c643252d25ae2d9891e92cf43b40c6494787360e42498c117249d2416191837c868b0c9c1a248f5896e10ba46cc68706c5034619383a306890196a58822904e20b2a00dc96b11b2251c498801b12e601943008967046a03444b785a3240247fc410869f0f2623d487392e1120903464b5865501a117ee1cc8d7e80cb25ac034806700ca17ea4b5d01112e625ac4a3893111b204644b385a1046a11b4410879321ce2414970940911e940464b58fb18d3a467a7d3c643262a17526e0c91f0516512248fc63f1b810346033806901a217f4032c06900ca36fa068c91f062201a4033806512d60344976801b12e61a7435388590f720f041d083650d12143a068c0d1003625ca068c96b01a20c6c033891f06223ec4324896f00d23e9c2ed90110d46182435385ad0c7621543b6826d04521752808c06900ce407c80885dd1f5d1c4e0e68712a64b050c99254f7814653daa6bc55329ad55c63229372924718b449155418c821752163c1e9058d4ce61cc9338a627038498952998c7a4a62842c4272109025606f80949c1f1b7470748bd8a9a22f2a71c55329c54f3e3219540a6771a549e7530187b24cea8a1c05d22854bf602e92fc890b099c9804483890a1b14241556f883e010403a4d938106364a9c0d3810f354c4637a86ed0f6243ac98883c6aadb1a4437a556b8ae6) (q (ReplayFast.packedGroup 6 0x3da606a825b006a01c4b2a8f691c11595606a82612d0a37fc06a825b004201c485495a11bea021411082610382382c24f82e30bee103c1058def085a380c07696389ecf59542ec820b1bde38242f585ed1c1637fc7b392e1829638127b3cdfd067a082c6f79665093e0f2c07684111ece0fec6fd87cd03c207a48668fc525c2381ab2ac0d52cc101c606a8d5500e245bcb4840719c1235542ec85eb0bda382c6ff849f00e237ac0ec8def01ca14ac6fe40719c1217ac70585ed1bfe127c6aa80711aaa035412d82151be209ac09cc31b1bed01c66ff8e0b0bb2070419e81390e6e1f441ff840100e2004400a914305d20b8cb2a8dfaad335a1412e46f39c0a0354b498d55041637bc85a814b004237ac6fc86f31be60d5412d46f39c0a5a4c6aa820b1bde052c6f581df1bda0b943798e08ad2f4c24aba5695901e1f32379c1551aaa37f403e842b085a37fc70180ed0de55a4e702901502aa07646f756919be209ac8df8df69ecf0704174849f25fa3d9c04280111bea10042ec918c85670acc18b568f867a096ab2ad6551be95a362479669879a110a105ce092cf637fcb348df30416382c8f98df104ca479c6fb568b86ee05a2b44c1d100ba0d048cd9155228245b40098252a3370034007919aa2bf0b5417682ef1be637ec108834104a61ccc8af531d9c16036424a849f0942126c7018dff1c0e380420484072d1216cc98e900cad13101c86b856f21595a1e6f5835d1bf50c660e981cf039237ac6f683191bdd5a162f58e08ad07380cb40c4271c1117ce2f9868aacff184c14d567d80fa10b4704567b885601f27b4c42b0bda3da42065679803a023c7008e09215210b4701842b209237fab3bc06301b559d66f6837302ed59ce04282e122a958ae6fc83551bd54126b2d904890c719844315049a09203b42478e052b3a58ac3f355b985aa0b5c16c82dd1bea37ccadc8e0aace319846fb566f892a382ab36c42b1c1159ae2f68e089dbb127476e8e06acd3082c70582fb0bd6598612e80212169082e32396611bd6082c969d6691bed082e6fe849f1c0a4b4c3e786f123e637c48c28df305ce177410582530682444c6fd566980fa10b4b33c6611c055986b3096659c06598e216807cacc3382c0ec8e4b1bee42d400e965d2cbf036418d565d80c6476438b8df30e8637d2b2dc4171c0959661aa8df8acaf127c1ff5655ab42594e1a88df8aca30f346fe564fa29e3822b26c26504d238246f88d550cc2453c7014edd892e12447008e03011e3b72b25c53f21ad592699e8df8ac8f37bc0e38e9d1bf557260e081ed038a070c6f58ded020214fc976910f26630e6c99851e9877e37ea804d15107fd392e3308e0a90c71b4c70547c183e637b40e181cd1bde40246fd47439c1201f42078dfd085610b46ff8e4b0bba0f2c3a18dfd010a0b9c02f85dd10c6127c1e5833d23d237bc6fc87c11bf601f4207842d07f6572470156458bba0f2c24f8400a95f1e7c482505d87060e748474dcfa95e373c20c905ca95f104420a8de2a947528ca4cd499295e563e28d8a0aa4cf14646344ee79dce499a761cf571b1e05347614e57829a054c0aa8e569d470e647514a2f97f629a408b8b269457563c57949a1aa220d824c2c985134228bc08a8a2a934304440898a9c930b26844c281171335547e2a9951eac87157c2404eb7ac863adc2338e02ac8711a42318e00a3f31a648fc5641838a04e28cec0dd233958fe3f2871b0885324e6548873192558f61b88360ac771a5c1b48d2cac733e4c97e801507f13e467c88fc104ce371a751d0d103c20e3a74acea31ae609a474a5637820e05dab1ac4ef082627ca9c1c11127054fde08b93f7113550561d09414ac67045c44d562f8c8258bab18c1f110ca1d440c6562f8ab6553ab16c089011a487a95ac6912569426e322909aa58f023c04692c6ac574544a5856298c82553aa9ac3292a6939a6046808b0652434270cce191cd1589e46d92f4ac4b023404583b3286d588e8a883faab931f44ae45205811a022c90255df8b66577a2a5c4e30a95588601a80330665587e2d595f2ac3b156c98a9540ac3716b4019828b0662247c00290d1095e05d422b5619811a023c00253738c864dcab0bc28b0732585605382d0ac2716c411e9540a7bb3b649ee94f6ac230e34345560f8af61b52192c325021e0cdab06c68f1081582e655960b1a91582615a9158938f58245a649ad935a271c08b8986ac1710646a0560987d22d02b03c0e901ce346ab02c0f3026d084e10582130669580e284842ea4831a7c92055b3a3762c1aa8dcb5904662a829b6c23504622bb2414c6990d2e182237ec6fd105132e62138610912356cc03a48778f8e1fda439c87300fa47dc34b887706e234b465c842d085634a48538d2690e721cc0a9869706e2327a43bc69706e23492439c8730d2e270434d8a1109de1a649b68a2690e721cc44888772a3626e2448ca0510e61a64448951b1439580623b84a30995546e36091ed04fe39348eb82fd2a3645d2affc5630a1557f609f850ca23b44742e055fb8e1a438aafcc7c70f7957de0e89322abeb03a4ab755ed951e045c63755e38a2a31a2a8dc68103ba076428653b3938208e45134a1f8a32287a5baca83022a292a439c10d0d821b0c34d8b7510e547fe02591fe9813302421e90890cee4eca604c43d1811) (ReplayFast.packedGroup 6 0x1ea489d83a101e200c46578cb129e259546fa83770e261a2c0b48343067e167c29454f180be32c4309868b0c5653c2b4ec777229a04046f683831be600cc08181052cfe5a5c89d83a101e200c46588e072d3a380496283771bea59f4b2a569d9bda5a6422f84590aa21512b4cc05f0c2618b4a78d4f11be959fe658967f1c0e126470096490d1559fe65885091bfe59fc24b8e00ad2f1ddc0808ded039a020c06083831be6017c8a691f52d2b00ac0128071091a036ab49cdf72d2309a46aa567f8cbe5966314868aa29b00940158071049e036c2548e028eef04046f683831be6009401580711c161ddc12780db1c06129425384a31bfe381c70085272299591630996551be945368a6969510d11dde70581011bda07341c18df300be020c0608777094247d48aa880f22a259646ff96451bf959660808ded039a00cc012802b00e214247038869268214942938e031c0246e426190a48eef382c0808ded039a0e841c18df300be020c0828103018203c4019803119621a2c2d996551bea08441bb87770502185470084a123ea44ec0b48525217a1b6a250c1030202128424f8e0721b637fa3bbc083018203c43bb915d22761c640b4849f093614946ff90d71c01595614d92d505290e0eb2c8382a1b311141b9967e9bcf32c434585698bce38221c1c03104b5030606082d50062096c06083831c160ba4b2a438381820b54018969885b317c434540c5a5aa43641cb40c185aa00cc00f8025005601c46f982e505b20b7c6fd8df71bea0304b3b8d55018a51f41c583830ad2379c1338df08e8f488c70445699be60b7c6fa80c5006600ac012801f05ce382c0188cb10c564e3a062cdf300e20b541728dfb05be37d41738e0b006232c414d862b2a120ef2060cdf305ce382c2578e01096a381c16f8df505ca37ec06280c105aa03c4018865705360dcc1c58ded0a4e4b143a388130ad159f6315868aac9312bc3149138ac7f07543e083531bf544360e981cf03aa37ac6f696491bf5101602d8493049e1f543f1886d2cc211848528525018d088665882211c0a382c10e8df5006a0084202840d081e37f4b118fd309c64432b11c495096e380475b96610c2a0f34b1f44059c1637d425584051c0218e430a96232c8f42a46aa5623884609fc61e544b8656512ca29556f892a127c24d8e031bfe3804047884aa63f37ec0ea931f1c0d44a602f8df5010a37ec38087050faa44a47038df9263f37ec0e88deb039a37b408081c71bde01c43e090bb069e08140cc838f263d54ae0e48dff09225a5c70248f59bfa37fc1e5849100c2023c207824f00e212b4a958e0b2ade37bc47a80632cee476438b82ef1be637d46fd85dd038e588cb39556f896e082c217552b895a12dc03882f12cee10ba8f4c8130fa237f48f495731bfd545e1969516a3d3103c12791e91c0e124c0e484c108c254ac85251e99c12392c20781ed049e01a42158d551bfa0554ab787070e121d6c3f59661011e591c74e91e903f5598612784b71c023adc24784c0ac8312cc03882f12cee00744298e08aa5714942b3517585e245d2931c3cb093e104c2ec83fb0fa21c2402092451bde498c6f9914525fb59346fb526380820f2c24f84130bb20fec3e8870922a201848c28df701ce09ac03a8df1202a46841aa8dfb2b421f04b398df4a48b03940aa8074a28b082c6aa8071196237cc15fc2671be20c7415f82bb2489450e30a86529f9b0b8ca954fc5a30a37ca6c9d2fd07f11bce3798e090ffb008c42946f3aa421bcc3ebd66b1be51bce25885091bd6140ca9085d900e232c4b3e8e030de6093c70485e92196382c1738d932d1237b47e68dfa8de759f470184951c164cfc70441c18de24af2099d56f1bf901c670280711be6590470181330926381c0f48dfb03ce37ac1a081dd1bde078c7e2824f0296498c3eb4133ac82380c0e087fd1bde04cc6fd81e503c207a46f58fc51c0e4b848b3873710264d02099d6411c06093c09991430ffa37bc0388df300be070417291f50eb645146f592630de607ea931c0d5077e04e2379c1e70de6381a8a2c0711be65904701824f05ca5a228a1d6411c06093c0388df3010602ec6f681df03c237acb448dfa8ffb5904701824f00e237cc0e0820b03b2075c0ed8d551bd637b47e28dfb01060b941a096932285093e07480ed2cc104ce2ec87fd1bfe04cc6aa966d0ffa37fc06b840d004642a2099c13300e2093c6f941339bfa5a4cb208e0300e237cc02f81c12ade1c04128872d0faa020c0068ded0266077c6f547fd80e237cc3fe8deb03ca37ec17281c103be37b404196411c0607646f780ed03ce381c02f849124c647d27b3c41100ed1ff670296411c0612440388df30ffa37bc10581d703b635546f68dfb01d2219a3fed6411c06105c24880711be6017c0e080ed02963d9c39b91470fa21ff41fc91450a4200448aa82d92c195906b4e8e089ecf052c0388df32c823d9cb48569dad3a598c6aa569f84d237cab4ec0711be603541348138ad3745c414d5691868237eab42c0eb01ce59866f7820b1aa93d9e0e081e503c23d9c6f55655aca637eab15c5ed04b94b666f58f6984164b846f74f679f8a459a038c0d51ed201c496c8f672c553da67b38deb01aa5a4c6aa90b50042596412d4f679ed23d9c6aa969300e13da606a825b00423da485a96931aa9)))) (q (q (ReplayFast.packedGroup 6 0x12bc316829b02ea117a085c10b0266382c012802b00e20bc48a680db0266382c19f8deb0396020c0038dff00ba030424684af09521c847008e030fa2098a085c1331c160cfc6f581cb0106001c6ff805d018237dcb4283830e421f4408584af095238047018263879e596c1fc410b9bee5a1419f8deb03960304041805d07061c84409871922ba042c6f98343068237ec19e82630266382c3698e07088a37d40858df304220cfc6f581cb018200cc038856d0a4a149c700845f0c26492c1404445867e37ac0998e0b1bee0d0c0858df3068237ec3698e072d0a072c060808300ba0e0c3908813006615b429285271c0218b422f4383867e37ac0858df306860d046fd81331c16001c6ff849d0da6381a1a1cdf704c6042c6f980071bfe0d0c6fd83831dba5a421c1cdf72d0a1bca1a1c2632d0a042c6f9833f1bd65a544334263ad0a04cc705810b1be60cfc6f581cb000e37fc078803301b20bf417b8dfb1bea0d041bb83430de605a424b85251c02196422f4133821637cc19f8deb04c611146fb9685070604cc6aa83410eee37ea222c263000e37fc0858df30bba0cfc6f582eb22be37d2131c10b088a37ca099c0070e2637fa085c0310266042cb4293331bed042e0ad8133021600c425086f28217001c6ff833f0062127c70582fb0216098a099c03102660be4b29825a826704ccb4291851bed04ce2ec8dfb1c12179c2f58133000e37fc7058713893e1bce19f8deb0106072c07880c1228104ce0038dff1c16127c19f8deb0396020c02e80c101e200cc018833d0e8a37dcb42825b2b421c6439080d91bea44d43e8837702d21494806845f1c020f3c20040078e8e37cc3798d55067e37ac00383411bf61ddc70481330bca001c19e8033003e0094015803100e232c4389477785de09a46fb4747acd604ca379c133080e1d1c19f86f309ce14323a3c33f25b11c4e9c783bc826f0cfc6f58025005601c43894133806604dc20681332d051c4e7a58dfb23b20d046f94133826e0cfc6f5802500561cdc7038133038a07446f78dfb265a218c6fb4133867e1c4c6aa9015049e37ac0789167219a1c1c0994713806604dc389473789ce0cfc399c5630a1904de19f8deb018203c424684b1095612947038e011c06074c043824f1f2637ac7b490151aa9001e19f8deb018203c4003848d096212ac2528e071c02380c0e98087049e4502003c01f0e6e591c0038df700661cdc20682690fad001e0038e0300661cdc2068025005601c4399884b22ea1c5c98e400780661cdc20685d9067e37ac060824f0eee381c70287c11aaa1eac09b9015084637dc39a90cd0e8e1bc43838df300ea001c12947c184161bcc0a58dee8f570cfc09b90cd202a1c1c3e04777849e00cc39b840d0bb2139c19f8deb018203c465881d309264504041919b1bda37cc08385f28e6f0cfc3bb90cd0e0e1cdc6aa87ab1be61d1c6fb96811c0640543e0d68502651d1e01880710e660bb43a347ab8e6e35543bb90cd0e0e09a43d58df7016e1cca39bc7770e6e1fac207820b085237bc7018dfd1c0a59848f48df70e665904b3747ab867e382421390150266380a3bbc33f1bd61ddc0e28def0416355409bc33f1bd603c480a81368eef0cfc6f580f102751cce19f8deb00ba030407880330eee0bb417782eb1be637ec6fa81d1010a1eac8aa824f1c065a0420685d925761ccc95e4777804a00ac03880da8e8f55bc70585f504b91d1617680312d1d1d0e06080f100624504250c33d04bd042e196810a86871d143d391b304220d0413d830724190cfe19f83431c160bec6f9801f05e237dc13490b51aa90d0e1a1833f020237b404181050206030465887471bee0bac1768df51be61ddc25087431aaa38243e090c91bfd1f066f9805f093e1c6412780e51c0645146f744a18eee0cfc3a38df705da37cc02f81011bda0bbc6fd82eb1bea0ddc08183970686020c06084a10e321f046ff85dd0e86355403689de8f830cfc3a38df702020bbc081864721b61b6a3bbc1011bda0cfc3a38df705de37ec1758df506ee0bb46f982110686036406080f10066457489a828102d2184c30a852508be38023a3d64d1be637e4081810500620d546f3825e8e2759b4206438384ca37c4330964f1c050d0e19f80d9020237b4012802b038607346f78dfb04164cb417c8d552d3e37da19fc02b004a01c406d833f1bf60e0c6f9805f020237b40418103018200ac246871306861ddc6ff87c11c1604d425a84af0e8e380a3e0d64d1bee37e480c90d106291dde1c18df30e260d0c6fa848d00be04046f68083018212c425584b31c0e380470581cf0a4e1c843ed965110d51d1e7038e01039e596c8f14713867e37ec1c18df3229a382cb2691131bed0d0e19f8dfb068637e41a987c0868712341c18df300be04046f68083018247d4390913b0fb60d0c7058445ac9a04e21a1c48d01e200c425984b5095e37fc7038e010a4e4b141e790d8867f0e0c6f9805f020237b40418103018203c401883a1039a1ddc8a6969722760cfc24684b3096a12bc3908dff1c0e38043ed8527258a0f3c1bb964508890cfe3bb8105020632c43a3969722761ddc8a681011bda07341d083831be6041408180f1006600c4b3f969d067e3804b4c9655217a37d4292968a867f00cc3bb914d020237b40e683831be6040c082967f2d2e) (q (ReplayFast.packedGroup 6 0x1b7c2b9925f23da31941d082fd1802197c254848d18661454250859903da2a02250c557244212ec62a448da3da0eec2b986df098e09242ac81fe888b1a74347865518ee47b41d09563180110162c294dc87af00cc0118124874f044c08a8a4487070e0c53d811116850e0e089811514850dae251847708b50d0e50f8c6a8683023c25690e4827304e471b8e29053e38ca19fc1e3221d0c6619492ea85e7373c20f8dd485cf16cc2d68606858716e466a42bf9afa3b0a157c093055d0aee32185d48567191c76842a586224c2a13dc0f722d1098e31f828b0c6d093e1cd869b1ab9082e349906283f31a1c1af41d5892607543ea41c185fa445a09dc0fb2af104e609c8fe105463e3209cc2a505423e0209bc1e11cb5042e23b80a900464fb2078c0ed243101a61e68fe680cf0ad4855400780d2019c6f980072d2101c629b817880cf01a403382fb1c16599c03382fb1c1601a40038d5500e209ac6f88e091bf2109c6ff8e051bfa498c09b40719c1232c40388dff0bda46e41eb8cd5263637e2038c0071aaa01c403382fb1c1601a41358df1026e37e2038c06705f6382c0038d551bf237f49318e0480cf019c0349685000e355402d80710216380c8a58e01010e04e46ff8497079e09ac0788df11bf2382c8b791a111b60d5416e85d91bf637ac0e88ec68273042c701806700e2129406d802f1c1217b421391b882173824034810b0bd6392a085c1391bfe01a418080712ce2097409d92b080d337dc704810b04c6380c0348df305da04e62f6813880d3098c7018df7021601a403881c103f212542478e0b1c020bc404780da83f337dc0fc91e71c1507e66fb820b03f237d416f82631c06093c0038d5500b609ec042915522da4af439088130382042c03480710566380404780db05de37ec1a08deb0a124d0470342b39bee082c0fc8df505be098c701824f000e355402d827b010a1c843d6914284f707e46fc8df722264c7a0e0c1f91bea084416f80071aaa37e41318e03049e37dc085805b01b2123425884ab0966381c7008e0b038258fc0e98dea8383021438f91b3038107e60038d5504ce07e2131cdf700e2382408584a504c637cc03487171bea084421384cf018203c4705908504160c6c18e957d05de0a746fd82b30ebe1d8c8ae880f1f9a09ec7008ded1e4a382c2f2944d1fa6592c29288691c0d0ace18e80071aaa099c95e8df1067a0aec1b58df884c70bb42f692b082173f146ff80071aaa37f420a8dff04c637f41e580f11c16127c10580071aaa016c1fd915122260acc18d8dfb1bde0bac072810a8567098c0038d5500e232c415f42639bfe380c24880071aaa1064127965f0416016c1318df5063637e41778dfb263e4024b39426380e208869738716841746146f985d91c12479c70585dd1bfe082c79282211c064214252831d01820b0a110d3671c12479c70591851be617746ff85d904163c9470080071aaa37d46fe8615096e126c020841f1d6e4b2c2df860a8417103c8c28df31c12479c70582e700e201a42138e031bfa088438b82631bea381c042820a84c701c403487171bea001c6aa80411c06093c8c28df3092a098c04780db0a120bbc80a912900e9098eb118e02844312c42558e071c02021c105cdfd081e001c6aa910d0809001e0038e0883f337dc6f882eb0565070618b829d1f99001e1108e0b000e37fc21580118ffa4cfa003c1f91bee56e4b318e03049e082c6f780071bd6381424881c50296105c0e080112c7108860fc92d28383052c20b81c083f301f46fe96631c06082c6f7842b1bfe54ac8248e0711ea3802003d665041637bc0038071196207e40e481c70386381c6fd8ded0a1237fc8248e01095a572429f8457221e0e2496141f9841637bc03881f91bee59e4110826305e6382c70384ad2cb908861058def1c02412411042f3acf6124c6fe8dff08220f2c98483f884c712bc178967683f307e4110d67b1bfd07e66fe83cb08221244adc824f1bf201841058def000e01c40a09173067a37ec1fc83bf0f9a45443ad87a922aa07e41d38083030259d20e0c1c51b2505d6248841124a104ee70584af1c0212d4703965b079e021c030824f091a08746fa82d722620c640e981d52d0d04e609c84b31c120884b15413980e24ac209bc49f05ba5a1409b8df5010a04ec702841b23424d646fd83551bd640540e89638826f463409d41338b5a1752085cdf5038e59ca078c647096e32bc91040c18996155c2674025839244b2003ccb10066001c6ff810b1bda041c0848025091a127c24e84971c16381c700853f2cb2117a012c1391c16098c6f987371c0e009401580c11bde082c0d59692818304dc09c8e0b02661cdc7038175067e37ac06080f1038a4b847c94139826e04e4131813bac9a37ca09bc2631be6001c6ff833f1bd6030409b82f31c161774b448dfb05de4bf209bc0d904c637cc39b8e07000e37fc19f8deb01e202cc12796851c0637dc09b82f105d604ec7058df50e6a17740e042f384c637cc19f8deb018203c417e82f71bf637d40e8834123c1098e131810b1bda04240838de684c7098c1768df72d0a0cfc6f582f91bf607441798df5010a1d0a131c10b1bda0424019801f004a00ac0188cb104b609742b4950082eb00940158071049e036c2538e028267042c6f68033006202140438df51c02) (ReplayFast.packedGroup 6 0x4dac886850114154436832839d26d604340888a7d21db1b242805065a0ca0e6436486bd21cb15cc36c91d703b624726afc14b1abd436e04482c8a0cb0e7436486bd20ca15cc2cb904f027e076cac8963ca0cb0e7435e86c30d92419286cd2650f6141962b9859320ca165a868c21b048d42e692f8128a0cb057484095910a22413c0ed9064a13354846df50859b1a2fd2840c59703b2413a832d5831efa0f5421391b90bda47aa700c15f022e3802831c15f298a1e6a4dbc9b70eb12dae85295290a1d0be6287954505f24d524d0c0cb2a222682526cafb149a045c5b55055884e4cfa063c0830a4e126406349b7a28e48da4d0d13713410e0e1c18a09022e26da829c49b2281413e0ff859694931b647268a4923ad41363cd81f121d94126971888892cf1e6c0f8896696eb41245ba811302222d32824ca111332045c4e0504781be02625f6cbed07c62f8a371c3230dc540663498695163940563438df09d970c8c11a8eca8bdf045c87f4543873a0e6480c84e30d921b0c35e857b2c1e4d3436c90150772150c25782cd0c5217bc289501987321b2435e857b20324d32700d55d1c0140b60f88a5a8bdf17bc32f50198db2078448e42e185ca0b847d0501589c615ec9a686d90d160784b1b500d8d061a24b4d4fef8b063fba6e9c1c31ba537ee2d98dfa9c5337547144c558386315246dc04111b540261ed96489fdb0e64ae243f783ba0fda761c0311d853f9e32094fa9d07125c7414fe188c65a327b3c4911ecd3dee2d98f7a9fa70374ad74fc5894656127c0c1472aed3da60c1944895031b7c5404f3f834e1ea23d5c1950f553cce31d90469ddf0204ad4417f83be05fa76ec3b52ab53b1e1e994349d87007ca7a4145828e051275cc58128453abe98693228a6718c431b84b30a6539761218247042e573a72dc68f0d2a2d5a3d7c0590f5d374e06f91fa9b9f0164092958b1fd137360f08fd480e3078c07d81a100e1372e29f90bc9a630bdc3168d3085e70bcc6e7841b082e104c6e642f385e6372c210841d1ba5372e82984231b950bce179905484c30be41304e4b8d1e1bb271bc68f0dea213c35386751136043427e4e33a7121aaa5aec69d23790c1618286510cc923964728b5c9c53009c32290989c1716fc3044e098dba1bea5b3c7d102e9095e744850e844f095c1134b638aae1cfa578c15f15e123962b988e496ab40b43534b4b821a52ea472c6df11c92cfea9e82d2937f101c82748e98c8a38b243fc69910fd239636c88e911ca26fc2cb85930daa292625481c0937f15545a58693137e092425b95e70da926fe4df8555169615345aa84d50ab229242ab8113167e523c22d8b67150214645b1869d1d712cfe2aa855914922d2c08981ed0d262cfc048939e967f15542ac812914922d2c089858f0a9a2d5426a8557167e1a4c75b939a9c0f1a442d090c325450bce17990649c0b132c2c94e038436172c3774e01822e063219cc5c324ae0ce26ffc5510c82112c244457d8afa547a6fec09321020ac26fdc6550b3618e431f89389bf31a443498c269bef16cc2db829a9beb27840964df38a1e03e4a6c433986460ce2236c235283611b26f8c36106c60be4ae14def9f420ddc7d94ded8d5a1b2a6f5c43d209a185a6f3c5a124d9375e3498e5c9bab18f484c4db187421b6a6c9c22920e11d0e11a8693108e1bb4862881d21d613bc3a141338c7604ca6c6c2351ab9362e277889a9b1315ec2718eae933b0c444ce4d7d808e0fb4ad380969abb1a54a3f4d55847220643c5947299631a54a5a4caf838a07da632c1511fc531560a79542989b044408a8a6298030f5c2de90e925812e562f5959a950315dc50fc65b0da901a624d806892bf0be485c49438916154422f8482816f14743fb87f90f8e1d641fc80c3016e07da24ec49d07f221dc28e491da4b21b6248cc7c90e060fe405b807491eb128c22b45678932159a46dc421248e45ac922486982a2568c8908fe290cf03d4392486389323fb20dcc1bb00aa06e23fec05900ae06f23ebc0ff277d1f061cc828b2c3600a49f147ad9b6244223d5c0fb03ae05e23d4c055014d1dde31e8eee8ec71d8c3bb8d8d04ce3cfa3bbc26b04ca362a3b1cf351b1209a4799475f871614f23a3c96d0ba51d1631f828b07320b423a1d2ad0b851cde34a909c8e6b2d4454f935f16a51c5e3538311232d1c4e35d848a86bb198c5a7866306ba1a7c5c8869d18ee1c4c36d86a306e21cd41b08505078a1c5a39ac66306ba1a7c5c88bfd14261a7463b871306221b6c2c286d70d7a1aec35c86750ce20ca418c8bcb0e422a14a7c810d066e1e3c3c9881d10b211b43558c750a364a5c617472183e204449c04717940a31d2389c66317fa0e84379c68f2ac5198e1ae827e8b6b19cc72e456d873a06e2278c5b5081217da222c51b09e10d76222835d0c8e2ff4347848d908e1be4a5b435d8d3e12341ae8b7b0ae647b420385110a160794273814086bb197432d848d0ae6497c8f6835d184627d4347851926b50d76203938b0a220d748b98f27063600744a1888d216a1464a93456983da43f2263c4b70491123624685570aaa191c34792210976313428a9484891b196c32e869f091a2dc48f683bb123a246406d44a1a60a0e3a246c6471c9a12dc33188450f7247b46eb91d6888b1114323869d0d3e1a3c4af8b9518ee))) (q (ReplayFast.packedGroup 6 0x491c5954d5187d2217c9329165177a3ac45994b5d9776491c59842238b1a0bd41d082711bf23cc45ae829304464efc6a8905ea77f514c35f910c9aa30bd414985bb0446181c6a886310d7e1a2a6a8c6d32cfa335c6a385271aa12d766fc83a11e6207bc5ae505f9862308c619905d87d24992798cc171766057c7984b5d8c7e2d7433f86310caa195c3038d471a76118c2658d4896bb18fc6fc873f0d961b4436786310b360b9c82e8c3118462d74619505d94b230941f48c388b1b0bd42c686bf0c7e56ea5aed2b32739296682f905b0a4e3ca22c6c2f50b1a0a4c9a282230da61954b3e8697277d16361d082711bf20a245ae86970dba1b2c82e8a59147a16347584b5d96ba19fc31886d30caa4efe3038d4719ae354469d852718624acc6114b5d874209c49d286df0d9e166c6fc8b5d10be45947588bb896bb2cd4a4a8b5d16654e960f786ca8d070e64341539fa57213fa056c0ad00ae04ca9cdc311297d4e2636e86af2bb2182a9c0c39b25c94db661693c9188913a600d84e92b1200da2b8c54d0ae127be34588d3803627ba2b8c01b0ae2234c524936ca6df19544b5536d8ae23dd29b5c9452ada20f29a0c3b50cb21b5a45bd195116e2512159c27105654cce32a86d4a65b15ec9e64e978c7e1b2a485c01b12163a5c14384e88c331b6436a83a10c8e0dec33c8618922716cc32a89130c654c7ea9f81bea63b182c974530d83ae06540ff4f3f86a2568207fcf3f034e049409480ff0f314c2e2d9863f2aa618e2984c3cb07d94c1e1328c98a60b36ac6ce82651b754bf6118923a9d1b18fc3194d7b9d1a35a41338e869af31a6c2aa873e9aef14dc36c49739af209946bb414b8ec635ec0aa814b12e609946bc52f78c0a560a97ac64912894bce24883f8a5d7149422b52e78c86205a971c39d0146191416952e1873a190ca7f52d9816601d2969c6df0dad4b2e11a85a1297e170a8dbc69f236d3fce6da92f71b79006e7f9857300354b162d992c18caa17f295dc26b1b594ac614883948d0718fc1458ebb07261a0c34386cb255b1b3c48f52658d224e72931cc4322fa2b3292bc6310c6e0bdcadd5251a2160f0279cc6050d5e1ae435d8f38904751544118664a3b718144708f428ba316c410a85d0868b0e8c1a291db28193c169548f0529a5492e9b6951aa48f057c6d4521981164dba906c6b70d82164a903c093000d47d629f91f49c3702040438e1aa3f714ec2569528a3eb0c64250c4a1221d47ae1cc838e9fc318547f051e98a1e36fc34491d6a3c71a443498c70a3c3021404080871c61476683d84fea2a70f2c8a951d799aa551a8a9c061093e454a8d9c4ef093913ae36f956689d313ac2748036a10346c418d456f8a9a1b84271856f21021432524c6df149146a609685d4a0671a74819519784c612bc48f4e5580ae091a0a4c149029e39528bfc63f0b760a24319513187320a2c90f491b8d2a246a250c4a1072d1f7604687dca253020c9034025891e03b4012915aa1db07841c49636a133035c26750598d364162832d099216d411e28a8aca80c7018c02895ee9ffb08e491d4e8189c61432713c1e50281318e8679236980f0c747fe47cb9d061f2ca584beda2fe09ba532cb3517823124447c23528ae35623d6c5a1254511ae2b18e2708d5150e1dc9566874f1e64342954083df41943d6839d03de2a3c83287ad0a8607bc1d3839917ae1b244478a6518dd223e63d815f0d7a13b4ab0878921e645944474a6586465302390c3110e410ce66c68c6283df150c832839d0d920e648768ff106720e9c14e81ef17962a1463095610f161ec4509896783e23dca0f7c6bd0d923fc40f78bd314b62f1c08b82070252276c0f8896717a23d0c5dc85171d01259e2d0846c83df1af40f78a7d26d6264c824851714e23d0c296cd8d151507be0af81ef0a5a0444505452d92ce282a0f7c15f09aa045c700956103de1e243c890f30ea21fcc65d852d1c9213dc24c8467008e411c2b5880b0e150ce61d390ed0f5a41942a1839d07321b2435e86c7175a2ff45328c0b180e057c7f88bf3022e0ce46028f432ac2045c26a87890f2243cc3a887f31976392427b8439012212245f643398b4208d419c43a7a0ca2c843648399073a3fc48328543074e44c2884c9b9260e2d121d3cb1513720c440f883c70f621d2c0f88b4f074e4422068c3a3235203420bec17d02f64eac084803301ae103428950ed8f5a419489490ed16bd45b60f1817aa1db43b483287ad22520e6487f8bd6911f24141d08c7b292e223a876d0650f5a44a487686c9021a045c2808c6ea25343b483286c90d7a45b48cb86af0bfe43fc08681170a0244a28cbc6bd0d5e17fc8b69065073236345e8516da0ca45ac35e88e716b145ae590869122d30c448afd4672ac545366c68bfea28b4bcc19d50ed8f5a41941ce83990d7a43b452d8a45151e1bec538899300e645144738a8aa28b08d4873878f0eda0c441375143846a48ea8a0c6952ac543b651d8a690d5e17fc6c68a668f5b1eb4876913b8d1e4e9289bc0f90a191eb683289b920ca0e6458a913120ca150c876868f16422d3c0f887aca26341941ce8a44a21b19542cd50ed873a419488690ed074f2d141d389b8a25b544401b85bb266d313662689e6a1db043487651299b1a31a2890c60125e9445e2d582baa21b0434832839d0d92) (q (ReplayFast.packedGroup 6 0x1354423885f15e21be487991650ac632eca3193cd0c8e0e849108665120a0dfc16b8b1b1192009487e40798d2e426c03c435797ca2cc453989f903e23802193c2710c7a18d2189cbbb1b1a2c42111d4a326b501e66c68a3c80cb019403c8c2682fb1e0c40e90730b8609c42cf863280f330b45028b2a80cb37e40328c31186e09dc59640659bf201e4111817d00ca312ca198313166a362c43287f3166a135427989fe84f3191405182d080cb05846fc807902fa01945f4884716364de455d864503de09e4323827f2a06533a13cc6f913d61992032c2231bf2058403c817d09aa019435c82790c8e1b5c36a83a10ac6425432386b50f464d6c1938615276a0dea193c27f275909e66fc848c80cb09dc032935b04fe5252032c277108e1be441886471706488433284b70602239454d94d300ca10e43d24277908e207413b897f233d09de89d84ef26b505f65f2848d0c8e05f2111c07902c237e45dd8bc1174e2efc1118645156609dc5c14223974e088c13bc64704f1088e42386f910624cac114921b29a62e0c910866504e210e455984b706021e94165407980f230dc7d88c330caa09fc617407989aa37e40b0822304ee18f403c86b50f460c9c1ab8c490b66443432a8633087209c484a85630db60e84189837a86af13546fc835717ce19541ba950326b50d5e26a8df906ae0dd41bbc847103a4d6ca4a913b233e13bc4bf4375803618f436f85571fba1b5c36a83b90776158c2629095087212021abc8470df2191ca5b43278bb239f4532431386462cd203cc4d50c7a01e437a86b5109e1e8c189832717d62f9c34f86550d4a09fca814327a0ee09c48dd8d8318910c4e35a87a316fe2e042d9910d0caa18cc21c8271212a158c7ba86db29260e848de867506f501e626a85a106260c9c03c431396fa1b7c2ab90e484ef2f0413b8bbd0caa09e63f0935a84ef006c47e869d237a36542ab843b0fc1088e0be8647244230e425b85571c9905f613f8c3882c305f40b08c1f18364cac11a8b2882c305f46fc822302c2308c959835682c3088c0b0827702c610f495a864704fe309213bc22302fa30aca1884d523821d0c472422382fa05841118df9184e310c618843d09aa217ca3590971056057c2b1929314e60dd46204223977e2eec5da8bb702c70fa421e925324223c120b0cdf902c22f7424686470c7105860be8df90446308c5da892d185624ac6138bdf087a217ca199361256a43cc8b283e107d609e413b86470c960c4c0b0946b0a5e19ec2b18db106f905860b08163225d0c4e25e83131de90d5ea198c34844737e40be822306ae0ddc42386ed103a21441f492a924da312c33886a686ef310c61884d528d6425c0af856314e60dd661c801b126a1b7c7ba8a8126960bf426592a686af2efc5dd8bb7178210f41f484d51e0a207c32387e08447088c1f492652866311a111cc3118863114620843d19be14644fc417d844605f498e86972bb216cc29e81e31f321a2a0bec58d0446056c1ab8c17182a11ac1058563183215640be43579852088c1ba817f07d2056c1ab853d02123b249a5837686af499461987330415088e111868106ae1b741ed8a592bb21954886881106f24c2c31f957b211d296698e835786ae1636308858c92533b8c9d347e184fe36522c6d5df1ef642946fd435786ae1632235c01b125218e460c843b8ae629221abcc290446181c1ab86bb06ea11ac1edd52923f644fa1abc22309a629ac1f492652382312428c89fa8447088c36283db087616cc88690a506ad10ee98e83db84461b0435d86c507b616cc32a910d0dae4294af543db8b1a088c614860714b210e48528a7507d23ca43f083e90876057c1ed4a759bf230c426a95ff21292966303837508d70fa423587e1a4ca30ca235c3e91e5229645ae815f07d20f6e9328a750ab230ea111c223214a11ac36e948d08ae0f6c1ab85c48ca72e0c908909486af1a5c34586550bfa0d5c49d446b844610e46fc846b182e305426a90950c7230642b186570dbe381231cc27f183111ae11190a508d61844aef446b8446354461484d5087237e453583e924ca30ec36f8865212a1f84235443b96ba142a1bbd2651875088e1118379263a088c1bc858d06f20ddc6a843798b66195431c43779bf2181c5358c290c2613541f48feb14b23ca482d843b16ba0ddc1bc90450da618e4830859f0b720b8c88e952120ae176c32995b096bb15cc5dc4a6b803624d461c86258ae6292413f458d98423ec460e4375988a3ec4620422384460dd434b86dd127645c432c8625274a0a4a1bac22306ea47b460c437584460dd42c688118caa51c4886458d8b1a30a41f48a6a8ca720443294a6ba4ca43145678239166516368f68c3886eb09c41ba8f3106ea18fc8868d510c7e443430382711bf22d740f78d4686eb18fc88686071bf2163460b8c211766305460d8a6b183a13541ce869d0b42417c66b83751a69417e39f8c188b1b18fc886858d1aa330c46118c33256649922c6c63f221a07bc3038df90b1a351e31f910d1a8e30a66168fb11851351e31f83e91a76296436586cd0c62167c861926c8b1b181c6fc8a73073a163435b8d471a761b5c23195e68b1b1cfc61c422384e20e842c682230d2e56d431f910d1aa23cc660b8bb3248e2ca26a8cdf91e6230c46a88c229e6337e45ae8d51176a) (ReplayFast.packedGroup 6 0x27368dd88f1290a467c34e89cd24be111471e89c291e346eca42851911e2408c5b78a511b9e07c43479558a047521428d91bb24be2df48cf869d1c7a2e6a478d4850a3246eca228dcf11e235627fec027178d3fae088833b04d605627eac5ab266d3dd6971936704f13d8e16893c705a531369c38c4c94d7048c0908652947b08d41198a98925b0ddc066895c8b0b161453543db87b624b451e4b1181da2c427abd4111489301654593d918093d2e28d95da9ddb03747764c258b563092485d27112150d1634e83449dc702ec771456b892615aa748c0ed1d210d2630083489d8700cc7614c1d8dbe307270dc0831c353cc634791e29e53137c9014f058d2a4c42335c033260116d633585b48bdf52042f74edd81aa3b72776c0471dd93bae0e7958c8acf07242b3486782a6219a771c0b9233503c60e480f08ad707242b54e9d8c7e585a748c4912b39006604380188e4b054c3924bdf97be2bca30cd4810c312f7e8238ada93cf279c28c851513c9279e4f3851b17bd39f601180a127a912361db83b5091938f620384db1be63b025bfc68f16fe566271dd287125e0d2271bc6b90d7a0b2a702c2bd015137ee2b189be92bb47b44ae827e97431a7c34e8ba09bf3036c79385850a192c2e34f8b0a9b9f272c28c8b889b9b499c50e457d8afa138ca7193929b8b146453e42cf859e0b2a6e0c3212c6536c634c864116c535662ac83769aa3498481a431986320d926a3c39d10fd34d6768800519bf195c22b4c35a31a30d266bc1e706c9312601b865319a9311e2f186d705f60d92622d4a70481310e2bd854f25493106273954a861f15ec1874c3584ba0bb41654c3181b21332615c6990b5a5422167d3ff059d30a66e28eab029e3d5a613c07b0bad30962d79064983f43a49264c1d877615e436c4c1ba3e610ca60cc4db0a2515f6271857c982f4d1431a4c1582be51aa5f2c3b901b50ec602a82d2875f0ebc1d880da977f0d7c1b183af1e4d2ef6344835b0a252eee0f782d0976b0b2c72a82ce9767146428a89b096ff044c2da48fd827a23f2464c6df11912d762b7882c9663101caef4b2987323702193c55f064d2c460a1946c95e31354918879a959b0e74559c0a30abe06ea538c2cf217e39524fcd3ab06c927ae348921c931707bc82c49359d2214c22f1d41f0dad0fae31e9058804b00941f589350dba400c97483670c160ecc36b85e3288d24d6012893509b6262c61f43eb87d62f946c68b1a92cf136c71b43eb926a27ac4fc8a712ada1ec44b383ea9193232436a4a73a8de1b5a4fccbbb17ca29cc4fc8721166129d632a86da94df035c0ff4a6b8b06036a532ca6514d611942318e3894d7408c2348e3a94cb38f481884672049287e2c18a1e94b34c7c0de4a499d92575c887491d84522472500c2750c92522c9de894493d7511401244eb877213aa4d0c8c928c5262e71b8b2e923b3d7ca0992e284f30e7413c4137923a04dc36c497f86360b2a4b6c1f328f124d692f8024925b0f6c4c549298c22353200dc01b23b11f7600d87dc9223006c90c48fd803647a2464c01b149120b600d91d6903f006c89647af80361eba408c01b134114ce00d85328fc3006c6e647d78036373a3a3c01b0e8d0d0600d83408f4b006c3eb46a980361aa23c6c01b22951d0e00d91748383006c0e0473380365402329c01b12d918e600d938e8c4b006cac5461980364eea2f7c01b29a906ae00d81aa8b33006ca98458d8036541a2b7c01b2a21130e00d84c28ad3006ca3e44c78036520a262c01b253d12f600d8fd4891b006c825448180362802235c01b1d390dfe00d8f4a81b7006c06d4037803600da1abc01b20f501964168824804b0094032427784723d8c8ca402586fe2f8c1bf8277004a0d5c488843b13ca2f946fc8bdd07d23bac530811309ee13542b78be086ff0dfc2358d8d165d11ae1bf8c388877155c1bb43eb9b1a26c21bfcdf906fd0f6e08b811313610dfe2b991ed04fe0e8432390fd244207b42634377803618921bac1f1078d0d5e36e857327d6509213bcdf904ee30e41bb8c3e84ef006c2b9827f06ae155c13b8911149109de00d83570aae00948f683b7076a0e8436f857304fe37e413b8937098a15a42cc42778dbe00949f58df906ea09dc8dd8afe86eb006c2ab837486af09fc1bf8c4526da0d5c32a926518910dfe0128df90dbe15cc9f5935b0a3246ec4e1437d91a6247a1bac93514910d5e6fc936d2866312a189c229265500960128064844707c4088878c804b00941898df906fa298435a87932ac22c6a012c2230dba0d5c18980251bf20dd41be869721362aec7fe8b1a86fb37e401282232ac60e8499643758dba1a5c84d8acd10be4594415857b1b12310c13a861886af00942bd80250ae230941ab8df9004a088c2b89389298650cc61e4357804a15c461c43278036028c7af8ed929ee45240de4223864e30fc6fc8222864f15c4012417d8a3224a20b0c29b2b8e0bd436b40798b665552012c02500cb309c6c68b2a804b01940b08df90626009403c8c3117c22cb456482391706211c9bc8647186a18f40be407989aa01e41938abb29122c6a193c6b50f264a146ac8a9a80f32f945668b310ca62e0c191885f0872191c8b2893b0742498c1938eb0804b1a5c36e909b004a2cb42f78a6e804b1a5c36e909b06ae11846fc807902be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fc76086bb00e126fe34d83b30652136c7f886bb0d9229ca1f2ca0506f617e490e83e9298e2d121bdca0506f624b447289bf0d1e50148cf83e50ce60094797925f283a2d3c6fd9096937f1a3ca02919f07d23104339869d1626290459e937b182a2d0a1bdca05153a18fc496868f243a0fa41f2802520b626fc8cf86b50cea1e8c92f941d0caa360c138837b07421b5c58bc6bb1fe126fe8cf869d162e3cbc76089bf221a0f5cac9505ba43a1a3c37a884f281a2cf49888b44953b24b45028a9d140a1a3c92f905a953b2d2490e823307d22a72580c3e9243917e62fc91bb140a2c02557c525214917e690e83e9169228148dd85f88af34dbc2bc45f990f624b43518aaf16063a748cf85f916154876347940f0ce2487282dca4524964c745504fcf875210ba5d9cbb329b516d65a389bb0a3216d2620c5bf20b5306e0198c40864f0e7419345b780524f72113c5b7044d2bbe2dc8fce839f180460d40c7839e031a07fc05501fd13a657784e8870706041c15335a66a0d9298fcb0b233d3fb67f686d8a63b0c2c6fe53118caa09fa897cba1233d3a8e32a92d29d3b0a2c74e912f003e008c76a930b0d0e3a8c75d530b84c6465c22b512d8c8e2ca25a4d12d233d2cf659e83e916914c0633a883d0f16519282dc3e500492ef6b1092c295df022c0478546925b24b488b89e6958f0e7482d49e7925a279c26d930093cf24b42d394850d46528c56389e704fe0c34323960c94df17b45de4a6b87364372496ca6f125a2bbc1ce930b232629aa985c92d24d92bbe496868f0dda467c87586750d3a2d6ca328aee9f4f04f46f8492d94de15647d3892c84ab095461a4fa79f4e29be537925f1d82043489d8f6fa83a467a537c13314de49b26d3c63123f61b6a6cccf6f1b4e366218cc17f063140563429014a60316ac7e552f18aba007c0918a58a35349348d442278656089a70bce17221d2dce5b98360a583517489d52bb852216327d3c5592c320dda535c55d057629ac7d352a9873a4aa2959c39d19994aa634c94e0a54f045c89d4a559f6229522d3c6010b4d4a9625d8b2ea53f1b2416952878b5a49cc96047f18b5a1a643f84255a31a09544bf52738bd2429475a49f993f24b525bfc51916fd3abe0e98eaea4e34b0ca7b4837906e10c4012526da4da52126dfc4c3091517962f28dbea4c7498c4694483a3ee598c241526d9f620d0a537c57312ba29ba89fd505227e0d92933c0cb24c70c6cb165227811a02240659226a4a703541dd85e294df1b7c5378248a463586432b521b87762f9290cc7b106e9485e50d843d140d3c9679292c90c6947663bc93ab0a19369e7b78da704ca36da647c31123b1317e62f8c7f087a323a17fc3b5051e0bfa751cea302f101c696a80710db148464898f6514e9195e32c865701b515f6ac0857b0af947be8be927b2411381602b8e04a3d32e6c8cf51e38a32276a6e2cdc51325019621e80648bf316cc32a895f0bf147661858ac492bf1954ad0944d12bd475e1388deb887200123bbc5a502be37aa032d29300ca51523b2c44f0aa21d942a386850d9a1dda8e0c4c3090546d61f4939c80373b5400d519b86162d528c7cc6f07d231722bcc6df0caa513499992d3050a15e28bac649241107ae06d8585077607aa7ebc4d5212929be5378fd724e54236707865ea0d718dc318865920d5337e66f86368afb4f9c2be45798af20ef2125d08d04961b5a4e8c9d113e1452e764853d0db5452631986350b72115a89fc4e70a0a45cc36c513782f607840f186d893a3278c1d189d08f4b00dc3d29136a25f3a7402a87448897463c225512d8ce241ea0b4c73d02d1257e2d986551272244c319895f28e12e6e34e869f173528c60f88a30a18b4314547512593e24314534511d9896308421e8c3694431bd435a87b10f462882872c38f03c20e52864d03513e13d469ed84889e9f363c7a88f4e987330e4af18c86a0df41bc61f50c583e2302a7a8c4151ea141ee34893dea0ef195ca644fcf889a46d273cc44d0009399e7e7850c8d531aa42fe4e19a1ae536401994aa990b3214019845c9c2f078c2884d57a19237ca4aec27f095225720c2ce191aae105470b80071cf2061473350619e4a4b2475a4e799cf2105473d4d678b664cda6b2cd6504ca359a3e9c41f0fa53f3e06b91249f9713ec36285d49f5b56845ca8ed09ef33ef40a68ed29b4b369c2098da49df70bdc1494d9f9ef23bec6cf82691f153de67d692bb1ef10a8e7b88e2b05463e826d6cdad1f9610547e7503b894a133a814d03b1b8e107c81450598c824162212c0730849417e178865e9e57548c1b147d3882a3caa212c4bb084917063b4826e89f31a4c423881d07ce170433b91c0884b0f8c08984250fa613e282dc55310fd415ea1086a680375874b17855b0c8254ec9ea80570036584c052504ba5c609e4175969a88970c3c9a6844b02e200da2dac5b52379411e8dd8b991b1a2c1a822c08d0112485a812c10d1e7938ee2ea868509f9333634c864329c12e76b0e9613047e006a5c6c08d01120b424e7d2cf1b4527363008e3a924b33fca698ccd05c624924e4c3a322f1271607691ee91e3190497895cc90f7521443d91bb139e14645c6925f173921eea4291bb11e227346e7887b0d1e467c4238671106209fc1bb85710c8e155c4e48617087a2712811c10d2275) (ReplayFast.packedGroup 6 0x32560aa8fbc925f0e2c7d045d18ba224ba595c6970dba38a24b3c77f12ce18ca559c6a3068629b69bd94a28b87170c1148f748b6f076c1024489813e12221c2c6bd148215ec1c243db87b627cc536811116550fde2d2917486bf15bc1af4327a462197a13cc3271ebe0e7455980fb0116028c1fb827925224cd48df8dff221e16dc7f443f7864e3d7c1ce8ab301f6325404580a30d324d1499a8dff29ee4b0c1c693af1f310c9e1fb8327192a1a642d6924c992b47042d695712c324cd452c8036864f4acc193839d0abe028c0de83f72c321a642d68c95021243da1fbc643255253f4a7b832708be3b642af962907ee538c64a4327a9ee00cc01183d9040a03549688326992b4cd47ba4c8baac21e2487991651976475c6b64c1580e63252341c55302e61a0a5b2cb6519153046114908296cb2d949309141182124161ce869510be43f435a916503da2412269c4d318294fe634993f8920b1e4c482543189863b626f5c2711bd614c2a14c231293d483634a92090cf2226a675c6e10492483497493cd200633aca1483530a2150a6370920d04924ba4675850b0a22139c0db4de39fb640741348de2a84b17ac17d916e971f295c08b8b8e99d74cfc857803309ca14340ec8ceb0281508e5a0823115ad508629f959290c70f3423388632996025a9c3c691270d40ae590830d1541276601095c08bbb02144ec43ff80ee0ffc81585dd1f693bae2938eeaa83f4d6c552541d8616420a584d41b161208d4552541b96122bdaa09c68f280937266e48e4898931a6462454118266529aa07c6410ca61752a02c6b52852467a880d1010f354fdeb2f905ea41f4fdc2f147ed99120c1c90743378f161fb419b54038bfe560a973c6dd25cd4fde0148feca7070c2c128920f19110cde19b867b09e50aa618382a8a20f07c49c1503390f6441c81953ed95524c2a980c2a51089466e8cd93011cd547c618582a984620aa48f8951895870c441858ac2a66b08fc11e80369c171a1c99a4dcf9b9e2e7a208c46907df104438791af22a20f2c0ba83ef0bb2382a389c6b90e2506ee0df81bb01f604aa51eca3d164608c456153e38d921b1484653df8bfe578256ecadd04622d1a9eec5032195396675d868704c5395e1f493f69aeb1a549814d71891e118c4364d5f87123e6223ac47308e92676185899c83b7076c0ee93cc890b054c242814d1cb105166b88e571abe05140a88d749abf395c6af8d62a7b70c2c55e414b8296367a9ecc28505a14f5688982caa7a3094451a5385837e4e140de53c9a37e08129e3d2c308ad4efea7e84cea77b0bbc49d53bb84c2566c49d46078c0e3d6256ac4bb15a94ed62549462a7674ecc4d553ad8d2a5472358c5ff0d614e9e9c98357025d4d9e1438226a11b0b449b382d2967f0e7459f4f87a11a518a167c643231a3e1c16753a58d321a142d78fa78ade3e9c01b539d8c8608fc9e553938c8616c411e85d486af1a149b98356a59b0f5c9664fcf89663f3a9c2c1d704093f4634b86dd2135244e196938486f319549628fd112260de42049594a71f44548b782fb127547268e48e6aa7131a4c34a8b2a8a6712ac29953878d261a545a3537d97620aa460953798a0e10ba9b6c39924652bf61148afca6b72b8c08b8a36a68b4d9c971531d846a4caa984c23504662a7a7a8cf5109a14bc6119823513354b060af8b56a54f0cb4aa44f2987ae3ca294cd2c308b9478e312844d824641a21eec5b3081211341ee51c1889a53da8b8c23920f5456e19490fb0732496c1d985e2a20b45c4b0a50fb86520ecc2fd50dba92226e284bc4c3085d416eafc9308a0472bbc22682b7050a47027eec09d25e1204699588e485f3204420182f89ec70ecc2644dfb811a436a515ca2b0b6a21ec7ee855f06ed29661448278945721ec2da85bf1456028c94c8afd08fa028c2af8d19073a54f47f481bd14b205ac1024afd84f24b8c142831a945728ac2da855f1fe128ae51594ce8ecb18f42af839b0eca500c57e476582e61d92274c55329c613a25c5c63d089212a4b214b87a7a2443a5a5c35713dd2cf655487ae95fb113ca6b4a2b8d4628acaee8afb937214645a24aa9806a4df254bd1e3178d295632b8b28920b1e6c5a589048c6b08e484145b5a3762a5caee887b0b6a2bec52a8a8d045212349538aa8891b18f41cc828b0e8a028457780890ad21864872848d0cae112431a4aa9abba2cf45544a5590f628b49b78a5495f72bf454b8afb0b6a21ec31e8b3d2276045c5268b8702be467c6d48c4117152bf62da8d8910f52bee2da913b243a533c08684ef1e7a294254bc87b0b6a1a4457e8dfb15f63d8c54b936f263d3d8e5c1864704fe2c1a6fdca390c7a3624582919f10be057c33a8b0b22ca0e04620c2711b052dfe18f83e584520f9259ec55b25812cde2d986551b06101caf94b139fba10ea54ec28301b529ce3dd915a92d7191c4b545b586f608a45a4437b8b6a29cc54e892d06f62c4c89d811114392c4e1bd892d15152a76811923c94e729cc1bd892d16b129ce92f85b5925a0dec506913b0b6926fe36f89be948307bc1cf4a3f8f523d8a4dfcc1d0cae1b5436b857717c913de1f484f692cf09c4a5e45f98d1e43ea1bdc37b137e17e44b38b3a937f497c2fcc37b140a28fc59b8b7f13650f962fd910526710dee2fc83e506f601c61d983291fe2)) (q (ReplayFast.packedGroup 6 0x11c85c812c834f109c7e0413b80824912023c12d008e38ac09d81a70ab24ca209dcfb5008e38ac0d38f41033a3c2c0e18181007604ec6d1804101ca07dc3ac870500ea10847de413b808e38ac02a8fa9008e38ac02a812d1f6e366c7da83cb1f7a01840238e2b034e3d040ce8f0b0386020c0d88055030204b467c80a9027611fc15e911b0b123dc47d08fbf009a0834aba87c90dce20d48eb413b80763e9407581f70eb24544aba8fbf094e1c5426540c388363ef2023cfb5008e03748218da2808f3ef40c0813b1da6030c9548f0b008e04b401d842108ea449c7768fd308c23eec7dc870709461d6c6e98f410b1636bc45e8195a14a142a061c13b1da60604096803b19f206540cf8f4103523edc20981d508c211a42338fbb1f7220d46d188db1fa63efc38087070b1214fc3e3875b18b607dc31180c307fd0756023803b08ea4aa20d4c1951e8204ec7698047030200ec0d48461012e1c443ad81f7039208020d4c1951e82022c0238181007606a404b870b0e221eec3ad81f7018607240e38fbf1f6612c495f87e108d63ee49459668835311a42338fbb03aa3ee209dc12d008e060401d81a90f9a1c4409d86eb012e3edc7dd846108ce3ee4852852503aa3c2c0e5827a83ab12940c092bf032a3efc7a088db0b22132a0d4c181007643343ad9237195e3c2c0ca8f4082770f2c2098047007655ccaba83fd07f252c47dd8fbf0bb2030c24f8fb90b163f0c7a09243053a404c7d282a126a23e82096c03b09da103c0d48fb5027604b40c082a308c211dc715804703aa11d67e980dd1ca50a8e0d48475027504b609d81a9025a11dc3d4412d835213b409681d58e2a368a096ce2b025a03ec78584ed081e00ec7e987010e5a03e4421412d835204ec25184ed03aa04b42078e2b00763f4c381870d1ee21334230919d26260a741518fa5238e088209dc13b1f7908062848fbe82773f0409d88351b463ee40d484ed081e00ec2138fb704023ee427681a9084e3edc24b8fb5027620d46d1804100b6021c20780890a3e06040d3819d1e823c2c072924511b6070c3808fbf0faa129c0f3856b85aa036a28fc05503aa42cc09dcfb91f6a06a4276840f00763b4c7e08427085a3ef47db8da30082147c0a894b11c561f343e887a9219a1c242309237248a1f2c7858f410a4a075c09d451f9f6a0104276840f007606047768e2b034e06747a08f0b1f924912100c1511c5506a60d48fb483b31f1c39683f9002a459a0d4cfbd1f7613b4207803b03523efc24981d91e82080476988351b4657d446d870903021fac3f2886c8403124c2b580ed0076203c40987e90eba130443b8cae83b307647858195040507667dd81d91da613b401d923710c643347db87072bea26a46d141d983b220d4100851f1b4506a682184ed0eae3d044418ed31f7600ec6d195f50e021cb43dd91d503511d5e27687571da6220e41a96028eaf3eec07684ed081e1d5c3f288831e1603ec0f1926f14e605e2441cfbb09da220c6d1803b10c63edc4d4c42b1f811d5e0e28fbb00760604ad187570e1a1bac715819d136e3c2a441c1c51f763ef407684ed081e00ec02095f523821c1c384875b0fd632bc0c087e510da12541888fc323ce3e9243bc1810fc9218e6318f668fcb118423487a91c55147e01d8181034e449c71544ed89da45846d144ed80763ef47da842113ed075601d851f1f763ef40ea89f7083a3ed20ead4450a3e3f040ea8fb71a32103c7dd84ed0f5238ac3f28fb4908748dc76947e59ece011c234905a83ab34642078fbb09da00ec2158da31f6a3cbca2280412bea42943d487031f7229943df81d48fc757d423183cd25de1c0a28fcd1909a2147c7dc840f1f6a0f34276803b1fe226a4715804708ce0fb43de87c50f8e1c24a588fd31f6e16462148da28a3f346423ac4a309990c5e43b851e83ab0f341f641a9a46e3c2a0a8c3cf092e220c7e9403b82a23d043f18da31ef2076410281511e8207547dd87e31b463ef40a98e8f217206a467c925f03024c3445e858b1f7e164478583171c5600ec06e93c51f6a218c7dc847511e91f8e0ea8fbb00fa1c562168fc0862f05447a091f7062d07560ea91f703aa05447a08317862e3a3c7ec8f791b4507560ea8fb4862f4a546d14295a4162cf20eace2b214e0a5490981511e8232546d1846903aa0a7409387150fd621b20eac1511e82444c7d98c951b46016c07180810fc60604375870b0f760c5c8e382d505d60bc43ea81d51f423f0c0e881cd1f7e3f847698f0b1f7204048fa81f28fc705447a091131f6632546d1805b08d2038c040886d0fca1f8c38d831705aa0bac17887d503aa3e847e181d1039a3efc7f08ed31e164bb47dc4295a14e368c7d28e2b1b2e11a438787d910864c4c330829d05423dc47e18fa1042e34c417b82951f72184cb464d979b4645446cb92951d1e01649598f671f6e3de428392d0a5673a3c07c8f78a14f38ac8538fc0a28345043de50a780fa10ac7de90a71f6d325624a84931f8606ac7df4151992a368c0a88ed30286410c7474d7d88d235f20a8d2b31d1e05447de52b3992a4aa641a8da2a52b054c7de51d781ee3b4a8eac7ab0a4a14fc94a8fb8a38305548ea924494e73ee4292848f14e64a528bac5091da545063e38f66a0a306248289324a1ef19847d24f7588423ed26ffc6d31f65) (q (ReplayFast.packedGroup 6 0x2de044846b1f8607a425880db05de43da059c40f259d02c60238e8f03120052053c52508bd005e7da80a7030202cc00b8f0b01623efc0238e8f01ea038c7158fbd00763f8c05b8722814f038c71580b3009e02c47df8fbd008e3a3c01d80a708ee3eec7da841d09de14740238e8f0fee02de3968f81023d02ce0588fbf002e3c2c0718e2b1f7a368c23a818701ce3eec7d2847709da38147db841b0166060410040b3808e3a3c01d837b1f6a13bc18b95748163011c74780171e1603d40718e2b1f7a02cc23b8fbb1f6a02dc05180b11b4603a4392818321423d02058c0b301c638ac7da84771f7611847de80471d1e03c40588fb6823f462c76940f18166038c71580b70142214c7e040b7808e038c71580b31f6a3a3c00b8f0b01ea118423b8fbb016e02940c0803b1f7a3f8c39487072bea368c39587c523fe3edc075d67b1f8102de0238e8f1f7a13bc025841d0076013c02b8da31ee257d438187bf223e0fcc11a811e816712b40238e8f002e3c2c07a80e31c563ef401d8fb5016e02ac05495cb0302008c6d18fe310ce115c39180b30a4a374205bc0471d1e3ed402584ad002e3c2c07a808301c638ac7de803b053a02dc011804f00ae115c0b28da31ee21494309805b084231547a0834105aa0a147d0820d04fa1dd438286e92bea0f2c7dd84ed1f6d02de7da91fb095a011c74780171e1603d40718e2b1f7a00ec67c80a703023f8c391873d01d63d040d780b708b63b0cacb852502ce072c0e68ed31f660c240db40eb808e3a3c7de80171e1603d401d8fe30e4e070c4348fbb01d6079c15140b78c260e740c08f0b008e33e42b68e9706820a147d0901b0da23eca058d14123fd005e0718e2b011e02c47df84ad0a7e078c06d8017030249bc0bd8031003e00cc08380a7014a372c2fd847b05060e6423582ef20fa2ed200bc0b71f763ef40718e2b01623efc256853f1f6a10740238e8f09de012c0f1808f01b600ec0788ed301e63f8c391872b0ee21f1c3e295731f6e4294b25846107da005c0e9916d032e2c447a041d38c260b541b9828f05023e82078c0b11f7e14fc256808f020205fc8e28329177d03be8d787e71d2102c605b8fbb01c638ac7de80471d1e00ec05880ef032e3d040e480ed03ee1d648a38f811da6077c7da80ed007607240fb87590ff21c9c3aa808f0872011c747841d18ca002c00683d10ad603c2077c0b101c638ac05b8fbb030e013c7de8563008e3a3c1d48fb51e7a13bc53e824921763b4c12b8fc110a63eda058c0e31c5602dc7dd8187009e3ef4249808f008e3a3c01d8181075211847da804b09de107405884c10fce45448a391af0ff255d47c083ed07e6148c7db8ed3079216d425582cd0ade2efa058c0b71f763ef40718e2b030210e40c383a91f6a10740238e8f009611848ac849302b600ec05880af01da03bc7a08fa521760ad48c18ed31f423dc41068eaf21a624d20c3cda301d211d205bc0e31c5633e42518477016e06041d480a70156368c23a802301ce039422c8fa51e8218fc16090a3040502de0e9854101c638ac0c38fbf08ee3ef405b951f03ae0ea47a08da311b63ed205bc1d30a72011c76a80e31c5611dc2518fbd1d1e1e3405b80a701564ffc00f80231f6a0dec0bb845909de2a0c1cc863f2782133205bc1d301c638ac0c38fbf08ee128c7de808f032e538c7a081c9016e11641048da301ca11d2104c61305aa013cae58037053a0a14104917f1f4209f4a6f82bc816f011c747803b07920f4c7da8fb709de104c05b41d381c638ac0c38fbf08ee128c7de80471d1e00ec85284571f6a3edc1e484ef082612720c3c477011e14fc0f1942106d600cc01185b9221e02a432b891e81c73ef40238e8f007602440718f410312147c00a8fbf0946061c785853f03c61e347da84ef03a63b4c079824508c22daa0e9c53f25da0fe40bf839b0b2a30c20c3c0e31e82147c7df80471d1e062400a8fbd0546079c0758727044103ae3ac80ea81c715940e980e3085201f2071c1d31f6a12ac04880471d1e3eec00a84690302061c78590bb12223b4c0718fbf257e592c29f8713268245b2071c0e309260ff20e9cfb703a609ee7de80471d1e00ec7da8ec12c69074e38a81d284af3e04867957483a73edc0238e8f00763eec00a8181030e3c2c85d8ed304ae3efc24881d304f5147e2b280471d1e010c7de803b01be07240c48ae1002a07dc23087591f6a4544aba8fb70852147a2b2cda301ba11d228fc4ab099513b60d3960087a3202c3e384931f7200ec25584af1f6e3f0cb2b85db25e6148432886a70aca0f4489490f088eb368c7de80471d1e00f401d8fb5084213bc44840159f763ed400a841d1f7900567dd8fb50076011c7478fbd0dd61c3c39380e309de3f8c00a8d7c87ff105c7de43fd8102011c747803b01e6074c7c9932305aa1cbc488870d21c63d021fcd3ab266205fa1efced3038a011c74780df0076414217ed3251da508860238e8f030603d401d8fbd1fc63ed2075c78d0946011c747874122ee03ac7d2822105de37ba075c1c3007603ac0fb42bd80760bc417e8fa505423eca151c0471da63a3c07a803b1f6a3f8c1ef8722854303ac8f2427b81e64bfa100c0471d1e03d401d8fb503ab55d462c8fe28353011c747803b03ce07740f18ed31e823c2c0c18cae825b57d48e18d70808f) (ReplayFast.packedGroup 6 0x38ac7dd8011009203a40214049802e3ee47db94b10fa21c240098181002a38ac00880471d1e00ec96e8043a316368a009c00b1e8242ec008ced31f6e00447df80471d1e3ef412b8fb480233edc00b8fb91da60044027804b0e5e1c3489a94b1002601740c0804300923c2a021c18100163d040238e8f0116065c0d58e2b1f4a010c07080968093002c7a081dd0fba3e840238e8f01e6405c6ff40139f6e005c7dc83cf092e3b4c008804f0802012c397871b0886169474194b1081e004c0238e8f01e601840438cf71f86176c03d8f7100921b9c107805b0a523c2a02ec00b00ba3d0202dc061002e3ee404380471d1e03cc1e780490dce002c7a0805b00bb05741ff8fba80b7011c7478049223e1c340058f41007606040cb811b1c5608b404d404b802e3ee47db8ed30022013ca58840f079e125c00980471d1e03cc03080870076581499092372bee0cf47df8f0b1f6601ec7b880490096110c3ec86e9041a3d947d0404b811611ac00b804a809f011c74780f3002e3ee41e7849700761f243e6871b219a110cb029321246e57dc19e8fbf1e163ecc045846b00973d9494540139da63edc00b8fb9008e3a3c01d8da3007a4a3400994b08023011c7478ed3002e3ee47db8497007611847da84671c5600446d1928d009601dc009c7cd0fa2433438492d9264500460238e8f01e6005c7dc849700163d0401d804f07524cbc0c08f0b1f7a072c2098fe303b21c8a005cfb5001600440588e2b1f76005c7dc803b025a273a005c00b00223eec07680171f7212640238e8f081e3ed402583cd08c613043f391af20223ef2008c011002e3ee47da800b0932072404380471d1e3ef427780b71b46016c785805d0a4a01a400993ab263202542098fb7213e3ef47da80171f72011c747800b00b63c2c03480870932072400880b71b46004c02e8525275605fc7e0839b03da4d1c2ca4095807627ca034c0171f72021c7da800b0932072400880b71b46011c74784ef079a00ec2078429093a3eda02ecfb51f7a011c74784ef007601743fb8069081e1472034cfbd00ba1fdc0238e8f002e3ee40058fb5093213bc1e6803b0ace147440684130e363edc22084a52321017600b8fb90016202c2b3405b81ea060c2938c65262e3da2008c0b5002211d200ccda31f6a011c747803b1f7a13bc21089f7247a27ca008c0171f723ed41e6800b008e3a3c01d8011081e10a47db91b31f7900460088ed30016158c00b80471d1e006407a8f0b03be016c0bf950d059900660088ed300f63dc405f80b51f6a002c0e480171f72011c747803b00ba3e8417082e3041a3ecc7e18019026a1d6c04580891c2207da02ec0111da601747d282d51f6a002c0238e8f007602340348fc305d23ecc0f2884b1f6e02540ea8fbc812b011c7478181031258247154069802e3ee40058499008e3a3c3a181df1e16060c775405d85b60b5c16e8fb31f423f0c04681348023011c7479325228e1d6405a82d50016072401d801103f5016e04582d501b612a47e182e905c624bc7d9401186060c6c7d2400b802e3ee40238e8f1f7e3ef4005849709363edc7e1801100b6368c01e92450e021cb428482fc80b73efc00b8fb90016125c7db848f1f7610a47da85090027011c7478fbd09de005c7dc803b1da603cc96780df1c5500467de840f1eea368c0088fc080173ed47de800b1eea368c7df84131f6e02cc715850907bd002e0058fc300d23ecc0e38fbd1f7e005c7dc8087008e3a3c02d8da3007a039492280130e0e0b843ad81a90fb9016e0058fc300d23ecc7df80ef00ba016c16d82e11f4a46fc3ee405d9f7e01847db805d22e9016e7df800b1f8612d40348fb3038e005c7dc8087008e3a3c01d87190faa1c343aa805b1c56022404a81831e16078c06d82f11f4a0efc0fd4095838e005c7dc80870e321c343ea875500b638ac01d95a301c63eea02dc1c7008e3a3c01d8189012a0a8414e90131f49002e0058fb48027016c88c9244801701a47d982e9038e3ef400b8fb9010e011c747803b09de02dc6d1801300ba002c0308ed31f6e037c71580b301e2118423183a91f764c64214892a81e3005c7dc83cd008e3a3c025803b07da1ef43e187bb0e52110408e85250302060c9d58f0a81bf119c1224013802e3ee40438fbd00d23ecc0e382e9016e368c0238e8f002602cc71580df08ce57ec38c4013802e3ee40438fbd00d23ecc0e382e9016e368c00980ef81da037c7dd8e2b01c74d1c7e04013802e3ee404381c705d202dc6d183cd008e3a3c277804b0076455438c8ca50e4e46bc8ae875507da11842338e2b009e0ea4ae58181053a0a847f18fa50026446c7e68fa0816f016c21080e5223204ea034cfbd1f7e005c7dc80471d1e07a405b84a7097a3e847da804b09de0f340348da300b61084072813b0e021c0c38287bb0f7e0fb42338e2b011211ac7e185dd10d6070c0e285251e163b4c0bf8101075e4712034c0471d1e3ef47da84ef1f7e005c7dc803b00d23f0c163846b1c56022c233824501ea3c2a034c0471d1e3ed40258fbf03d202dc25384bd1f4207b400b8fb905c601a41bf808b01123c2c0da8ee71c5621bc23390de80d3005c7dc8fa10c2a3ed47d28fc1085a453c7b88f6b0ef61f6c8c88068816f02c47158fbd1f763efc00b8fb9008e3a3c05b8fb71f6a118c077846323fd)))) (q (q (ReplayFast.packedGroup 6 0xdec114940483ef50ac8cf41e5a2762c520efc1e503ee01745dc81df156a0c2c4ed807304de1da43c5867d1629077e5d681e503be2ee418889db00e609bc3b7876d108a1ed41ba8a5b04f240845e141e5962a080c0ef8231156a09e45d68bb903ee017434981e484072c540fb805d1772080c28b89da840707dc02e8a5b022e077c5dc8209041a080c4ed8c2700e635ca101ca5b04062f5c0ef81f700ba045c1048231156a083c75586ad03de21fc2a88bcb11121fd43dc89db175a40b47b9420f83ee01745dc8bc3084a276a106c1df0c8608c455a420983ee04a2101c1f700ba3654a008b14840350e442741fb8ab62e720fbcbad162a1a545dc8d1903cb53bc5e141df97a207666c68b1483ab1e2ca6641d3a7ce4bea0e6cc4d135d07261b88f2a838b26ac552811515c5070e6268a3a836f08d463f41af914a2e7a0d5c65706f9037e06f8ab08353044454741a78d2a059a0cbc46106f506561b88f6282cf26e40b38195016e26ea0cac18313820654974401386ce4eec1288012832b26cc0c189c10c0a26c40ca83a1135e4c040bd4195a3da26e20c3c6dd28760ecc194913e830726e48f683a10de626ba09cc6011e6502de09c89c110f226e421d80b682a31ad477a87b9096e0f1c0f6859c827326e409c956d109e503498889bc816f02dc4de89b3281626c434894ef135d02de34880b7133608cc7a340b78b421b7c4d980b71382054434e90870c7e4abc11483e906f6205c4da40b7830626c44d9925f016d060e4d789b30f5a206441e817b8976393a0b3c879087505962ab88e882bb3d5c7b94151938204e609c864711ca168c347922120f604ee25b82290086393209cc27f137104d6a97831a825b16b426d8133266e422c27e411f8d3216b40999571047a0a2c73c8638820b400c34b857323da04748b9810500664cfc285411d8a2256442f493568203045c9fc40f7a42e28a207ac0591dc103ce50d8c670a2e30da078c32913f103be5c78b0c81db1b241c7839306625742075c8e324762432071c5af0ba903860af8c8a80934bc402440df84662e8a065c11302222c0a064c5ad04c608f411f961b08aa00da063c15b07424b5a061c05501f6067409240bf84a2002a05bd583281618149c39169270e2c7459191b5164902d602e83e924ca02ce7048b5a81631a7482b85de813736bc0ca405d968a1a545f9956300ba2fcc36e809787421b5c04ac64701170c44a7440778842108ca34405d98de01dc637868f00ba2b6c0458c6d012a2f1c1cc83b3246643740ad8271233e521443286710ce61a7440392090c8e2acc36d922918c102565a2809518de467ca42869d18d6025c1a494a2812f31bc0458c6d0d1e211c40e939918d102560458c6d18de1a3c02e8adb0c8e2d148cf9485108e48ec338869d106208a4904861704e207bc5598c612c1a10f4180922b189d022e637808b178e2d1404a8a0518d10256947892c8117017487d8ada80bb01745f94077a3762e22034c69509ad017602e8c6d061a2d146c68c6900bf1a5411891c90566420a02ec05d00bd011618682750d1e583442f86b52106467c2fc8ef50c9619348b2882b0f0e19c433a91950c3a0ab41c080451b01017e309829d1ffa29f450581f1232a1ec437a8695168901761548b4480b719241888822808f08d4188956d0b8100f60258047169200f2025ca3d0622012a027c04306ed012e01e8a3d0bf20f041d091ed2495011e0238ac3007a090c18e83711f06012428c924b15ba010c7f84049934e08c44dd4047a90a00f2021c5570ab20dea01ec31d0486323c58483711f0500ee6ae8810802f302c6468af317ae0aa45af4015808600f400a950b002e00ec0108035279e0d7c8e982ef1e4d00ee00b803d09b200ec023823f274a5792023c03d002a0c74a854043807a0054a8588d92bca0c7200bc03d00160cf400a808b011a01fc044808f1c86371c7f290371e46037416f8017008e3ba482081cb01ee414a00bc015007a1364021800b011a3f9416f8dc70112390c06e808b1e46023c81b805f008e005c28480c7207d011e06680cb019200f426c83268087023cb0c80cd011a2604a85905f20d900f601e803b080e073a01ec03b042a543c88a803d28e2173a01ec03b26b200548b780cb042a46348c4840f274a015c02c823f1d82390c6e38ead250226140c0885d02a640f201dc03b22424ba4ae6892d007a0d2436280150cb60ddc26684348077010c18e92e9125a011c3238043002a368447086d704c20d4401d4047a5d224b401e801500923684023950f004200c43a3404980860c72023d01f1bd209ac7cf4043a5d2005432193cf03de57842d58c3506e23e4201ec08d011200f43218bba807b022404691cb0272231200ac01523e600f42e985d70b4e16c435c950f2a461b5a01ed1f325b60c74780403b991e400200cc02b006223f200bd02f208100468fb887b16ca0044532825117090056974837080173ed47de8013081e011c74780111b4600f400580171f7200ec27787e3034e3eea009c019002303ac005cfb70022002c38a827a80173edc6d180c3008e3a3c01e80110026060400b8fb91f6e0f3c030800b1e82021c01d8cf902a252c448c8e2b0fa2447c0cb87091e164b7407a80e70dce046c7d2822b244a3dc402b847e802300447db840f04f500460098181002a) (q (ReplayFast.packedGroup 6 0x399a1eec3dd025110a6081938c884b0b4c0298e5c884711f47f44401918239aa1ffcdad1b4a108420d8fc687fb1a549fd43f9862227b21f8c62b0cbd051e1f9848507e2051c4b943f39af6359413582691d090fc624292f887db0bc49de43df8616424a1eec4db1be50f6e4d28a3115810f468b08ec0879f04549fc43cda1ce07621d5c3ab1fe50f260b78aef1baa234c31e86190d9e18ca1d7c5a122e1069e0d383c90026076442386f9075e2754a569274875f0ebc0ec43c9871e0764a0589df25ee277443e925f0876275c82e89d4878f0e7474b438f93c6059c1c78a0513b90e3e4f18167071e24b411481f6875f21f421d438f9c96278a1bfc68f0dda24b487593fc86bf4d7c9448e6a8027004c1af43798452504a009c379004a477c4fd833d00250de64f2837f133e0c340b3837913fa017c012437f9386059c1bc89fd0c7e009487d89d306460dfc44d89f725c235e41ed437f8d92279418881670d2a05444fb437d8d2a1cdc91d86b5060208a43d1953705950de6012837913ca0c441af85ff13f61924332883d2872059a1bcd2e906bd0dd611a816686bf27fc0b3802506930c4ca0943418a2a38ca18bc5591a8d0c4e114892c8607012491d42fd8d724232064d6190191006600f801885c7157c24442e1972a174216dc1071ec10b5e31f93d885ab16cc1bc42c789b60f72161c39d1fb90b062d593de83f758bc0fd42bd83c2357a159c08d25750ab6aa78dbe854b19fc80a42a3a50e3dea13dc109229509ce2a8844a839f073c2d34257822e13540af9063104e52ba122ceb5007908ce8ef8024820b560c2b9827f020a33aa115cbeb061a2b4a0bec39b071d057634a86ed04624e5a096c31102a102cea758b9e808b01dc5ad80450dba239c5ac916b008b01dc5ad80b311ca04b459d8b21008a2d7c43d817d16b216ac496827304522154188876d0df209b43348665049a4a943238666816704b403b8b5b008a02cc0ae8b5f0d1e0dec37a8229109e09cc5a48b5882bb2c8403b8b5b23be09ec5ac956d0f6102ce0598b5f0456057402e812d167601dc5ad82330c022c045ac4233845601dc5988b5a816708ac03b80b28457057402e8693025a2cec59094ef165d057602288dd00ee2d6c32a917f04ad04b60228645164204b45af86dd0622262c115412d9a322beca424077808a237403b812d16b2057459d8233048a584c1ab8798848b2d7c34e9495237908ce0ae8b3b16420c4468c822b80ba1a4c71090ef213905760968b5900ee2cbc59084bb04562d7c1888b2f0976011433488450df21ee4796805d25ce0572115cb210d3a5592096c077165e04b47038b3a825b1a448618077165e44ac1f38d1900b902d61148f4680ef01dc7d88b5e80ef0a8c2d086911642059c8018367062201dc05a8b3b04561bd490c8a44816b1b7434b80452136091203dc6dd22b501de590831102ce1a4402280b50dea52fc59d87b10b860dd45224045964201ec597902b154201dc5ad804516be1b74a5f935f054901ee207812d221201ea096c077008a2d7c36e840f04661714a22812c80f7059c207902b0466017427c8b5902660c7403d80731b790a967a18b5880ef08cc32a804516be477c2d982a50c0601dc59742a5808a4ba45af407796b240ac5908233008a2d7c550831d2496090c1568f8b1f0601dc356826f054a1da43638966855b40ac18e924b04863e32152c23315422d64925826f0ed220649a1927916760fac02e42a382322d62119cb2105462a8447282a516b6169497a883f10364d8c1198b06854b239455082a328be2d640228b5f0bfe0c741858d1f23910a8e472804516be2a84323864916b61b748ef86d716b20e84af88821054a2c82119c8e5008a2d7c5508a0104660762150c369017d0a3e353884f10aa1dfc37c8283a0e60acc4a24045808a3dba140c7af1e790116351803d008a18ec6c1827115421a3c8158c1113cd011655088e50502009c0ec88d7008a2c82140d5b3154216ac351868f05021bd4a42883d16422514a23864706925252140c68f148a23940ec86ed0d6a21443d1828102be2d3c3478275233e19c433a8ebd23de10e435d830e850309d495042738c861aac94b8445165d08ae230817d11ca1a4437686b510a220543dc822b16be09cc8958b5b04f71954ab4893a84e70fa4a22805c84572374a42921d281a436c1f48b5b00ba195413d417d8d222cec2d1817d256a488423189ea82fb2cec323864916b605f4115893b10420e84152417d96762d7c0be831306f505f63248b5b0c8e168c46e827304f601740be89b884f7101c34d944b04ad09ce59790db261e4a8a12bc4db23c509160ae87b10dea059c1038f570d222d6479c807d182a2cba119c02715420ecc49d86471eae22da116c3b3065251bc139923284571b742df85a325461bec0124221919608e418682b10d2a430419d81892121083eb1082c284133a24b0840c9819204ca101d65f0995079618581df84622fb4a3241d983ca2f5c0ef81d902322f420f2cbad03ca2c540868203041e01741f8820917860884114892d16022f42110d413162908260c081df1206241c1048bd127e609e42fc8bd3156a1a7418691950dee2d5477981c705d2193c4e242098bf20822107c203041b043498c4209962a5774546891d1569080e0868b150d2a296c08b805d1e7a) (ReplayFast.packedGroup 6 0x422c68c87f100210a96a2281cf1d82216c26d805925a203e41eb80151fe21aec7fb836f24be081c7978d1911ea0a9414a91f3057d0a967609445039e422c3f8429586de081c43d80f702ee3d4a0e7cff10d7600547fb80151c7a3fc43628d191d8251143d48bbb0ee6497c82181ce806b00d405b42478b6a44ba05bc63f0b7602da10dc63f048e086c05bc289045901c601b85692bd10056038801500b23b0200ac4db0d3600546ef8071a88a136c27d8ec11a3202dc0f784db0d361b1403882a5147d0a4e2ad8e7c802b005414a8370825f136c09780a4802b0a4c99b84db078a0a540f7869b06563464760812f288a37c400a90d50b960b3c0e7432b83de1a6c14984db078a4cdc2d885af0c860a549ce90451f4d0c3e18780f720610c2636e86ca85f30114177d0ff03b10a960109104852b0a4c05b81ef09b63fc4a2287991d823cbc36286bb0d661abc99b89d91c064b3451f82a51802179c14a85e4854b07bc1e291db186a419414ad1ab01e10a4e343832d052a4dcc14941d39efe116c25781d2852b5114196832b065202dc0f784db0d36346476084fb052a1b1451f41d386560cb401b840909e229bc35440b783a602dc19682939d82095626d92d083a73b0402c863f00aa07bc0e982d2845b337c31941f98776575a05bc0b71d81052e2dc85ad0b7618fc0f7813f00b2014402a8bbb0c1a052a09fc0372326049205bd337016e04fc2d6863f03de136c34d8295171a27bc02a81d385ae0c6a0e7c37b040e0dc40bb800b1e6e099c6c7413f83de136c34d962d13de048c09f40b7827a4cdc26d850d0242561c258802b0b5a359c34d80b71c160bbc6fc414b86e246347c8413f8c7e58b41eb87af07620492075c1a72476059a05bc13d065a00c40f784db08fa03ac92f8ec11fe21c7408682070d8a30d4169933723ee167c3b18c05029611b405b40eb827a0cb4019801f005600c426d869b01d63fc435d958709fa1e948c386ae81d7007c854925f040e11f409e832d0d3606e41b8813f06c24e2c075837b02ee3d3c01240eb83d200c40f7858301d5072611686d6837304f41968031039258f20bbd0c5144504fe273832d0be64a9a075c645097a2ed2062cec92b0205da052c119014a58944bb81cf125a08a48cf869d01d5029605285a7026604641b881d304aa06e41948027289e13241b086c9070a4634062813d027e12820dcc0a50266169c08c837103a6095434c81b92a12175435c86c50c82494c36b86d91fe224b4323857b067e2dcc9b88467063e081494d8b75113506e605285a702320dc40e98255063a1a6434285b10b5e0a940fc8fa7027a04fca8786d70db6081435d86bd0af60cfc0dc8ff1025249b423d425583de0aec321825503f1074e052813302320e841d981d30c864e4ca96829283a70dc449681d2852707bc9ea41d3863a323c6868c8f08c24274a9240a585f20ecc0e980310d32008410d80350b323b2410a84d9272642fc1ad811907760ee414991730a0e3fa41848207069a0294773434da4da2a3a184c309216a10ba184c4c3233202a40da429383a60854195811906e20d8a0e9c2f903a60a4c34c85ad08ea18ec94b83b922de30ac1ad83bb076604641b8834d14824d5423f86d30da23b4436595b50ac2408c99a42938d3216b423a83bb07720ecc1ac8309105a141c0299097052511feac881c8869b074c17c83bb07720ecc1a680570526130c7f3434d85f2074c6158c49006e1a241ac847e8527008c11f82931a69074e08c835b26e20be41dd83b907660e84114834d03a612242478485047e0dc400a860124da1182242c6992a1231242428036891f50c462244898d3211d6271857b061214320e9c69902320d6c17c83b3069a54241dd8177091211d4271857b0b52152c18481d289130eec1dc81190d324fcc32084c309121a2c41681c900a64de2244c3bb0772130c34483592b22160c244802300ae250a244cb5d08ff100c287447585f20ecc34c811906b611d41a69509077605dc1d0847f18922d74242c68906b2100ca798f7f0a2511fe1039371045208fc02b83711dce11846e2948488eb0d6c08c8699069a54247f4435b85f2046434c8ec1288a136c02c90bf039e422c968813d03910be634c82f90d0a1a1c2d585af0b5a0d6c7f88ec10d761ebc09e8c4686b70be408c834d8b5a08a41a6804526e20d6c013941316ea4c0a1adc35b24762a5c663435b86b648ec65889e2869b16ac2d8823f06e24e9217cc34d05f1119e8e48aa4869b046411f80591d820d340e782291f62119a1a6c31d00b2014c647834c880b1aec35e87fc86b72d3491d8bc8869b0dc47ff8ff91d3236cc277815314210be634c811908ea33548888643080a4a5c8b7835b069a0be2202c11908ea100c27284050a1511ee1038b751cea3a9474c83bf2249101626c86992a12100ca79911103de13942028cd5065204642bd833f0cd60dc4760847b0d7653e410391f3085e3f147738a8f1b8a30a44c9447b8dae21fc9a891f3085e3f143a195ce88eb1a64a84856f006e0854a99446b9d620762230cc8f08c1119ea098b5a88c3211c84e878326fa2b120e7c407039d1166029842e8897331436544118822049a221c2151ca91106ad0935d059510d60948fe9213627821eec43507b9032e4d680cb14a2045451c443587ae04a4206952109b6))) (q (ReplayFast.packedGroup 6 0xe2c1458e1b073a1a5c04180870102021436e93cd1276158c32382ab0d96066c712834d111622146048892869b021c0408e4686830d040028e1b03420e7434b82ab06110d0615c8005068212b41a687450052114402c821a8683116c3a2803500521bba15cc39d04e71a5c36e8272800b0e7434b86dd04e60d8436e834101460e7434b8083010e021400283630aba205c74b82b9291e3c5a1b1c083010a0d8c1d189011b5223521d1c083010e3d2465d43638106021447f8da911a100161b086dd0106021c002890912b2237c45982ab0f42205c4038cbb129500161b086dd0682028c34b8643272606b41b18005056e04ca1c6cd871e1a099c7834005a7260d8c2d686430d2e01fc002822d1d1a4b0ca46865903d658821b1c6dd0106021c042948f02c23c5a1b0c6dd06820274051839d0d2e01fc0418087010a0cc41b1948f1e2e334c15b836105821a341fb897086c301fc34b83410dba0d8c1ce809d0662020c043808506c22564336897a86c702741ce8eb92702242c15c857f07260ed406d436180fe0e7404e83310dba028c0418087010a523c78b82b9102e0d82198cebb05160cc41c983b703550d863488083010e021442f936121e6253c65d896086b723ec45988c686831b741a0435982fe429434b92fb0a264f1c06b8f84869b3b1c22e4341834a0e7434b832b85561b2a187c07f1ab10b9e0408085119d0b6e04180811c920644089c11302cd0b3ea178cba858732ec3ff8e48854b39244754295916623aa149c79f11650a262f5950e84e70aac97241af839e007c09081af14562b045568acb0d3e1a9c42a86f915aa393a0f9c68509c2137426f803526160b0c01b41cf945601740d794c30b7e0d0401241af8d4616fc43d91e902972cdc31f803c82830a7409fc6a300790486aee8044820716fc01e40b782ce1e6c0d3402b835e011200fc011002a07bc34d925f005618fc081820f003e15740a080b703e604849c280a3056a4c546c18c430459048605b81ef003e497c2ae802b0c7e51ec34d80150206083c26d81230242030c09f87af05122eea05bc1ef003e497c2ae802b28f61a6c00a8103041e136c2268d610296048409f87af14b202da0a5c55d24be073a0a0c1ef003e497c2ae802b28f61a6c00a8103041e136c0a0814b089a358401a80370242073e4b694f92b3d052e015863f003e1a6c00a8103041e497c0f784db20d2048c09080c3039e04fa0a0c01f0d36136c971827912f2377a00fc02b0296359c00f8015002200bc34d8103041e07bc0a0962d0caa45fc01b81071ac209cc31f859b1a324292139c63f1b061954aef961f0c21052e00a80110295050600a80110282052e26d83dd09f90506180801f0d3600540158103041e00bc31f925f002219546c192c71ace16cc8bf8271056a00dc2148107249a0dbc10390a91ad63b9c0d389890dfe261a00fc103005e00ac92f8011002a136c34d8021003e0ccc3458d670282052c9014141802200bc01580150206008400f83330d36136c34585ad004a0b9c92f84d10282136c029805107524f8c27f414186de40a2081c02b05164dbc31f925f002200540f784db0d36040c2ad83eb1b12123457790bf287e186479291d10b1a1b440a08c18820700ac145863f03de040c40b82731d760e4c34392ac84e700ac08180d3006a497c00a81ef0aba51ec0b5827305b62952139c10302de00ac0f7925f0aba51ec31f881709b61a6c4f7809d287e0bf20a0c28b27563aec1c98331076e0502081c4db0206153c27d41038056136c04d86bb09f5026e145863f20ee3fb48a483b70da6476404d8e58814329c4165402fa00600541b3402b802a033c00a887b002a136c34d802b005e15f40698979209642fc139402f8056157492f8011002a136c1b7802f277e3b648378c85061e41a490a91611dca370c0a69038805f00bc015925f00220284268829304f2040a050c02b002a0dbc92f801109b602848378c852062323463d843d18b90a4e92f801109b61a6c84c84d11ebe2b3494892e302421ebc887838d24e1040e92f801109b60c0408190ad2076142a081c02b24be0044050906f26763bd2050c01509b619140518e19090d00be015855d24be07bca3d402ba4be004400a836f040e05dc152801506de497c1038177005600bc05081251e79028607d8f3c805f497c00882a50ab619140508f51091500ae92f8177040e00541b78d610056497c00882a50c8a0a4a015d25f02ee081c00a836f002207bc34d802b052a1a1cadf802f0ad23ca4152402f83de497c00a836f00560a546b08177040e3bfc0088e75005e4b3c081832b0222274416789f086574b0458c42cf99ba43f2081c36f1332295c5348a5f1ad60e8c0818e271e9900be66e8ee714ae29a48e78a5e8057081c017808900563b9c45542958d36136c3458d6124be05dc103801506de004416782951e52181c2ad864524be004400d865301f2553460c90bd0b06133c870429582ee081c1b78c85052a3d4c88e90a925bd0b3e008925f002a0dbc1038177054a156c34d925f06de081c0bb84db0a02355c7ac42a589a241bc7aa41cfa35a0b4a015c02d005604fa008cec1039e016479794451a32005426d83d725a203e442d82a500220afe8528e5e80233b04a22908b002210dc2e59336802338f49ac8ec11fe21aec7fb836f288a) (q (ReplayFast.packedGroup 6 0x22cca3188ff0c8e10ec04d861f129d02e60518003114e23544a088b3022e240492794c711e5018e05180030106020405c8063114e235472489408173000c04180811142231c724891480c7000c041808100c6063c16d81f1110d018e44c88a310e2018c08a889d0526531c44f40af821a48f2051c0a30ae20112051c571014602bc041808101721e443a88e4900ba516c0c840b98ae2493c498945b00b9028e05180050ae2076447b83b3265902be05180050d2e000c44f86dd073202bc155889d1c5a48cc29b93ea815f0c8400286dd265a15ecb0786af07423a04323934f02620fd42f4868d0d4209441a386fd0bc1028e00180a311320a4c05788a3022a21c2057c003014602bc44c40a3814615c402280afa8b60a4a051c083010215c4022805d1b9222ca002c0050ae225d2004c081010a02e46ec4005800622a4041808112c600144ba8191021a002491e89528013000c454808301020a94002c9270106021c04080850e9e1d243c190f31bb232ec00488c28007000c0028963124e028c46180af01731df48798083010e0b9c3378530800b15c400240af8006028c4618ecd124d028e00285710006028c49f80b900fe021c0408963015e20143ef8831018a260c014828b006a25f405e809d08e20fa43128952818b000c0f7800519fe33344be40bd815e43cc0408085196a217a051c0b90006001449380a304f225f405e8963015e200c402881510621be467f89830e8a08a47ad94b712d61a3205ec0a300fe05cc5668e1b1dde07f42238a9c8173000c002890f052a1e8440380af0ae2258a057c0030106021c65d8009803e254a002c97500070c3c05c895700061b740048083010e0aac12780af0d2a00149d888ee815f020c04382cf11a1001600186dd000a0aac12780af00d222d2057c6950106021c9d840638106021c65d937f278500260028003004e02f4031838b001218b449d4009817a000c031838b02d600240028087010202bc72280c5040a3892062c087010203ea057c00300c60aac1cd8697034a0c22031c0bd00060ca40418087128e018c70d8f2106a2469c8fb838c80c7018c001832901720e6c34b80af037a06d42af94fd278d02be057869700060ca496180b9000a009c05e829100fe00dc4a38063013e521c35d90af06a60312057c063000605bc4894063800a000c01380bd052202e403188392afe00240438081015e386c1c587ab1c8a389407dc3bf063a38d2057c083010e067418a91f71e3a361c1358f0680c700140018027017a0a4419480b90d2e060403f808301024b0c3178063249a00dc02a80af1ab6385471c838b0f562dcc70f8e4111b638fa057c0050006009c05e829100fe1a5c19492c30c5e493401b805900c6189c1cd80fb22e60d541c880af034237b207dc003065202e459580c58d2e4b0c15f40bd94d6000a05cc003073609ca057d0ab1b41002600288b1010a231c34a82312839000e00286970dba0314a46800300124f34a318e0f201202bc0068bbd2272020c04286232aa23c3c490830d117100361dd800c815f18b4125400d80fe036a004c00d1276000c00280c501f63bbc36e869700fe020c042932d2bae511415581ad1dfa002432b93a32c4242f2004c08501063bbc9968f1312761a5c8fb8d85001218a4aa895091e1e47344ce814f1cc5002604280831e223bbc05780bd017202ec9d1810b21ae42f41a78f150fa64f140a48008801b0314a46869700fe07a4006857b274242f45f29620801b031400280030da603ec777948d0dba1a5c0c0800d0172020c042857b1e260aac0d691491dfa157c424847703623c6473188691e3503eea4686dd049618b449d81e90979000e06286dd000a1a5c001824b0c5a518c49d875f2b69000e062819b291a1b740028697030202bc00680030172020c0408085196a0aac084853f03c614f40bf833f1f322e1c9e3868b1c1a03ec2af88490c52001c0cc893b1c3a0e8499281430e5e451c88f8759023607d481a8da9115d0426a4686dd0d2e020404293cd28c6383c0f08647077a3e14717933d06963834345859f0c522e1c972819f0332001c70e814310ea069c4498a7f02cd031636e80050d2e031408481a3000a1b740418087010a3c5c12582f5041e0aac60b420f810e020c0428f17000a068c84782171e0e089449c8f0d0dba092c83a955103cd068e00286dd0106021c042893b03463c5c49c824b1df641d46ee8f0d042e554478381e784ca3c720d1c005018a066e36e86970213068c0d2832a818b1b7434b8087010202147188e1b049603149e6893b0a7a41d46ee9256818b020404380851c62386c84781e100620312002c697010e020404280050572066c0f3820f1c62386c9e694631c1e3b2415e8031021259f414d420fa91a079c0cd82b9000a083c1a0839d1dde0d341ac831b25210d661ac8eee869b0354178921f170d0d060f39462841f079c0cd82b91246518a0f3c2b9000a083c06b81e303ba079c70d8acd16d5083e15c819b000a1a5c0418081010a3f441a08f7f2b2600cc961820f067e384c70a8923069624ea1a0c697010e02040428e311c36443c7cc853d00621a2c01786dd06c605842d6896883372cac15c80050d2e066ca46948f278e0a2c1a083891ddd0d063a2802916524adc9f6419b800a02041a080070572021c0428e311c36) (ReplayFast.packedGroup 6 0x2bac6018647015e20f44a240c98192031405d40d584e250a2064cabf016e0d7457286f716aa1b7c93d40c58462504a05ec663233d02ee03b8b571cb60d748c040b996ae060c5ab8b430a321aac42780af9cb61bd203bc0af017202ec58f811916a20c445a1869325d2180c5a9905d167201dc2ab8150817702e405d8d8d017a046463a900306ce256c8f68d59298e0e845438223179902f636e81190df6285450b8311259502ee05c8119229902e605d8367017102ee5f08b2d015e308c4fa8115017647b461740bb965a0e841d9917921b22eda05ccb7b004a1b743588c33277602fa05bc30b06222afa057c01f0dba02bc54f8ac91e721bec5738ae927de4e6c55f40af815e497c61740af8dba3ce437d830b016e497c05740b78e6a52fc58f40af861602bc63a935f297e2ff2057cd8d18f9028e13690e704260b941d6876104a5021e5de8456810b045419b4081a10a2c72027c571190d00ce2ac926906ed004e3c9883302cd00264f880090066289a004c1670d2a013c00486ed21d6004c05b804f0012190c34c839916c6288a009c279021a07ec5ba4009809e190c0098a290012059c34a8a0701ee217c37a882b107a4a4c5b2831120424a5c4ff404f802628a40b389ab009e47c40d3404f93560c340b38695009e1ad48648d7521061ee43c38793074209c48ca82b1066a0624042404f8462059a009c01316ca013c50381670d2a1bb440a8081071e22540438a271e8e379c11493b314223a742ae81f309f5021e0b386950dea20f435a87b901020e3c188917900be19941d0912d1355004e02781670d2a281c37a883d0066289c043860102f6004a043c0331e66289a042c99901070c7c0be408182ce02048a18a26809f059c02781a72476020c4cc804f034e002450d8167010a05dc700955f204a2842042c04f034e020c4cc80091436059c36f808504ae0e7c9d990591421021602781a70dbe002450d80831332059c12b801f1421020e0418afd009e03aa041c04f034e059c04193b32475020e02781a70103059c03fd23b00c708a4099404f82ce22540198a27023e26ac647805e806736340b34019ac662dfc48d40098ae2288a001c0190006013c42786a70d3a1a340049311008a36344b44019801218ec001804f109e1a9c34e868d0b6649fc001804f109e1a9c34e868d00320024988893280330024001804f109e1a9c34e868d0caa09fc001804f109e1aac353869d088a1a32007c63d08922e2c318400d81921f02004c00f0012021c04293608013000c43d8971001a213c2b894c724be0022007c063000621ec35386ab0d3a1a340068019001e0ca40018033014a25a2019d4991faa4f4a00cc6a31e5e29b2007c00310f61a9c34e868d0d46020c042807f0146089c057800f010202e4001887b00661adc00c4081810e021486b962b1fe9003e001887b0d4e1a7419e8087010a003c0bf80330d6e006486b8edb1dc63e8a007c00310f60cf400780bb0106021c04080851c263c5c78490d706d6094c7898f151e322d9c3b340af800621ec353869d0d1a020c043808501aa03641dc865d04b20c640578f168147000c43d9365014602f406a83b9063102f60bf9365053640340188ec906c9028e9b2807f00061a9c34e868d01460a5c6fb80bd21ae248c2fe40bd8106021c70d8f071e1a0ad40f340a380061a9c34e868d0106021c06c82eb0cba02bc7838f1d04ca3c3203fc00310f61a9c34e868d014601fc10b9365053244ccae3952d056e035406c83191c3602be86b93b90bf901fe001887b0d4e1a74346807f010e021405786b7017a05fc00c840921ae3fd48f085e50bd2015c13d8732803305fc00c8e16817b000c3518083010a02e61b88f10815f000c353869d0d1a020c0438081010a287c0198cd11c263c5c162911108bd00ce00186a70d3a1a3450f8087010a05fc52481072b0e00cc27390d7080e342c8658ff481470034001887b0d4e1a7434686ab0d461aec36085432266028c0bf8a49226e561ca84855d080e16ac61c40a38d82000c43d86a70d3a1a3403f8083010e02040428e131e2e015c23c81d325310036001887b0d4e1a7434691ed09d62a04006400990021e740418087001202bc45980a2815f20043ce88ff11660022051ccbb1201002604180870011018e427804f929a000a004c8d119762352002c229009d000e00180051102002408888c68013000c041808103221d3c3c1800500c63944458400580c6001445680050006018c041808110ea07c4088818b0ea21edc7b940058006020c0408005031e1d443db9194800b001411880bd0005001645d8003060e020404282a70f0a1d443be90f30106021c022857111aa32ec0c880af11a1000e0318003112e228400288a30d260b9a002c003000a0024453854f0dba0aac1c295d28013000c45080630012225a031c005005e018c0228063014602e402e89570106021c04082c281731a5405180030106021c45393b11145018e00286dd01461a5c03f8083010e0aac03185551c5a23242b180b9101214bc46a8901015e0a4a05cc2ab00c6001436e86970aaa38b4001808301021d4c3d1835b017222cc44c818f017b07c40b340b98106020444f80af0321018e00286dd0146000c03f8083010e0214031874d0e9e1d24875883121e6459405c8cbb0a5e14c446885630cee))))) (q (q (q (ReplayFast.packedGroup 6 0xd60588033039e00d42a980870242467c43d8ba124224d32090c57b0069021e01a80b110f616b431d80870242113c8358132824300d4058887b0b5a18ec043892d20d6114c34c81211b5e42fa090c9e11072090419980570d1614ec2a08405026d021e43d8121125a08f42bd84e8806b0694058887b027e09e401a808704b60a8c01991e8834b00cc0589046827f1a8c01e80b1290a467c43d80330d461a7c5cd949312be1362043c0b110f6036432c81a5035204fc34c8ed11d6a021ca5491a5026504fe058887b0cb2069409f81a981b218fc1428ed92291069601980d9099e02c443d8c310c7a2cdc8f441a388d60112007c5ad0652501cb12800f01b5068628a958e833f15649344033806602c4941887b26221a9c47c8d58806700cc351819f0342531c1cf8db10079068643d8b13033f067c058887b233e4c44585419f86f20dea019c0b1006621ec2bc8246806721ec2bc91bb263e21ec49682290d1e4304b0c90e706760cd4526831f006506662ac83c6832306a4022418fa34a08b20c4c3cd008905fe362837682fb43b46bb41498776335c36c413b8d1e1bb4428800516161a9a021c0430b560ca47348699024220b2040c08101362fec058d2830009026e36e809b17ee1bec04080bb00b9026e04080b10c8e2c7404d8abd1f622fec49d83b325fa2ea204dc0b1163a19245fc809b17ea020487d8ba902762fec002884f0f160c4c873413b81622c74040864917f243ec5d4832301362fd43238ed104e2406449d83a122f500ce2d68032816304ec5fd869d02762fec058867901020014427878b163a026c0bf8bf48277026c5fa85d9010204ec55e807b00ba4bdc0c7413b963a02047358231080220f4626877f0f1650a4a8c827114d62ea2058c0b116aa4f6c0408005109e1e2c58e826521ce2ea487d839920662fe204dcb1d0102026c5fd82010009026e58e80810136191c49d83b30291026e04085d906be05f403d8abc8103026c5fa818917f62dbc040813b17ed026e0c8819903122fec0408bf716de1b7458e9383157a0174970819f2b5a15c48f6857312ba026c92c419f83122fec0c8819d8ae6066e675827e8333245c21d805c83132dbc58e832101022fdc3518188810302045fd8b6f0d3e1a9c4268795109e1e743c5887b163a0c840cc83a12936093416a82711d622ea49b7946515790666751805c8103477c040419183322fec08c819083330644496822916de490458e419183222fec5fa85b5035e245c6ac4191832238245fb419197ea2dbc7b68b1c827704ec58e418f922e35642b88bf117521b7458e8a630252313489b815f1cca062e05d836683133be45fa8bfb281a213c3c5817f86260cd20becb1d0293223c5d4413b8b421a840ea8797104a43e488593628237226c33d8dd6808708f49b3403387321a64145919704c6047ca0b93c6800b001492f80450692001400a813e800b1aac0be814926221b7c2b98c1d000a07bc019904f008608a409d81490d562ecc0b388e5023614649958b4682931aac353869d06861a9c34e868f23da0e8409d95631649048611f892c823725bc00240c58f4e046a002c68f000a03148f6857304fe4c441d08647024204ec91085f9153212dca1683c2824347b41d094c7024204ee13f86470d1e488409d941282431a9c33a868f11ca40d48be8b0e818b1aac3518121018a0522090cbdf014a00f2002c6ab0d4e1a74351800502422d6c05280c517bd0486353869d0ae247b413f94c70dbe0d741d0864702fe048456f8ab7117e095c6ac8a3482431a3c35a960d206a504c3d1829f1d622eba002c6a70d3a1aac33a86710d1e04848f683a102fe0014606903515e905fe353869d0d1e2a8c81a8b24800b577454688bf000904866418b5b0242362c4f5417da932029457d8d8d1b990486641812115bd05ee121837a82a31a6c85f90f509f903568cd81f70c8e1e0406a4149808a0c2c34786df029217e41e083a124ba2e0a0a4c68f10c21a9ca068675164a4c44a6391ed11ca49dc587414380ba47b41d08bfb26e240d2098c5eb0dad047634c91a88007000c8a9411b80061c7a085c0030dd1035606a8ed082134dd412e4107a2ca43cc0af8deb1ad903ee9ac844081ef1394201850a81d7284c0f88bfc8193076c2ba40bb8d2e3df48f6857304fe560c1a9811d19d5011e02385bf01760ce45a140bb819203ac05183e7008e02ec9f483cf143203dc50983832b4a264207bc0a307ce4fe2075c0c906220324051804507ce52fc955912b11ca4c445a940bb817602dc05183e7297e4c242e340bb968602ec56c40c9808e2c7c2df80a3067208d427a89e8808f007c02340bb861a35549b587b124a1011e02393091ab9011e0b38047015f497c0224047a4be028c039804717f9028e05d80a30692028c05e8c75140a02ea051c07712ca02bc05d80a31b1a31fc06493a718f503266c68c7f019208a4633923b179e00a448d8a88819336340998c7e814701dc61b80af017632040648c7f01d6300c1889349294a4e6432488210f721dbc3c98f7322f2071c05140eb80ee02ec61b81b7019332046018e5b12de2d941fb827101922f3c1cc90dd00b62e5a064ce5b0d6a1e4c3218699064648ec44d82290192043454495611c76319a064c39d29c231ea057c0771cb603245758c03015e31eca5c92d2815f) (ReplayFast.packedGroup 6 0xc694836d06a20d5469981d1199d020e2ec804d00ca1b0c35f8d211a3632742f685eb01d234546918419010602c416595a11a1e3cfc1aa8d1119960ba40e880031a2502c6032804d1a4217b468a8d1b010604fc671408380ca1a6434b91f90886090c6898039196e0a74208404d8d02013425280dc809b020c02681a519d90136068808300ca0134058806519c604c61348ce0816309ac04dc26719e9013604180b101360344098817d009a103c0d0821d227a13140d487010f8e349c9a98d24835301949228cdb04d633620d0c0650d861afc165814b8d321a5c01e413f8d321a5c025413181a2020c032813f0bb220a206ec4a70a15034604d86970d3232ac30480b10d02324c38e91ab193d02c634c86970c2232ac0588d4c8137026c2ec808302fa068420780dd192e33a4676804d19ce03440328ce301ce1a5c134807519c20534672836d06aa332206ec09b00ca1adc06e8c9d195609940988c9881bb05f403280dd04d6345206ec09b02fa06840d28065086603741358d1281bb00fc20785d900ca0f2c1358d1104ce343c67a85eb1a46127c1fd87d10e12491466d81a901ba03fc0a541a985d2127c03280030a5607440a98ccb198603e48fe41a580ca32a41358d1c834305f434c86971252006c0d08ca3082632820d0c01b0842106c69b417d813605f434c8697197105f66558d4d080e02c6058801a829721cc66140dd80ca039c06e8cb68137020c03288290295013604d8ca1009a325a0a5ccab027f348409dc26b19dd04de5da824281071a5c1b88d2500ca1a6434b8d0f193e34b43088609084e17646938d2b010609a400540d18e021f1c9a9408380ca343c07386c10d861adc35f9425010634bc225849f02a614aa058c4211a75026e020803f19cd020e02c91f880cb444c03286b72ace0c6a032c6990d2e182434b83711a5900be34d8032804b2c2465f401b804a1a54017801b00ca45a45f340258036020c0178b3328060092041c025005e30ec8ef801a80cb08cc00d402f80ca00bc00d80bb17c5019600d831122be1a540579388805f006c032802f0162026c0588065003600942ec93bb07be0c74128805b19e64a1456885ad004a006c041869709b63b045ea85d48163006c57f8b6d293a2a9a032c01b271201940588b6d250a2a9a058c0652712006c04d80b1250a2a6a058c09b04a21fb409b83a123da2b2a04dc0b11635019600d80250dba026c13c8317158e028c068802916fa04ec5ee806517d104ee02d8c3c81a3009400d86dd01360c5c5be8be3062203440ec409b8bb2006c09d813f1636026c6e08a60827f4e2400d80250dba17640418697062203440a58137027e0e8449d81d91c5a0e64907803505ee3b740be839282970094188805b11ca1bb4099876b1b2504fe930813682774e2400d80250dba2bfc5b68b79149e0c445be85710146095c5b483991dba42741d0920e8107020c0228083119a05fa041c6c70d8a1ae4012863b10fe020c55d8be9027647c45d3413b8106006c012863b0d8e1ae4362887f027602c45b6413b8d8e1ae434b883a816301a455d408380361a5494286c70d721b14012887f0036020c55380bb1595020e03486c50d8e006c01286b910fe18ec568805b23be2b3a00dc025003602c404140d58462035209cd25f0065020e00d808306922bfa070c01f0065020e8dd801b966a009400d8a770106190c1ce869929c230fa041c22b15a608c400d8a7717d61a5435a923b206a420c3c98bc1074209c40418334803704e4012801b189630fc2b88c3701c2497c616401b987e04e41919633185a184c01281811136043400d8c210d2a15c483384d3186d04e634a8bc102722e0409d8ad3073243ec86e8c4b04e204fc1fb8b64827f06045e0802502722e0409d8ad326da0ecc1cc90dd21f6312c09f828704e20ca449b83c506ae30b408b920c827f1a6432386490db62d942d58208827704e45c08181053a30fc012869902761b7c1d993eb183a072209dc6c702764f2c012413b8452246c616869517d60c346fe8d19184104e65f581390456441c0044139804a0e641909633185a190c6bc8c3e826f1a848bc910321f1032e6c688e4806700cc04f40358732496c90740338066017409c8033027604dc3518035019604fc1b4814b14a62a44533834504a21fb405f8a5d1466098412f821f0bf5052e08b8b9927ea320a09fc139006604fc0ec8005109e1e2c09c8033027604dc01a9561151504fe35190fb007904ee01a80b10b6904e60658121925a08a4a09813a819700d401986a30242027c09c8137016224b411492412926032c9c8413780660112090c033024200940d0948482431a8c04f80b10295027e058887a80e30cbc9584035816200cc01a8053073621ec351803d063a1a64b0c8f331f5a0bfc0388e29024205bc0b5809f07924694a07409f8abe18ec171809f2952112415684ce824321ec3b286a3007a0e6c090840528210486351803d1bc224b2038c0b110f600d402986a3007a58641cd892d22222784038855302e608643fe803680e302c4019803500a61a8c01e887b1e663eb415191e880a70e6c43d861303021a8c14e863f00521a0c145936f010e44c416891890c120da4b1d9045155211f47f28e4300160b7c1088f5d1b8e014c10d83c900e1021e1cd8089013a0cc40b7816b0355)) (q (ReplayFast.packedGroup 6 0xca8b40eb80062d8a074c00324ad037e001882c81bb000c6ea40d580060b62068c0032445031e001873e818b000c31c40bd8006505a05dc0032b7902e6001909a816f000c2cc40b180064932055c00307a9028e00190be8137000c2c440998006428a049c0030d950216001868a810735d445280de801b0ca400640778042008c2de4053803a42d2023c0032a2a1a2a017c033005e48f40298047003e03d2017d485005e006c28d818306fe272a029c0530aba1a8c00d836f24be13442808f4b22c2409a029c02f008e09e44f09111000658bc26d8280808f24b4017c033005e497c0d7402f828204e4019801f15d9001e023800700a62ff2003c02f019e001c0298044808f033c0174007805e011c067805318ea020c572802f00ee001c13c92e700ba314c50983e3079d020ea4e802e80a7028c20780bb005f014c04f802e80a700bc0298083010a2dc4924884f0f1600bc0038b1f19122afc014892d04520262042c02f00a6020c003892d0452021434f9241051e1c5c54f824d04a209e41518b52810b000c003802f125a08a431d8b0503ee1e0441f828315560e74a708b9080a7000c017808300a606bc00394e70079014e041803d172600bc92488590f722ffc02989c91799014e0038053005d020e0038093073a499c0428083137e31d2041c007012600bc002884f0f1600a449682290106026658f90e71755020e188802f000a001c13c88550df202640418b3881330d240174093805e001442c87b910aa1db4427878b016e00f40498abf1ee6018c54f833b04de053c4d14093805e024c01e802f01aa2c7a049c03d000a215437c884f0efe018c14140858b7e00f4070802e81074084051407b86d2301a017cc7b000e25946ac40258976006a003c02f02ce27a4012807b00121a540038a090aaa04b2003c02f02ce00940428a1500f6002400389a325ee006c3708991022e040487f83e30105001e01789e900f600240428a1502ce1a5418680991406001c79c94ed0035001e01789910132280c049829d02520e0c0558006813300bc4c88025111a021450a80990706059c04d90ff034e531c1b3409b805e01ec0128f7d001102662ab8799074e140427089d90fad0216017807b008e0022041c1a700ca280a03dc0bd004900be01780a280df07c487e80c72c6100be041801f00f601bc04c8c7f005e300c0f88085022209dc5754099805e01ec0378c0303e2021408880990452451204cc00300f601bc012802f180607c404281110106155404c8c5721fe51645e7819301262bac32186df1c59026620788f080df00bc042811106ba146c037809903e2468c352884f10ae1e2c39d8fea81330d745ff831327ad01be28d802506ba00bc04281110b6a0014781884f10ae1d2c3c58d551c461cec19282290476065c03781f1298e2eaa037c15902ae01bc0c9818d0132072c0b4870a810b020c042810d247a0092042c07b16ae0d7428d8b1f0d4a215c39d802f03e25142041c07b017200bc1c1807b081e00cc60180f318ce07c4042873928a100be03d8a431512146c041802f246a29ea041d25f004901ee0128f7d081e062a012cbfd004a076454280450e42284a012c02500f6020c0238c7481072ff40228083281232241148ae502660b0463c805b18ed020e5fe83110f1e1e2c37c87b124d501ee03d8b90804b01ec5c88c7b004a0dfc022407b80060ecc041832917fa31ec542893b279a191c04d807b15c9026e07588b680f74db48f580f100f617c41044083806600541b98ae517fa028c00288590f72215437c833d20f225148ca9477092a12fc17481c7075a2554062406580060592026d619185616b426d855b273e207a017c111022a29ea012c33d0b6a00cc012855b24be2d64a2e91b6804b00cc00f817a8007000c8f9802510e600bc00180650d321b0c34b86bf19da2c248fb82d2804b000c82186bf00ca1b0c02682d3005e1a6434b8024809b47dc0014039883a006a001c0390106000c026809b01a203746538c99193e326c65585d90d2e0db419e92bd0ece1f443308cad0bd202c206ec6990d2e1a6c1348d011a0a184406e84231982054c68140dd8bb233ecafa87010f8e05d42038cfc81a300e403286990006020c02686971a36341c67a8d0f1a42184468985d900ca1a5c2038d1502ea1f3c378836d067a4af201cc04d00ca1a640688243042e469c14e86e500b200e468d8c9d196e344c6618469083e46740a98d1c8073034410b86e500b200e434c8243053a469c0418003009a1a5c06e82691a0232cc67d8cc11a0a049c234841f07de467467e81530cc217a46a740dd809a03448d382170dca00e434c8243053a020c34b8ca719223284330812708d232ac65683ef0bd2328a068c003013502c665181751941026e04d80b10262325a058c26b260d026e0328c9d0136338a041c00300ca1a6434b8609195634841348d048007019434c8697000618248c68cab1a4204ec03286990d861afc10a81368007020c001814a8107020c02685ed0bea35243308d528007020c0268003195617ac6568661194d000e041804d000634fc6a085eb0cc2350a001c04d000617acb0584310035000e14e80830bb2013434c867f0d2e17dc308840f000602c469e81750f921c34093826b197a110c67840b18cc2020a001c0652c0e1a5c6a58d3905ba) (q (ReplayFast.packedGroup 6 0x940cd4241895a0852119c4a325d508b60c486f50f6208b40229569269508b62b98044845704c40f4800680eb103c03a41ad881e06b200dc4170035089e20a801a844b106c00d42238842006a039c0730035087e28b801a843b104c00d421b8a4a158210ac52508b5084e292910e800f1514003420f8a8e001a104c549000d05b60b680068403115400341ff8b02001a0fec57f000d07ee29a800682e705cc00341cd8aa6001a0c1c54f000d05d62a680068263138c00340ab815604c204fd0fb013d047e046817481db0bdc1f840eb803a16da05ac6911e8d016e3428da6806b0e6401a80eb008900d6022819b016a01342b88007087a00d49f2804e806b00d4323827f008900d63218035105601141cc8d7926e2217a01ac03503b6190c0cd80b5009a0e64022857101ea031c6bc8a81000e116c04f8189036e4dc421e908906d2558c1388ffb074246fc0764035816a013401a818300b6062201ac5d907660ca401a86df008902d61cc863f016a047c9b840b5816a43ec0c1936f03b618fc1cc86ed0ed607340998229036e41c20e6c1db009e49940e6811f9af2011205ac1b526de076c08f848d009e4cec05a41c7a6e22e0a03dc60109a207240e3807a805700ac002804483ef22940d041f580ee02120f9d371108d07b602281d9249648ea051c0a3066507a62bd800683cf050c0b441e3914a03da025c24300960dc47c740eb8c8a03aa0b8c171000d001600295ec809f00140274083800a020a059c0050165050e0028142832300140c840ef800a03ba004c005001100ae002802a838b00140e24177800a05da00bc005002d0786002941e83b700145b241d5800a508a0e9c0052a25073e002935a839b00144e341cb800a463a0e4c00520dd071e0028c8e838300145ba41bd800a28ba0dbc00529c906d600288ec835f00144bb41ad800a14820d5c005176106a60028c0a834b001462841a1800a2e120cec00515ad066e0028b40833300145f74197800a31720c9c0051279063e0028a78831b0014547418b800a28da0c4c005164d06160028b1883070014586417d800a2d320bcc00516ed05a60028ae282cb00145794157800a2b120a3c005173d04d60028bc48243001455c4105800a2f2207bc005156103c60028a6881c3001452f40d5800a2a9205ec005149502de0028a8280f300144a8404d800a323402694c700f1027e1d992d3183a1b7c2b8832925aa055c078877901aa178a026c00511ca013454a8695174a027c63990c11261027e002925f191901e60028c8d000a2f6c92f80050ae2001c36f88e5009a2a5412b8c72809b01e436f809f062e013204fc00518262be404f83a111ca1a5481a409fa3da01e60028c8c809b0014065804e8087538c003403389ba001a017c3290109001607080050d46048401e4005800a1a8c070803c804302148cb82632a520e64131828b0179001604f9311013e3ccc4968005004251040194021809a24b4002823f0046008404f863b005e16cc939822d0066511c77d8078800b0134496809f0c7600bc2d9800501ee02dc0c74005925a08a4002884f0f16010c0c4404d813e00bc026803281ef4444496404d8c760b1c026402f805e24b44e6821509b102de2e5922f222202da069c0150079032631f8135059503069059226815335fc003405787c6006a027c0a900122d840278a930222303c0f880c9009e00245b08a930222015a054c0a9074247b464340a996c2013c5498009174649543c587b1181e07c41e1404f807a321c0698bd9009e02a4003800916c21b7c032801f18be31c406093950ac64fac5d140d3990e497c07b40c98d2a43f4a2c83a1031a064c0ad8f0525ae2bda054cc0f16c24cec2a980d30af64d345ec815b0152032491d8da9074208a41388d910db6479c71b40f79e6249845b08c0f0ab203264828c0f206a2bda060cc711e623f5a054cb61283648ea04cc69510bd015e87f8bd8809f013c6074053810e1d12027cb612676321c027925f23da1b7c0038c71074240d457b800315261ad4b19825712361ee418f83e517b1007602b900325d2032400e8367063a497c2b991ed04fe04141d0835106a6181407b8d9f0a224e1c82a8e4d049215640f6812921fa0fcc0a381cc803b00740ed80531ab207fa00ed2e92ad610b4858801d06ee161c9da80c080af032412192f7033a015c06492e92006090c97b801b063a173437088e7222227842b8914f23720eac0b28d79013603ac04c94ff269656b40bc8df52342061405483ff06a60c2c9e88a2c82cb032491786c906ed02a60a2899c80af03249178057087602a2064c27f0ae603240b484a920061b849a585970d8a1b248228164819305a425480c90dc2076c2c5858f1c1e268490588e7064d05a6064817d241605a42b99463096609240e0934a82fb4bdc0ce416982d205ee179842f003505a68f980c98192058e1f6831a819337ec064814f06ed05664cb8995131e058c4c640c9a006056436286c9059615642ab8dfb02d203240ba857728c63f3c0cd417581b612f4a3041698b0e4d2ca3184a902cb486c1b341599bf60dda0abc3991db9053e362929e829715c40034003800606620a0c003169504fe0018c1e8277000c21a40a18006028209cc003041104de00183c68263000c9ee412d80063a5a093c003258503d600194e081e7) (ReplayFast.packedGroup 6 0x1e40ed85ab1502047410a83691d4d01e62d2882f252501c6190806700e201e4b19818e80f301c49b8943d108e08e440e801927c20132038c32102ea4dc403386c90d8a02dc0408079034a217c1108ef1108e226c415801903c208a411d87df021e013451085a3087a48e4492827107c20a341684025a87a08a403393710d6a1e4c92788470df2217c41586c500c6013403881a5087a4a4c0ed9121004a393a038c321108e1f7c08b84d5031e49f40ed9121004a015c9f8401980e2018c99d804f00ce1ad403d87b90f26063c0d2819d2ac2006409a407b80ce026437690f30fde022403d8083016a076a044c18b1cae05a2041c22f047608a403386b50f26211c37c881d013243cc30986bb00f6076c895905d060a0f840e580b700f205d4192810b0eea09f492381051fda505499c407b8d761b14886933326de10e42b181fb00f612e408240718332019c07880632676013c362808302ae08e403882af1882076a041c19900ce03c4031804f003e0ff40404063801a018c022407f845a007c9b84063801a16b403386c90d7601fc03181d9028e4fac919813921b9018e031943c8067586c099826304024cd2006c55502ea020c044800d011e025c019400d8d8a16b4033811d01e206f40cc81ab001a02b49038156801b16b4006891f26de0b840bc82a103b5023e04480830aaa023c04bd37100ce1ad43c98091004202560708117020900862d68021129204ca048d3710d6a1e4c031833a811f022404180670aaa4dc435a87930d8a16b408e86bb011e1b641d0903500ce1aec0c58169024224c49f580f6811f019c05681750aaa1b2436285630136425421c8eb50c8e2e0c0ce818b02d2073c75b810081131554043d3710459020e2aa9371045a15549b880670d921b1404180f1010e35440c5408786fa0e8404a92d2810705d42aa93710d92057c42f8da92476041c1388229006616b4064407b897214bc0af80b680cf15642ae806726e24da40d4406780f615640e6855d26e2217c879806700ba12e42318045079e002203dc6c5001e157c36486bb033604d40cc807b012e0df203dc55f03361b14007813503aa48ea033c6bb0ac61b641d0855d26e21564362800f0d9206a40ec8045206a0df40b240538a0605ea025c0250cd100be31d800f80a6001c1cd80f5004e012c21c802f001e4dc403d864700cd01ee03d81da80e3055c1d7818880cf05945c181a88097012c003802f0066003c1cd80f526e21ad44328793100e14c40ad8395063e1a1c02281db0f6601c2025c007005e00cc1cd80f526e2009c43288070a62056c025802300b63784099405b800e00f2025c02f26e2001c019839b01ea42542b18865100e14c40ad805b011a009c03383870ad21b642028133009501ee75a8071809e05941d7804480cf0e6c07a802f000e00cc9b88865100e14c40ad8391212a158c02d802700ce1aec36a864702ca071c0d4406781261b3c122405b801e001c1cd80f5004e0a44abf808d26a218bc36d86d5076e0e1c35d812700ce4bac11980d700b61ff48ab81330c1220da033c44901b5016e86380b1245900ce26a81e6801f001c01e8007073603d40138d83052255fc32a910d001e587c019807b2c4e3dea019c3d3004e16cc06b8db927e6031426794a8805f003c003839b01ea009c019802f1b0616cc886865500b6587c06b83d3056654e4975405b808a001c1068082805f0e6c07a800702ca00bc1cd80f5001e076c9c1814680670e6c8c9855d02e600cc1048071089a08042c6402f873603d4022400f800e0e6c07a8a6b2a6a003c0138291246605bc194814102464c62007c39b01ea001c00793b7004e0e6ca9a8329280e195a007c39b01ea4dc40038067012648cc0b98a6b2afe09c40ad80270ac61b34017800f009e082c0b4808102fa0c3431a402f8766016c105802f02d205f42d69489009d019e003839b246605cc0ad86bb0aba4fac2b1820b03cd014e0b981cd0455001e003804f00a64c7401a4053800e0a741cd8181009a18fc9b7805321f60a2c04380fb0c120da40058fe51c860b7c1088f5d23e6371a021c43d0d2a1bb4432885f21d6201c4158617211219dc33c827120fe0cd40ad822927aa0e4a014c4af0429001e047839b0c8600d4014804d000e597c1658271222e076c34a83f6800f023c1cd8643000e019c16940078c86001c021808f01220e6c044809d01b605ac1db80e3098d019e1cd8643011e001c021809112fe03d401a830100ce03341d080be819b1cdc0d440bf85fa1b62048c39b01ea55fc1da82cb05e21b6a047c39b0c8603d401a808f2afe510c048408f847e08f41cd80890c8603d401a808f0b56024419480de812308a4a1e8146811f08f4014804d006a076c12e819506d202fc0bc86490115022632190448087010c06680d90b09010e014804d011e10f413c82410736190c07a80430122022404e81fd039211bc3ef801f03e507f61cd80f50b0a55fc1da85ef08061862021c08f005209e4120839b0c8603d41b88042811f0e6c32180f504f200d434a8029009a093c0cc864903b64a5c0e49368808713345324007873605cc0e6887f000e07f40ff86d1240a2a741c94007839a05cc1078043000e023c34283d90499093e13c803501160662107c173039a083a06bc0d7019a14ca126d335057509266c6804e848f)))) (q (q (ReplayFast.packedGroup 6 0x4f14a0c80ff063603e41a7803705ae07d201ac06b02f6141c88993268067000c0b38fdb0c0a02ec7bb803f046a27b48ee80e500ea1c1c3fd81ac8057009c00f803504ce000c30281670022108c0198f89279200aa01ac267004e388c94e402784d2009a019c003025201ac37092f70ab2108c2c98f9b029a3b3c284817a80631abc001402f86ce006a015cf9b02aa3cea013c011004e00ac00180e7003609ac7ce8f771f2e180ca9180411f36097c7ca833d06aa3b3c0a681d1224601d2015d419003d009e00f801d0845007e001801f0042180c013802f1d2600ac8f98d6e805f4e3c001402b805209a474f402982c6000a013c003004e058c74f402780060c047458027003e0084301826b04ca35bc749918d23ee0b22013c003003e0084302831d1d3e090c7458025862228f2010d2e90005007e7598ebf044601f46b7401d8232000a00dd0030005006620680112789005e10f805c802b006c6cc400f803a000a006c003003a0172004c1ef0259001e0089418800b0c2c1ed40038022016c00386df00060014032800e800b00140e080070296002400686950dc603840d591ed03e2555a006c1050102413405b4005800e1b7c00480030172079c00186df0172001434a86e3024235440d54007801201740068015000d0036006800900ba045434a811b272a373c007818d00de06a2006c00900170174003c11505dd001606e8dda8007001c002804d0016052c006804f28ea000c765819a801b1b7c0018317001a066c87f80110061003636f83170296000c026843d001a076c5408215002e08b42d58643251e175200bc695036e25bc68b824704063512006c14b087a000c324929310623bdc42380bd0cde1dda005c045000648ec0d48007000a01346c682291dee1be40cb804f0c860c44025808b22420082003c00500060dcc00b8003000e002c87f80110389002e003814b0dbe013400182750d2a3bdca1c8da9275a1ad43c188310f620e843c9925d2112186c0c98199087e0e946ec9195046e437a003c189029601340cd843d00060dcc0e980d50dbe092c0038d090052090436a40079d8a49ec81a400580160114124800b008a000c87f810d001a06bc0038063000a007c00482050dc607740eb80a900b900160058003008a43fc0088004801b001c0058003008a1a5442f916521fe043491d8229001a076c00183231df2013c2d682ba801b000c022832306e618fc32a93a904e20a140d18381248e0e840ad81ef031a29d436b80670ada07747d7848105f9002e003807f0dbe001c14e801103de00640964007800e06d40228103009e00341bb4007800e0594118923b0005001e00192fd02ae52b404540038006003c0018135030a048400381db04620c2c34a8d5d009e017c02c91c8800f0614090823106161a540038655005e3b441389082800f061409086950d6a1e4ca3286790616211c1188783056220c4026800708ca185ca5681d8800f061409086952941000e001804d000e04d40d581d9030a1a540a5843d10be211c41586f92526076c0c28d8d0622013c4b7804a800f00440038035009a002c0a58025000a0e6486e8271076600d4906864703d21b6a012c00b000e052c015400b809a002c012843d032d0096012839922c64db2012c0070055008632481da8017001c01a804d013e002c321804f28ea00c40fb400b800e027c1cc804d018e002c01a839904fe191c021400b804a0682001c003006a4dbc0ed8695108e1ad440e879300424fbc0274003802204d40c2869500161bb43f7810509aa076436f8003012a024427b804e8017052c31f8027005e43ec1cc936f01f60da4059800a805f013c6c68184804f052c0ec96190b5a00ca00fc39d0ada06fc0b8816d2462027475a917f040200da00ac02f000e009a007c011002a00bc013839b033e05fc007401580b6007c00a94c70022050c01e80a5000a00f49fc8057032e23c41148d74804b155c012401f803e014402d4031834a045c0c7401f80b600440778069039d0056008805b039e078ca638164802300ec008801f0079004601d801506da00ec0048011006248f479e81c909a23aa40388dc302a640e2038c01100f900c67f88011002a136c2ae80311f9616ac1ee40598c920132018c03100b203e412a40318d8a004401d8c250baa173c00f80310c1e005426d8fd50162028a018c011184a157436481830d8a175441c8031065e086410b90e52b6d004692f803b1d8204340088015008a014634a90c10676493c11880f68077033c00ac03b00a23ce403885ff1836005468c84db07a2497ca228ff1259a3b0426886c50d76060c086812502f61acc95c952120c210343438c252bfa03641a995b726ee0e5c17c407180a22c5c357405180f2497c0048ec100a2048c103817700e20dc40398d8e80f3136c03c906900f23cf491e8071040e05dc00484d10392064473f40798076136c03c80fd078a06e403cc03b002a01e4b0c81332222207a03cc125002a5344086925f05f101c6097803b802a136c7f886c50d7615540c1855b01a61acc03c924b20f600ec2cf8071010901e67f885550aba081c00a84db02a2301418e8ac324963cd2038c6870652011c55780e880b702bc043402f805e016a012d371045a05d419e937100ce1b141908071009e018c012804d033206f4040843d09aa) (q (ReplayFast.packedGroup 5 0xca41d993eb0096052401f803306ca1a1406880ed286e29ac9004017805a00bc0088129002e00f402e805b0766012c535907701da00ca02dc05f002e007402d405f80ba004400b801d084600bc01e8129001e043431f839d026e06cc0a782d12cbe09c402f80ed00660e84022910103b1017e0088129008601740178137039a4f1400b801d084606cc0a7965f25d618fc3188647002204a402e802f026e005c00e84230366053c1809387108101760088017003a108c017803d278a506401685bd027e012c8e6816100ba00a4164405d805a005c00e802f007a0044a0c93c50b7a012c02dc00f03d9005e00893c50252003c016802f22c200940bd908109a2007c05c813b133a005c6cf40258036008401d8024805b006c010835100660bec144802d0b0a00da00cc01b03d204c400c404f805e07e2018d1f70d8a1b1c0dd400582520a74018800500b6017418e830d009e018c02f800c809f013c039807d1ad1018e1218a471d0d017e0f88e2129650176018815d0089016e0b3803102b90016018800502ba059a002c08100620a740948057001e08c419d87910fe60014039801709e619ec0f24005840e0074121831d1cda00147434057801e0112018c031060e015c026405982520c740b3899d034e0164114824321ce1e3c3c186f900ba31344c282a900b5017674a8d691d36009c1118ea080b731341418a0e80b3059c09483f325fa261202ac0cb144900c662681c302260202012d5210049007e00f803100aa36f202bc69300190156113900e806308741118db6803f36d480382252015005600f80151b3d007e6f18d99044a4c1200cc03706960212003c019005e006c003801f22c200c40bd8367007717a401d803308160d2c0554019800e007c8b0817b003212c4259803a804b4b2401d40078022001c02a801f004a36ac00e84231b3a09940148dba80ab007c09580f9005e00c42159586804b007c821801f000e00448c280248007047c001405182b2000a027d2f7000501368af80028097061c001404981d6000a021cfd1000501067c38002807f509c001403d8df6000a01dd463000500de9e68002806b171400140339276000a017c6dd000500ae2ff8002804f1814001402580060074aea8d9d1b7637943018025004e000c301918d05920154a0c93c50211009eaea918d059202c4874923f036204a2003c00325d2000c013801f00361814301802b005e00ccaea918d26360d541a880071f123f7c8028035009247ac16481a701863c7a003c2ed000e097201ad01d029a3b7a019c003003600bc30186051f563f6c909831d006a02ec0198155029a00440f78f451dae) (ReplayFast.packedGroup 4 0x42dc00c400582ce1a544c483110099000601f8033000203b402c804b006e56ac17b808d001e081c0f54001803600cc01b804b001e081c00b802d004200bc0008005004e004402b81e900a60214023834f267e008c8548145001a069c12b8992800b0044004803327ee008430580010036012c01b800500ae003c1038017005a008401781e91482014c042804701420d3c2158645028a00340d3825700a1014e28293268013012c01b80010ac6003c017801103d2290402b80050c7e00240648637043611cc11491f30872014c042831f00b50016002800f040e005c016831d048626141ed8e731cde0994736405b866a1e2400690f309710166016832d01e60d92000c02d0d0e0d9401b803f00960084007802f002207a42848a41000200d42e485ad0b5e024c2f180a7043646c4241817a800300b400880570066005c00e800100ee4fdc85a90d100b60fca000c01d00962904016868706ca00dc284813d03d2004401781490066008400786590c4218a4049821b0906000402c80c112fe498c2618458800300840198629006e07a4008800f005e012c52086210126086c241802d0d0e0d9416686130002015c284859f040e005c02d805d08da301202ece7b1cc239bc7388e771ac6018424b821100da1cc202dcd8d1419012e0168021005e))) (q (ReplayFast.packedGroup 3 0xe007800502ce012c0d386950006007486090e706ea2872001c00100120e74021802d001e00bc01a84d10c86013c00a82cb1fde000a004c005004226740048027183600040258017001e00bc01a801f0266013c7f780250082038c0f486c50d8e084ca7c4009809600140d3830302cd00160028056800f005c98c8031005247dc1ce8b3f00fa007421240058002005c98c804b001e002a000c00f008a003c002804b000204441774001803600041a980050042003c1038017028a598c0258011001200340ec811515e24124003852d004e00e2002c01b00020d4c025802f02ce069c008800d0012095c002400983d2) (q (ReplayFast.packedGroup 2 0x512000c01b000200841a9834f006600dc28280d0800b0004017803d00f9000e000802f007a01f4014801b0096069c0008167005e00f4010802b005a00ec962801f07f23b2c02a40018096003c000800502ce069c1918029000601ac0248007133a077c4d24003800a059c02581a7000608a487380050025) (ReplayFast.packedGroup 0 0xd8367002e000c00280010092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35585 : (runProg 6 (evenMask 217) (s35585,get4 s35585 0) p35585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h48 h52 h54 h56 h61 h64 h72 h76 h84 h90 h96 h98 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R (R Z7695 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R (R Z806 u72 72) u76 76),(R Z4849 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R Z1791 u43 43),(R Z5627 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2695,Z6895,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3999 u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5017,Z1049,Z1049⟩,⟨(R Z1971 u98 98),Z5833,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u121 Z2952 121),(R Z7078 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5316 u90 90),Z1182,Z1182⟩,⟨(R (R Z2188 u98 98) u108 108),Z6430,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3351,(R Z7299 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z652,Z4696,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5452,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2443 127),(R Z6760 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3530,(R Z7510 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3783,(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z4885 u48 48) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5661,Z1833,Z1833⟩,⟨Z2746,(R Z6938 u98 98),Z2746,Z2746⟩⟩,⟨⟨Z292,(R Z4071 u96 96),Z292,Z292⟩,⟨Z1079,(R (R Z5201 u48 48) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5998 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7124 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R (R Z4443 u48 48) u96 96),Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R (R Z5345 u48 48) u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6526 u52 52),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3390,(R Z7356 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z685,(R Z4774 u76 76),Z685,Z685⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6804 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7568 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z7768 u28 28) u52 52),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4942 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z6998 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4239,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R (R Z5240 u48 48) u96 96),Z1116,Z1116⟩,⟨(R Z2052 u48 48),Z6118,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3205 126),Z7182,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4559,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,(R Z5371 u90 90),Z1358,Z1358⟩,⟨Z2339,(R Z6646 u52 52),Z2339,Z2339⟩,⟨Z3445,(R Z7413 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z705,(R (R Z4797 u76 76) u90 90),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6842 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3635,(R (R Z7595 u28 28) u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R (R Z7817 u52 52) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z4979 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z5761 u48 48),Z1924,Z1924⟩,⟨(R u56 Z2888 56),Z7053,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4295 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5273,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R Z7244 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4635,Z615,Z615⟩,⟨(R Z1390 u123 123),(R Z5406 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2396,Z6732,Z2396,Z2396⟩,⟨Z3501,(R Z7470 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4822 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R Z5590 u96 96),Z1718,Z1718⟩,⟨(R Z2638 u52 52),Z6873,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,(R Z7641 u52 52),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7706 u98 98),(R u1 Z7 1)⟩,⟨Z811,(R Z4860 u76 76),Z811,Z811⟩,⟨(R u107 Z1805 107),(R (R Z5634 u48 48) u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6899 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z5034,Z1056,Z1056⟩,⟨(R Z1975 u98 98),(R Z5843 u48 48),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2963 121),Z7089,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4399,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1194 20),(R Z5321 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u107 Z2233 107),Z6469,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩,⟨⟨Z663,(R (R Z4738 u76 76) u96 96),Z663,Z663⟩,⟨Z1485,(R Z5466 u48 48),Z1485,Z1485⟩,⟨Z2488,Z6779,Z2488,Z2488⟩,⟨Z3563,Z7517,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,(R (R (R Z7746 u28 28) u52 52) u98 98),(R u65 Z27 65)⟩,⟨Z864,(R Z4899 u76 76),Z864,Z864⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨Z2757,(R Z6957 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R Z296 u72 72),Z4115,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5212,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z6014 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7132 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4472,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u121 Z1274 121),(R Z5352 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,(R Z6550 u28 28),Z2313,Z2313⟩,⟨Z3417,(R (R Z7375 u52 52) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z690,(R Z4780 u76 76),Z690,Z690⟩,⟨(R Z1577 u63 63),(R Z5511 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2525 57),Z6812,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,Z7582,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,Z7782,(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R Z4948 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1900,Z5700,Z1900,Z1900⟩,⟨(R u56 Z2826 56),Z7016,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4265 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,Z5250,Z1123,Z1123⟩,⟨Z2067,Z6178,Z2067,Z2067⟩,⟨(R u126 Z3209 126),(R Z7198 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z551,(R Z4563 u48 48),Z551,Z551⟩,⟨(R Z1365 u28 28),(R Z5377 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6682 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z7428,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R Z4805 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5549,Z1659,Z1659⟩,⟨Z2587,Z6850,Z2587,Z2587⟩,⟨Z3644,(R Z7606 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R (R Z7828 u52 52) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),(R Z4989 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,(R Z5768 u48 48),Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7061,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4300 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5287,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6374,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R (R Z7255 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4651 u48 48),Z625,Z625⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5419,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6737,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3509,(R Z7477 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4830 u76 76) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5594 u96 96),Z1729,Z1729⟩,⟨Z2645,(R Z6883 u52 52),Z2645,Z2645⟩,⟨Z3692,(R Z7661 u98 98),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7716 u52 52),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4866 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5645 u96 96),Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u120 120),Z6919,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4026 u76 76),Z247,Z247⟩,⟨Z1067,Z5042,Z1067,Z1067⟩,⟨(R u7 Z1984 7),Z5954,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7101,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z452,(R Z4424 u96 96),Z452,Z452⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5328 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6498,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3376,(R Z7333 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4743 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R Z5481 u48 48),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2500,Z6787,Z2500,Z2500⟩,⟨Z3569,(R (R Z7529 u28 28) u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z7754 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z875 20),(R Z4930 u48 48),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1867 u98 98),Z5681,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2766 u125 125),Z6976,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4203 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5220,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3119 u123 123),(R Z7146 u98 98),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z493,(R Z4486 u48 48),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5357 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6578,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,(R Z7386 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z695,(R (R Z4787 u76 76) u90 90),Z695,Z695⟩,⟨Z1591,(R Z5519 u96 96),Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z6823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z7587,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7786,(R u65 Z63 65)⟩,⟨(R u20 Z926 20),Z4956,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1909,Z5715,Z1909,Z1909⟩,⟨(R u56 Z2832 56),(R Z7025 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4275 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,Z5254,Z1127,Z1127⟩,⟨(R (R Z2082 u72 72) u120 120),Z6246,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3247 127),(R Z7211 u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z559,Z4581,Z559,Z559⟩,⟨Z1372,(R Z5391 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2382 126),(R Z6702 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7446 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z4811 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5566 u48 48),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,Z6863,Z2608,Z2608⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3975 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1023,(R Z4995 u48 48),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5777,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7070,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5294 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u46 46),Z6398,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3326,Z7278,Z3326,Z3326⟩⟩,⟨⟨Z632,(R Z4659 u48 48),Z632,Z632⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5435 u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u127 Z2430 127),(R Z6744 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,(R Z7491 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z770,(R (R Z4836 u76 76) u96 96),Z770,Z770⟩,⟨Z1736,(R Z5609 u96 96),Z1736,Z1736⟩,⟨Z2652,Z6887,Z2652,Z2652⟩,⟨Z3712,(R Z7674 u108 108),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7721 u52 52),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4879 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5656 u48 48),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z6925,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4059 u90 90),Z270,Z270⟩,⟨Z1074,(R (R Z5195 u90 90) u96 96),Z1074,Z1074⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,(R Z4438 u96 96),Z460,Z460⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z5338 u90 90),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z2258,Z6510,Z2258,Z2258⟩,⟨Z3384,Z7338,Z3384,Z3384⟩⟩,⟨⟨Z681,(R Z4749 u76 76),Z681,Z681⟩,⟨(R u126 Z1535 126),(R Z5488 u48 48),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2504,Z6799,Z2504,Z2504⟩,⟨Z3579,Z7552,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R (R Z7759 u28 28) u108 108),Z35⟩,⟨Z882,(R Z4937 u90 90),Z882,Z882⟩,⟨Z1871,(R Z5687 u48 48),Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R (R Z6993 u28 28) u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4227 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,Z5233,Z1112,Z1112⟩,⟨Z2031,(R Z6062 u28 28),Z2031,Z2031⟩,⟨(R u126 Z3201 126),(R Z7159 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4531,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1312 u28 28),(R Z5365 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2330,(R Z6610 u98 98),Z2330,Z2330⟩,⟨Z3433,Z7405,Z3433,Z3433⟩⟩,⟨⟨Z701,(R (R (R Z4792 u48 48) u76 76) u90 90),Z701,Z701⟩,⟨(R u127 Z1597 127),(R Z5525 u48 48),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2550 121),Z6833,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R (R Z7804 u98 98) u108 108),(R u65 Z69 65)⟩,⟨Z961,Z4967,Z961,Z961⟩,⟨Z1920,(R Z5733 u48 48),Z1920,Z1920⟩,⟨(R u127 Z2866 127),Z7040,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4286 u48 48) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5269,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z6294,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7223 u108 108),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z572 u28 28),Z4627,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1379,(R (R Z5397 u48 48) u90 90),Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z6716,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R (R Z7451 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z4818 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6869,Z2613,Z2613⟩,⟨Z3665,Z7622,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z3988 u76 76) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1041,Z5010,Z1041,Z1041⟩,⟨Z1959,(R Z5819 u48 48),Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z7074 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4352,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5308,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u46 46),(R Z6410 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3335,(R Z7283 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z647,Z4675,Z647,Z647⟩,⟨Z1464,Z5444,Z1464,Z1464⟩,⟨(R u127 Z2437 127),Z6751,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3524,(R Z7497 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z782 u48 48),(R Z4843 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1787 u43 43),(R Z5613 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2661 u123 123),(R Z6891 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3727,(R (R Z7689 u28 28) u98 98),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7699,(R u1 Z4 1)⟩,⟨(R (R Z808 u72 72) u96 96),(R Z4851 u76 76),(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨(R u107 Z1793 107),(R Z5630 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2700,Z6896,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z5019,Z1051,Z1051⟩,⟨(R Z1972 u98 98),(R Z5838 u48 48),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u121 Z2953 121),(R Z7080 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4393 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1187 20),(R Z5317 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 Z2226 107),(R Z6434 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4715,Z653,Z653⟩,⟨Z1475,(R Z5457 u48 48),Z1475,Z1475⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6764,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3531,(R Z7512 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3784,(R (R Z7742 u28 28) u98 98),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R Z4887 u48 48) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,Z5664,Z1836,Z1836⟩,⟨Z2748,Z6939,Z2748,Z2748⟩⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,⟨Z1082,(R Z5203 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6002,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z7126 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z484,(R Z4447 u96 96),Z484,Z484⟩,⟨(R u57 Z1242 57),(R (R Z5346 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u48 48),Z6530,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3412,(R (R Z7360 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z686,(R Z4776 u76 76),Z686,Z686⟩,⟨Z1554,Z5497,Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6808 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7572,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7770 u98 98),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4944 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨(R u126 Z2816 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R Z5241 u96 96),Z1118,Z1118⟩,⟨Z2057,Z6126,Z2057,Z2057⟩,⟨(R u126 Z3206 126),(R Z7192 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,Z4560,Z547,Z547⟩,⟨Z1359,(R Z5374 u90 90),Z1359,Z1359⟩,⟨(R Z2342 u125 125),Z6650,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z7417,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4801 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5535 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6843 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3637,(R Z7596 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R Z7819 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z4981 u96 96),Z969,Z969⟩,⟨Z1925,Z5762,Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7056,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4296 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6358,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3317,(R Z7251 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4643,Z618,Z618⟩,⟨(R Z1391 u123 123),(R Z5408 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3503,Z7474,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z4824 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R (R Z5591 u48 48) u96 96),Z1723,Z1723⟩,⟨Z2640,(R Z6874 u108 108),Z2640,Z2640⟩,⟨Z3689,(R Z7646 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R (R Z7708 u98 98) u108 108),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z4861 u48 48) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R (R Z5636 u48 48) u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6900,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R Z5036 u48 48),Z1058,Z1058⟩,⟨(R Z1976 u98 98),(R Z5845 u48 48),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7090,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z436,Z4403,Z436,Z436⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5322 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6470,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z673 u30 30),(R Z4739 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨Z2489,Z6780,Z2489,Z2489⟩,⟨Z3564,(R Z7518 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R (R Z7747 u28 28) u98 98),(R u65 Z28 65)⟩,⟨(R u20 Z866 20),(R Z4921 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1854,Z5668,Z1854,Z1854⟩,⟨Z2758,(R Z6961 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R Z297 u72 72),Z4116,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1099 u54 54),Z5214,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2016 71),(R Z6022 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7133 u28 28) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4473,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),(R Z5353 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6554 u28 28) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3420,Z7378,Z3420,Z3420⟩⟩,⟨⟨Z691,(R Z4782 u76 76),Z691,Z691⟩,⟨(R Z1578 u63 63),(R Z5513 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2535 121),Z6813,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7583,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7783 u108 108),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,Z5703,Z1902,Z1902⟩,⟨(R u56 Z2828 56),Z7017,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4267 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R Z5251 u48 48),Z1124,Z1124⟩,⟨(R (R Z2079 u72 72) u120 120),Z6190,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7200 u52 52),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z553,Z4567,Z553,Z553⟩,⟨Z1368,(R Z5378 u90 90),Z1368,Z1368⟩,⟨(R Z2347 u125 125),Z6686,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z7438,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4806 u48 48) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5559 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,(R Z6856 u98 98),Z2590,Z2590⟩,⟨Z3645,(R (R Z7608 u98 98) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7839 u108 108),Z141⟩,⟨(R u20 Z982 20),Z4991,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5769 u48 48),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z7062,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4307 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6378,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7259,Z3322,Z3322⟩⟩,⟨⟨Z628,(R Z4654 u48 48),Z628,Z628⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5421,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R (R Z2426 u43 43) u48 48) u63 63),(R Z6738 u28 28),(R (R (R Z2426 u43 43) u48 48) u63 63),(R (R (R Z2426 u43 43) u48 48) u63 63)⟩,⟨Z3510,Z7478,Z3510,Z3510⟩⟩,⟨⟨Z754,(R (R (R Z4831 u48 48) u76 76) u96 96),Z754,Z754⟩,⟨Z1731,(R Z5596 u96 96),Z1731,Z1731⟩,⟨Z2646,Z6884,Z2646,Z2646⟩,⟨Z3696,(R (R Z7665 u52 52) u98 98),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z7718,(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R Z4876 u48 48) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R Z5648 u96 96),Z1820,Z1820⟩,⟨Z2719,Z6920,Z2719,Z2719⟩⟩,⟨⟨Z267,(R Z4035 u76 76),Z267,Z267⟩,⟨Z1070,Z5045,Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z5958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7102,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z453,(R Z4427 u96 96),Z453,Z453⟩,⟨(R u56 Z1202 56),(R Z5330 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6502 u98 98),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3378,(R Z7335 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4744 u48 48) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),Z5482,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2501 u108 108),Z6788,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3570,Z7533,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R (R Z7755 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z877 20),Z4931,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5682,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2767 u125 125),(R Z6980 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4211,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,Z5223,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6050,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7147 u98 98),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z514,(R Z4487 u48 48),Z514,Z514⟩,⟨(R Z1282 u90 90),(R Z5358 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2321 u61 61),Z6582,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z7398,Z3427,Z3427⟩⟩,⟨⟨Z696,(R (R Z4788 u76 76) u90 90),Z696,Z696⟩,⟨(R u127 Z1592 127),Z5521,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R Z7588 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7798 u98 98),(R u65 Z64 65)⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨Z1911,(R Z5725 u48 48),Z1911,Z1911⟩,⟨(R Z2851 u63 63),Z7026,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4276 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,Z5256,Z1128,Z1128⟩,⟨Z2083,Z6269,Z2083,Z2083⟩,⟨(R u127 Z3257 127),(R Z7217 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z561,Z4583,Z561,Z561⟩,⟨Z1373,(R Z5392 u90 90),Z1373,Z1373⟩,⟨(R u126 Z2384 126),(R Z6710 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7447 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4814 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5567 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u98 98),Z6864,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3653,(R Z7619 u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3976 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1028,Z4996,Z1028,Z1028⟩,⟨Z1952,Z5784,Z1952,Z1952⟩,⟨(R u57 Z2940 57),Z7071,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4339,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5296 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u46 46),Z6405,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3328,(R Z7279 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z635,(R Z4666 u48 48),Z635,Z635⟩,⟨Z1447,(R Z5438 u96 96),Z1447,Z1447⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6746 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3519,Z7494,Z3519,Z3519⟩⟩,⟨⟨Z775,(R Z4839 u76 76),Z775,Z775⟩,⟨Z1738,(R (R Z5610 u48 48) u96 96),Z1738,Z1738⟩,⟨Z2655,Z6888,Z2655,Z2655⟩,⟨Z3713,Z7675,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,Z7722,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4881 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),Z6926,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z272,(R Z4060 u90 90),Z272,Z272⟩,⟨Z1075,(R Z5196 u90 90),Z1075,Z1075⟩,⟨(R u7 Z1993 7),Z5982,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7120 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z461,(R Z4439 u96 96),Z461,Z461⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R Z5340 u90 90) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2262,Z6514,Z2262,Z2262⟩,⟨Z3385,(R Z7339 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z682,(R (R Z4768 u76 76) u90 90),Z682,Z682⟩,⟨(R u126 Z1536 126),(R Z5489 u48 48),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2505 u108 108),Z6800,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3589,(R Z7557 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R (R Z7761 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z884,(R (R Z4939 u90 90) u96 96),Z884,Z884⟩,⟨Z1873,(R Z5688 u48 48),Z1873,Z1873⟩,⟨(R u126 Z2803 126),(R Z6995 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,(R Z5235 u96 96),Z1113,Z1113⟩,⟨(R u56 Z2042 56),Z6078,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3202 126),Z7160,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4539,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5366 u48 48) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,(R (R Z6622 u52 52) u98 98),Z2332,Z2332⟩,⟨Z3437,Z7406,Z3437,Z3437⟩⟩,⟨⟨Z702,(R (R Z4793 u76 76) u90 90),Z702,Z702⟩,⟨(R u127 Z1598 127),Z5526,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2551 121),Z6834,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R Z7592 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R (R Z7806 u52 52) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z4972 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1921,(R Z5734 u48 48),Z1921,Z1921⟩,⟨(R u127 Z2868 127),(R Z7043 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4287 u48 48) u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1137 7),(R Z5270 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6306,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7232,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨Z1381,(R (R Z5398 u48 48) u90 90),Z1381,Z1381⟩,⟨(R u126 Z2391 126),(R Z6721 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7455,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4819 u48 48) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z5582,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,(R Z6870 u108 108),Z2630,Z2630⟩,⟨Z3670,(R Z7623 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z3992 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1044,Z5013,Z1044,Z1044⟩,⟨Z1960,(R Z5821 u48 48),Z1960,Z1960⟩,⟨(R u57 Z2947 57),Z7075,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5313 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6418 u98 98),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3337,(R (R Z7288 u52 52) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z649,Z4679,Z649,Z649⟩,⟨(R (R Z1469 u30 30) u61 61),Z5446,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6753,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3525,(R Z7499 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R Z783 u48 48),(R Z4844 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1788,(R Z5615 u96 96),Z1788,Z1788⟩,⟨(R Z2663 u123 123),Z6892,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3729,(R Z7691 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7700,(R u1 Z5 1)⟩,⟨(R (R (R Z809 u72 72) u76 76) u96 96),(R (R Z4852 u48 48) u76 76),(R (R (R Z809 u72 72) u76 76) u96 96),(R (R (R Z809 u72 72) u76 76) u96 96)⟩,⟨(R u107 Z1796 107),(R (R Z5632 u48 48) u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2706,(R Z6897 u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4007 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5029 u48 48),Z1053,Z1053⟩,⟨(R Z1973 u98 98),(R Z5839 u48 48),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u121 Z2961 121),Z7082,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4394 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1191 56),(R Z5319 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 Z2228 107),(R Z6442 u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4734 u76 76),Z654,Z654⟩,⟨Z1476,Z5462,Z1476,Z1476⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6767,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3533,Z7515,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R (R Z7743 u28 28) u98 98),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4890 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R Z5665 u48 48),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2749,Z6940,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u72 72),Z4084,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1088,(R Z5206 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6006,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7128 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4455 u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1245 57),(R (R Z5347 u90 90) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R (R Z6538 u28 28) u98 98),Z2295,Z2295⟩,⟨Z3413,Z7364,Z3413,Z3413⟩⟩,⟨⟨Z687,(R (R Z4777 u48 48) u76 76),Z687,Z687⟩,⟨Z1555,Z5504,Z1555,Z1555⟩,⟨(R u57 Z2518 57),(R Z6810 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,(R Z7578 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R (R Z7774 u52 52) u98 98),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z4945 u48 48) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5696,Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z7003,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5245 u96 96),Z1119,Z1119⟩,⟨Z2058,(R Z6130 u28 28),Z2058,Z2058⟩,⟨(R u126 Z3207 126),Z7196,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,(R Z4561 u48 48),Z548,Z548⟩,⟨(R Z1363 u28 28),(R (R Z5375 u48 48) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),Z6653,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,Z7418,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R Z4802 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5540,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2585 u54 54),(R (R Z6844 u28 28) u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R Z7823 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z971 20),(R (R Z4984 u48 48) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1928,Z5763,Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7058 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4298 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5285 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,(R Z7252 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨(R Z1393 u123 123),(R Z5410 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R (R Z2422 u43 43) u48 48) u63 63),Z6734,(R (R (R Z2422 u43 43) u48 48) u63 63),(R (R (R Z2422 u43 43) u48 48) u63 63)⟩,⟨Z3505,(R Z7475 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4826 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z5592 u96 96),Z1724,Z1724⟩,⟨Z2642,(R Z6876 u52 52),Z2642,Z2642⟩,⟨Z3690,(R (R Z7650 u28 28) u52 52),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3752,Z7712,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5638 u96 96),Z1814,Z1814⟩,⟨(R Z2716 u84 84),Z6905,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5038 u48 48),Z1060,Z1060⟩,⟨Z1977,(R Z5848 u48 48),Z1977,Z1977⟩,⟨Z2965,Z7096,Z2965,Z2965⟩⟩,⟨⟨Z440,Z4404,Z440,Z440⟩,⟨(R u56 Z1197 56),(R Z5325 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6493 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4740 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,Z5469,Z1490,Z1490⟩,⟨Z2490,Z6782,Z2490,Z2490⟩,⟨Z3566,(R Z7520 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7748 u28 28),(R u65 Z29 65)⟩,⟨Z869,Z4922,Z869,Z869⟩,⟨Z1863,Z5670,Z1863,Z1863⟩,⟨Z2761,Z6965,Z2761,Z2761⟩⟩,⟨⟨Z298,(R Z4191 u90 90),Z298,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5215 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6026,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3115,(R (R Z7135 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R Z491 u90 90),Z4475,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R Z5355 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6562 u28 28) u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7383,Z3422,Z3422⟩⟩,⟨⟨Z692,(R (R Z4784 u76 76) u90 90),Z692,Z692⟩,⟨(R Z1579 u63 63),(R (R Z5514 u48 48) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),(R Z6814 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R Z7584 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7784,(R u1 Z45 1)⟩,⟨Z917,Z4952,Z917,Z917⟩,⟨Z1903,Z5709,Z1903,Z1903⟩,⟨(R u56 Z2829 56),Z7022,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4268 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,Z5252,Z1125,Z1125⟩,⟨(R (R Z2080 u72 72) u120 120),Z6210,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3245 127),Z7209,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z555,Z4571,Z555,Z555⟩,⟨Z1369,(R Z5380 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2377 126),(R (R Z6694 u52 52) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7444 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4808 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5560,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,(R Z6858 u98 98),Z2599,Z2599⟩,⟨Z3647,Z7612,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3881,(R (R Z7844 u52 52) u108 108),(R u20 Z158 20)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4992,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1947 u54 54),(R Z5770 u48 48),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2935 57),Z7068,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4308 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5292 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6386 u108 108),Z2136,Z2136⟩,⟨Z3323,(R Z7266 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z629,(R Z4655 u48 48),Z629,Z629⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5431 u96 96),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6742,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3512,(R Z7479 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z758,(R (R Z4832 u76 76) u96 96),Z758,Z758⟩,⟨Z1734,(R (R Z5601 u48 48) u96 96),Z1734,Z1734⟩,⟨Z2649,Z6885,Z2649,Z2649⟩,⟨Z3708,Z7667,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7719 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4877 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨Z2735,(R Z6922 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4044 u76 76),Z268,Z268⟩,⟨Z1072,Z5052,Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z5969,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7105 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z456,(R Z4431 u96 96),Z456,Z456⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z5333 u48 48) u90 90),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2256,Z6506,Z2256,Z2256⟩,⟨Z3380,Z7336,Z3380,Z3380⟩⟩,⟨⟨Z679,(R Z4745 u76 76),Z679,Z679⟩,⟨(R Z1498 u125 125),Z5483,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2502 u108 108),(R Z6789 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3572,Z7534,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z7756 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z879 20),Z4932,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1869 u108 108),Z5683,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2769 u125 125),Z6986,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4215,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5228 u48 48),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6053,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7152,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4492,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2323,(R Z6594 u52 52),Z2323,Z2323⟩,⟨Z3428,Z7400,Z3428,Z3428⟩⟩,⟨⟨Z699,(R (R Z4789 u76 76) u90 90),Z699,Z699⟩,⟨(R u127 Z1594 127),Z5522,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),(R Z6831 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R (R Z7589 u28 28) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R (R Z7799 u98 98) u108 108),(R u65 Z66 65)⟩,⟨Z954,Z4961,Z954,Z954⟩,⟨Z1914,Z5727,Z1914,Z1914⟩,⟨(R u127 Z2862 127),Z7037,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4283 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5261 u48 48),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7221,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z564,(R Z4621 u48 48),Z564,Z564⟩,⟨Z1375,(R Z5393 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2386 126),Z6713,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R Z7448 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z4815 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5568 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u98 98),(R Z6865 u108 108),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3661,Z7620,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z163,(R Z3983 u76 76),Z163,Z163⟩,⟨Z1032,Z4997,Z1032,Z1032⟩,⟨Z1953,(R Z5817 u48 48),Z1953,Z1953⟩,⟨(R u57 Z2941 57),(R Z7072 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4342 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,Z6406,Z2160,Z2160⟩,⟨Z3331,Z7280,Z3331,Z3331⟩⟩,⟨⟨Z644,(R Z4667 u48 48),Z644,Z644⟩,⟨Z1459,(R Z5439 u96 96),Z1459,Z1459⟩,⟨(R u107 Z2434 107),Z6749,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,Z7495,Z3521,Z3521⟩⟩,⟨⟨Z779,(R Z4841 u76 76),Z779,Z779⟩,⟨Z1765,(R Z5611 u96 96),Z1765,Z1765⟩,⟨Z2658,Z6889,Z2658,Z2658⟩,⟨Z3715,(R Z7676 u52 52),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R Z7723 u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z4883 u48 48) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),Z6934,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4063,Z290,Z290⟩,⟨Z1076,(R Z5198 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z7122,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z462,(R Z4440 u96 96),Z462,Z462⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R Z5342 u90 90) u96 96),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R (R Z2264 u43 43) u48 48),(R Z6518 u108 108),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3386,Z7347,Z3386,Z3386⟩⟩,⟨⟨Z683,(R (R Z4771 u76 76) u96 96),Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5490 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2506 u108 108),Z6801,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3591,(R Z7559 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u1 Z37 1)⟩,⟨Z897,(R Z4940 u90 90),Z897,Z897⟩,⟨Z1879,(R Z5689 u48 48),Z1879,Z1879⟩,⟨(R u126 Z2806 126),(R Z6996 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4235,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5237 u96 96),Z1114,Z1114⟩,⟨(R u56 Z2046 56),Z6098,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3203 126),Z7162,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4545,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,(R Z5368 u90 90),Z1341,Z1341⟩,⟨Z2334,(R Z6626 u98 98),Z2334,Z2334⟩,⟨Z3441,(R Z7407 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z703,(R (R Z4794 u76 76) u90 90),Z703,Z703⟩,⟨(R Z1600 u96 96),Z5527,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2556,(R Z6835 u108 108),Z2556,Z2556⟩,⟨Z3632,(R (R Z7593 u28 28) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R (R Z7808 u98 98) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),Z4973,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z5736 u48 48),Z1922,Z1922⟩,⟨(R u127 Z2869 127),Z7047,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4288 u48 48) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z6309 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7242,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z606,Z4631,Z606,Z606⟩,⟨Z1384,(R (R Z5399 u48 48) u90 90),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6725,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R Z7462 u98 98),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),(R Z4820 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1706 u98 98),(R Z5587 u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2632,Z6871,Z2632,Z2632⟩,⟨Z3671,Z7637,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z3996 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1046,(R Z5014 u48 48),Z1046,Z1046⟩,⟨Z1965,Z5823,Z1965,Z1965⟩,⟨(R (R u57 Z2948 57) u61 61),Z7076,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R Z5314 u90 90) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6422,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩,⟨⟨Z650,Z4687,Z650,Z650⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5447 u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),(R Z6754 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3527,Z7501,Z3527,Z3527⟩⟩,⟨⟨Z788,(R Z4845 u76 76),Z788,Z788⟩,⟨(R Z1789 u43 43),(R (R Z5625 u48 48) u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2665 u123 123),(R Z6893 u98 98),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3732,(R Z7692 u28 28),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R Z7705 u98 98),(R u1 Z6 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z4857 u76 76),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u107 Z1799 107),(R (R Z5633 u48 48) u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2713 u120 120),Z6898,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4011 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5030,Z1054,Z1054⟩,⟨Z1974,(R Z5841 u48 48),Z1974,Z1974⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4395 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1193 20),(R (R Z5320 u48 48) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2230 107),Z6450,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3355,Z7314,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4736 u76 76),Z657,Z657⟩,⟨Z1484,Z5465,Z1484,Z1484⟩,⟨Z2482,Z6773,Z2482,Z2482⟩,⟨Z3534,Z7516,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R (R (R Z7744 u28 28) u98 98) u108 108),(R u65 Z26 65)⟩,⟨Z859,(R Z4892 u76 76),Z859,Z859⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨Z2755,Z6953,Z2755,Z2755⟩⟩,⟨⟨(R Z295 u72 72),Z4091,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1097 u30 30),Z5210,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),Z6010,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7131 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4463 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5350 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6542 u28 28),Z2310,Z2310⟩,⟨Z3415,(R Z7371 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z689,(R Z4778 u76 76),Z689,Z689⟩,⟨Z1574,(R Z5509 u96 96),Z1574,Z1574⟩,⟨(R u57 Z2524 57),Z6811,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,Z7581,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z7776,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4946 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,Z5698,Z1899,Z1899⟩,⟨Z2825,(R Z7010 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4263 u90 90) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,⟨Z2061,Z6146,Z2061,Z2061⟩,⟨(R u126 Z3208 126),Z7197,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z550,(R Z4562 u48 48),Z550,Z550⟩,⟨(R Z1364 u28 28),(R Z5376 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),(R Z6666 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,(R Z7419 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R Z4803 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5544 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z6846 u28 28) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3642,(R Z7605 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R Z7825 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z973 20),(R Z4985 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7060 u98 98),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4299 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5286,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6370 u98 98),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,(R (R Z7253 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z621,(R Z4650 u48 48),Z621,Z621⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5413 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2423 u43 43) u48 48),Z6735,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3506,Z7476,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4828 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5593 u96 96),Z1726,Z1726⟩,⟨Z2643,(R (R Z6879 u52 52) u108 108),Z2643,Z2643⟩,⟨Z3691,Z7654,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7714 u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4864 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1818,(R Z5641 u96 96),Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),Z6911,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4022 u48 48) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R Z5040 u48 48),Z1064,Z1064⟩,⟨(R u7 Z1981 7),Z5858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z446,Z4415,Z446,Z446⟩,⟨(R u20 Z1199 20),(R (R Z5327 u90 90) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6494 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3375,Z7332,Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4741 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5471,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2495,(R Z6783 u28 28),Z2495,Z2495⟩,⟨Z3568,(R Z7525 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R (R Z7752 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z873,Z4927,Z873,Z873⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5680 u48 48),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2764,(R Z6972 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z302 7),Z4199,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5216,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6029,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u108 108) u123 123),Z7139,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4485 u48 48),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),(R (R Z5356 u48 48) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6566 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z7384 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z693,(R (R (R Z4786 u76 76) u90 90) u96 96),Z693,Z693⟩,⟨Z1590,(R Z5516 u96 96),Z1590,Z1590⟩,⟨(R u121 Z2541 121),(R Z6816 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R Z7586 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R Z7785 u52 52),(R u65 Z62 65)⟩,⟨(R u20 Z924 20),Z4954,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1905,(R Z5710 u48 48),Z1905,Z1905⟩,⟨(R u56 Z2831 56),(R Z7023 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4271 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,Z5253,Z1126,Z1126⟩,⟨(R (R Z2081 u72 72) u120 120),Z6214,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3246 127),Z7210,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z557,Z4575,Z557,Z557⟩,⟨Z1370,(R (R Z5390 u48 48) u90 90),Z1370,Z1370⟩,⟨(R u126 Z2380 126),(R Z6698 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3455,(R (R Z7445 u28 28) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4809 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5564,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u98 98),(R (R Z6859 u98 98) u108 108),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3649,(R Z7614 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z3898,Z159,Z159⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4994,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5772 u48 48),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2936 57),Z7069,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5293 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z6394 u52 52),Z2151,Z2151⟩,⟨Z3325,(R Z7274 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z631,(R Z4658 u48 48),Z631,Z631⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5433 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u107 Z2428 107),Z6743,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3515,(R (R Z7484 u52 52) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z761,(R (R Z4834 u76 76) u96 96),Z761,Z761⟩,⟨Z1735,(R Z5606 u96 96),Z1735,Z1735⟩,⟨Z2651,Z6886,Z2651,Z2651⟩,⟨Z3710,Z7673,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z7720,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4878 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z5655,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6924 u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4055,Z269,Z269⟩,⟨Z1073,(R Z5193 u90 90),Z1073,Z1073⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7112,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,(R Z4432 u96 96),Z459,Z459⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5335 u90 90),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2257,Z6509,Z2257,Z2257⟩,⟨Z3382,Z7337,Z3382,Z3382⟩⟩,⟨⟨Z680,(R Z4747 u76 76),Z680,Z680⟩,⟨(R Z1499 u125 125),Z5486,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2503 u108 108),(R Z6796 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3574,(R Z7541 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R (R Z7757 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z881,Z4935,Z881,Z881⟩,⟨(R (R Z1870 u98 98) u108 108),Z5685,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2770 u125 125),(R Z6990 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4223,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R u126 Z3200 126),Z7158,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4508,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5363 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2325,(R Z6602 u98 98),Z2325,Z2325⟩,⟨Z3430,(R Z7401 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z700,(R (R Z4791 u76 76) u90 90),Z700,Z700⟩,⟨(R u127 Z1595 127),Z5524,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2548 121),Z6832,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R (R Z7801 u52 52) u98 98),(R u65 Z67 65)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,⟨(R u127 Z2865 127),Z7038,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4285 u48 48) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z6286 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7222,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4623 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1378,(R Z5395 u90 90),Z1378,Z1378⟩,⟨(R u126 Z2388 126),Z6715,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R (R Z7449 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R Z4816 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z5570 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u98 98),(R Z6867 u52 52),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3663,(R Z7621 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z3986 u76 76) u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1038,Z5000,Z1038,Z1038⟩,⟨Z1954,(R Z5818 u48 48),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7073,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4343 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),(R Z6409 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3333,Z7282,Z3333,Z3333⟩⟩,⟨⟨Z646,(R Z4668 u48 48),Z646,Z646⟩,⟨Z1461,(R Z5441 u96 96),Z1461,Z1461⟩,⟨(R u127 Z2435 127),Z6750,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3522,Z7496,Z3522,Z3522⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4842 u48 48) u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1766,(R Z5612 u96 96),Z1766,Z1766⟩,⟨(R Z2660 u123 123),Z6890,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3725,Z7677,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z7732 u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z4884 u48 48) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5659,Z1831,Z1831⟩,⟨(R Z2745 u61 61),(R Z6936 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z291,Z4067,Z291,Z291⟩,⟨Z1077,(R Z5200 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7123,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z464,(R (R Z4442 u48 48) u96 96),Z464,Z464⟩,⟨Z1235,(R (R Z5344 u90 90) u96 96),Z1235,Z1235⟩,⟨(R Z2266 u43 43),(R Z6525 u52 52),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3388,Z7348,Z3388,Z3388⟩⟩,⟨⟨Z684,(R Z4772 u76 76),Z684,Z684⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5492 u48 48),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2507,(R Z6802 u108 108),Z2507,Z2507⟩,⟨Z3593,(R Z7566 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R (R Z7766 u28 28) u52 52),(R u1 Z38 1)⟩,⟨Z909,(R Z4941 u90 90),Z909,Z909⟩,⟨Z1885,(R Z5691 u48 48),Z1885,Z1885⟩,⟨(R u126 Z2807 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4236,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1115,(R Z5239 u96 96),Z1115,Z1115⟩,⟨(R u56 Z2049 56),Z6114,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3204 126),(R Z7163 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4547,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1352,(R Z5369 u90 90),Z1352,Z1352⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,⟨Z3443,Z7412,Z3443,Z3443⟩⟩,⟨⟨Z704,(R (R Z4795 u76 76) u90 90),Z704,Z704⟩,⟨Z1614,Z5528,Z1614,Z1614⟩,⟨Z2560,(R Z6837 u52 52),Z2560,Z2560⟩,⟨Z3633,(R Z7594 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R (R Z7815 u52 52) u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),Z4977,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z5741,Z1923,Z1923⟩,⟨(R Z2874 u120 120),(R Z7049 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5272,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6326,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7243,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z609,Z4632,Z609,Z609⟩,⟨(R Z1389 u123 123),(R (R Z5401 u48 48) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2394 126),Z6731,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7468,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4821 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R Z5588 u96 96),Z1714,Z1714⟩,⟨(R Z2635 u52 52),(R Z6872 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3675,Z7638,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3998 u76 76) u96 96),Z194,Z194⟩,⟨Z1047,Z5015,Z1047,Z1047⟩,⟨Z1966,Z5826,Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7077,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R Z5315 u90 90),Z1177,Z1177⟩,⟨(R Z2187 u98 98),Z6426,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3341,(R Z7297 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4695,Z651,Z651⟩,⟨(R (R Z1471 u30 30) u61 61),Z5449,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2441 127),Z6758,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3528,Z7506,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u96 96),(R Z4847 u76 76),(R (R (R Z805 u72 72) u76 76) u96 96),(R (R (R Z805 u72 72) u76 76) u96 96)⟩,⟨(R Z1790 u43 43),(R Z5626 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2694,Z6894,Z2694,Z2694⟩,⟨Z3733,(R (R Z7693 u28 28) u108 108),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35585 ok35585)
