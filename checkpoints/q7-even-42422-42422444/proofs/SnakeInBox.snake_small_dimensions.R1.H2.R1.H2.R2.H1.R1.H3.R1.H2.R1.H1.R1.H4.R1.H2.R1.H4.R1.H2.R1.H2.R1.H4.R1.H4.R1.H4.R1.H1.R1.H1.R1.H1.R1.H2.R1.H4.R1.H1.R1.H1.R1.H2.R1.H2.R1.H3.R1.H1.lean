import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 101166210400294) (lf 57349)) (node (lf 125355869642914) (lf 1026940568519524376) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162629) (lf 9150611997831264501844) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 7010456377123196321800) (lf 7315497005) (lf 7315497005))) (node (node (lf 900799099506311300) (lf 1008900880973791243) (lf 999906875724578884) (lf 900799099506311300)) (node (lf 3288719403) (lf 8412697176895033917484) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 134699302060040) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264484952) (lf 882780300735184904) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1204243) (lf 954875280517398604) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 1035927976967716918) (lf 16644513974) (lf 16644513974)) (node (lf 6510321755) (lf 1130494776672829472) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 909804095509413900) (lf 3293453) (lf 3293453))) (node (node (lf 846764701211852940) (lf 136348502524010) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 138003206307928) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 828755800259641370) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 3391869) (lf 828759099868315690) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1144040757645852696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 9371972930014716657754) (lf 7449747535) (lf 7449747535)) (node (lf 17248936113) (lf 6125057697579801018376) (lf 17248936113) (lf 17248936113))) (node (node (lf 9887797121270329483274) (lf 1035927979182309430) (lf 111057654382666) (lf 9887797121270329483274)) (node (lf 16040452267) (lf 9371981911925203976236) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 1103492968776024076) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056381) (lf 1071931485487693832) (lf 2056381) (lf 2056381))) (node (node (lf 5704458261) (lf 1026937269984591883) (lf 5704458261) (lf 5704458261)) (node (lf 4228309039) (lf 981896874993221696) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 8191075026037589147668) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 94565113888792) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 9371972920119112007752) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788370116) (lf 134703328395332) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342667) (lf 6494001599448057430048) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 94560952975371) (lf 96764003221552) (lf 1409392645)) (node (lf 58826892337187) (lf 981879282807078956) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396644407632502259728) (lf 1035953265735155812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 125353654517824) (lf 1187975) (lf 1187975)) (node (lf 2523172) (lf 8265042165009354391606) (lf 2523172) (lf 2523172)) (node (lf 14564368585) (lf 137998642053140) (lf 14564368585) (lf 14564368585)) (node (lf 140203773386943) (lf 666609717644263436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 1035947767908483083) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926222913568) (lf 1035947767908483136) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 1130514568285077542) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457321) (lf 972858890352525332) (lf 3457321) (lf 3457321))) (node (node (lf 10625612834976808763408) (lf 116553870213144) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729796874249) (lf 8486484170782192386124) (lf 57729796874249) (lf 57729796874249)) (node (lf 135255904018658) (lf 16845176912) (lf 135255904018658) (lf 135255904018658)) (node (lf 3490139) (lf 87967910199328) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 125351036649483) (lf 12348883014) (lf 1105927)) (node (lf 11068532859376786292772) (lf 7822338316140471222316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995624981) (lf 1130494775062216712) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 882806691161735176) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 981894679258415176) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 8486457137089800208438) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1130491477735243802) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7010501415318493364236) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 1117015860944044043) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042086981) (lf 136347495776320) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517664) (lf 1130507971886301232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506485) (lf 855766399552307222) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 1144024264971190296) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1117004865827848268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004680) (lf 7969660047360073564168) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457381) (lf 855785095276511268) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 999900283486847014) (lf 155659)) (node (lf 1368103) (lf 1144034160575987736) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9371981933915436531796) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 693629116385280008) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 106507) (lf 1035922479140667403) (lf 972885277557784644) (lf 106507)) (node (lf 3154468903) (lf 9371927868729675431980) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1130484879725854732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 972852292208869384) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 1026932874287022156) (lf 1812127763) (lf 1812127763)) (node (lf 21072691226) (lf 1144014369366818870) (lf 21072691226) (lf 21072691226)) (node (lf 6510321741) (lf 138001058627616) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 76972793921548) (lf 3244303) (lf 3244303))) (node (node (lf 990895282450497676) (lf 139647305891946) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7822338331541218279556) (lf 8486484168583169130568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 16845832296) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 765696606027989018) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3506557) (lf 7969786166841337839658) (lf 1204363)) (node (lf 3288653833) (lf 819749694476828716) (lf 3288653833) (lf 3288653833)) (node (lf 6375989319) (lf 1144034160576118874) (lf 6375989319) (lf 6375989319)) (node (lf 17181819056) (lf 7010501413119470108680) (lf 17181819056) (lf 17181819056))) (node (node (lf 112711552868493) (lf 1144014369970962486) (lf 130849266532432) (lf 112711552868493)) (node (lf 1450033) (lf 900819985864589366) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1103503963892465676) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 116555346771979) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833775) (lf 112157300195392) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357382577569822) (lf 137999715794980) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 7010510426915794632724) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 900819985864507416) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 1117002666804592712) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 138002265882694) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 792721502327144480) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 4295163911) (lf 909831590682116158) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 94565114052652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404363979179180050) (lf 1144039658134257764) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056403) (lf 747672311913824264) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 7114063883) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1130494776001740822) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099197104318) (lf 5903651734897633214476) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945346057) (lf 1117012563684425818) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 1026943867054456896) (lf 5570601027) (lf 5570601027)) (node (lf 9371954918371161129118) (lf 1130534359494672422) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 7969714098252183502870) (lf 3309867) (lf 3309867))) (node (node (lf 15100813471) (lf 126450682822680) (lf 15100813471) (lf 15100813471)) (node (lf 14497161412) (lf 8412724216084984234060) (lf 14497161412) (lf 14497161412)) (node (lf 135255904018598) (lf 1130534363252768862) (lf 135255904018598) (lf 135255904018598)) (node (lf 3244383) (lf 828753601907441700) (lf 3244383) (lf 3244383)))) (node (node (node (lf 581639) (lf 9060565016) (lf 111063023288394) (lf 581639)) (node (lf 103915728511147) (lf 8486421102795223040044) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 138001058430984) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 972878683709308936) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473609) (lf 1026930675532202056) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 8412697182392592056374) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765561280206010400794) (lf 1130496975293464602) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795))) (node (node (lf 12684894363) (lf 1035953267949748324) (lf 12684894363) (lf 12684894363)) (node (lf 117111478853827) (lf 8043699260418551283784) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179297) (lf 1130525564072607792) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 82470351978518) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 1035940071326973976) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 8412697198885266473044) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 6124994647185017716744) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 1071957877390688292) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 7453340380972290916390) (lf 548883)) (node (lf 6912663591) (lf 1117015860944044056) (lf 6912663591) (lf 6912663591)) (node (lf 112713499443340) (lf 8412724223781565628506) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718439) (lf 6493974564656153624584) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 999906876395864132) (lf 1155211)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 14564352151) (lf 1103472078054785036) (lf 14564352151) (lf 14564352151)) (node (lf 9445854497302812229816) (lf 909801896888844296) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 112159515033676) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 981894675969933376) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 137999447359520) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 828744804740546580) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 94562295316504) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167501956) (lf 8412724213885960978504) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930162520133) (lf 1130514569895690302) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260743) (lf 882790194729222170) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3408255) (lf 93465468256298) (lf 1597587)) (node (lf 7046832165) (lf 8412535047308448284716) (lf 7046832165) (lf 7046832165)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 8191093033839028895752) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 116553870213131) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 1008906378532094006) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 1130488178797658132) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 828743704692031500) (lf 2089087) (lf 2089087))) (node (node (lf 10256632912558071889926) (lf 1144030862645379156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 139650796011678) (lf 1008922871206674496) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101321423) (lf 1130534359360454692) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 101165002719252) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 1008906378532012056) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 16442523718) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 972878685319921696) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 109960491499544) (lf 104465953521726) (lf 11074084997)) (node (lf 95668988559498) (lf 7822320301741961707564) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 9372063008604333998182) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7231889363602151653384) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 136348770959424) (lf 1433735) (lf 1433735)) (node (lf 1396180759362191382) (lf 8412634131997808754742) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 136904298930377) (lf 138001058545686) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249067233) (lf 7453178237092054122508) (lf 17249067233) (lf 17249067233))) (node (node (lf 48930482233353) (lf 1144034161448697946) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 1144037459110920256) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1130507971483648042) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 7010510428015306260502) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 918844280247222296) (lf 2617548835) (lf 2617548835)) (node (lf 14497161352) (lf 9371954907919625748556) (lf 14497161352) (lf 14497161352)) (node (lf 7047274597) (lf 630578719320277000) (lf 7047274597) (lf 7047274597)) (node (lf 3375457) (lf 6494019616045590200356) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 139647037456408) (lf 118759604682840) (lf 1122313)) (node (lf 97318390243469) (lf 8043735273822407524396) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 134699301781512) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783975) (lf 7453340364479616499720) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 109960223342664) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 8412724203990356328502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7969759128750899150860) (lf 3211529) (lf 3211529))) (node (node (lf 14832328845) (lf 1144039659006836836) (lf 14832328845) (lf 14832328845)) (node (lf 125908377182403) (lf 918844282260521032) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 138001461477438) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440955) (lf 720660609754202138) (lf 3440955) (lf 3440955))) (node (node (lf 6778298403) (lf 981901273039798296) (lf 6778298403) (lf 6778298403)) (node (lf 981896882577490058) (lf 9371927890719907987540) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355938164705535279146) (lf 7453160220494521352200) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3441003) (lf 999889284209819684) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 8781559997477323096102) (lf 1138821)) (node (lf 819750800901554310) (lf 1117018059967332376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 9371954915616207143002) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 720650712538939400) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 900819990092513334) (lf 999917870841004102) (lf 1155085)) (node (lf 12819243183) (lf 9150611975841031946284) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 1130496974353940492) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 74773770665992) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 981901276328181844) (lf 12013756563) (lf 12013756563)) (node (lf 8523358271) (lf 109958276907072) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 1130494776941264932) (lf 1843421) (lf 1843421)) (node (lf 3211543) (lf 6125039689778361270292) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 981879282806915096) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 9371954905720602493000) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134550210374361710628) (lf 138001460822078) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162443) (lf 6125057710773940551712) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 9059893259) (lf 855785096081817648) (lf 872488965)) (node (lf 1333122667527847972) (lf 9371765739143089799212) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 53331750395977) (lf 9371981940512506298464) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 828753600028393480) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 123154362794048) (lf 385035) (lf 385035)) (node (lf 97318457409680) (lf 1116992771199598646) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640382) (lf 7453151215494289850380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282159251) (lf 1008926172627337306) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 1117009263874179136) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 138001058676774) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 81370840350740) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1116992771199516696) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 138002266128458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 882793493264105504) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 119856096296984) (lf 107764488208452) (lf 13221601413)) (node (lf 24741897609229) (lf 8486403088396713525292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 7010555456314998652936) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 918844284475113544) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 9371864823832450269238) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 137998776270870) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 6272613637970259607564) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 1035951066443415563) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 1144039658134208576) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 138000118448170) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375413) (lf 101165136658454) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 1026930672914726936) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 9371972922318135263308) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 828743704423596040) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 792723699068698660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 900814492534374444) (lf 104460584534078) (lf 79791760533807327459983364)) (node (lf 846773498580123788) (lf 954857686116761644) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307530389) (lf 137997836746760) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 1117002668079775816) (lf 10805715081) (lf 10805715081)) (node (lf 1515702) (lf 8486529194683838267446) (lf 1515702) (lf 1515702)) (node (lf 9224371956933029609626) (lf 1130525562596212762) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 12684894349) (lf 1117019159478976523) (lf 12684894349) (lf 12684894349)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214430691488) (lf 138002266783818) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 6778363941) (lf 116555346771992) (lf 6778363941) (lf 6778363941)) (node (lf 59928820162635) (lf 9150593983432754987092) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742797) (lf 675614717875765256) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3391859) (lf 909828290939273254) (lf 90117)) (node (lf 125355399856260) (lf 1035947767908483096) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 9371972926716181774420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7231817306008113594376) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 1008900883859898412) (lf 107759119417412) (lf 109960357789828)) (node (lf 3288719399) (lf 8486484153190006341676) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 137997836943368) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161192) (lf 8781532959386884407304) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 981896874993221643) (lf 1543675923) (lf 1543675923)) (node (lf 2031801) (lf 9150620988537844842550) (lf 2031801) (lf 2031801)) (node (lf 6241869909) (lf 1130496975696117792) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 909804095912099852) (lf 3326221) (lf 3326221))) (node (node (lf 990879889287708812) (lf 136347495776267) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125907840311429) (lf 9371900862525073948744) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7231889373497756303386) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3416479) (lf 7010555475006696325162) (lf 1204359)) (node (lf 3288653861) (lf 136347495776280) (lf 3288653861) (lf 3288653861)) (node (lf 5302214727) (lf 1035947768177016922) (lf 5302214727) (lf 5302214727)) (node (lf 2097390) (lf 6272631650169745866760) (lf 2097390) (lf 2097390))) (node (node (lf 9887797121270128132100) (lf 100064887128118) (lf 972888577166475338) (lf 9887797121270128132100)) (node (lf 12819226791) (lf 1116987273641803820) (lf 12819226791) (lf 12819226791)) (node (lf 135254427451542) (lf 1130514566540247052) (lf 135254427451542) (lf 135254427451542)) (node (lf 2105589) (lf 5534689831825006821388) (lf 2105589) (lf 2105589))) (node (node (lf 10182981044251920580612) (lf 1026937272601968724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8523341879) (lf 1008918473160097856) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 1130511269615927332) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 720657311219318804) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 1116987273641295896) (lf 10805829787) (lf 10805829787)) (node (lf 57729259987013) (lf 1035937872572366920) (lf 57729259987013) (lf 57729259987013)) (node (lf 134155788370084) (lf 138001863278660) (lf 134155788370084) (lf 134155788370084)) (node (lf 3457357) (lf 828753601639006240) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 94567328481304) (lf 972874283515314224) (lf 2483134469)) (node (lf 7181017131) (lf 1008900880973955116) (lf 7181017131) (lf 7181017131)) (node (lf 1728595) (lf 9150621013826612281444) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 747672310303211528) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 126452897726528) (lf 1302673) (lf 1302673)) (node (lf 2523156) (lf 8412616117599299239990) (lf 2523156) (lf 2523156)) (node (lf 16711885013) (lf 1130488178931875862) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099734106334) (lf 8781316788803793485836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346069) (lf 1035947770391609434) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 119853881704512) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 137999850012710) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522857) (lf 6125039690877872898070) (lf 3522857) (lf 3522857))) (node (node (lf 10625756950164884619280) (lf 119852807749656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57730333745161) (lf 981896876067078220) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 138004682096720) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 972865487422292000) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 125353654517784) (lf 130854232637510) (lf 73735)) (node (lf 11068532857727317475340) (lf 8043699245025388494892) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 1130496974085505032) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 101164197134344) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 954863183674900534) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 1130493676758532122) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1144037459715145824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 139646433312832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738332016672) (lf 138000521019440) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522869) (lf 882787995034877974) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 954875276826345496) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 1144026463994724428) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084363) (lf 8191020976244990836744) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506533) (lf 101166076264484) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 101166210678822) (lf 286731)) (node (lf 3691307043) (lf 1026943867054456856) (lf 3691307043) (lf 3691307043)) (node (lf 121509793849485) (lf 1117009263874359380) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291503) (lf 6051252706886319079432) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221195) (lf 94565113888779) (lf 999906875724660804) (lf 221195)) (node (lf 4228243499) (lf 8412724198492798189612) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1130488178260787212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956054201) (lf 999873890375745544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 1035940071326973963) (lf 10134659219) (lf 10134659219)) (node (lf 172627486654490) (lf 9372062982216054931510) (lf 172627486654490) (lf 172627486654490)) (node (lf 6241820749) (lf 1130507970812559392) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 972854492306014220) (lf 3260687) (lf 3260687))) (node (node (lf 990895282853150860) (lf 1144050653854679160) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8412634141899923931268) (lf 981894677043822664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 138004682702958) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 7453277323980437848090) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3539325) (lf 855785095679164458) (lf 1335435)) (node (lf 7046832167) (lf 7527091331768779194412) (lf 7046832167) (lf 7046832167)) (node (lf 7449731143) (lf 9372063002007264231514) (lf 7449731143) (lf 7449731143)) (node (lf 2097328) (lf 738665110377365512) (lf 2097328) (lf 2097328))) (node (node (lf 11610988677) (lf 109960223064128) (lf 1071975465952804952) (lf 11610988677)) (node (lf 35737416622125) (lf 918834384642506806) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 134699570495500) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 1117004865827602496) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321435) (lf 1130525563267301412) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 8191102047635353419796) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 918834384642424856) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1144024264971468872) (lf 44535120453641) (lf 44535120453641)) (node (lf 65428391796839) (lf 16442327110) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260753) (lf 855785095008075808) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630814725) (lf 9060220952) (lf 104465953325118) (lf 4630814725)) (node (lf 783720904639398026) (lf 1116987273641459756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 9372063007504822370404) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 8781397851398063046664) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 9329000512) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 9371846809433940754486) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1130496975025029142) (lf 123709622493385) (lf 123709622493385)) (node (lf 9408965512754617893054) (lf 6272586616372495335436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18143619751945) (lf 1144034160575987719) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 1035951066443415616) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 720658410730946582) (lf 3326251) (lf 3326251))) (node (node (lf 15100813457) (lf 7114063896) (lf 15100813457) (lf 15100813457)) (node (lf 118760746287240) (lf 8486511192379956658252) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 747687703466000420) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 7113736203) (lf 118759604551760) (lf 1122439)) (node (lf 97318390292621) (lf 918828889097732140) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995510293) (lf 1130507969201946632) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 101164197412872) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 1035937874518523976) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 8486484158687564480566) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350219) (lf 1130500273828397082) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 6494019602851450667020) (lf 3547567) (lf 3547567))) (node (node (lf 10403094669) (lf 1117018059967332363) (lf 10403094669) (lf 10403094669)) (node (lf 125907571876035) (lf 8265060189303468556360) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961569) (lf 138000521297968) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 82470352060438) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 112157300195352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 8486484175180238897236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 58830516477995) (lf 828744803935240200) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309929) (lf 90166933372964) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 909818389160575014) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1144037459110920216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027404) (lf 8486511200076538052698) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911055) (lf 828750301493461000) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 1144008871808172043) (lf 1071967769371164742) (lf 1269899)) (node (lf 7449600047) (lf 9371954890327439704108) (lf 7449600047) (lf 7449600047)) (node (lf 16577716441) (lf 1130493675819008012) (lf 16577716441) (lf 16577716441)) (node (lf 1121531563521802424) (lf 909801898499457032) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 1117004865827602443) (lf 10403111059) (lf 10403111059)) (node (lf 4362592311) (lf 1008916274136809536) (lf 4362592311) (lf 4362592311)) (node (lf 1810651) (lf 1130522264463933472) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 675621312663830548) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 900814488306286616) (lf 4228128799) (lf 4228128799)) (node (lf 56629748359235) (lf 8486511190180933402696) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 138001460625470) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 882790196339834906) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3441023) (lf 909820590197129258) (lf 1597603)) (node (lf 7046733833) (lf 8486322023603420708908) (lf 7046733833) (lf 7046733833)) (node (lf 16040845519) (lf 9371972933313251541088) (lf 16040845519) (lf 16040845519)) (node (lf 203417570787410) (lf 738665112659066888) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 139275) (lf 119852807749643) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 1026920777310011446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 1130491477332590612) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975096895) (lf 7010429357724455305228) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632915856673923078) (lf 1144030862041055243) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 139650795946142) (lf 1026937269984591936) (lf 139650795946142) (lf 139650795946142)) (node (lf 17114603743) (lf 1130496976098770982) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 855765297758978068) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 1026920777309929496) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 8412670172889455689804) (lf 48933703852101) (lf 48933703852101)) (node (lf 65428391780423) (lf 138004682096710) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 999900283084193824) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 112159246352408) (lf 1071961177267748926) (lf 13221568645)) (node (lf 1417261) (lf 8043681230626878980140) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 1144050653250650218) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 765686708141637640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 139647037456448) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 8486421108292781178934) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454554312) (lf 1130507970141470742) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105593) (lf 693631313797922828) (lf 2105593) (lf 2105593))) (node (node (lf 10330573015638421454868) (lf 1026943869403299936) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161633475) (lf 1035953265466703936) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1130511270018580522) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 8191102048734865047574) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 954873077803057176) (lf 2885984291) (lf 2885984291)) (node (lf 118760746287240) (lf 8486529206778466173004) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500755017) (lf 630578721601978376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 7969759141945038684196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677795333) (lf 139646432641035) (lf 1071975470918910040) (lf 1677795333)) (node (lf 103915728511117) (lf 8265096202707324796972) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544200348022960848916) (lf 137997836664840) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089207) (lf 855758702970912776) (lf 2089207) (lf 2089207))) (node (node (lf 9731940489) (lf 1117002666804314119) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 8486511180285328752694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 137999044624410) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 7969786150348663422988) (lf 3227913) (lf 3227913))) (node (node (lf 10805747853) (lf 126450951569419) (lf 10805747853) (lf 10805747853)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191840) (lf 134703329247300) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473723) (lf 6493992588950267789338) (lf 3473723) (lf 3473723))) (node (node (lf 368677) (lf 1008922871206674456) (lf 368677) (lf 368677)) (node (lf 981897982089117834) (lf 8412724220483030745172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355929156955920744490) (lf 675614716265152520) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457387) (lf 6494019617145101828134) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 91266445082662) (lf 1204357)) (node (lf 1035923583015338118) (lf 1144039658134208536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 8486529214475047567450) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7969714090555602108424) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887652990688889487364) (lf 918834388602028086) (lf 118754235842630) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 9371972904725949218860) (lf 16040468655) (lf 16040468655)) (node (lf 16577716375) (lf 134702523580428) (lf 16577716375) (lf 16577716375)) (node (lf 25502253148) (lf 8191327221019652587528) (lf 25502253148) (lf 25502253148))) (node (node (lf 14161240211) (lf 1008922873824018516) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 1117002666804314176) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 1130496975964553252) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 828750302298767380) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1008900880973791256) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 8486529204579442917448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134568224772871192612) (lf 1130534361105285182) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195211) (lf 828752502127362080) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 123154362793995) (lf 101166881767472) (lf 1409359877)) (node (lf 1333122666856742920) (lf 900814488306450476) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 53331750363153) (lf 1117015860944126048) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007251) (lf 7010510420318724866056) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 123151745286155) (lf 647179) (lf 647179)) (node (lf 12282388643) (lf 7527172402059630149686) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1130507970007253012) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563509310) (lf 666609716033650700) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12282224791) (lf 1026940568519524363) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 1144030862041055296) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 1130507971215212582) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 909808493958610964) (lf 3227943) (lf 3227943))) (node (node (lf 35736342700049) (lf 1144014369366392856) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259970569) (lf 9371900864724097204300) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214755541699262988326) (lf 1130534361910591562) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 87966299504672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 123154362794008) (lf 107764488405060) (lf 11074183301)) (node (lf 59926403964965) (lf 900814490588217388) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569875) (lf 1130488177992351752) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 792708305905909768) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 954873081225707592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 8043735279319965663286) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 1130522263792844822) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 10671579283) (lf 123154362876000) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 126450951569472) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555735073) (lf 1130525563669954602) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391797) (lf 909828289865531414) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 1035937872303685656) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1035940071595622476) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032805) (lf 7231790284410349322248) (lf 8121032805) (lf 8121032805)) (node (lf 3375461) (lf 7453277329477995986980) (lf 3375461) (lf 3375461)))) (node (node (node (lf 110510650499205) (lf 900814492802809900) (lf 972881980096708670) (lf 110510650499205)) (node (lf 846771849111306380) (lf 9150539918246993887276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 1103500665089097736) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 882780299124572168) (lf 2023607) (lf 2023607))) (node (node (lf 11879456905) (lf 1144024265575612488) (lf 11879456905) (lf 11879456905)) (node (lf 16644513974) (lf 1026920777712959542) (lf 16644513974) (lf 16644513974)) (node (lf 9224362949183415074970) (lf 137999044902938) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 101164465651724) (lf 3195149) (lf 3195149))) (node (node (lf 14832377997) (lf 1117019160754192486) (lf 14832377997) (lf 14832377997)) (node (lf 117111478853765) (lf 8412670170690432434248) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 16443179088) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7010510430214329516058) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 1117009263874179096) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 9371954912317672259668) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 6051225685288554807304) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 792724800862027814) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 101166210482214) (lf 155653)) (node (lf 1026915284114751620) (lf 119853881704472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 1035944469642133588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324327) (lf 693629114103578632) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 109960827576454) (lf 1026915279751708679) (lf 909834882237677636) (lf 109960827576454)) (node (lf 4228259887) (lf 981879283881033772) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1130534357481406472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 909801896486158344) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 981896878281670732) (lf 1812111379) (lf 1812111379)) (node (lf 4228210715) (lf 9371981917422762115126) (lf 4228210715) (lf 4228210715)) (node (lf 6241869901) (lf 1130500274231050272) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 990895282853200020) (lf 136348770959466) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 138003608961118) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 765696603746287642) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3441021) (lf 792726997603581994) (lf 1335431)) (node (lf 2617548809) (lf 139646433312792) (lf 2617548809) (lf 2617548809)) (node (lf 6375989323) (lf 9371981937213971415130) (lf 6375989323) (lf 6375989323)) (node (lf 17181819056) (lf 6493992579054663139336) (lf 17181819056) (lf 17181819056))) (node (node (lf 11611021453) (lf 1116992772206690358) (lf 118754235842640) (lf 11611021453)) (node (lf 16040452263) (lf 1144008871808679980) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153878) (lf 134699570298892) (lf 135254830153878) (lf 135254830153878)) (node (lf 2105565) (lf 5682263784414951669772) (lf 2105565) (lf 2105565))) (node (node (lf 14295408787) (lf 1035944471588290644) (lf 14295408787) (lf 14295408787)) (node (lf 8523341871) (lf 1026932871938015296) (lf 8523341871) (lf 8523341871)) (node (lf 12913153249393756454942) (lf 137999715713060) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 7969732111551181389844) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 1144008871808172056) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 9150620998433449492552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 1103500669115629636) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 747685504442744864) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 100064618266648) (lf 882809992917844030) (lf 4630618117)) (node (lf 7181033515) (lf 1026915279751872556) (lf 7181033515) (lf 7181033515)) (node (lf 6107603027) (lf 9371981942711529554020) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7969741112153366380552) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 126450682822667) (lf 1433745) (lf 1433745)) (node (lf 20669825044) (lf 8486403093894271664182) (lf 20669825044) (lf 20669825044)) (node (lf 15101272265) (lf 1130491477466808342) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106302) (lf 5682272791614206427148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619768329) (lf 119853881704459) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 1117012562409111616) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 1130525563401519142) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 828750302432985110) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225552) (lf 123151745286168) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99135754527527676485861384) (lf 9150566957436944203852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130857387704486) (lf 138003205652568) (lf 130857387704486) (lf 130857387704486)) (node (lf 3162463) (lf 1071944679627227168) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 126452897726488) (lf 111063023091786) (lf 188423)) (node (lf 11068532859376786243596) (lf 8265060173910305767468) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51133264076869) (lf 1130500272620437512) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 909828288926007304) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1008916277022687304) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 9150539923744552026166) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955625001034) (lf 1130494776270176282) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3416479) (lf 828753600296828940) (lf 3416479) (lf 3416479))) (node (node (lf 10805797013) (lf 1144037459110920203) (lf 10805797013) (lf 10805797013)) (node (lf 97926681079912863791333380) (lf 1144050653250650176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944727638820388896) (lf 1130514568956166192) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359031) (lf 82468741365782) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 981896874993221656) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 9372062994310682837068) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030211084331) (lf 666607518621007880) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539301) (lf 999900283352629284) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 1071957877524906022) (lf 548875)) (node (lf 3691372583) (lf 1035951066443415576) (lf 3691372583) (lf 3691372583)) (node (lf 121509793800333) (lf 1144030862041235540) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 6125039683181291503624) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 352267) (lf 94567328989228) (lf 107759119499332) (lf 352267)) (node (lf 7449468971) (lf 8486511174787770613804) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 1103469879031496716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315284696) (lf 74773770584072) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 1035940073810214988) (lf 10403094675) (lf 10403094675)) (node (lf 21072527386) (lf 918844280247222336) (lf 21072527386) (lf 21072527386)) (node (lf 15101305051) (lf 1103489671583268896) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1144050654123114616) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 9150566955237920948296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 1130511271360757822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 855785094605422618) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3359103) (lf 972878685991010346) (lf 1597579)) (node (lf 7046750217) (lf 7822239236948668891180) (lf 7046750217) (lf 7046750217)) (node (lf 7449862223) (lf 8486529217773582450784) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 738665111048454152) (lf 974947) (lf 974947))) (node (node (lf 13758472325) (lf 112159514787904) (lf 13758472325) (lf 13758472325)) (node (lf 4362477615) (lf 954863182198341686) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769429) (lf 1103512759985618956) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 6272559594774731063308) (lf 1810621) (lf 1810621))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015575691422) (lf 1144026463994478656) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202833862875) (lf 134701181108260) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 855785094202769428) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 954863182198259736) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745223) (lf 9372062992111659581512) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 16844980294) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 882806692772347936) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 4295163915) (lf 972881985465417790) (lf 9463472261)) (node (lf 95669055742090) (lf 1144008871808335916) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 1117019159479009382) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 136348502523968) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092710) (lf 7822338321638029361206) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249067257) (lf 7010456379322219577356) (lf 17249067257) (lf 17249067257))) (node (node (lf 48930482233365) (lf 1144034161180262490) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624713411) (lf 123152416636992) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 134702523826218) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375405) (lf 6493992586751244533782) (lf 3375405) (lf 3375405))) (node (node (lf 123156108132496) (lf 136347495432216) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490487432) (lf 1008918473831350348) (lf 13490487432) (lf 13490487432)) (node (lf 66527500755045) (lf 5682227753418909384712) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 8191102056431446442020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 136348502523928) (lf 12348883024) (lf 1237127)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731908) (lf 1103489669972656136) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2040055) (lf 1071957875511640072) (lf 2040055) (lf 2040055))) (node (node (lf 3288604689) (lf 1035937872303685643) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 9150566945342316298294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 138001058578458) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 828755799320117260) (lf 3383707) (lf 3383707))) (node (node (lf 12684845205) (lf 1117018061242564708) (lf 12684845205) (lf 12684845205)) (node (lf 117111747289283) (lf 8412634141893413404744) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441441) (lf 1130534360165761072) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359035) (lf 999881587628425238) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1117004865827602456) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 981901274113589332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 7010438362724686807048) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359083) (lf 90166933454884) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 91264834388006) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1035953265466703896) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 1008926170412744794) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 7010483398720960593928) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 100064618348598) (lf 118753162035270) (lf 1400971)) (node (lf 11879702699) (lf 8486529189186280128556) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 1103473177566429196) (lf 14967054487) (lf 14967054487)) (node (lf 2089211) (lf 972852292208951304) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 1117004867103031372) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 1026930672914726976) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 1130525562998865952) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 7969669061156398088212) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 918828887084204056) (lf 6375612447) (lf 6375612447)) (node (lf 12027628456416746422278) (lf 1008916274808094792) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134568226422340206660) (lf 1130522266477199422) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3342663) (lf 84667764621338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 93465468338218) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 819749697295401004) (lf 7046832137) (lf 7046832137)) (node (lf 130856783569098) (lf 1035951066711900256) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023669) (lf 6272640657369000624136) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 119856096297024) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1035927976698970166) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 1130493676355878932) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856606773254) (lf 1008926172358901850) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019320927797406) (lf 1035944469373550656) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321375) (lf 1130500274633703462) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 882786895523250196) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 1035927976698888216) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 8486457149184428113996) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 138002265931850) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 101165808025632) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 116557292929048) (lf 107764488126532) (lf 10000375941)) (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 765686710423339016) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 139646432968715) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 137998776188950) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 8191048000041778364428) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573015638421438472) (lf 1026943869671735392) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235375299) (lf 125351439925312) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 138000118366250) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 855785094336987158) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 981894675969933336) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 5903624711100845686792) (lf 8121032807) (lf 8121032807)) (node (lf 3440993) (lf 828759099465662500) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677860873) (lf 94562295316491) (lf 122058139566174) (lf 1677860873)) (node (lf 103915460010125) (lf 8412670155297269645356) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429617172) (lf 1130514566271811592) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783927) (lf 8781505937789120135176) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715085) (lf 1117002667811340360) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1008906379203444790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 1130514567479771162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 855785093665898508) (lf 3260681) (lf 3260681))) (node (node (lf 12684894357) (lf 126453166194790) (lf 12684894357) (lf 12684894357)) (node (lf 125907840344261) (lf 9371864833728054919240) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564941984) (lf 16443179078) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 7453223280784909303834) (lf 3506491) (lf 3506491))) (node (node (lf 6778363941) (lf 1026937269984591896) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 7969669054559328321544) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506539) (lf 828755801064947750) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 972868785957175334) (lf 1335429)) (node (lf 1035927981061849222) (lf 126450951569432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1026940568922259546) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 8191075019440519381000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797105876965343236) (lf 954863185621057590) (lf 122052770775110) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 1035922479409578028) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 1130507969470382092) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105595) (lf 972852293282758664) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 1008922874092453972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 1144024264971190336) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 1130500274499485732) (lf 1810645) (lf 1810645)) (node (lf 3277079) (lf 720657308937617428) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1026915279751708696) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1026930673317609544) (lf 1646665) (lf 1646665)) (node (lf 13134568226422339960868) (lf 134703328313412) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244363) (lf 7969732118148251156512) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 126452897726475) (lf 96762392526896) (lf 2483101701)) (node (lf 1333122667527831560) (lf 918828887084367916) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 101553310987325458780586000) (lf 1144037459111002208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 7231871349203642138632) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 125353386082368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 7822320307239519846454) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 137998641971220) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884026638398) (lf 7969660049559096819724) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 819742003734659206) (lf 1026940571136852058) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 1008926169741606976) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 1130511269750145062) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 7969903248337021779988) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 109955995140120) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333810761) (lf 8265123241897275113548) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 138003608223824) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 972865486348402720) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 123154631229464) (lf 12348686406) (lf 13221666949)) (node (lf 59926403964941) (lf 9150485875051465343020) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1130491476527284232) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 792708308187611144) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 981894675969933319) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8265096208204882935862) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1130525562327777302) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 720652913172807692) (lf 3227907) (lf 3227907))) (node (node (lf 14698143899) (lf 123152416636939) (lf 14698143899) (lf 14698143899)) (node (lf 55530505183301) (lf 1117019159478976576) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 138000118644778) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 972878684648833046) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 109958276907032) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 9150621000632472748108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 666607516339306504) (lf 7047258185) (lf 7047258185)) (node (lf 3391845) (lf 7969786163542802956324) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79174032212100) (lf 918828891312324652) (lf 107757508804676) (lf 79174032212100)) (node (lf 846773498580074636) (lf 9371900847131911159852) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237829) (lf 1130522262853320712) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 1144024264971190283) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 9150611981338590085174) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 1130534358689366042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 972878683977744396) (lf 3244301) (lf 3244301))) (node (node (lf 12684796045) (lf 1144040757645852683) (lf 12684796045) (lf 12684796045)) (node (lf 125907571875973) (lf 8486457146985404858440) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 16845832272) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7453232287984164061210) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 1144030862041055256) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 8486529211176512684116) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 6125012661583527231496) (lf 7315693645) (lf 7315693645)) (node (lf 3342703) (lf 855785095410728998) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 972878685722574886) (lf 548869)) (node (lf 125355869642884) (lf 1117012562409111576) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114897932) (lf 9150621005030519259220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076833871) (lf 693629114774667272) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1138699) (lf 1026915282369413164) (lf 909834883848290372) (lf 1138699)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1103463281961631756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307046488) (lf 74772159971336) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5570207763) (lf 1008918476045942860) (lf 5570207763) (lf 5570207763)) (node (lf 21072691242) (lf 1116992771199942710) (lf 21072691242) (lf 21072691242)) (node (lf 6510321749) (lf 134702523744288) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 8781559983183671934988) (lf 3211535) (lf 3211535))) (node (node (lf 990895282853200012) (lf 139646433312779) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8412670172896167502018) (lf 8412697192288196706376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 16443179112) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7453250302382673575962) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3473789) (lf 7453277332776530870314) (lf 1597575)) (node (lf 7046750245) (lf 1144050653250650136) (lf 7046750245) (lf 7046750245)) (node (lf 7449731147) (lf 1117012562409242714) (lf 7449731147) (lf 7449731147)) (node (lf 1949872) (lf 828752500516749320) (lf 1949872) (lf 1949872))) (node (node (lf 13758505101) (lf 1116992772475125814) (lf 122052770775120) (lf 13758505101)) (node (lf 16040583343) (lf 9372062976718496792620) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 137998105182220) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105533) (lf 5903624713299868942348) (lf 2105533) (lf 2105533))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 69823216672815) (lf 1035940071326974016) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357932668928030) (lf 1130514568150859812) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 100059853537304) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 9371981927318366765128) (lf 48933703852103) (lf 48933703852103)) (node (lf 134155788124324) (lf 134703328591940) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211601) (lf 747685506053357600) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 100064886702104) (lf 104465953243198) (lf 2483200005)) (node (lf 7181000739) (lf 1035922479140831276) (lf 7181000739) (lf 7181000739)) (node (lf 5704933395) (lf 1117018059967381604) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 8191102041038283653128) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 126453166161984) (lf 1695889) (lf 1695889)) (node (lf 20669825044) (lf 900819988146356278) (lf 20669825044) (lf 20669825044)) (node (lf 16711950553) (lf 1130493676490096662) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099733975230) (lf 6272568601973985820684) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48930482233367) (lf 119856096428122) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 1144034160575987776) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 137999850209318) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 720658408449245206) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919787536) (lf 125351036977176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119310502109321) (lf 9371927886321861476428) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255434215590) (lf 138003608305758) (lf 135255434215590) (lf 135255434215590)) (node (lf 3211615) (lf 6494001601647080685604) (lf 3211615) (lf 3211615)))) (node (node (node (lf 319495) (lf 126450682494987) (lf 972888582535184458) (lf 319495)) (node (lf 97318390292645) (lf 8412634126500250615852) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 134702523547656) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798647) (lf 101164197216264) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 1026930675263766600) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 9371900852629469298742) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955624935450) (lf 1103475377529241626) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3449251) (lf 7010510422517748121612) (lf 3449251) (lf 3449251))) (node (node (lf 10805797005) (lf 1035953265466703883) (lf 10805797005) (lf 10805797005)) (node (lf 112713432342723) (lf 7822338331533634011208) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212065) (lf 138000521101360) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 972859988790263830) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 1026932871938015256) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8265123246295321624660) (lf 120410282221763) (lf 120410282221763)) (node (lf 59930564976683) (lf 5903633718300100444168) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 101166076461092) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 855775193363628070) (lf 286739)) (node (lf 6912598055) (lf 123152416636952) (lf 6912598055) (lf 6912598055)) (node (lf 120960038027460) (lf 9372062998708729348180) (lf 120960038027460) (lf 120960038027460)) (node (lf 13503584176538181550126) (lf 6272613635771236352008) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 614411) (lf 1116987273641295883) (lf 972885278631592004) (lf 614411)) (node (lf 4228243495) (lf 1008900881645305900) (lf 4228243495) (lf 4228243495)) (node (lf 14967054547) (lf 1130491476795719692) (lf 14967054547) (lf 14967054547)) (node (lf 1153058410315284664) (lf 1071931485487415304) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 112157300195339) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 954873077803057216) (lf 1548461) (lf 1548461)) (node (lf 14832853205) (lf 1130514567882424352) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 5903633724897170210836) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 819749693805658136) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 9371927884122838220872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 138001460543550) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 101165405372442) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3383707) (lf 101166479114282) (lf 1335443)) (node (lf 3288637449) (lf 8264961094718503436332) (lf 3288637449) (lf 3288637449)) (node (lf 14966972619) (lf 1026943867457142880) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7969732104954111623176) (lf 974931) (lf 974931))) (node (node (lf 13758734477) (lf 116557292929088) (lf 13758734477) (lf 13758734477)) (node (lf 4362477613) (lf 981884780365217846) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332377) (lf 1130485979774369812) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058959936684220) (lf 6493920523659648335884) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10256524826167014998022) (lf 1117009265149542484) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139650796011694) (lf 981901273039798336) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025195679) (lf 137999715991588) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 972878684514615316) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 981884780365135896) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 8043735291414593568844) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 138003608223814) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277139) (lf 101165807747104) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000343173) (lf 109960223064088) (lf 999903583229689918) (lf 10000343173)) (node (lf 94569476931722) (lf 7527172396562072010796) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 1144040757645885542) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 7010528434717234380808) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 136347495432203) (lf 1302663) (lf 1302663)) (node (lf 1396180759832092694) (lf 8265060179407863906358) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 136903762026697) (lf 134702523662358) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105599) (lf 693631313126834188) (lf 2105599) (lf 2105599))) (node (node (lf 48929945329673) (lf 1144034160575987723) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 1117015860944044096) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 138001058709546) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391789) (lf 828753600967917590) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 139646432968728) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 9150593979034708475980) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273498697) (lf 7010393326728413020168) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342687) (lf 747687705076613156) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 136348770959384) (lf 999917876880851032) (lf 1368199)) (node (lf 103915728511141) (lf 9371864818334892130348) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200349672429731860) (lf 1130511267736879112) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130743) (lf 855758700689211400) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 1035937874786959432) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 9371927874227233570870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 1130507970409906202) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 7453250294686092181516) (lf 3178761) (lf 3178761))) (node (node (lf 12684845197) (lf 1144039658134208523) (lf 12684845197) (lf 12684845197)) (node (lf 125907840311491) (lf 8486421118188385828936) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942040) (lf 134702926594110) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 6272613645666841002010) (lf 3391803) (lf 3391803))) (node (node (lf 3020202019) (lf 1144026463994478616) (lf 3020202019) (lf 3020202019)) (node (lf 981897982156300426) (lf 9150566961834990714964) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164705535475754) (lf 675614715594063880) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391851) (lf 972867686445547556) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 91266445000742) (lf 1106053)) (node (lf 127005875364007) (lf 125351439925272) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960037978252) (lf 9150593986731289870426) (lf 120960037978252) (lf 120960037978252)) (node (lf 17114718415) (lf 720650711867850760) (lf 17114718415) (lf 17114718415))) (node (node (lf 1663115) (lf 100059853537291) (lf 6979977286) (lf 1663115)) (node (lf 11879702695) (lf 1026915280154820652) (lf 11879702695) (lf 11879702695)) (node (lf 16577667223) (lf 1130494775330652172) (lf 16577667223) (lf 16577667223)) (node (lf 2056411) (lf 999873890375827464) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 1144026463994478603) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 1035937872303685696) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 137999447556128) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 675621314945531924) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 954857684640038936) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422340206628) (lf 1130525565012131902) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457353) (lf 84669375315994) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 3539327) (lf 972870984980430890) (lf 1089541)) (node (lf 1333091880531165192) (lf 9150404810258172526636) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 53331750412361) (lf 9150621011627589025888) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056437) (lf 6494001586253917896712) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 123151745286151) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 100062672191542) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 1130496974890811412) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563640414) (lf 666609715362562060) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671546515) (lf 1008926169741606923) (lf 10671546515) (lf 10671546515)) (node (lf 1144019320927797406) (lf 116555346772032) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 134702523793446) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326241) (lf 81369229738004) (lf 3326241) (lf 3326241))) (node (node (lf 8191210140627843104918) (lf 100062672109592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120437257) (lf 954875278302806092) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1130525565817438282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 882793492593016864) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 119855827861528) (lf 909834889216999492) (lf 11074117765)) (node (lf 26941055131661) (lf 8412616112101741101100) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 1130484879457419272) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 828759097586614280) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 918844284206678088) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 9150503894947532996662) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 1130514567211335702) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105569) (lf 8781343810401557757964) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 1017928978064244931) (lf 1117018059967332416) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 53332555800657) (lf 1130514568553513002) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337))) (node (node (lf 6644097059) (lf 1008916274136809496) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 6124985639985762959368) (lf 7047274569) (lf 7047274569)) (node (lf 3490145) (lf 7010555471708161441828) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899151881) (lf 94567328645164) (lf 130854232637544) (lf 4899151881)) (node (lf 846773498580123812) (lf 8486457131592242069548) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311307530437) (lf 134699301863432) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 882780298453483528) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 1117002666804314123) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 137999044706330) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 14832378005) (lf 1117019160485757030) (lf 14832378005) (lf 14832378005)) (node (lf 112713432342661) (lf 8043735289215570313288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564909216) (lf 16845832262) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 6272640667264605274138) (lf 3522875) (lf 3522875))) (node (node (lf 827429) (lf 1035944469373550616) (lf 827429) (lf 827429)) (node (lf 44535388921925) (lf 1008922871877861460) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 8191029983444245594120) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 7010528451209908797478) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 999890383721447462) (lf 1597573)) (node (lf 1035927981531652230) (lf 1117019159478976536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 9150612001129799385178) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 720650714149552136) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 130849266532422) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 9150620983040286703660) (lf 12819226795) (lf 12819226795)) (node (lf 122060287918230) (lf 1103489670241091596) (lf 122060287918230) (lf 122060287918230)) (node (lf 2056413) (lf 999873891047030792) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 1026937272333533268) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 954875276826345536) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 134702523777060) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 7969714097152671875092) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 1035922479140667416) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 9150611991234194735176) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 138001863196740) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 738678306798600224) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 136348770959367) (lf 96764003139632) (lf 4630585349)) (node (lf 1400875) (lf 954857684640202796) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 9372063005305799114848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056439) (lf 747672309632122888) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 125351036977163) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 8043681236124437119030) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272277) (lf 1130514567077117972) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388927) (lf 8191020978444014092300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619768341) (lf 1035947770123173978) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047604256) (lf 1026940568519524416) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 137999849930790) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 81370840432660) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293649) (lf 112155286831128) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852041) (lf 8412697194487219961932) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 16442523728) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 87967910117408) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 125353386082328) (lf 118759604551750) (lf 13221798021)) (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 1130493675550572552) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 855785093397463048) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 981894678989979720) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 8412670160794827784246) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 137998776467478) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 6493992581253686394892) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 1117015861950873696) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 1144040757645852736) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 1130534359763107882) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 101165136936982) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 1117002666804314136) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 9371981929517390020684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 666607517010395144) (lf 8121032777) (lf 8121032777)) (node (lf 3424613) (lf 792723701350400036) (lf 3424613) (lf 3424613)))) (node (node (node (lf 900799099506311300) (lf 954857684640038923) (lf 972885277557702724) (lf 900799099506311300)) (node (lf 1433647) (lf 8265123224305089069100) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 1130525561388253192) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528440295513) (lf 8191237149027105013768) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 792721505079361672) (lf 954875276826345483) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16644513974) (lf 9371972910223507357750) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 1103472079396962336) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 101164465848332) (lf 3260685) (lf 3260685))) (node (node (lf 14832279693) (lf 1144040758518464614) (lf 14832279693) (lf 14832279693)) (node (lf 125908377247941) (lf 954873079279550536) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 134704671424600) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 6494019610548032061466) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 1008926169741606936) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140421) (lf 1026937270387376212) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 6272586614173472079880) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51463e42ff96120bfa8b4c0c3019e47328a4c445096a140c8a44981852e45c23b6c695065d0bfe17f86370c8e0c243b6882f0eb20b040f681f70b462bea3dec65d0d050bfe17f81ed23f51d1e8c687468dcb208c3de42ffa472199437283090eda1dc43bb882f10261e0c3ac8769106e0b0416782cd03ee089409592331302311c17f8d7118d245d48b4807ca46744dc31b86470b46148434b863f0c9230742919233185d1b9633286e4a4730c243b6882f0eb218dc3238695058207b40fb85a3189148de3308683059a08ac19d52358a421a5c31f86950c9228945028523141e48ce26384a0a4630aa43018624a26744cc3b6481190262042917c70d017948b6677917d19a546b68d091aca45748240c552299986484465747b190461ec2913c0fb239948961f98d90a4471a54552831914914886677864b0c7e0bdc584c69516120c4c1918b6296131a545848319156d1dee19d877b0ed9487e049824f049a00bc06a9156a43b1734863517d835645f290dc039007632740b58cbaa4330c8c184482d905e20b48a1521799d217a467a516b818645aa86bd0d718b548562198548a42710a469f5211821a462a907c1d903fd483634e862aa41701b40d882db027947c68f88cc3031e3312904c0f300f9481e405873aa40b03a40718c54a4071ccc379c80b0de5480616486dea3ff019409746df80ca1b7a8fbc101021247da8fec0f1017947ee1609129061147e6417876ca3ef462c67251f581da03a462e51f3858245068a08682a3e306440cb8ce0a3df013c882475b8eb60b028f6cd410b6a36a28f5c81d0df5432e319869b219620028f4d15d0d75479e8ae91428ddb1bb441686baa3cb063c8f1c0bd013a4786382881b0df101fe036807f23bf1a8434f91dd809a013c0c446e38f2a02f4371870ea3b71c2405e51d9817a0e5c38491d790161e3a8eac06700d234fa8e9c5b523a30d2c1cd51cf805e09428bec09322f94736027807ca393472405e51c7a38e02f28e5c80b0e35472638d880b0e11471e38590fd02591b7e05e87090dbe1c6c09a51c58116023467451c390361c5a8c8c0652321470615191bf80de0b6410c472b8ff21caa691cd2318be0e9469251bd83c209428ddc5a9073546e634a82d9065d46de0cb812ca36b0a8c17946d98db21c5c09751b3835a061a8d8c81d0e4d46be2708158a35b1a8413c827d012a0a7c8d5c1db04a146a640d878aa34f1074034819b234b02f438486df0f1e0e528d1c81d0e0d46860d3919f8d2a467614c8332a3371cbc0e1516b8d2a45aa8ccc0bd22f745ec397519781860ae28cac6952327069c19951918212463e05e8709231b1b7c38d812ea31706b48ab5189821604f28c3c71d0ff21cf28c2c71710361bba388c731103a1c42103c095040d43ce04b90f2a307013403e518190621fbe41187eea2fb1a5c8be4207853e0932100c201003a081a8bfc09322fb044c0b1517b90361c128bcc4291b6545de14c8624a2eb1a5406180c5066d45ce03782a322e3076410c408380d6020a8b7c481025145b603782a303b2086a8b5c0c5066545a6323863700a2014c2d25167a1721a028b2c01f22c700cc0ff51618cc6457e35c915d905a1bb440fc81f0d35456634f86490c6e45628adc0f900f945661bc8484a2af1a5c8aac09302c542f632e90bca2a71a7431143318c9218fc251432f8662035419751518d2a0a9c30f914f81ae0cca8a6c6cf0c221b123b5c65906e6146c24246eb8dd61daa372c3090eda1dbc37686e50eb220343b382c10d06089c1665129a2521db28a5c65909861a420f1c1e303ca194a8a4c46f0dd31edc34286e9102d451e0538416a28b197c2e98680a287197435d511da23a1db28a0c80f227f208c3ad46e790221b9c3bf833aa27b19ec89dc6550da61a3289cc1df00691dee376877aa26f199435d5135837a0cf2899c6ed0ef60cf2898c33d059e1dec3b2c82f0ec944be2af912d8f62208c3e9475d8eba0cf4373877ea25720b4894c82f0eb1449e28e86aea24b0b0c87ac69b21ea1d72891c5110d5d201640286328f67204c3d951218d2a19a4362511f8f821f643ba47bb905e1eea88ec82f1019446e07e82b8a2331954346511790261d7288ac29d0495444e2af881110261f52888c6570b41443e366868ea21b006c0188388a21701ac884c0fb00f90eb61d68e9507523a221d6c3bd1d320eb474351078cda1a4a1dec3bd074e3a3287dd0fb0945441603580f900fd440e0038005000210741d38395220304bc87fc79121fb1fe438e50fb835219cc2a450f9819a034c01a50f78d361f7c87ac8131049077e0ee81df0ca543ce21783f2a1e319b434650ef8c4618ac14d90ed8866036a875c517082543a6320864d0941439e07c90e580d601f2871c0f900d643861e3807e8f8b206c3e250df8a2e105a86ec06b01f6020286dc43d0f16436640d87a4894b1294321849ea1af31d42708c7ea1ab1a6c19d882110461df2869c66109761a12868c51f061e1aba867c50507ae17e4866c4e50d361eec865c82f103d4326150824ca18f1a0c2cb90c5901e1f7641187dca187141430082610d361d4c3ff8826a183145c35750bf8a0a0f5c27450bd8d0642ee35c90b9901a42de417882ca16b193432185c70b820a9410c50b38bbe12dc34350b18cc21a12857c44f08a200d2856c313060d) (ReplayFast.packedGroup 6 0x34860e081b122f1347606a81c1034a06c493586a10d3e348414782830512354468e8d609a4303540e081a5036249ac350869f1a760a2c1428d331a6a347692881868523347414882931a7534766a4828f1b35346e1828d5a9993076c1128d2a838307046644d1980220562666c1c103663326664822d19bd331e0d481b51a15200e8d78d908e2f208c401863283831c5c0e08aaf198e08b46e34cc7835208b468b4aaf82561db629092688e2f0704095863f0c92493c6804607862649821ecc6970d2a2abc1918b468383070438b83d90382181c8fb91bc8e93042409746078c0e1c5e164876c8c0f06d40a280e724d6063406b80d500c608a49108075044a33ac67192270c0e33a20e0c71703820f640a2822d0e9249ac67d474982121d2238bc3d90e2e070669d81c1192e49ac67280d501920c14699825124a2076c69a822f1a3107069358ce501160f640a280e7031a035406481c10e6a0c143fc8d330dfe09341298b088e2f49ac0a280e7031a018c1658cef021245c21ecc3d90e2e331a36cd26b19de04240a280e7031a018c03c86d90ddd1c5e935869505920cbc1658cef021205140c68063025e1c5c40d86ef199a363c1d58d92999b1a8434f81b924d6061c34a82c9065e0b2c677812b036e14840a280e700c601e401e82291a363332663c69507b20b2419783131a752c2601c809a8e53357c9138d3087b306e493586a10d3e061c1ec8d2301161a8434f81b924d6061c0318145031a348c663822504521c6c405872902120354584815909c2346c68e8d69047e06d491f4d1b81aa49449248d2b1a3606d41828d209a4749ac06a8229044a367a584c145031a018c58487f90e3a04ca584c1b9028a039c37a8d231611367e9258cea9a471c2c350869f037249ac0c380e7031a035c06a80c900c61a5c01f8d2307de10240578d9f1b46093420e8d53051202f2691c03d01aa349c1148d2296131a8434f926b030e061406a806300e201e411482251612349c691d2491ac92c2602a80d701921a5c1f783f30812348c057916287b31a8434f81b924d6061c0a280e70256063406b80c900c61a5c672808b0212331c38b871d0e36206c3fc880b0dde1c2c394815907b235041f784091a7e350c69e83ab007e01e21ecc08b031a192c31f84e11a8a06d417b8d3b16120c541ec80bca4db026c64b526b835e45f4934c63f0c92129a933c0e701d63442932c5550881498e057827aa4c31a5c34a831915dd45ee03181450265181e30387f90e6a07028bcc22d1b31372605e917b038d33366b082cb1999181e14481d5011a1a54385873d017a084c2d486070c3e45e46e4525fa3961ca28d1c015017a468c36d4d1d9a3a352c8d5c0952355497614d861ea44f076c913525b8402080c92cc1db04f1495e3bc8794a4a30244135824ca3c3478405e524d8e0e02f286cc0bd0882436438252458536188a91fcd4b060a358291ec095247148d69208340a45303dc15c5227812a099c12751c183b24702910c109237b05143a44d0580c6037c04d807919b71bcc37e4cc7821204b23bdc0fd0ef531f634a8c7c998b01bc4c04c7d835a46723bdc1a322ae008c017917d0126192c31f91a1198e0bda03ac2ff00e61dec63e8cc500ea45f404986a10c9618fc0d1915702ce008c8d682f7247209e407e8cc7852e036c10d8cb58c26454a63ec77b00e6024c03a81a322ae059c0178c7c8eb7208c3ad4cb18d421a7c14b82b9018603dc8ab810d03151dee039917d0ef632c4663807502ca32d40a09244996301cc17f8cb103fe33168be864b0c7e00bc0ec918b05ed32ce15783409963024c350869f0d2e006c02d805702c6068c0c54caf86320cea3bdc1ed00e6024c34a80750346455c0b3802f03e631f4552877b149131f6350827d04f60a54128477b863247ec184822f0ef51dbe411876e8e93018c0738191038204b4346d1cb0e6501d603982ff00ea1d244e585a1067608bc92245a18efa208c3b7830880eb01c48be80930d4218dc34b864b0c8e18fc66d8c7d00ea1a340a58145195e48a42d08ccc8d1b45f40388cdb18fa024c35086370d2e192c323863f1a0a33140a08cb3242216860b5810d05ee058c14b80c3237a0ae413d81d900b6080c09484810b4101d611a8d17028a337a039d20d247a32c4039806b244d01ce62d8073248e0bfc16e8cec80e71a34926923f00e601d491a923d1962330c9108145052e338407e82b904a649440e6854b0ad205cc67b8cf91916107c2208089013649563d692538ef21c0a928c63f0c92493e0d484a6a49b48d403182ff05921a548d0829919c20ccc92680e7031a06c4661814500f21bbc40d8717026548d634a8077247e0a6419981b1036a33e46769235060548fe67787498d2a48fa380c7490f9a1c02926c039007a322c925cce3249303dc13882b88d1b18dc31f869d0d1a0c0c676524190221dfa91ecced248248f462d5241a4820bfc922814119860b74923cce5045a33ea922c695144a272c921c31923f5490617f869519da48f462d822519ca46e416e8cef1986050491fca250632272a91ec11f00d61a8434f818923be482291dc23119f548e60f0829d04a148ce14b8218a31b1a0c8bac69b101e208c41051718382463439947418ffe1d02689c04d0315336e66d8cc502a2316266dc149028e317263eccdb1a26)) (q (ReplayFast.packedGroup 6 0x368a8f8c1570d2a063c8f88d0b247f0b9c19b4749a42e0a5c0db86970e921a548de85490a96018c1d5922122a548e607b8dc2a443107434a861f0b524882912c69707e7025c1f95221a4060e6290bd1bd242734bc8a952038f16206c3d28440a3a70eac031834b072946f63a491a78866454a649c03906960fec04e86fd10161e3c6494b09961203a406f80eb1ace371e1828d6c9b8701bc14b80da9adb329c8808d589a5f191c31f86951a5d358e04b869707e60d3401383ef052e036c07b90de96130c145844d3da406071a69ac1990116469a698c22d1b81324e0318c92961306643a4808b161234c469a8d471a7a36cc2108dac9a7b10ac20e8dc29a6b355420e8d589a631a5c217809707e60d341a180330622018c69892391a8e09441488295017a1c24405878f1ada34d4031839507360e942da8d3c9a631a5c34a81b7085e15242a5809707e60d341a183ef07ea35546a98d63074a1e2c40d87a5087a3562584cd31161210842138db4961334c414981990116018c05e870910161e3c584923d1aae355491e834b1ac7018c6ac8c9387560e52584cd31052606646a48b09192634d669f82291ac5324e14981991a6a022c03180bd0e12202c3c7834b19260e541d58d4299270d2c03180bd0e12202c3c78dc69613025414a922722020934129808b00c602f4382881b0df22c2401e822524d92c26382881b0df2022c5848c929a930a4c045819900c602f4384880b0f1e355c6998d5500c6474a698c7491a6236ec6a4841b1b8535266af809524720c4414881990116018c05e870910161e3c6d9834b1a920eac6e14d4980c60e52394cd5f012a48e46a482250e5134c60db86970d2a10cc2a4854b237a48f46aa91f71a6235743c583b110361e942208d58a3ef47dc6d4841b1b5947de211841d1b6946f68d7920c9a631a5421980630db20d2c1cd83950b520eac698861ea35f1a5421986470c7e34be14d8d2ea34f04248bcc2cb0dbd440614a92509b8f16d41cd4da39b2635f68dc8d7c9b37039c07480eb1b26359c8d08d109aef0b2419b4cd399a60fca6b6cd49045235b26b5c3f5087d35a601c809e8e1b02f438687cd0ff6183a3a4c74922a5358620d8063069635826b2c0631ac30eac1cb4d4b814a09f26a2c81b0f4a10fa69acd6504523502693c41f1993018c1d583988e931d2469382a71992365a693c1b70d2a33241998d9699a7009c06d47498e92022c34b8cd3012e10c41f983431a6a09fc1538d931a4e363a69accd3012e1a5c21883ef0d3e0fcc1a68417004e34d2669c74909c206dc34a8d91054e0cca3a4c4e10d2e0c143a480250042009c06880d304a2334a664c3051ab6025491c82a104a233246a24d35836e029c06d474989c20c143a48d55012a48e4150825103b634d46a3c09505420944019869708620fca69ac1c11a811d2618287489a630a846ac4d2f8b8e187a3a4c4e1036e1a7c34b86d9012e10c41f783f300660d0c1a684170e9234bc6ac82a104a134be0458d2781d60eac8d3474984fe0a1406d825101ee352a36ccd57012a48e415082511a82076c0e0c2251a4d06de93581b701d633dc36c81a7036e03ac3a481c1036e03ac91e8d588db3499c0dbd26b0db206dc679470f8e1e02f20dbc6d9038248f40db81a71a4534ae1828d54836f06dc0da86d9038234a691e8d239a4635520dbcd29038249ac0db91b90db235da694c1c10db248f46aa81b11a470c146c74d219b5e107c6d6412f828204ba68ac063028a04ba684d21719f92606350869f030d1b668a981c1247a49ac36c8429083a36f46ac8cf7036a1d261828d928db3035c34a80d50c3e16a40e0926b247a47140c680c900c61a5c36c87491aba370414583ab017a3404384843f10160fd43c783ef072e0d2c6dc47498db2035c34a80d50c3e16a493581c1247a018c1d88749073247140c6878f0f22202c3fc87090e3a02f41458d0319d206946658109064204d23a4c06301ae06340e0923d24d6471406a86950c3e16a436c83b1130234243c7879110161fe4384871d017a0a2c6748d5b0366332c0a287489a13018c1cc49818372018c06480d7031a070491e926b238a035434a861f0b521b641d88d01062248340678521036e49941198d291afa0b744c04d018d2e1ea43d6880b0ef21e3c3878397017a0d0c1a5828b19a70fcc6ab4cc7a38a33a467b828b1007155486c46d9838249ac36c8cef237233b236cc0d70d2a035430f85a9031a1b646cc8dc1034e06c41d58d171a42337a36cc0d70d2a035430f85a924d6070491e91c5031a0324031869707621b646638d011a16364c0d28cd302120e643c5878d103620743d28727087e0fd41f788029a0307048dc81a71a11331e6638d97034e345236cc3b101ae1a5406a861f0b5206340318d230a4206d4680814502121b6488083968db3001c36c4d238382348c6cb91b91b09348e1d880d70d2a035430f85a9031a018c69581b11a4634860848d209a57035c06486971b26155422087a910161e3c1cb834306964892691c1b9038249ac0db91b919a134860318145025e43fc1cc4d1d8dc60e62680cd970366334a666c705017907060e081a51a423404073926b19ca022c68e818d00c633346a29213017a1c1440d87a51a8e350c2aa83c108813486690926b045208941168cfb1ad634bc91383051ab9) (q (ReplayFast.packedGroup 6 0x48f40e0843319ba106406980cd07b60a6c0db80630d2e0fbc8be8163005e0404086821b0b523584303879105161fe46658cb70e3a04ba1f7c291247a07042198cdd08320f6c14d82a919d20a2c69183fb191633ec1198d9e852307042198cdd0862106406683db053606dc34b82911a82358c67a828f011a359a148c1c10866337420c80cd053606dc34b829102c600bc12883ef0516335e1478d3287df0d2c04783ab07b6018c8d24291838210cc66e841907b6339414786070b6233ea03ac3db053607040db86a10d3e1a5c1488cef1b26024c0b18023021a2c240e0922d19de1a5c04981b702c6043465d8141243601d40318419086236446c28d8e85230f6c14d81c1036e1a8434f869705220fbc660ccf70126058c011810d161336b406d43ef87b60a440e081b70d421a7c34b83ef161233cc04981631b8604346d64b0987b60a4469743ef8d2a0a6c1ed82910c3e16a4584828b011a07040318697083a0eac697874919ba02f469487050e12206c40587a50f1e349c21f8cf91b6e0fd404983ee87b7070407380df01d63444653816719ed0a460e0843319ba10c420c80d3019a2c24145808d036e018c34b80bd0e12202c38d8291197e0f6c67b917d02c63364080810d025e330265fc1c1036e018c34b8cf322fa058c66a802f0202043465e8141025a0b2491943db838206dc03186971a5233d48be816319ae0404086812f197d0a46584808d051607042198cdd0832018c05e8707103a1b6c21880cd07b635b46a182911b690f6e04681c100ea06dc031869719e634fc6d4816303aa0f6c080810d002a00ec65e4d6d838210cc66e8431083203340db86971a5233d46a08d67a2fa058c66b810122f12c2614d81c1036e1a8434f86971ada359c91e8d5919d22c240498163021a368c6e18dad81ee03f40c54da3838233a48be8ccb0d2e024c0db8163021a32dc0a0803b00ea018c2188d631a8a36161ed832587560c9403c4d7da3521bba6b3cd2f1ada0a6c0e080cd086210cc6b38d451ac6337414782909adb037c0758d6c8523023c20c8063017a1c24405878f1a520a448e84d45838206dc34b8cf31a8a35526b3c1c1036e1a5c6728d451a65358e0e081b70d2e33d46ab8d45a39e058a694c1c100ea0f5c6914cdd833a068466e917d19f1348e04783ab00c6324e05e8d450e09181e031808f0dc635820e0c1c101d203ac6b38729038203ac06f80e91ace371c6c943d98c0e0f620e0c1c124190c96377881b0f160e520e0c1b703820c945848dad1612106421184290d2e1a546de8db51ac61522584c4190d2e1a5420e841b1b5e15246b18da8864b0c940e08d7d064a070491e8d930edb0c146ac432583820a5c037808b036e348c192819923e2468407e80db0122025c6c78c9d19263642192c1c1064a0c4491083250382348c3b6915323721d246c2476d864a07040db8695052e0cdc173876c864b0c9469481c0864b348c1929153038248f43a48d1b1b2d1d261d581b700c61a5c34a85490a96368a192d1530756348c0e08297247a01bc3a4808b036e018c34f8697064a2c2468580fd01b6024404b8c9d08263644680c3fb12092c262908d3110050c960e082971a461a5430f85a9247a01bc3a4808b036e018c34b8d0101fa036c04b895116120c9405e4d018a420eac3a4808b00c61a7c34e85751a020c146814d018d2e155493289391a01348e8a986491a4607040db8695052e0cdc173863f0866129a691d153038248f4219919f1b66348a8cfc1990336365a6d9c08b00c6467c05e8db3234e0a2c6b851a7838248f46d98d4e9a631a7c34e81b90aaa15d4698519f9b6610c41d591bd1ae136ce21981c1052e01bc31f86490c26087c16e84a69a93342c1458d029a631a5c34a8c19182a09141928d5096131c24405878f1ac235945848d90838306dc34a919d03811ca60db919e8db305440e141c1838234c46a142918b6237020e0c29103821b640db86970d2a469c2a48d2f0a96363c1d592030e5134663c68c97903a1e6a0e0c1c10523106420e84211a5e36ca0e0c1c11a5e0a44697808b0332018c05e870910161e3c3948d188f2b025c1f7472980c60eac3ca41c183321b640458063086610bc14880bd0e12202c3c781c11a7e474c6a041c1886610bc64b83050116066403180bd0e12202c3c787291a9216d49138d61038136be20f8dae9b7702541268d25856e036a36cc6d91b1e1b6468ccd3f192f0c146aa8225244e349236cc08b00c610741d586d91a5e0a4468c8d970336325a68cc6d91a5e0a441d5841d0116018c0cc8c97817a1c24405878f0f2b0e541cc8343069648948f68dba8db31b646cb8d3b0336454c20e87490116018c2188d9106961e546b085b11b311e563c6878f103a202c3cd870907ba02f41fd8289193a44046a846d9883a022c03181990db20a4405e870910161e3c383881d0e4e06641d5841d0e92022c0318d1907291b66218819901b203341d5841d0116018c8de80bd05160a3c36c8d33069644041268395192e094c3ca83fb24a635a28dec0630e12202c3c78b090729366e0cc808b02020562584c34b060a1b623a4cb091b362c243a491bd2443454c0db8695054a0ccc6c751bda2a646f4697920c8e931d249065217817a1c14384881b10161bbc3c78079000e0e526d1c2a524411d2658492170e92) (ReplayFast.packedGroup 6 0x45f404980750d2e1a546308c7518ba3164033828f011e064c165807f190a109c2f48c63243e489c880829504a2094c62f8c55005e038402184df22ae0f5c0d78aef0d6a31fa03fc08f00ce01d414d8c790e3a106c05e870910161cec03f8213039e07541288c6280ff01d464185b118e501ce03f923d052233d40398cf300d2108c1a583ef0e0a33ac6778ced00ea316c07c923d19d20a2c8e2806f0c0e01f4671801b006e013402982550f16322c6788cc301c60ff40ce84de8e0b48f48e28cef19c2064c679806919d20a2c67580ed017a1c24405878f054a01bc38281d92376086a382cceb2476338a1f7c29119ea01fc91e807319e60d2c21182a519de33a4145807518b6471403780fb19ee33ec1d483ef0e9233821f7c0690d2a064c07780bd0e0a1c2440d880b0f4a1e3c1cb85a90c3e10cc9328cf885231c6c03f829100ea31ac07c83ee8f1701bc0d282dd02791c6e90683050e351d268c180fd052e48f4350860704f60ae2393c1a501b51c6e03f8291247a01d463191df00ea48f463180fd00de01f231bc1d904050a4690691530c6e01fc14b806f00ea1a54219861f0b521c6c6358d911a160a446c987271b1e366407d806906960ea41cb878b10361e94220843f0aba0fdc6ca8c8f1b191c6e03f82970d2a18dc219861f0b5248f48e281990e36355c6da87491b5236e41458069083a0ea468e4c8f80a6438238dc07f247a471434a82970c6e10cc30f85a903321db418280fb247a01bc6818d5923ee35746aa80ef075201a41a583970f16206c3d2843f07f61c6a3b6c07518c61c7463c8c7319060a2c20d806906960ea48ec463780fe48f48e2919f0c6e36446cb84e11b2e1094685923d1b261c9c6c78d310aaa01a4385c0bd0e161fe43e585248c6f01fc31b807518ea03ec1f7c06f07dd18de03f923d197648f465e8ca70eda323c31b4cbd851635246ad8d5909c234c2653c4231a41323e07d806f191e34440709183194d323e07d806f01de03948c18c8e8edb01a469546378382467c91e91c50eda191c31b85a3017a1c1440d87a50d3a1a7c2ba923d197a48f468d4cbd89c20c1434b8d031aba155493285dd182132ee03a830518c532de04a90c8993b0a8430f4b0980d6014404044e38d2a0c6456c44dd89c6137486547298e1602f203fc07f24191c5620d91fc8c0f014487341c180a2442a03fc07f01ae484a03fd15300fe025414a825100ea181c06381c10d66316a0e0c07f0c0e031c04a829504a201d40e086b318d5181e04a829504a200946dd41c18116070403f8095052a093412982512202489c8ea8d2f23ee031c35980750c0e31d2359c025003a01f2303c07518c231e462f8c55051e010c1fd80e509bf478404f407f80fe454c0e0c1c119de46bc66e41c1a35e467a03fc07f22a504be35981c080ff01fc31f8649235e129a03fc12f00fe01cc58480fb00da0fbe8ef807c80e73424039407f9a5e0fbc07e80750c7e192421984df00fe316a26fc43307de03f403a863f0c92181c26f807f18fd181e07e80750c7e192463a807f893a0734262807e89bf475420c83ef025e01b426f91c50e2a2074383878d0f8e02f430384e123aa106403a8c7918e60d2c39485248e2b138420c806d0f362c241828d931b1e0d2c1ee83fb0e2a3272584c075060a31aa1f7c4df161233dc67080ef07de34ba584cd2f025e137c1f783050e4d1d266da80ef1a1d1ca621d83948e4f364c0778d0a8e3b01d462e80ef18f104be097807518c601b4303d1df22b504be6ab86071abe109c699806700ea318c07d806d09be4714681812f017a038438dd183193104be6af84271a66019c384880b0f1e35541a5812f0735181e0368d2f1aae356420d8d3300ce01d463184df238a10cc30380bd01ca326438ac04d2411181e6ab8d55069633a46ad84e1083601d463191c50e0e20743cd83dd07ee0fec6a98c9900a6482226fc4df05160a2469d44df99ae35421f7d1d5086610648e280bd0e0a1c1c384881b103a202c3d287270e760fbc21980c700da01d426f82c90c0e1c5462d4607818e01b403a860718d61c5603e801b0279181e063806d00ea04f400d8d9b00fa435a26fd1d508661064063806d0c0e0c146728cf719f2137c6794607a3aa10cc20c80c700da34ec6c98d971b1e137e03a81d5042616c468b926519060e7404243ef8e161fe43e584191aae33a46ac8d5b1a0613841edc5550a490c963fc871480eb483439480748523108c6c741c189be135c865407580ea48320dbc08d0dbd01d603a9152825f357c2da8d3280eb07040db86a10d3e1a5c14d83db00ea33bc6c9809302c6008c0868b09038248b46778697012606dc0b1810d1976050490d8063083210c46c88d8f06960c9203ac29b038206dc350869f0d2e04bc660812f00ea07041f782910c0e07040db8dc319e603f415b8cb08c0f01d40e0864b0c7e0f6417b917d248d0a461ed841d075634bc3a4829087df1a7c34b80930122025c64584131a0233d2148c1c119ba48f41ed81b700c6370c07e82b7196233e46638ce0825f070431f864908660fbc097829119ed0fbe0e0843319ba106406980cd07b60a6c0db80630d2e3514679808d051645f40b180bd19aa04040868709197a202c0a0871b025a32fc1658d3e825f070421984310c7e19240978cf5052345f4253412f8522)))) (q (q (ReplayFast.packedGroup 6 0x6e40c04d01a38632c267dc2c1227e33e63be833a99ef15740e14cf1a3fe43f400a4cef84ea1aba676c033071533ae00383948d1b1a348ff4cd981de3362671c2a70c493386234812299bb1a9c3154cd98aba1e648cd4cd7a3fe497c0ac4cc199820cb2192c325002933562b686ae99a31b843ac4ccd80a24392663c6c10665330e197832d0ce6330615386c2997f16c41a28396997b19cc3614cbb83621c12658c197021247fa653c7810d35323e1ba9110991743dc2cd4c858f761392641c30f04f11c0604d8701049131fe34d8781067931f61a8834f0ca531e60cd879898eb1b4433985330d8531ce3b2875898df03e4635c04f21c91cf639e90fd026931960a28c64905f19ec17b42f58cf60bba176c2ed0c8a0bd2415c109026920a60cd9190904f03848f24825883e4992411c28f1a69207621291d09037022468248138caa43c2405c655220d01f60c8807c9013064468a4805883a35923ffc0891ad11ff603a90d6877b0efc1de407980c601e204fc089013d028e04480a2849302341244159811605621cbc069072d026e044809a87bf023c1ef439580d20e521cdc06907350e6603483988427019c109413580ca04d2098c065026104ce0328132825b019409643dd811e0f7204ec0890139028604480a087c3023c1f044e38caa138a3fdc06d23991fe640988048fcf204c3f3476990261da2391c8130e451f7e40987de8fb3208c404474f90461d3a36ec80b0db91c4e40587128f33206c666478390361e623c0c7830f011dde3c187768ec71e0c3b147558f061d523a1c7830e851f5e3ec87d68f831f643e047b78fb21eda3f9c7ff0fe51fa63ff87e88f471ffc3d147978ffe1e5a3f0c7ff0fc11b8641786e08fdb20bc3f647798ef21ff23e7c7790f9d1eb63bc87ac8f131de43c447cd8f9a1fea3f5c7cd0fd511263fc84488f971fe43e547358ff21cd236dc81d0db51e1e40e87868d3720ac34d482190521a6a404c8210d35201e413869a9003209434d4633901218ca3d7c8070c651b86400863288931ebc22440158dc2005236ec6dd00291b6e36d801498d30a7c1284c65821201948db4c6380de48ca630c66d2295317e34a914c98bb025488a4c5b8caa443a1f5c09707d502c604880b08b47195c2d1421980de08621f6c09707d90fc604b83f0844301bc110421d80de087210dc06f0435087e037821e84a30254128424b812a092a126c0950499093e04a824e8d971a5436546c98d2a1b22362c6950d891b0e34a86c28d8f1a5436344878cb2121a27bc69709ed13e634b84f889f71a5c27d44f58d2e13d209ec06d0279021603580848b4f195c2d345a58cae1692246c6590919122632c8488890b1964242448b8cb2122a040c06b01011a3e32a868e8d27195434946918caa1a4227ec69709f902f61ea80bc98b319ac89d4c5780a2437262ac05321c52aae03a8c84930301d463f47a180ea31e23cdc07518e91e3e03a8c728ef701d4637476d80ea31923a9c07518c51d2603a8c608e8f01d462f474580ea317239dc07518b11c9603a8c5a8e3b01d4635471b80ea320a38ac6d10d5d1c26036804d22b51c1e0d2870580da462237dc75f0bd71ffc3a941838dae18aa0c0c1830d5a0602271c4c921e10f6602680f321c90bfe08480650e8d0a462a4845309f5058e80182cb1eb502f60098c7d017904be3bc87a0817b004c14c86950666030c06780bd2306004c8d08980817b004c14c91a100ea31844c080752492317c1138c8280e7206c3924013802635e403980131ae101ce039917d002602f40d181570c9618fc17882ff025e48f434b809302c6008c0178219054a1c6a097c07302ae192c31f917d00260bc417f80bd02ce1a7c271841307b102f60398013017a137a009c01300e6024c03a8697025e068c0b180230036456c63a8c6b011e05940b3917d00ea319462c920518aa315c1428065033a0104148809b0df62074383871518f10a4603a825304ae487c631412f80e601d4384807300ea1c140098291247a01cc05e917d00ea31948fa8c5918ba067419c812f18ae040c09f807522fa31640329170825f01d46318c650d421a5c34a816b021a315413c915704ae488c52081af149a179c2f5812f18fd1c2605e8c6a8e0b02f463a429180e645f4325863f05ee0be205ec0bd0e1201ac350869f245502f6086916922ad01f6081813f0259004e03e806f00e6024c34b80130346058c017877b2465004e03e801300ea31ac38480bc8027004c384807d017b01bc884407f80620e3a009c07d00e601d463a807f190a01d491e8c630bd2109c145917d18b2019462e8193011e0a5c63c871d017a1c1c40e87450f3632c412982490026074c1ef8c5f07f6492462a407f80ea31740c9808f052e48f403780930d2e1a543b685a90c3e086c06b802f02c501f634b8073012601fc0d181630036008c07e917d0c9618fc17b8075052201f463542918d2e024c0d181630036008c0b3815705fe45f414843d98e0a0f62271c4e319a1137e03a8c68852303f403e83d900ea1a7c6308c7518b20b2c1eb841309bd01fe03f8075052231aa38dcd4f0bd2362a384c04f0d421a7c689407f80e645f4325863f05ee01fa382c3d709bd138e1658d3889bf138c555407f852201fa1f7c1f7218d0a4607d806b0d421a7c03e9183009e062a03fc15705fe) (q (ReplayFast.packedGroup 6 0x4b0604b80930a5a13e295fc0cb0192025c34a833700254af62fd8910a57712bc237c44508dd4ad604b80930a1e4ad295cc46f256f0b0c3b187b89ac302440148019012635840c052b5889a13ea959c091012a09ea958c019005607fa957cda304f54ab640387e10b294aae2c18652a55300640158202a1db43b42f752a7812e024c229853d09f94a9633092a48dd71bac16752a5859e1a14375c6eb10314a8e04b809308a613ea66dc03900f2336c3ff52a18cc20b0c63982cea53f1d6c3be529d823e0b0a94dc661062644c294cc029019204f294bd20508d94a5614e81e104354a4e14b928aa523016405851618bf618148b0528f8bf6090c40f91f9060d4a360f381e90ca54a2e0ec821a87c3108c1a5839b1a320f82944c5b507314a1e1f683f30a224382942c23520154a0e33186b8a50303f493fc1a701b549f607e927b8352036a93cceff00823cc2416c82d101943168628682a4ef01b425249098afe166a473c8e711ae0d7c48448e786c20d6c4735275a2ea42c26becd7d072949ce26386d50d230be4348527180720fec04e526f89c20f72936c05b025149ae14c832ca4d30a6415c5267a3d60272932c7d7104133860248ce0a4c30a8c10c525f8e26048a6c6c17b1b19494e08181091d49494608c9154a31f01948c7524f80be00d2925c533065d491e2c486790ca548ee21585ad072d47260c891c9026548ce0d6829f065948b688b877ea3130c8c85890b90d75438e28f80af031525e685b86b692e706e42b049598afa165a4a0c5150d5d249e28a848490cf19bc409c6d30d1d1afe43386bf12f21b4c4094889890a193488848679112250435f8979124e25644b984a90a0246240908866924f1afc4bc8889128212a42668867124e140c090918892e7130c4934967889a1212444c8890a261a5c91648898116023c044808d061e222418687730bd61fcc871826303da07e44b385a312e615ec2f9522d8d7e25e4911c655244548ae3ef87f0872302bc13e4387870e007c1c852238da61aba910c0590812486e1a68388a427446432085a290271afc4098978a4131d8c16052058f6e20824bec5230a021582462c50f089a121a35fd205101e1afc4be87bd118a176c4b35205918a259c3f789731e0317dc78052038f621f742ca863108d945e622584bf090d23b6226848a86170c6418548c5a3a6231447686bf12fa19748bc8959096e1a122f8c5fb103e1fb42f851fd8cf6129a8e6c67b05e1231635f897d0cba23148bc8959239a1afc4be865d0d0a12b449391e586f2112c2445179a39a479428c91fd2406249c8bc84b510cd480e1bc848ca3fb1afc4be865d118947de36b8578a3e30c6c16751e58d7e25f432e88ed23ca1a128f6c8070fe617ca1a7c64d0b46444402f834f071147968e684a90962249c28a91df8896121a8eac7ed0e99474e40791d18ede20f28e7c37f0b49473608f91bd907a1dc488b82c2a3771b5c35751b986b212128dbc379222146be2c38034a34f1a9c31151a58896467e28e8484a337148c27351898116023c274844523071efc3d9846ea2f31afc4be91718cba1a128b4c375082d456e14f8332a2a7203c34246bf8d9e1afa8a6c1270915452e2c385850069438622984f69a4b0ad469246bf8d7e1f0e3e1890b8eee20f6045808d06191b2688a86c28d7f242c4ac853321c220f404386bf222a1b22274c50309d11afe188890b12b214cc870883d010e022c04691150d861afc18551158c32185c8838574a21f186406d5109a4820cf2883c1cb0392036a462c4a90d091afe3b7877d06221afc31282a906762312880c6730d8d43b63f98806a1c3022c04784ff0a1a1454880490ba1da438428f890b0bf225ca880c94109d2249a878c311067943b687090ed12ce17dc4b950eda1c21a5432b86af061e2224871c5fb12e5438634a808b0112023487184ff0a0e249c32c86af061e222418690e10ee5438e045808d21b943862f581f304c5437640f91f90619435e29e86c6a19345d434050c7899e44ea7adc2a11e0f076c1254f01811e02346dd4dc7a2ea1a126dec8110d0936ee2bf85f289d3111427446cb8ce61b2a6dcc09101ea036a6dbc01b03fd36d628884fa9b671e541f9834d21bd36be02d82029b5b47ac3c6481d80ca207487f81349b53010403280e1013601f48e186f89b47195c1014d9f8a32062a6cdc03f074a0e5c6becd7d00f1365e78385b51e0114ee29d8d9588a613d22bbc6730d8915c62bb86a50ae1364e229850d0a5613d26c8c0e5008a100c04f4d8f82ee05d466a4d8d82f21aba6c5c1a5039936162c686529af305ec0bc8cd49adb0f640c04d698cea1b0a6b3c5330add359628b840e9ac71f2c293416382c641226b0c1290a3a061a6afc44b0909357630b86c29ab3111427246fb8df609826aac41f0f31354e87a82c49aa301b40d880da9a9f19cc36885330d8d352601c83b7080601e46a2ccdb0139350e1df80790dee1eb42204d4182ea1aba69fc1b3027934ee31086ae9a6b06c414c82db065934ce28088009a630a6c15c472780da1c9a695c51b0d5d34a669082b89a1f06d4687476b8982112c3b54d278aba10f2691c34507293486187827a9a3731f41c64d158f461012688c50b0d35343e15390ec85ff0bfc12447018072037c3804d0ba2520c1a684c403013934161e380829a07) (ReplayFast.packedGroup 6 0x4e463398e0ea71f07dc160538da5ce1a1a9c5c0cf0182073445e4fbd9072463a78ccfa51cc5204e70e88131f7a13242618f18a71301ac73183a91cd54dd603593889e33033c06081cd00d6008c00b81291e324dd49b68df9027e4e266f283a91bb93c6601180170252033c06081cd26f23c6446d538798b64e0a9c2c5070ac13c660908f189bf301b40358df9075237ba9bac06d07820eac7b481451f7d4db60358e1f0752385a7dece1d20aa1a2c4098fbd019e030442d81cd087218ac42984c301a2030415c8023002e04a487150558da64bf27dece1d0992213a45ec06d00d622f27d7c50123d13e961d583b720a93db637791a9072936b66d6809c9ecf01ac7b2909d07823a2a7b2c3ab07523a7a7a1c12108e93cae03683ab1ece05147de4d9b868a366a790c06d09453c6e66882c09e2f4b541604df79e2e383c6fb4f1790b6213c70784ab10a9376e06980cf00da376c2a4481390263876336913a9c2b19b4707c06d0896128a6fbcdf7096612bc4714df7923612e446d4de3913e08444ab4ddb88a6128a6ebce69028e37aa45ec8af117a3764036806b12f304fc6f548bd80da22bc0358e12915f22bc0a2814b1e2122be78d81411e89204e7d788bd099225e44098f530986124c037806d115e375c0a581411e9608b47a14dd7917a3ebc26489790926130c4098f5311ce22bc78c806d1e2e4de2457c8e71ea601bc0358027002e22bc6ea8de51bae37742d893790746376c1c69365118606f44ab48af9ea60344067806f00da01ac01288af1c1a387c70b8de70b62040c187824b0666383c70a828903aa0674165873d8e7a084a457c121115d239e01180170251204e06980cf0a921a5c26184930caa3d4c409868b224601bc01380170712378c6fb8fc11f763ee47d293750b62236c475936511cd37de03681451eca4de26f1c06b1c323a647438e7b07464de24bcc4c31f5e3d4c4bc8023002e04a46f18f2b028205147904de380da01ac6fb8de31c393d4e06780c103993cae036822d1ed9378e09f8de292f301bc036806b0046005c7238f53028204a479547d192f21f427d7c8bd1f5e4e0c422885b117a21c4254884b063644dc41a84c30fae4db442a538381a2033c037806d06660bb27d7c8bd10e2005c01286891f5e07b4425820306324d9443286630d764e063ad8830a6ff0c6c89b937d86764dee3c088369cbb088c72e50e3861e438a9bcc8e3109e06f44554f17828a052c78b83b11e254dd67dc83bb1f814dc603786110b913d967b28f6b87623daa7e5c3b11e7d22f69b786cd0cd21a5432a8fcb117a4dc442780d1018201bc01380171f5e4dd49bb901b212e08a41d29041211a0ae413786af0a3a147c1c4537780de0ec41169014a6eb01bc0358e871d32390c2d885dd10ca4dce9b2885ea6e301bc03581bd11c601dc7438e9926e2390a45ec8ab109601dc037806b1d0e3a6445e8e429c4b08ac7124fcb819e03040e68fca917b16c42ee88c326ca22f29b8c5b10bba255c9b28952a6df1b342714e119c1a08ac7084fa1845a08d47d0536d8a0e157a9b5c5130d5d3c66037806b1e463c641168dd4915f215448d81bd115d3f2e037806b1c323e941168fc09f5f01bc0358faf26d638b67e5822d1c594dae037806b044e08cc7214faf80de01ac74c901b044a3fb27acc06d00d63d6473181451f5d316e3348c5aa6d308a41128fd4a6cf089474c536580de4c0a957c6ab255d4d8e37a879107560e540038078a263065c0cc9130a6c3144c0c5535f868a0e841ca535da33e04a23a5c04d0e9534160298d04a6b73ea41148fa69abb1b3c6ae523f854648fa9acc0c7018a1b0430f535788124d561a683eaa6a704140ac53518cea1b12277c4ef22a94d3e0f182188f3f0f7c30687cd0f3d20ae0cb882aa69b11541aa8652a6970a241095349833a04d266bc51107ca14ea3bcc197021204fc66b474b81e60202124c2490e961de43065347a2121a1a9a2c4c50add367e18781871b3e04348aa534388620d541f653418a661b4425f856ea67f441c98f533d900e1fcc2f6533b8fda1d6299cc06f043600ac06d5337901e1f742ca53358c2219c436153338cbe1a02998c60108094cbe225932d8cf6194a995c04f01054ca61af932508e218c42cd9327a5aa0b0a992c7b926471d8c16253218afe165295cc62f25714c7e28c8574a63b114c25351818bda460435b531b8cba1a02231c63108c6166a98cc5832221486e2d1911100be486a203c8070f46101a98bc67b09394c56280852309c94c4e18780af04f14c461b5837d006901fe00d807ea61f17fc0fa82af04c94c3618d833ca61738e4984cfff074a4002983cff5200617a480653058422402a981c5830b8d4c062c090ca98bf19c462f52ff86221b1297ec66d0d1d4bee2be90caa5f3025c049851309f14bde1448798a3470d2c8d152f580560862979c51325454bc69328560a5df145c96246338c664bb63db846ca5d7147c20952e985861d8c34d92bd8c024af2960c50d25814b9e40792e5a27e0b0a971c3111a9d4b86161876310321a1296fc5f911194b760488019012a00ac96dc20304f54b66048809504f14b5e2658484a5ab1f843af52d3823e0622968c677094545e628a9178a59f445c16052cd864642f2965c1f3259343d416052c78eb6203a962c0970122104a961c57f0b2d))) (q (ReplayFast.packedGroup 6 0x37bc2b48e8b033e3744181514380d60ef474350818a3a477a6e8c06b1d0e15a4745841f0ada15ac0378e3f18e21e3c1ce80d100c2009c00b8025099a42041c486af07ea05e41878dd10496022402080e5013a394c97b86f8a12b1934245508f8a363776225848a86633774198908180d63cdc73b8e87076a3a3279bcf3721013ede0378f638cee171a79bc3a92285379628f848a86630cc41dd83b71bca425a79ac677094d3a6e3398870888f097c04f43319bca01d46ee8f3706623cd46ce907d07823a6c2238d8f1f6d111e83e841f00da3d8c0a284469d3741f40368f631ea63a6c2aa814510b53f2e40a86869bcb37741d283ab07624232223c19f0952152c26384bf10da2154343880f0f6211c4223844523fe14943e7871e9bbb3cdc011801722de37726efc06d00d606540cf8de69bbb37946ee8fcb00d6377a6f2cddd00d60eac1d48de49c8b0c3c78e4ddd80d637747228f36a113090c856507f80da3c4e3268641094d1de6035877920fe3c4c733507f8ef20eac9c44779a0ba01ac3bc8e629f73194432284a69e6f0cc429092769d2b034c0688027244a35068ca8012874301ac2e483ad07420e9c74c43b9877241fc1e1908287730ee484a4c7b874a0ec41d7908e8b930ebc9d343a180d60eb474e4331873a3cdc2e48fb9066201d436b83a107560e941d78c7b1a824e748444da5a5aa167263dd3751b490e867dc933306633ee42e48f37073a01ac19883a11d123a1c1d98e770dae01ac9ce8c711a810e860358331073a0e8463d8e95073e39f49ce86d71a810e860358331073a0e9c1d08e7b0dae4e8a9d4c82d0f794e8e9ce806b18ee35066a08578a73b009c00b84830a2e0e229cdc44b124d45163349118866301b4198476d80d645143b641c7828e06440e35397a2820b0a9bac027002e196432b838ca28b034c037806b004e489405ec0bd0f3511be281846e8ef30eac3bc4fb99e6e172425f88e69d373edc1d58fb89c8b120447345c98b924e742e491451d36255c409895f0ba6391479b806b272e420274dce45228a172479b8e9b1026257c035939726ea4206740839f1d313a6e1d590809c8b39142e4881312be42744ab85d3274539168a285c91026257c035891b09624ea47228e7d07463a72722c06f0b92204c4af891b096201ac9d48e4500da37d474d8359075a1a1c407880d0f6242dc23a84710a06110c31789350a7a128c4b1867b27361aea9d4c5c91026257c48d84b1228a4e9e1d583b1214945168a285c927394516409806b228942561db9094a74b146c6af5397873a4e5a9d1c5c91026257c9c8896327434b9c3de5333a6660efc1e0909aa66742541e190969e6f4ccc0358ddd9bba3cdc1e08f38a73f203c3d88474a6eb174c9ba5333a6660eac7e5539d80ee216a9cdc2cb113d4e6633684c70daa44629bac5d912ae4dce4348952a66701ac9ba8dde83af075c37048278dc220322e4c06b0a9610dc2e488271bbd47263c891d721fa476c00491fe904f152c40985c900d6209c8a2c3031cc5450e1d18e7aa13315fc2fb85969ecf21b434291450d0e196c43285d926e5209e2e488269eaf160c2d14e738c9a19042514e5d9cba3922413c437102601ac4138e731d29209e0358437073a204c9cb8e7b07463a62304c08b104d17267ab8437102618242e4908121323d9c25b84ab1256427633b8e0ea1330ebc85250818b920e744099397212e0e9484645c9873a204c03683c307760ec484e8f67272e42047b18493028a4d942e44f67a1324dc433b8dda8c133d5c21b839d239218241e183bb1ece427684a8813272e3d4c7db4f6787760e74409806d213a4e5c7b181451ecd42761e190949ecf21b42e988648c13204c739806d1ed201bc80b909d102601847a98fbf01ce0514432886d10724ccc32f880d102e42dc3eb855f0a02215c29e887122861adc3048f66a39310dc1d283b1211a0ebc1d88f57086e0e74409939721493d5e21b8fcb1ead3eb689f82c69eaf10dc79b45c990da176442f45c58b9219042e24f479eae05147d64f2b874a4162789c3b120d91de61e090608b7713c42048180886f1de41db83bf086e0e74409806d0b763c4c7a98f2b272e3d8c0a28fb69e3b195c3574f13886e1de42dd806d1e263d4c78e4f13829605147894f1d80da3d1c0a08f1c8b771de41db83c1077e10dc21c839d102621b44298687101e205440687dd0fd242dc2dd885f2136420c1bf84d290d319dc9b245bb8b76219443486030c2221c47dec65d0d6d16ee32f857d0b7608942cc486980de19dc2e5857b0b2a17dc4344f6785960a3c8e4477990261de4739c4b7097221b23bcc43700d6033c0608779039a385a3bcc39d102610dc0358e8909a601b46f784391d1a0ed473b93971bba04fc43688530bb20dfc42f443b815e105a21bc437087210ec1d483ab00d6204c1ce83a71d3a0e7c74093971bca3d9c6fc80d3019e030473986cf039a15249b6813f0ef139ce4098f6700d60ea41d383ab1d3a0e7c740839d1bf24e5c6f2810300de392406980cf0c463d4c9b68191027e3ef43bc828f0a921b04739477987520eac0358813073a0e9c74e839f1d024e5c6f28df91ece033c0608779039a4db29cbc48109a51de60c884d502061de48ff8e090e3213c464b93931d254dc63389370a72b0c648a1539386960f728c8c1972321) (q (ReplayFast.packedGroup 6 0x46ac13e5305901e1a0297bd32508e9236e0eb88daa5af0a8431252bb8cd21b1a944c5f70afe47b2940c65d1b8d48fe8ba8686a07b06e481e479f884e1e7a6cfc5191b3d46263329188a40303ac97b47138b9a1c4a8fac0eb26c53e867d0935aa38b175498246d981ce1b6240ec19f103937de2fb93749b1703f46c54c7b895237da223c043088d0ee663d83b8a337140c95d51958cb24cba79bc42b251134260728d089a930a649404cfd8a02466a67ac0e51a9120960778824903700e440d4cf38a2a4b5a674c1af1e6d10ee28f843a921317dc4844ce5836248fa3ffc31b226d01f6032807c8f37037c3ff476d8116023c67a8cf3011a33a491e8ce51a8e33f4323863f27950a0e01280d104a2008c0679157238a01b4035873b0e4a04243c780270d2e034c1f9879b08461db4037874905061a540cb8013232a47d4900833689df06bc2774e15898638528a2c6cd22894b7e30092dea66b1b3c99a51218d9a44829e8c0d907d94f3e2608d5ea79b10cc15080daa79716d42e586be84c707e413153c9899615ba9e3c8110d054f160ec8218a78714ac9a253c1a62e1c1a9dfc31126a14ef62e881f50bfe25629ddc297043d4ee6017801b0405485e90b8003001a35f29dbc1d904394ed60068394a767193c2e353b18ca20bca9d7c051241d4eb621981b50d8215229a5c1d526954eae33984530a7a12729d3c53d21c14e8e36886c6a73b41a483b85e9205d4dd61b08908a6db1454243533381fa15c22e4c6790b0617021d6c5c907590ef62e48e99077a3a722e4c5c926654cde603836117b913be08d84eea5ef0efc2ae8440a2df113427b51678ca631f486cc58b00693dae32e91670d6d3d9e298910698bb078462e4f65823613cc8aa4f5380960ed42c983649ad30ccc6b4832c9e6f10bc27885489c93044c9054e1981fa073415c8df98a320c3c8dd4df3803e0d349ae4dd382160b5c09e4d918cee17026bcc2970435249614280f121b120e61d98403008a039420e834526be1e348eb87870f520d8c257843c904f0d1420e8d910dfa1de68eb83948b2b17f42ca47138cbe15f499b86828d13209c341456390b601b4256886d094a148440943a18a3e062a0ebc1d7074201b40358df91be50e8638981d700da0eac7b541d78e260e841d283ab0762075c84643a18e26075c1d044379bba134a1d0c06b1e6d0e4e28e848a8663140c222846c83af10dc1ce87130662047c0358dd303ae05041c98e1922f23d4a1c9c027002e0e34434806f00d60e4c1d085b11c850e860908924872701ac74c41d78742075c26187790742075c3448dd3086e0d64254806d10aa131c42d88130a0e1484253844308da1ec43e9856483af20e46e98437073a0d641d084a90662040c3898027002e21b42b1838d09a621547248685101e205440687b10f2e35e44388f6526ca21941c985d3078a00ec0eb819f033a4ea20ebc06123fe1c6436d806f00da406c7e081d70ad2110c2534f6590da009c00b839d0ac60e3472483a109521a14407913f0c821a3674a85a28ac7374c21b83a109520cc4081806d08ee1a3442d8f67101e205c3b787d70ac61594290819f1b3a140425387190cf619cc8d8884510e2056490c4dd38ef20c0c6e9854b066204fc1ce8359074212a43bc806d004e005c34488130a42153c261907f094e0e3442a85a3088611b43dc87631d2b07b41604dd3866204fc1d0885b098e0cc409f885b073a06441ac83a10952040c3898027002e21b4346838d10aa47fc38f87cf1c92374c34284290a4a203c72ac503088a45ba724c65b0cbe4d944324dd387420cc409f886d0d1a215441c8191086e0d6425481030e2601bc342880f102a20343d88797216e35e443886bb0d6e180c21582930b8a463c43280e70b5a0f126bcc06d0ce614cc253931d0886215c281846c8d1b3924198456d8d6e42e43424437866215b409f843701de0644346456d8ada1c4c1d483ab073a4dd41d0806b1caa3a546bc8dd28adb1c4c1d08331023e15b48bc8f531cab0eac9b64e49823e45e22b6c041073a4dd41d5802701a602649ce9225002e0e249d183f501ca02241d4841d01a201bc0358061004a4db4724856d0ad243047b2819f061e027412586f925ee39529d1cf5326d94e761ce8027002e0e2428f8027002e104c1c45265a4ca15929c4c2d30ca54dde0ff85a49d17147c20a468d83860644081868c8c1f3a2c307516f8f6211b21d0c3a10e2540f608f8180a02f1b3c35750158e66070a7ddc1911ed3040c8ff4dd1832a070a6cec19f23fd1c4e6e887131b3a3da26eec51d1bb936766ce93331ea615ac035878f01a23d4c2b686af061e446a6bccd791ea536761ce93751b391c4e3898dd11f760f047df47138e2637447b4c06f1ed24054114903c9ed3374403783c1207e08a480b4713a2de10dc6e883c1076e0cc40a580e70076047c1ce80d10182009c00b8f69020606440e1873305721c4c871812308ba0e2484144378a9610da7b4c06d1ed145be6e89377212d450e28e83889c2f14442094def86324ea26cecd9d077636c26e8c06b0662398c6e88e1722863a1c2a5806b00da37bc0c88103027e47fc8e5873301de070a8a1c06b00da37bc1988e631ba2385c0c88103027e47fc8e587331d0e03bc0e184378aaa10da6e8cdd11ea53a2e35883349ba301ac8a18e8900da) (ReplayFast.packedGroup 6 0x161c0ff556180b606229e9c51f015a4f4aaafc4af09662e5aaaecbfb096e2e0aaadcbfb097627f2aacc6610599555e2838503182d5546aa88b30aaab0abc19d5553982e11145fc5551896e2c3aaa7cab1238a2d2a59ec5070a062cf2aa6ca1113be12ac4fd484f83ae213aaa5c65d0cc2197c58255498f2a551e217843129295516067854920fd550e05f80c9039a3582aa0c09301220622a9fc1cd030d54f60c2818901ea0732a9dc29504951c462828a648247048c38881c2aa73195c80b55378ec6142434d553586fe54ce1a683ecaa631974970552faa5e17e42fd8a6eaa5f2a943008be2aa5b433c5ba552b897612dc4f05529aa5217e42fd8a6caa532a8c3008be0aa4f2a143008bc2aa43110ca90537da6fa1ae2a92c51d2a0b112ca8255238ba61ef49e5880d216e135ca5e5521a53a122aa8fc1df03fd54760f982c0aa37160c2d255198a0e14045f65517869a0fc2a4ac6cd2929545608f908eaa27197c8645511a58e1ef27d6cfad0d0d543e28485011785543696a8958aa1717fca7f55098a1214045df550789863162a82c4c30909540e14b8624aa0354042828501179d540660b8509178953fe0fc92c8a9fb19e42c58652a9f701dc0aa43818a3602b41c08416a9f353e42808509178d53e65e88505183153dea7b8b230a0a2cf2a7bc5010a122c82a7acbc90a0a3042a79c5fb1501539e88b87df058a539c2cd54f186b243129e3c5d3278e2f52a77c1f3152553b632f8c38a9d7197432f8bdea9d34c8c48451678cee459aa59c5f729651fe606c87f8a9cf0d6408f848aa9cb10c43134559863653942ac854d067a4dec89b54e5863642c4a20880d0a9e42dc89b54e3986614245ec54e180be016c24554df8c2a08625f5cbeb0a0a2ed2a6ecbf10a0a2eeaa6dc5f90bee2ecaa6cca710a0229caa61c5f72985535e0f98260a9ab1b9c34154d38c2a441a862c5f7218a4c82a4bc2a9292d53463f093bca5db17fc3ec47e3a5da1f8a8a3c51f228d533e281850b177d533687b9320a9971f343c954c98a06141c60a54c78bfa0d8494b54c58a06142c5e354c38afe07dc2cb54c18a3215baa5fc65f1b8d52f630286630d6d52ee2229296a2a71c5c8a954b986c2480a5dec5030a16141c5de54b78a06141c60c52b982424ae2a5ac4a907a152ce2fd8a44a8c74914a3154b18862188aa57c5170add52b6322864f0b8111d695b8474a957189c2e2858b18c51fe606382b90c4d11862f687f10fe6445c3fc880708c20b0aa54c4a9228948762be865f2439199e33386e0a35f169c2d18383235d529e3019488a48b4914315525da4ba18aaa52c67905e5528e3c08cb2a94315ec0f685a2a93f193c88852ab8cf64aaaa4ec57f0cca0b043af87590fc21b8422f8908a93707e4a4cd2c7216111ae342880f0fba44fc484846b058d525e0dc8340a92b19a4361533d8c064cf2a49c2a90c49524633385cd2319522e9bb948aa91f180c311548d89a244eaa34c65f28d1522ea3d83eca9130aa4313548783f20b02a42c8070fe62f52a41c6d30c4552067ab85c50c4e1724662547f83f20b1aa3ec5f728f94dde019801f26ed51ee06c80c728f52f562c086050bd929ae5ea85ff0bfa29aa5eaca970c022f52a3ec5fb0bf2299aa3dc2b928d54dde1aa834d26ed4c8e99187e4a8f30aa413b5477895a4ae695c92e0a8eb088c19d54738bf217dc5e454718bf217dc5eb546f86aa1632a36c311067551ae2188628a8d3173434154678bfa1c4aa00c5f9280148169028474a8cb0f2402983d0a8c710c430f54618bee1f62a2fcadb06362fc2a2ec1d711c5516e2bf85f728b343dc2cb54578afe17dc99e54558b0619dc32953c1a7821292a26c6952899514e0928034a8a312dc25d89d8a89f035c19a544d8ce6194aa25c03107e5453628d8381229946e625491b8a2031b3c88053dd86264f72a24c6cd2575511e0eb88faa88b075c47a544383ae22aaa20c31b27b923c60eb88f0a87f00bc018825101b20fcaa0ac0d501ae5052969d15525a550f60d68332a877055c18654398062007c094543786ea10eaa1ac121058550ce24e94318c9a36428a4c121229136ee2fb8dbaa85f0c0c68f542d8cca0c6c35c542b823e055c0c4542986aa0fcaa13c6d70c45509633b849ca84719dc2e546898b02197c344542189622e3a9ebc5810cc64f5aa0fc3190f7a4474183511fa23e13a2a0ec7b70fc5506e21882a1282950661f9941786aa0d3488841e983d2076c2d153bf8c064efaa0ac25100660fca9ecd3d91065504e25684b11729504689586b8a81f0dd498c540da58e1a1aa05c80f0d054f1e32e93c70fe150264078686a80f10c4a02d34d07e5500e2c1866b0b8150062c091eca7ff04f42534fad9f5a203a98ac44526294ff622b8652877b134c24e43ad875a0ef29fdc457027247f29fcc13927ef115c08e53f58a464ea29f9c05f04054fc69168340a7df03c464943ef8bb60fba9f6c01f04054fae36b8574a7d318d435753e781aa0732894c30d22520b029ebd3d70be920b641686848beb160430285f4a7cb034401a53e380be105a9f0c377082d36f66de877ea7bf4b9c85853dda21242c29edc37507994f6640887bca7af1fe43f853d58346036a9e9c383082d4f2e3ec880f0f794dd62d88f6aa6371f64407931aa6c712ac2568b9ea6b712ac2568ba8a65f))))) (q (q (q (ReplayFast.packedGroup 6 0x58e187874b0cae058c8dd8fe98606137a21ac51d089a13ec0b588c482c75a4415a968706e201640579143014a02442258fe902c6168c320858720fe00d421a84a7026e036a7f4c5a30c82161c707966e82c75a1c2259691056a0dc402c80af22861d2c04884a90902125424983030b46193c2c3821b05e60cbcb498fe902c659b418c9682acdb3f841138ffcacbf1974342880d216e4e52aafc1bd0a12557ab2cd65f2a79058ea238035023a057ca7c965902c659b4aa58dc70bc617546274fe9a01a089c7f45693a01639ac1128fe6ad23016405791430c4d2ae61918ab8ab4712e4513555f88721592aa6d55f2a9a568c5fc568f8baa23aab46cb4d0c0a2d2a596cb65165a2d445b185092d1717e46e3568983620ccab43c059015e5a161c485850b455a0e1918ab70c0a2ad28aed68316c22d3c5ae8b2b297a14242fc915cad071ef4407876f0619101e21c8406ad03141c2848bbaacff08bc1118e38a2870c3c32b967f04ee18842d186470b0a450c357567f854207a60f48250acfb4c44b3dc67b08ae0af4329567996be175c58e567786321ae2b3ace6b207608a4805566f8a3a42bc01a8125090d592e5d7964b169d4826904966d975a175c6285209aace482419885d518494e7e342939f2acd5576b37966d2ab920be9d68549036620bab39d40d17c959c605792eaaaa3554458d8b3909562d3aaa8d551096212b4589566f975a303c2558c3eacdb12c42568b98accb2d9458e84b11675592eb32964aacd70c641834e579ff24da472b521780d2485ab34c05d0251599e09d91fcaccb2d142918b4e8ed31da44195663821e04443295661818e035c0e651698a3e45a2b1ed63d1ff208b472b565f83520612b2ed1550301596e28984f4acb32c2c56585d316090d5e22a8356acaf0b0418c8d0aacab17544ab5653919a59462ea88c2a7034e04a16564f92be227c8e28956ac9b01b4828900b1ebe0b2c44a83191151592e5958b451672566458d56498cbe2d7ab23c211186d46ee28c91baac8b441c06d80a51b3d590e22d84f6ac8314d409d84a6ac7f0c4c67d563d845608d471c53d9a7b23ef2a10d42117e158ee0528278a9bb28242598b8ea98b5314a6e56398cba431423293ca87c70f8c875563788260f8e6d983e321e558d652f84bd134958ceb1984b1096a264ab19ca51097a265ab18d631096212d44ee563196fe12f44fc4f1b8cc23c6ab17cb2f09622c42b16c35f299936966d282c0ac57128c69f849cac530f44a3290e4ac4f07e4a88487983ae21e2b12c23f07aa17cab11c30305e558862b785790a6e441ab0fc57f0bd9334e2188cd2ac3b14146e3561b85320cd2b0cc4c50791585e18d833aac2b0d6438946e78dce42c2b09c5332669584617c868eac1f13148fb4d678da2359ab06c121265132166428330ac17146491156098cde5232b03d1eb014158169bd86b8ac07580c28185051771580e5f7850b178958061b0835f16d11b2636885190d9157fe28e8486abfb148c2b055f7abee49d2afdc11f090d57e61b68356abef12a4af98486abeb14145e655f3823e44922cbcf170b2d57c633b865321b3162486c55ef86e6103a416c65d105946e67e585969e3707e42ff8f1b088607e433082c10ebe1d8c3f088190b3646e434255ed9e2e2422af5c4a923bd57a626091dea93b527496455e78e9e1df2af2c5ff0bee2a8aaf1c523140d578692a843cabbf12b428392c90fb252ec2c99408abbb1b3c36347838d9e184431146f98f061be2aedc6cf0d893f2e3f08fcaabb31b3c9a851538cc2454aaebc5f7150911ae235846508ce53a2a0ec5ff0bee29e2642d41d12111f6e64287daabab1b4cae454b7a96e2feaae9c0ad0741334e04b8cd2aba3047c28e95caab9f141c2808bf0ab9b055c0c255cb8986477a861c1f3055e430aae4c66d09864462349c4c90d25571e28381211aa51f463e88560ab8b141ca6c55c3a7021ffaae0c605148d56fe2bf85eeab7b07dc96155bb8a0e14045bb55b983f24b0e78b92c2ab6f03e40c555b5a26a56ce91682c2ab631b348908433257525662e78958880b0f5c20255af83f24ca2ad6c121224956ae0de899ca1ef03e40424a6ba8fa29aa6fbd0f71bed56a60c281872b4f015409455a5a222017c0ff50bba1761a12ad1c4b9170156860de8998a94706f4a51869aab3f1b4c271559d885e1e52a91c4550ca54f1ea9193c6ab3706f4978559986b610e42559597a25e0cc23dfc7bf0f660cc2acac3112891466e02c8188a17f048495b919a89cf0f5c85f84e70c6214842f686032929564e2899222ab234c44888558f80be458e8b18388ab1b147c911558b8fb220c435b55898fb220c435e558788a6194aac2c42f07d9560e0f9940cab0304848cd557f8c2e188aabecd91054a0862a93d527250155ee25a92b8aaf314843634bbd837a0d025d7cbbd175d1ba633086e90661444e8898684aaef55dc30085f914f155de5db85fb14c155d60c2818901ea02c2ab9ca5f0ba62a825f3c01d00660e225d8c35b174d2ebe5d885090a022eba5d8cbb10a0a2f9a72ace552a4d4aae32b92aaaa4f549c2fc85fb14c555c6ab885f90bf62992ab8cbcd0c022a3aab3c5d52acd55be5d885f917ed55b62918a40aabf557caa6556b895a12c425a89d6aad311b4904d2090f71559e2ef8b7caacb198432f8ae0aac7) (ReplayFast.packedGroup 6 0xef60b18657061e0ef48dd864722210ef6b4d85870c8219349b480ab015e058c048883509520ef4ae794131bb600d21dec587015602bc1de4835ad36161c9b480ab015e024441a95cf006a511c47888db03ae511446b945d0bf2141c94050f9a1f25a5401a4e8987463a2241ac0af2d364da42c380ab02c60ef698c80912d6e09c431586a507e21904323864d2a8a0ef441a8626aa8b43e4aa28034ad6f058c2d355cf8a26573ab4dc163222159de826906fa0de1ad483955cf88b6057ca099575ab0a13eaa09c5132cb613dc1f6815f21f14da60b193658b0a4442639c2c118e647c20aec15d09ed48a6a88964a9ec7175452c43ad89a64c5a0b1c1631eae0eb436b922904e218aa47ac1ff03b23d8a23bcb39181610d61219656875b058c7ab80590122195c23b83ad11ea14741bf83712522030406180c701ee59bc315802f03ba1a743539535086a4554aba847b22cd23d623b83ad02c6160c7ab80590cae07fc0198389014e4d9415c88f4a6cb3d5c0ec85830c2a508a47ac05903fe0764315869d11ea190c2e348f580b207fc0ee802f004a02448b343ad82c63d5c02c874b012202bc0fd82710c4e184c31586a526d20dc4b37953526ca23c421a83ad0c8619e446f88d711c623d444c85010bf257da9b4c1631eae09c405781fb0c561a742c180590122195c1c4910d069e009c3a7c67722ce128c2e382e5057d11de0b18f5700b2024432b84d306fe11dc3a79291018203dc315869d03fe00bc0ee91668e9f134c23b837102c63d5c02c82710e9e189a9adc6792d0e194a55cc31915711d3e7ab82710c561a7430a858303f6195c3a580911f6e19dc01a865306060af410c963c82c7058c129874f0dae48a631592452451407632e8685101a42dcb3b474f82c6094c3a7837f252203dcb4e86268f3f00ec03c474f82c6094c02c874b24421d3c15480f701620ae41fa836f01a2035406c827f052a0a6c14b80bd203a07b426992210f3e5544aae90a3863233ea3cfc3030f3d407628f80910b4646bc326864109a60ef4739811305211e7e8399071205a417c833834b0b5a17a43cf474f82c6094c313805924425a74058836f0c561a943a588ab2b9e5a6c0f6874f09520eb480e8b9717025afc283935aa03b55449b495672cae090ca09474f84a601640ff81d903da5a7405883f50c0648841ac874b09a60eb43a78b9717522e0458d96b717491d3e3a580990cba157c3428521101e20343a787b1216e1ae40d0901d2ace0cc485187d908da17ec221965b1715428e34c850704ca0abc589501da1463a74852901d2086023c20d806301d20a3c64955cf84a60164910969d01620dbcb4183590e96195caae969b03da07fcae796c5075a5b1e5c18bab174e2e6428385fb297e2eb2b62d6ad2d31573eaae92092b9d5a6eb4180912d35573eaae94b72b9e18bcb628c0f088a30aab62c6871b8e203c2fd87b1181a0cc461456bd83e644a29b4d6bd2aa1395e72b8e2726d23f22b61c319251d430e3198be516ca430c61556c1889a596ab39c1f32ce508e60f98238a6b712ac9ad916117495afe18c9550ad7b19743de880f227e0c64a0f82c104aa5352b5dc46d0f721d8ca8e56b586322ce2ae7d4b72b9e314cb5a8c0eab9f1a1cb5d880ea96f573ca5b56bb8f6211b43ec85fb18195ae606280c3066522ae46d944703ae22ac47588e311e25ade283831922c15ad62fd9296ad670b5c25156b18f7a5aae407913f2a3918ce1218c5282c701643a5865702c618cc15480f701620ae4204837f05360a5c05e91a723765aaab4fc5df2d3d5aae3a596ab09a60eb2b57c3a90782398ab56c48f0926077ab55ca3b14be296452e86630baa5aa618c94d4ad4319ec9fe463382c6189c315869d0c66488420493430b4601640ff81dd03b21d2c8ca96a0ad4f2974b4fc5d7153d55ceab98aa68c67058c43c862b0dae1a9434e862700b21d2c048969d01620dfc1b786332d3e4edcb50c2fb2c795a7e313862b0dae1a9434e969b8b4646bc3268641077a20d641a8433035e057c2a4463390f2180c02c83590cae5a9c2d181ed03fe0774b5496990cf6194c22196972d364824319865d2ace1a142af880f0f625a7c1988a7ead375a84b4d56a9906a13bc33d81dead4f0164048864d0c9e19042c28587006a59d41de88350866057c4174def9bde157ab52d54b1b8d5a1e15d9686ac6b0b5c3294f6b94ba2a442558a7a9bdf37bc7b555c1892e12443295181ac6a2a9a1fcd6a307f23dac6f78aa30c0a2a7a7b5d5c114910fe67b58aa314da2a7c35b8a912a52160433183f923015a8e5498aa7154254bcb409512ad4318cc32e855f0d0242f440787b12d3e0c64521569fab8a148c2368a708c672a8c54f8a9114f6160433195c50c655a7606280c70c3d5a6e5538aa50d122a82b4cc4532cb55a5eb19954cacff2a442918a869caf59fc72b5687857a00d20b1c16304e207ecb43569581a25a4630f8626ad0f0c0c3a586272c7a59d6152821aac7b58f4b3a5683a2a2004ab24d64913a612ec5bc5649896a12b44eb50bb8cba42ea41ac4330522035430f46b78d6e1af4331831916b915b62fc8ba88abf19742b643f9906a1f5c85b85090abe0fe440f4b2d965a59245b2566d8c5e11b20b1c0af00b202440b19221069a1474a9a83f101a610bc22684f702be00d48a1c5870b45)) (q (ReplayFast.packedGroup 6 0x1ade11f830688ef28f451d8a4308720f1403b899088c319dc9fe43a1834e5ae40e6425d874209746298aa7181e30fc2fd85072595097635b83a1288a058c32b825d26323d5c1ac838303da36dc0ee81ff08ee00ac2308b2d0ea911865488a4b063247ec28392f71de21d7212ec6b707425114b6281630fce09742d3841503da0f54230425d83e60dbc1c183590cae11dc3aa84611fa60f5470d825d0a0e167c0ff96bb0056110cb2d8521055e4dfc77992c90bf62c1a3f3d6a70fcd118623b84610632376a3f3ca4b153e2a8c18c86630b02181435c8831106620dc89f87e70f020b04a3a85b884bb11dc7e98e1b0a0e09741604fd396c22d3c2fd8ee18582141c87a425d8ec644fc34d877d04ba0c44aaa4e1b886a30ea12ed65706320974770446196c22d742fd86630b021814230475588ee555cb5d84452d622d1235bc3a12a523f7434d87550d6e2d945538633055e535a35bc3a12a523f7440091170d6e25ce74a85a68d6f0d3c7e983a12a523f743ec88312d9e5b140b1958f0b4616141c4805d1c36596c29086b70c0625ca81ec6a7031525cea948fdd0fb21f4c96491a72d6e25cc0c54e1baa523f743ec877d1c36592cb539029863255527eecfdd17f214245dc4fdd8a0e142c5e74fd3a6ee0fc4b6895852cfe3f72778c157207921e6a21831910f12f4605f80c92a7d23d6b408bfb0a162f42455c09726350e861d096c502c622ac47a96cf1de2104a785c5df14bd3bc67ab96cf26320e0c0ff802b03ba36dca238fd291eb22ac8ae83a11156058c343880f227e3bc42698f0a915722ac98c8f570b065b3c1c188f49fa7195c7e98b2d8d2e2cb27eec34f2cb65394b6848ab874222ac290855f0c06189a455cfdd2d325b147ee932d11564be49bb9029235e07b4969d2c722e140a69bb967707f13f7632e83a12d8a058c7e984131fb93fbe35386249e17410c785825f04ae3fbcacc90369fbb0e84b6281630c562ebc3538e1b1fba035406b96909fbb3f742d391111b6e161c8aa956103fd3f761ac910d25a64e7a7b1d69f1ec53f4e9bb94e507e53bce34b96d29dc73b8c8148ef304b23f72778ca7d058604844d24ee39dc6095412f8ef09dc73b8c12b8fd2ad1b0c641845679947e141c521567781b2035c19984312b0a134c1819676aae7141c2b254efa9de0b02a2ec5070a122c7a91ac0bf01960ae26dac0c101a20ae21fcc3ed0b0a486a1d0d67f2d8a058c32b83f907424c647ab836f070636dc0ee81ff004a00ac91a841287430fe4b6281630742104a41ac15f1b690e861d088350d0a1a1c32f85df174d20d6b3f937707e622acb5f883507f20aa4b628163101e206489f8781068206e474a945c874359fc9bb83f311565afc41a83f905525b140b1917110321e041a081b928ba07b48b8880f227e469c1d0811f058d53b618182eea8bb025c8d7815f234e061a41ac3f92d8a058ca21883508263d5c98c838303fe00ac0ee8db706de59fc32b923587e64894596c45322cd20d65968b512cf22cec2838834965b465c596922981fa0732596d6bf07f2469c8b8880f227e058c94e83a087f359fc8cb82a92d8a058cb6796d12d7e2cb41a791a707f206e4914952f06821dfc3c088110d361a14b4094eca45348d48b843f9830e062c086811f22aa596c290965f07f24576ab985df2d8d0fe61fc81f31f592cb6b6796bf2cfe5b44b628163165a45c440b87d7069e469cb6a81b92452596c27d852102ae157c8ae968d270a559a914cb2d22e2203c89f92292a3a5172b6acb2d22e2203c89f929d03155b4eb4384f8a65b057cb2144f988a64cb2148c29109f15b469bb83ecacff0364b3f4f1f84860c1a78ad55d1e923c7c78a56cfa632563c7ab56cd80a6020a861cce90301386e8618e1b24515b16b6296cc9c370c6470d56cd8d4a18aab65c5d517255b26a239443288a075c85e831b1131465e06a9196ad8b147c28e86a52d8a188cb5f958f26315b163528f570c465afeb4e8d30acff031c15c55a5a6ee0fca684c0451a1156660ed824e83bb193c0ee95a4aaa706ac089813caa4f06b48aa4db7805e36da9ebc05f2221484614181870316024c8c5810d24220174009931b869a00d27a4d56b2acd3c56ab893ca9c37386cab8931b18763d245484e1b9e2a5664b3f8e1a9e93554c5e78c37182e090c9eb4f1f895a55dc9e54f15a752148ca934e1ba51e309a6facdf51e3e37840a28f149beb386c6fa814b1e91386e09f81411c354f5e1eb93d6acff54a4acc852323d2198c9478c4cab3329b45438a7b2cfe5662b5bc1f315214da6ab89280a31700cc017869722aa462c06b90f9a44a004a1dec35307d5058e0b185a726d209c40fd8057077a14740b193190122444432685850916049487c536980ae4da2b58ca87086a309aaccd59914b921e643c955528851d763ae82c0ad471814475569ba98a50843ec880f0d0618bca75865f219e313ab4aca850c0a2a0aab6c52b27d55516151821aaa270a9c30f515da2ba0fe2455c8ab10f145768ae96b104862d82a2ed69f147518ce3198aa6877b5adc02b83bd26d3058c0ff8587222111de23b8a7aa3e319948f84b0b86262c2a861d55d218548a6aa8922926d207cc1fc536983e655b452150c3a96e5a8ca97923f21854a7e18c833c9bb74a7caaa48d787ce103a41acb63149a2d945af85fb2a25) (q (ReplayFast.packedGroup 6 0x291c0fe81fb10f2020c26f91bb0d5e59843808d1584f209445efc0c527cd25e60d191548e030974187865703fa020c26f91bb04a6058c13392930c420fe438048798316061c086926c8e03134c380954d2c623d249ce48338606097418781630d4a144c28c84d317be07b40fe81fb010621e415492931a2a55344bc865d10663d24b544d15a00e39a411690708e0340b483390071dfa39a4839828903aa17a43804ca7857a45525b2c09303012c2e5858b6497bf0c3c5234bb1a44e09441508626948f450c23b48f183ae5b24b5188f092f355743ad880f0d0a1a1ca75865f24122ec4ab3487984f24b5c1284833aaa24b4a3fcc27b04fa169415a858704a11efe33d952288ef09ec13e82b504a10f163df931484bb0f1498c825d1eae017c32b8db703fe0774012802b10f2329a12ec3c526323d5c2c1825d2d8a058c32b805f03da12a4ac781ff03b211dcaa8955d10661fe223bc6d708ee15e431592450d42072470c4833aaa25574a11865d0c0618ce18c9411058111de36b91bb0d2e58dc2b743c5906651141e286d704ba12a4b628bdf106611dc5f28aa70c0218ca23bc657078a1b5c12e84a92d8a25e423b8833878a1b5c12e84a92d8a20cca238a4717bf4bbc596c5790ade072c0e490ee948f09745968657078a5b142548a4717be05d48ef4bdf84ba5b1425491f707892cb641983c50dae0974b6296652916364ca9784a9298a1f643be8b2d0a4215cc0dc8341055e58ca596d4212d36559c25884452a5a2eaa419c657078a1b5c12e84a92d8a058c41990df21d615e41b7947b039248949228e190c5520ce32b825d09520f144198a470dae2f7a537c24304c1291e8dd88790c92249a4bcc697237614ac4bc896690670f1436b8b2d106525e60b4857292cf14ac870483384ba20cc3889632906758bc5238e1b0eaa4b2a3f3d1172a391d562818505163d0f1612e83c50fce30fcad18bac878b0f1412e84a92d8a1d540b196c504ba0f1441987f92aa120ce25489790eab0dfc6af43c584ba0f148c087550fcf54ac5cc8c3929de177c32f9140878b097425496c502c60f143f389672aa225e43fcc7111ed51f9e3fc88330e221f9a3fcc3c504ba5b140b18979256a11341b883850ff213ec0ab8a6f095236d2537c3030d2e195c2d181ed03ba07fc0ec84f92486553c25b84bb137925e6aa88f490f7a203c40c876f0f0234521e2c25d09525b144bc8d5f078925e64bc86a717bd25e612e96c502c60f141c28371095229bc04989791b6b19042c38c7b2cdd29be2548187031211ecb3093c10a9206cc87d49798b4636dc8aa80d501ae465cb484879ad9a3fa21e2d551175e3c5443c87e684bb5b140b1825d0dae0f1497790eb0c564914a3d8db5220e55b46d943c5878a3d5c98c805f0b06195c12e96c502c6563c6db81ff03ba009401581d914de1a8465348af915e384c4bc8dd8994f112c8b34a6fa37618fc65a921129a6170a1e2c65704ba1b5cb628163078a437c875836f28f636cc91291bb0a5629ba5efc6fb234d29be9f58169250d0f1612e83c52a5e1b5ca4586331b2629ba37dd6bf0c5518ce5b28aa70c660abc0f986fb2a3929be5378bdf259614146534bdf97be2dd42e99672994f30945c785d32b0529be5378aa11512197cb0e447788ee1f9a1e2c25d0dae522c1e287e71b2611da2f8c2432a3a4cec2f744778e222d845ae8b2b168a090c30283d70a0a17c21e2c25d0dae522c23b8163078a45c440c8781101e1dbc7b18def0a425b0468a8a479476291c5208a49147a17e49e3447784ba1b5c23b8b2da916364a388c3190f2d11de3888163165a11dc6534b2d878a2cb2778d23106752cb632e868510321e04407876f1ec6345451f8a3b06b628f2388cb2d0fce11deb0195290e2211da6edc78120512cb612e8163165a0f147b14b2d8dae522c6c983c50cba1a1440c8781101e1ec43b78b2d1a2b4e8494f8ef12d19329e53d8a6d06b62972596ca3f066229023cbc1f31bb511de59c8b2b03e6180428592c8878b5aac8b8425d88ee0974b628163078a105ca978b2d0f2e2a9a596d52f194e2cb4226848b2222169c0939562994f29bc7858a930a1248fa1e2c47704ba511cb62835906fe0f14a978ca70f2f30fc5f281f30f2d329e1bf952f070a0dc432b8b2d0d2e4ad422687f909f6057c01a85870b4607b40ef865b258e1a12596d4f925951d5661f875517c91e5e28492c8878b2a9c5378f0b1526297c3438439102a1e5c1e28077134911de12e865708ee4c647ab835906fe0e140f68db703ba07fc012802b165a1a5c2269166965b4b4ca9488332d6254043889529152229745518a6d100e10e41eb8d1488ef0974b62816308ee25ce1bf841688ef0974b62847712e61f9c4198879089a122c08f95b3205125ce23b9171101e44fc4b9447784ba5b1423b87e7106621e4226831920521df43b787f909f6055c1844879aa525404388cca7205111de12e838506e20d64b62917110321e0443c8b2d08ee4ad422684fb02be00d42c39171101e44fc3464477a2e220643c0880f0ede44fc23b8711063243d619d82c11fa7095418347119ec637bc18c90bb2d2a148c388936888ef45c440a879729ee11dc9408e1b8c0217ec59444779ec611da596c25d0ff354d421887f88d7b180c29086bc9067292c5a78b2b0eab07cc16086012a6d) (ReplayFast.packedGroup 6 0x944126803304d2448c1f6496383c608724afc3f71ea5256e211834b072904d60cf813491c7143c8b748bda00e0b2c826485f862255e2425c5a510bd15962839476804f19b410780270aca12ec4258673041e009c2b284bb095219ec93b852110e2211418d937f2b8608c49d44565841e01842b281bd10d9229689582c28acb0184339898b0aca148433d88a511371ffc9bd929e804f009c030889b102603440678565092619ec33988a513160cd418d82fb2099226e01385210cda159633d86770ce649dca2289770982238a030c66d1199009e01180170cfa22f429080271096510c33d927709820bf4094938a804f22f4107802700c2215c2918e9a80c319ec32d820f0d0a20643c0867d019e0304037806b037a07341a082fd1c2608a47d140278a26196c1078685101e1dbc45e85210c8613dc0ab8027037a01844ad40d386260c22030c673243221c2013c8bd041e075c01385070a12018433d889b113a1dac44c4061917a083c013850703ae1484a20867324ee23ec2608930804f196c107868510321e041a088170fae15940788061067a0a140d0841f0c861484407876f107a13d40eb80d3004e324c1fa83ec92af03c41a048bd8cf6083c4ab895f03ae030406781cd0cfa01bc011801705fa3d6445e81290cee258c0de93791186130449ac935200d258e7d984931f61257e4ab884b105a0c6c4adc67b1089255e33e867b05fa255c9c58e9a92af047c32d92e092a7519c42f49358b6a4dd248dc1630715238e4958023002e21b40948121114a262c06880cf00de0cdc16183230eb23ca479990b70b6a4a0a45cc67300da227e229853d094d216e037806d1077193c32082f28fd344fc37087d909fe54822dcc4c924ed083e107895f03ae567c47145b786260b32107c89f12ae197cb2a940b113e59544ab865f0d0620643c088150fd222e442d86b1227e20ec037806d00d6018448d860312b616042dc85b71bc6083c33a893505ee0c44360833b067a0ac411481b91d3e377c2148d630e5124d632782c103da07dc2d189529237227cb2a89570cbe19f434188190f0222e4367806f0c4a0aa448d946d26a1216e44f965512c6216c29093a9063222e242dc89f12ae197c33e806f10b6246e180964e90b7075c47192770982246c036885b23fa114c8a48934913f227c2ed9372913f01bc2e293710c06258c85e8311288e4b3444f544780de01b433c825d0c9e0bdaa10d0950b4950461bc9318a7fb0a849f8d28d04a147d620e91f49f7704fc7dd4e8b815e3a2a9f3c5f72c3d4f962fb95bea78f146caf753c18d2a54e29cfc6d30c554c862fb9320888f038c22352bb8d9a4aea4b3c50d12cd4cb6289932c9be70d4c6f951158d9e44527b3c06d1ecd471e03291c6a263063c8984829811620a28e4c06523914dde1db803f00f135f60a291f5075643f44048011000a35f29b4c05122714d969f882c2a6831b442998574a6771414400531b8a2a4d028d9c6d10a1a46ca95dc6690d860a9c95d5315809e020297cc6710c3a1b1296bc05d07114b1e29c8574a2134424341510f8c2e443a92ec3e509e914de29b8d5ca4130a6c93e51b38a5a15d28c0d5b3253d3cbe92e86229cd33cbc73481411eb9459e02c805d03012f46049809117a13a260488097082939f6049809709f50ee61dc8e7d1d123a728aec1390945450609c82f2a1f75a1cb5050678ca247327b1c3190eb93c563098d909e17190c322811c9dfb03cc0584e558b0a0dc488847558eaa2c842858b2e9bdf140c28589048a77144c29d4db5ad0a169a6afc5032975327658b86051631315e06593e490bb217425b84bb10a1217642e84bd11c92ec68d0801292e7193c32082f091e316fc32945738a4215ca3fcc80f1caa55da380c1b5066514eeb2d84fb0a7606bc06d425d8cf2171a0b1c1630e0214744b987010ff24c641b8851d04ba0c3c0b1865718ae09743fc8f5703f61c0498c838506e2160c28e830f02c6550c47884811f6e59ba478c30f0312062c0d181cd056e189c419827888a3113422891548ff3097418781630cae2ec43fc81fd060623c48dd808309bd23c60b1825d061e1c045d883030ff207ec0fe851d2a8623c49c18c9c9a2b456c0d391b291e323c412e8163061e2ec43fc81fb0e02550c0fe851d193b42bc245812526ca00d25d8c7010a3a097418781630cae0dc45d88c57a3761a5c90891ad07e2004a5d8cbb118ae0c0c9c14c5784ba0c3c380954302c614741b88a47070a00d4092818902260c0c62b80d9056a09e464e862698af50f410d82ec9763097418787012a86291c17d832f043a2ec4a2281d72d1e59325d8c25d02c60c3c52396cd09be315c13c8bb104f9315e28e865704ba0c3c1b8838502c6291c01a81250312062c0d182b51c31291e2c381fb0b4523c6a23944503ae5a3c478474fa47a20cc2e1470184ba0c3c0b187011eae160c0fd874f04f220cc91e942290671854128474f8e021d3c28f8f5704ba0c3c0b18657056a315c181887909be20cc06b8e188e9f09743808f5703f607f42c193190cae0d3c18780830606137c8dd84d3221a0e24013802d0e9d1c0612e830f02c6195c18187010a3e291c0fe88790106137c8dd81fb061e598468a883383f607f428f8657056a386406781a92ce210ec455836f265a0fca380c30304ba0c3c0b186571066)))) (q (q (ReplayFast.packedGroup 6 0x254015809318b6086c71a8dfd1c9637c435882db0d8237a43e38e46918f032c00c80950056024c4b488c70436080c0fb82c11bf6388c710913f060a08ac67c497f9a52032c0648e3d12fe0ccc463831901960064015821b040638ec1138e289c7b34a471585b10ba2032c064802b12e20ccc4608319043638ea712ce251c4122866948e2b1c7a22824bac0cb019a187c065802b0442025c720809512e938f6065802b0442025c04a8e3d1c9a39044bace751c9616b44ba4e4d8b6225ec36691450b62025c0168019012a138c26188ef071a0e8c7288e791d060a24211834b0bd24dfa71ece3d0b6225a44bd86cd09c617744774e3d819600ac1108e3d253237a271ec0cb0056088435887c71c8e1b0404a8e35012637f46f8c3051c751f1e0498dfd032e025c720834b084600b400c84e10a521f243e391d7192e0e541ee839d07460fd41c58e3c931319cc450c0cb0056088406483371142228c4ba89890b620c8c71d48a1a532032c0158221019a025430f8df11c9a39d42d888a1064625fa73ace350bd2392a726ce4f0bd239d26f8c0cb0056088404b8e711be2390480982cb114134a67268d29019603241995691889612fc251556189020e32a9bd0c7071d34a67268d28a37f475c1cb4e6da4ae54da694cd29237e00640158203012a024c18c8e6d118146fe00c802b0406025404989711cdb07dc7364d29803200ac1018095012238a406580bf046234a472c4e6d9bf60c147114e658636397a726cc5f237e316c4c28097012a393473286110bd239b28dfc611019600ac8df85c49cdf0c147374e2b8122006404a802b040638ac69092350462396aa01c5d112d93a3e016801925de0f44ab083cc9c7f3a3c2d78e3e9d0b025472980971d0a3a3c2f48985280625d2b47c03300620afa84ac51b06fe42548e756858bee56f2993d327264157d634c95798bb655e238ac6950e29543ea8795f5182932f629e8cbcac0b0c64b02929e9b6332046d88dbead030f549f35677898a359a6d8c3ab1b6159ce0818130accb10741cc51f38cc247cab2dc1f703e62a2a633c6550606319ab2bc65f23e518e631c86550606361ab2ad17528d1165e2ff8596ac9f46a43c250dba1b6256a6d6c0e512b60fec6d6564d833a3da2b25c57d255958de07e827cac5f03ac9bb54cd8bee5332b0fd10f18e944263309108abdf15146ae492f97224d8c5bd4923925e248aaa0cbf5097627da790c1f914312cb625684b5141924be31a863b1e41248e35486a31659247e90486228c7312a448f89230ba2176c2ee95412c3a18d431c85c10c76127421984a303661a8c30a95ef125d587632a8121143d550632a812113bd248e254891f0cae195449184b309622862491c4a9123e195c32a892302422862491c4a9123e12b425a865713b212a4491492f80da047c35486ab2a82036a491c6a90cae1a8c1e8946521ce15e4505491f8cae18e431a86a30caa196431d892f1246300448f85d50bbe2ff4b0e8b7a925f18e431a86a30caa196431d85d10bb61774603892b125e2e04b0ec4a30b8212740d984330c2a036caf7c62b2b7f03ec1e8430d84860c32ad9c1f72a21568e9ba93bb0c4956568058f5f05964142a3cc313215a0cec11f9478a24f19641879126a60b0d4c27683f2a5ff180c97f459783f2165a901d203260933b600e8cecaa9f553c8ef559398b64d3e2e282a305b24d3aac7c6110ce21702abcc1f70b2d55b628d837f090943ee87d8034a41310cc9044ffb8ce6151c3634fcf88a60ef272ecfcf1cba38ca7e7cfcf045208947ef4fcf9f9e08bc7fd5561871e132c1c5468b8d160c0a0e2c555038955760ec8dae9eb3196434b850f0d5d048e081819102453bf628e8f58809b013477e5557a1f20d3400946e9895a1ba23edc503088a15fc1b0859507ae1f6aaa8d1790a2a12fcaa7c05d090954fe1918306aa73411c2d88ffc9f1302340458f8896bf2d7c1918ab4a4c307641739260aa6f064c077870ea1270a84128501986ba1652266c6d5099a4462809d093202616b480c50938b6216bc849553583ee07cc518552d80a2547a97ad2f501b5375e6eb8151028a3d72a95c42f09e24d52a91c4d5085e4d52a7cc34b08460e5aa7bc03900f1539600d94e4a59b017c01a8371259953be046808b1d955396018838a8f131e2438154d780a2444410154d38daa15e267bc0ef19ed07860f0829d0431532e9e294bb80a2522e06290e4a8f754f40d28184a8ef013c094547581f20732a36cc2d17fa12b46214d27874e349aa23d12b09f613dc2d2940b869a56129bfc5ad0736532c30642d180ca019c168537b934a317c4cf5375854a087a9b9c50f274d165e8f9862d0b2d4dc620d843ea59b017c1025219a43229b42ea85db0bbe29a45338a4f241f19dc2c19319241e3d5a90cd5d52b3e4862907c37d241e171a90cca4f0bae177453496cf14cd1a4e3368692a2df16242e3512b8c9a13dc27d83552b093ece34b9592933710bc1f549979f66266c2568996a24729ec54884af13453ece25d84b514e53d6685784849ea7115c2514f33a1e61272794c05f11553a6e29e96989bc7451425487d925e21df42909595067931ce3328c729bbf16d42d790609ac751c46238d478bfa2f824bbc42300d2023c0cb9607249909a66a3941b04d218ec35484f684d3188415084312836) (q (ReplayFast.packedGroup 6 0x37f401f83591b621aa435584171c16329464883b704ce380464080790dee1eb44128ca9195a10cc7068ca107d613c40c34e0d87ee4dc2656ccad0842561421f83f71941382e6d8825318da1954a178e059036380632c814b24da37426fec6551bf70c0c6834db19b62195418186572772347c6f8c2331b0d374632a83031971350e0758d429b7f18e465c4db1856e006c6d04dab8e6a37426d0d0e518cd31de32a8233285d31c692a843e98db0adc1ce8c6d18e236fc6d08dab0762223463b4da786064732638cc6d18e20eec6df4c7198da31c463b4c818066007c9574c71873a220a636c39d18da0ed41db8883190131b61ce8c6d0e9636c41d483c118e131b61ce86a90cae1aac32c82b518da0e1c6f8841304f60d341c6801d04a131b61ce8da70782220c6364df18d52195c32c838700be104c6f7c34d071937b68c791c91bd300441ca4dcfad26320e641822d044e389a641cfc9046638e25b2c319134d25fe7d08e111c3d25de0ee820092eb25544b8cf99045a382a4aac233044e3832493c4452306139248dc1210bfe56ba472c5490522036a122ce5d11ca091471248ef84360bda472ce5d046208cc1138e36914303ec446c0530101220e07d808490f723bc18b890c90ef17dc2ff888c908700640158203116920fe858911d2159008643b8097012200a400c8093108613fc0108975030204a49e38d0311d1008642188770122024c01087c7114223823e3c5050a02236497788e48043210c43b80210cfa00b401480190bb21f1c094883f10c623a422584bf2636246c4934863a5de25ec4aa85011279210e4bf88770122024c0c08989023e21ec42191250bfe25dc4bd886290f700844bf887710f602440498181023e262428e84a9012e12ec8fb885d11064f1c974487b90ee0244049818112fe21ec4bd8877023e26245b2487b92fe21dc01080910126060428e8989023e320c154887b12e1340e26591f692e3218c4609365037a54c44aa931b12e1320e00c802b040a047c04880951906221c771912509023a244bb4c83823e008443dc5d910f617fc892487b812e21ec9e38b6592ee44924bfc877012200a400c8093025206024bdc51b06fe3a22483c5190e2921de06480bf10ee0732474c8e9120e140448248e98a0a142449c48b58122025469048ad89964db243bc877004222b42ef80210bb623a2456c877003202fc8728e8e90ef4bbc28c865712f61c54187897702ea4bcc0dc8b650efa25fc4568c83116a232c43b83d704864b24a5091ec99074b8c19e48ad92ee22b49718c7e96cb4bbc28c865712f61c54187897702ea4bcc3ec897fa2f224024bdc65701920334065802d066643e470c818292ef4af496f9218920337bc48c8505120125d604880931143060441fd2b50052006409447c781222d92371c379279d0c5e04b809106ea1042148c697019a032404b80930521091e28c9676846f05047964021846e01d406580c90042195418b824712fe4b62123c315017e032c15c8233046a018c04b8091010e006404a802b012607fc1238fd51fb63dcc7ec8edf1fa2086c16e82d908460d2c1d880df0b523d347eb8397032e0a2c3714317846608d418a866f019602fc00c80950056024c353868f061e0ae40ff82471ee63f4416c83051fad0c5617c9054848f032c05f801900560ae40ff8245845a08d41198fc68043261411b822d00c6033406580c9004202fc04b8091010e025404988d1062a4bd44539299065a0c4c7fb8f7b1dce40447a8900f048e091406f8039032e042421191a2862b23444c28237046a08b403180cb017e025c0488087012a00ac3e3883f057222441218ff3204e4094775902304360ec4211834b01be0c5c18a85a923b120fe03a80910032025401592af107d1f1e4c28237046a08b403a80cb01920c4419987c7061e024400c809500564abc46886cf224e46ec8688fdd122a17e486a47c7819602fc04a82b91122090c7f982d920411d462fd8a6f259e1d4211bc8a10f8e08dc4ba939f12f6261401580cb0436195c04a89771a06090c11588910e9220fa4c4c30f1ac125d611b87c7017e032c15c802b0436195c04b88a1017a20fe18791bb2a8508de3e38f5703da20fc2c1825d12ea0aa410482370eb61cfa4bfce191ac125d604880951eae320c958483f8f8e20fc4ba8989257e195c06680cb0192008405f801901024bd4a0793030b8a19ac3388603130a24544bf8f570c4217e408f82b904de1abc27f91249313033406580c9004202fc19692f52606317c33588a705f62344732898c92ef394c2d88e3492eb1f1c45080cd019625dc36996110cd2262430f89751d0934a63698f2e92ef0bec06580c9065a00ac11088a711a225ec1899538907f25dc41f4d039cb616c471b497781960324196483f812e0244043809501262284681883f114e261446892991a520c4c7008e4f1b9e39c472c8ded048a090c0718423032e04244bb872907ae1cac0ac4d039a061b343154d038f8e03340658d030c3e1b4c31249758196033430f802b044225d471f4d038196340a694c0950126394c7378e0492eb16c44ba4d038b0619ac2e393c51ead33e632293b292ff229c4c686650122024c4688d032c0925a675485931d691f1e45087c6918f1b3c31148a1817e006487247c792fe22846948e2b118e500c2d685b10196) (ReplayFast.packedGroup 6 0x13da71ece511d7538161288eac99cb38146724e13805e086a672c02f04310cde787827f005e086478783371d860a4c72743379e1e09fc080802f1c2610cc2188ebb1d6e3afc75c833704420b2440e8ce51d4604d487f895a99cb00bc787827f066e08846448c87022e0bac1738eb327fa392a40ec3ab1c46372a19bce130c3616a42188eb908663afc75b8f0f04fe0404017800f04a23ab41458eb3066e3394164881d1d45384e787827f004600a4017800f01b60944756828b1d66384c71e48f18b7a23c2787ceab05123ab413f8eeb805e0942773d49506013b8e3d68e109dbf372c11ac2351d813a3e0ca88029d0b17a47564e4b85163ab2002c19d028a001472586b39ca21acc03c4005833a001c002803d025a3aa438f929324ae16a44028eb69d07108414991da9ceb0e5c738d1d70f522092292c4d50a4939be073815100f139962d483989cbb47241ca46b387823b02007c6b31d56003c72cce591b95394607580ef1ca1396e7558e59845a3b02729c39f1a4532fe1ce83c71d8232fc75a40e981da03a4728cea70426372a727cdfb1d651ace3598ea3018603547278dcb21ca007470282189c9f1acc75180d51d62368416e93c48d67035472882c91c9e372c359814500ee3a9c6d081a303524a2c9298ebf0b523adc09a84291921394606180d5043200740ec90e51b42372a727c0c31d8200dc7578231199a3aa2359cec11b96035411982351d523ac475793c505ba0b647518eb30d663a9c0d1911b1d4a099c6324da19c9e3aa2648c71f24ae0e62632c3051d5925a60068ead073616a494a46b39b96039c06a896904663aa49e29293059216a475b83b10d663afc0d78ea518ca1c7c87e92570dea01e400388051d7525a66e582351d5d1ace07384291afa3aea1edc2c9043100de07d90e504263a9c7288ec1003e00dc028805312d23ad47608ebb076a084c75380fb1d6e10741a286b30f1a1e443c387cb06ca0fd4648958507e23afc26a83da8e7b03f439345e1883a1ea48eb935e84273adc76086071d52178475d400f9d563b044928da11d5d002e0ce8065059600248ed86df240e003c10940098012002c39e4d1d8b520e7475b80691a39075613f829705323aac75981d50596084c8c3882a9ca306440c98ea305ce3aca709cec1018e030c06280bf1c9e372c71d8e129c9f08cc7604e4d9d76107475b4e4ba30a45ea720c2a31912321c01781191c82194cb5086770441390601782a30b7a37ec1104e3f87320ec47604803883e200a71eceb123823aa271dc06b01f6036a71bc193050a1e6271ac08d0516476a715ceb105ba3aaa714cc7d249d389675882dd1d451ace1cb923b0b5216c47618eab0d6659d2706c0f1073e1ea47064e23873e3ad4029839d010538862d88ec09c2708c4757495f81f63abc1188ec08fd7069c70c45e1846608c46e58eaf1c263af462a8eb503823aa402585e100d60084904829b068a382c20e80691912321c70c81a3034a3a94751808b02120e543c687870db6257c0e98eb904d23ab22f0ce131d7a315475a83451c163b0c15985ad24763abc3c981c10fd625a42f0867d06063ac2709c0f90952384c1e480849c27014c8734e1181e21102705c3ab074e0e7c6e58ebd18aa3ad2702c2dd1d613806215839884930a341244dfd885e4c126fdc2d91d6124961158ec08eaf3b04159c28701e2107403483a9046a08ac1188dcb1d623aac754860723823a9c7598193056648ec1a1800d069624946498eb90aaa0fd4ac28ebe85671d5c6fd82311d5208d46e58eb10c0e3a9c1158eab23823acc0c980f1050e0acc129841d00d2475c8ed808d18ba3ab26fdc235045608c46e58eb11d563aa430391c11d4e0ce475947578b5a0ea420e87571be3475c1cc4dd18d82544a6dfc41d1d7536c67608da1844e07047544d87861e02940c549f3aa9a5924ab584bd096e27ca6b9c99d1a5b18044f349958bfa2652689c4b509762fca5afc31916ad2c165af83131609343657f831316b133fe18c83231565293618c8b5e947328e45148323149928e618c83131471336e5b28313139d2d965b289ba96173ec470981491e892ae655c8b0a997305240a781511e1d32b629f815c932f265c8914cabad0e4732654c13b094319ec250415d8a260572652c6cf1ff5327e28f840e992b3d1c7304c9199223cec1fe8eba9923100c1fb8eb8991b00cc0f285a3071d206e40d8c670caa0c0c64f8c8d0d52195c32c8d071972070468f8ca51afe31541ec8c951922361c6bd84170b26100c5d9812113cd32966df8c9f9b621964a3b4c8d9036319c6d8865928ee06e440d86a90d560adc6898da098ef195c31b4c6d883a15741d3844082670644099481b903619541818df0903731b463b881b1929320621883ec9037323463b8ca104ce320432b92a9103636c415b82b504a6329464f8403192319546484c9f81d6195432c8cdb0f361c0c181926d193d329607586570caa196402f838f07ea336c3cd8703060659a464fcdd10f5a050421f8ccf08321c9a64dc0df19b5325632a8303193532461818d72991b19541818d7a98ef09c463b8d2c90370ad440d80e701be33fc9248c8c903731b46488db104a63294650881b1a1a381464f481b8caa37ec32b805f040607646d88e0104a6206c64a822d195532466488ca584e2328632a942e9923))) (q (ReplayFast.packedGroup 6 0x3aec06e80c1017e00246448c87077e054401b93771d523ad466281d905ca38a214ec1351cb103a675780e9001e04d40048eb10f1603fa007c00f04cf04d476f400f9d5e003c76042138bd2092208dc1e1198a09ea002c0051d4d003e00785a90425003e09a8dcb001e01bc1168eaa801f008409a8dcb0012003c6448c87045a08cc7558ea91d62370c14b8cc503b20b7c20c82d51c7a38a475a8eb71b36046c70c8ea68463078c10d4213826a372c11682331d564a4c7544135801e01ac760802104ce3b0c1098231026a3abc14d861301b504d675d8231042616a475b82671d863b04010806b001e10741d480e9054a036c21881351d721ea41a591be8463084c2d48eb704ce3b0c760802100d600246448c87018a03ec7578ebb083a0ea414e8eab0b7e08c47548eb100a24f140ec82d5006a23c4714834306a63ad41cb8eb923ae383214ecec1018e03140108f0e84273b04010829d1d56084c06280c71e1d084e75b8ec1053a3aac2d882671d8600841098ea700d6003c0748eaf0536075475d80db1d7210741d48433069639d475f42a180a6439214ec2671d860a94b3a928b003a3aa44af90e484cf084c30191a70c461a940c541b7883a06440a383a7036e00346f641b7828e0e9c0db41d588620a6c71d41b78322397209ac2131d4e10742198ebf1c461554708411b828a389208cd3bb01fa3a9c75d80059d620b2416e82d91d4600147594037807a39bc753822f01fa3aba005c13d0922125cb1a400980623adc0ea8ea50012106421484231d7e3ae427883f280133aec08c8ec3006e3aac0048ebf004600a40058ea7042648247a68dca8017002c3878e3d006e3aac75b8ce51d46019419b8101003606446be918f23b6372c0a391d70a51046671e8eb719ca3a8c00d81191d5e3aec08d8ea71afa442c6e5411b8016002475f802302323abc75d80371d560cdc75b85b50052084c93e8e0b1b9610bcb3f8f37044a3ae43c98ea90f9a099c742860c823300dc074c9251d55002e01b8eab1d6e339475183371c7a03a476185b500163acc14c860e81d300dc7558ce51d460cdc08082a705423acc756819d059606da01bc11b1d4e084c6e581190b5233947518065006e0a5c75780e9066e0a74756808d05463acc0ce91db23ae38fc75b411b806e046414e8ead011a0cdc14b8eaf01d23394751806505463acc0ce91db2396040400d88091b9634740414119806e0a5c75780e919ca3a8c1518eb3033a0a74756808d1e7500de0ea8ea5023604646728ea3066e04040178c89190e38f401b8ec311e21c3c11082c90dbe06747208eb2806f3aec75b8ce51d46040401780371b960eac70985a907321e4487e821905924d2472740379d6e00bc10c8ec1006e0acc7574009805e0024755813505460f6c0048eab19ca3a8c0cf8337020238f436f808d247a3ab209aceb31d6e04046728ea30eae04d438f925723960024755819f00ca0cdc71e86df1c6a25a23abc0091d560b24672852103aa3a9408d802f1e6a0872004cce51d46002416587cf1d65002675b87571d8616d46728ea3033e0cdc0808e3d00121b7a3e7c9251d5e3adc3ab8ec30b6a1f3c290800f05923ac477383348f9f33947518101052a0a647568eb305963d1c09a4757924a3abc6728ea3033e0cdc080800f053638f438786df05920b2c1968eb28e1f00bc0468e048a533af465f808283ab3adc6728ea300ca0cdc04581971b623aac3e78eaf0a5203a42d481d51d7e10a4387925707320e6c1ce83451d6a08a4b668dca83ab3adc6df81d51d86207475986c10eae003c6bb808b19ca3a8c0cb87cf1d5e03a47a2481d8f9e208c75747cf83aa3b0c6728ea301163adc19b80230052003c14d8e3d0f9e036c71d80fd1b963a9c75d8145083a46423e7c1d51d863394751819701163adc0328337083210c43878eb91d76495c3e7452983aa3b0c6728ea3032e022c75b8065066e3abc0748e510e1e495c29484311d723aec3e7c34b103a0e52294cce51d46003c0ea8ec31d5e1d5c6328db11d560b2c7598dd11d7e00a401180db01d2065c19b808b00ca394438787cf00625a74358852909aa13847964e5199ca3a8c6d88eab18ca0b2c759875703aa3b0c75b80230052003c20c842901b64d6475f4c659d6e36fc75780e91ea1208e0748db11d5633947518e4d10451d5e0ea8ec3054e0a846328eb283ab3adc0ea860f8eae3aba0eac60f1d6e36c475585b519ca3a8c14a81d51d59183e71e8ce51d4636c47558f0b05963acc75b842b032e0cdc0458065245e1f3472885b5001e183a785cf731d6d394675b842b19ca3a8c0cb808b066e04041648e3d0dbd36c60178f0b1b6203a46bc8eae9b63055c7858db1005e39447a84db19d6e3394017842b1d860a946d882209ee710ac7a8cce51d46022c0cb8f4582020cdc36f4f0b9d6e36fc67281571e160a9471e8ea3032e022c03283370e5243f47a2882a9e173c2ca5685c10c9a04727a6c2291d5d08d611a8eae9e8f461c9a54f45805e0f6a79dc337020200bc36f8e51859208726d8c2bd27ed33966728e511d5e0a5c7558db11cb1394676f8ce5018a006c87247578eae3aea3e5c7290f9614a2672ce511d66339475589251d5e34d47584e5182263a940178e509e5b0fcc75c4f0f801e08ac1168eaf1c76372a728c3051c09392e1f983ed0a22) (q (ReplayFast.packedGroup 6 0x6e42b9503da56e11ba813c31105e140960fb8b32a047193c7094f7f8c9e0af4ac84f77a1ca0f3a114cf7f1eee08a46ff502193b217dc4ee501f966a181459b4e519ca245c280dc52b1d79404e75a8b52a02314f49b986730d8e06b4644428f851e0a2c7fa500f8606384a707c0271c1d229645293949a1b07b49214cff99fe34327fbc6450c7a192c32893f09fe7193c322864b0ca24a343a74ff18c9e19142e182e10d893c3e0c78f0e9d0b17f47424eb5837a3ad20dbc0ef036d04ce0a3813298db03bc63649278a06249a537c5fb14dd3f6e2ed95b29e8f00bc7a34fd984524a127ebc4232725394e20e8e528eaf152c3ab47cd8cee1f320eac09703a93f5604892389fa3037ca7b4fcd8cee45ba7e3c4c123c93ec604494ee9f43112caa84f99835645fa7bdc6470c7e17027b9c5f72c713d46035936889cf14142734827873e209a7a6c519222914ee229853a8d231b4c348482f886620ba6fbc5fd1bed3d1e00d95ce9e8b1a849084f3b8bf656e279bc5f72585098e2ff82628ac712a42b148d78a22235a27cc69709f13cd62a595c49e5b1b3cabf4f19857653f2788c05b22713c3e07081c29e17087410d82c904fe471a102c05b006a49b410283711df93b9e02c834d08120e2a76fc64327611c360d086b50e193b0e30994809d833c6482e4ebf824e049486c440f86ea103a75ec6d7295d3aee151821e9d7314241b084ad24053ade2e68ba29d6b4a7c9208dd889cb13941ea8c9e9d6719b429e93a72892392498e4eb186fe3954888864d0b0e0e4c8a694529d5f086c94991429d5b076c8494d5d8a823572755c51d279d3aa6187922287230c3c1c84ea7842a07aa752c11f2b993a8e33b94329d0b142ca5c4e758cee112c24e4e699a9e069cb0f4e5b8ce61b2272cc6d72981250632c89409ca3490494f4e4f8dae145c2ba4e4d86fe4c62389c71306b251a440787e91019391e17a813c9c8717dc2ff8a489c8319543368fcf0ca538fe2c58250923f247c3154e3d8a361212718c05d2ac138b6251810b2c5538ae34b936a9c5306f48c04e258a3215e2711c42127dd38860be84169c270bc417982a3046138467d18f4f028a38e2411c57d1045374e22591df090a01741c5803106a20d3424e84a30366482c09e8dd300264652706c6612319382e0fb92c89c0b4ea42a6854f268d37ee20e843e8f1301141b18789013937ae0fc875a9ba30c649409171105a20642a78dd09bb312ec8b84dd18f024a7a6e5c5072b59370e1a985c29b7f0a9c36087009b631b0421995129afb10746be4da18322070a6cdc14d19ed35de32782bd057656426aac5f72c59186e30d86c29a3b0dd42d34ce58b9a595a66dc42f0f153326017803317ce46bc1c64cc1acda1a1265fc4170a220fcc2084c8999821b1a643c31306462c72632c42524dd304e3698c60978717f42fc8c4896cb176c5d04b2d8ce6576a3e8c5230fa12c2e5e28601150d25c6218935692d314bc0ae47cf83ee1f3c163495f895a43224aac0510105253636b90c092831b5c4a049258bfa17dc5e14227924a089c4b8894d0aaa38b24a6cfcd045a38c2113c9550466089c72385551c8524964928f9f1fe215547f64925924a24fc1128fa70aaa407a49fce1f0aaa3a7a492d3672035208e1b08594903b1d5c40e865f0f06304a3abc81d0eae31d240ec7570cba509c60c47cfa5aa16623e6c5890b811d5e32e875718321974301865f184a18543098c290f9a3d5c98c805f03da160c32b89510cc22bbc4a6865b0c5a1f3c40e8b8f0bbe0b043af87f3104645bcb438925006a07ec54485fb048617ba492d6a101061c6a411c2d5042a4704aab8822903b13140c1930307a20b7471d853509491f3e32e865f184a30a43e68f572632017c2c1865712a21984577894d0cb61f3c33f85df171e13141b593031b024d6cb43821508ae38a23e7c65d0cbe309430a861318521f347ab931900be160c32b89510cc22bbc4a6865b1b121f3c10a81ff103a208eb508e28903b25444a686512c825912404d051205e0c147c747cf8cba197c612865b26051f3632e8c210f2717dc2ed95bc8eaf18443ab478b869a0fca3abc65f1826197c299893f1286196c364472d965a5502387c097085e49ea37fce690dfe3c440a78dea8dff05240a18dd88d6701bc08c460f9bae2c2a306c44b2ad917a632091b68b7f090ca9f45b5a9120cea294c3590875149e0e0862a87bb176c61943db86da0e4a1cbc0c1228e3ca420943538c9e19041774337883e06843cc42b3854e49fa14ec06b078e59ba133c4092a2d08d65b2832319b504be20f80e507f613840ac872d0e5604bc37f83dd000e027209ac6a5207900f60778d54801f0164455400981ce35f2002ce4d000a0a747558dfb026a372c8b98da0800b04d46e58e5b04ce3abc0028eb3026a372c6628ea9007a003c0048ea301fa3a9c0a28ebb033a037403181e11d5a38d437986b2800b0a7475581351b963aec0028234823307647144005801e04d46e580fd000903a62648302806f15542934009801200dc75540099d6e00248d48ebb026a372c1d5841d1c420e6201bc0092352003c0748ebb026a372c08c85a91d6e39346644009801e03a409a8dcb1912321c14e8eab023219dc0048ebd0922078c631829d1c55002600781351b9603a414e8eab023219dc37780fd1d4e) (ReplayFast.packedGroup 6 0x230e0eb889900c2033c060806d00d606e442781cd0dfe047c46182c3227e1df419e931b063623ea461c06d00d6213c47386fe912b22540dc80e9288a075c44c866100c212a434288190f02203c3d888c311b60cc446f88b9253e23ea461c895019e030425f81cc912b03a4a2281d7113219842548685101e44fc94e886980da01ac457884e81d34e1c074469380de01ac72b40e98d2603440678c5b066a018462d806f03ae226447d831b0da62334347866b2a7223aa030c061118603a400b802510d2080a074c0e900de01ac6e740618b52018433e965301d222544694cdf80d652d2469c06f249d225603680e900de234c18882ed112a471403048d38c0603a4037806d19be22541768edf1a06234c36091fc9a2f14549e448d380c242f44694d038b5259440304cdf80c203a403791c4919b01bc036959480c3233436980e900c21a3a074c0e919bd16e629085b881d303a4a214cdf80d64452662c5151a05324602e919a9113222462185dd174922262eb85d1173d133e1bc84cf22321a944444c778d324bda62ec58703b2168a3dfc32b1949002683a90610852002238fd3210dbf48ac9f34009a0c23ed48368f5f001239aa31bc243185d1726187827689db024c9ea448d8d4a188a22cd26f1ed50ef6187827c80fb01f44aa400d9bda003472e42eb8112023c76842df89da10bc1de42a58cf6128c73986490ca2045a04fc41b07f610f492a809e838f132c28a848c826742bc24541178f7e43ea03ec07d03b204b40ec811682631a5c329845b08b200d2096c0510406160ca6b4119ac0e1e9a03ec05121ca031494581d90262014487280c5251601f403581d90042532c09681c10cf2483463b967b023104c62c18202825b0af495b41179af259d4313407d80a20764101807d00a202fc872407d86d604c415293c503b259d42de81c1025a01f40288c7700d64c440999261022e004c9ad4133a62259d42de8cdf2cf504c60288c7703b201ac09892af0436551406580d92aae080c2cf967c826307649db80510406167c6c8412d83b20144096813304320364101834d026104ce1a681d900a24abc10d80d9040604c61ba83ec825b0d34028806b03b222ac04b8c77054a4f14906968724fe0dd431b41118842110203ed4cb02220f1c1ce805118ee076403582c900fa3cfc85290971b82050cb3982030e3e0dac1ba925712b6428404b88ab1efe49fc2e493d1043501f60ec805100fa522c10d407d873a16a4096807d0e3e495cb32407d859201f408883c70c0e3c8c7e18103028604c2096c07d0c0e3efa03ec111078e0e740c8812d038e0b2416f92950b5204cc03e871f2396495c39982eb1b36426a175c5a92cc904ce7a08f39083a324409942df83824ebc1ce83c7025a071ca5d928b0cf20b24088805121ca094c07982790d4e44641818eff1b523cc20e3c0ef032201940ec81e1198a08648b993b704fe0a942d48d17038e426c81b907b215610740468df11d05071e077819100ca15740db903120f2427c0468339084246640e3412d832204440ec8f3f212e04fc081812d03c2331410c9035208209fc152808d01da463c21590a8825b044479f82c903820f647848da904a631749254111878e1b7ca6582eb1dba00a4018811105be04b46e08111057a076402890e5018a366494542df80a231dc0ec806b028e43948388dc5018a36bc94582df227104b676e81010dbe0bac0c894cb05920f1c1ce812d23961ccc7328cf7213539960808191059204b438f925701de04340ec841d1cca4a547c48f0a9dbb014476e90e49a2f345c81f4edd80a2076403580bf256d3666955820285d7532c76e82eb1ec247047af42eb80a231dc03582e70ff6042c17282eb1b3202fc08c4edda996014463b806b06223b743fd810b05ca0bac05f80c72aae046276ed4cb00a231dc0ec806b19be3d7ca5d8daf18d64a2c16f82d50b0602fcb3181189a2f41040db90428dbf31bc7df8fc1083a345c0288c7703b201ac0e094cb21ca0f647d482c9017e031406e8edd2516022495b8101057a042c08681111e963dc447881971f8a0a1c36f52b7a622080a957c5c90c6f014431b51399eae160c89c529980ae080a942c5fd21b93c360a2814b1e1908de11b8e5ea4ff10c4b3a935508b623c2874d0e9284549ee04a93cc98f3022c63c4d2b8cb234aa85cd0b1217250b2937c4b1095a2952929c053071d493e83b8ddf2015492e81a8f0904ae4102921c6c524121b1a920c18126c23e6291cc08d0502476a68ccfd71a32256a891d123148e4c4291bc1af085e455c0189224a45f48bc5eb8601153148be2ff85fd14d94846af28a990bf6311a903c1f724074e3c2e8950ca3db1a9c7ab826f0c55479629090cea3b30ca497c51c982ae16828e3d119095240f28dfc4c30c1944ce189913301a546d625c94faa1674b9c85951a3834e3fea8c8c5d92999461e32f85d50d05461618c916e8ac31f4c3be81bd226a217c2b045a18b420cf28c1c78316f91e2e218878aa2ff0c4c16187590ec644fc3b288190efa48da8bdc1a7191132a629a8ca899c70ccc14c8ce2a2df0cf492087bca247448c88851458bb6177c58a5139acc63c42891d14b03fa169a88eca472b2142b68568732a22b0f44a2150c9877a128a655c0cb2d0e32aa860d24b198542b68e58cb0995719ec8da8caa8ae7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f42fb8b708dcb0eb464444e789ce0c32364c0170cea1b22296c017258214b472d459588a6353c4b490c089cf055c9d34459867608fc154931286c74a5c3178dc681d3142c1b080e90c5a18bc3f18594864312d41b1420d841a0c8422c8b7b0f062df432a86cf0d2a43443078a5088b3083432a83210d9e1a5486886e50dd211642738a55217e264a374cb8714ae140c0f9869325911b96263851f0d2a1b3c32a94d31d7a36341f1460fa71e4b549de44e783f217fc28192c888d71e0c5c9420d841a2dec5c0860f14a207e46729182841b183c235820d170e11665298b850bfe139a106c60f08d6140c10684592a1619fe9b18b90841b19fc32d8503041a53fc52e420d8a06577c106467f8a062e7c52b867f0d2717ec5ce467fa97e1e0c5cd460f86421646367869521a218d440d83912626076c14fc25121260a7c362446b8642183c33f865b0b222e345298757171607e423592c88b23145c2c8865b002e140c22292ef0d9e4a5c1ac8c9f228e0f5486685211cd24c7a33fcb87173e140cabd89d88cb717fc2fb8a5a8c1f0c84367869521a202bcb38881b28d636ca2c8c4a91acd139e0fc95bb25910d062e8968486430c845b48b6716da2dc42fb85031c150c861a086690caa1a541908b7716f62dfc307844309ce2df4308959318bd139e58783d70bfa14144e985910a662de40de8807103e500463f87f30f760c14273460fa3ca0f5c28285918cfe5252190c3410b220c8430787831711183e1908b8b06c2142c2e894cc86430d842fe83208b232e1c2228591266a14848678b9c8b232e1c222850b17362e742c0859123ca52522c8c3d70bf24cf21a0c59116ce005c5b4850316da23645b9860f0c224cd462f8311036a2dc42fb881f23f20d043308307251e2aec11f8a4f06523cb41878d252c76036a1a0c5db0681183e5b984450a062db45b7865f16e217dc97d45aba35609e22c8c591170e2ddc5c696010bfa142c40088110f662e2ca6685cd1712584c5c284ad1981164628285910bfa16ac5c09655230516ae3c184450d9e183c32d8ba9174a15fc1eb85fd0a0a515c2d590ca8cff180ca2b465b8bfa0f9475b460f888a0d842fe85050c1e15fc3ed93210b7214843f086030d86196c3d7460fac962e8a2dcc3d70e3d16462828b7b173e11145ce85f9219e148499a8b9b0cbe4c021f2c57f088a0d842859297299a19fc86543639d0a50221a0c95f18ea2daa190d4a91abd0b2e32f918c8507424484384e11f25083e0fc89d8841b53fc52a41d78a7a5122068c6690d9a057464440cf92f2062a060c36d1c7901be00b80af07220ad415b851f21c60624276967107ca11dc017897880db0d141b1406b823e4e5a030c12125c1009e7cd8fe50aaa3f8a012c20d06420b32011c50f11d9005e0128017004601bc03580c101a20ae40ff82448047083c06885910506033c40d8e1900c216e40118341102614840139249026a449c871806d03ae01ac1658df5002e009417c820309920d3c8fe4023804e008c9368e15060516e6037806b12ea3e7c70f82251f4d083e18785b880c30c3c03081d7037a083c2dcc59110360a0c8dd4591850601bc0358017004a09142c88da31bf116460eb8061019e0304037806b041e07340de897e83af1644013884f03ae0c0a2c8d3990681158e0ab80d289cb10741ca43418606009a165c06d00d632e46f381431ba9075e2dc8812816b02d403c40e98bfa3ae2013c1d701d20b2c013886d10aa0d0428a84cb0ed64e6c84e86e310a60d644a9886486830b2c013885503ae130470740278596075c07480610c1e009c107806f00da21b42b183410a42139432e86610cbe21c4422886505da216c360942289cb141c8898685101e20343d886e5216e1a4c43888b910ae11141988dc706b2100427288528683141c0368341094e41fc422844308a61984a4c90b110ae07b440786e90fb21c5c1ac85911095183e262860e8d2701bc036882d0ffe0c44349460f80da21b493b8e730a6614844388fb710ca337c307469385da2112307c06f126a417a165c1d700da01ac01180170596117430742cb83ae01b40358023002e0b2c307c1290dfe13149c542cb8596075c26093908597075c074806100da01ac165892b1316130437f8dd7023e4602165c1d700c201b403586930596130430742cb83ae034406780c100de01b40e684cb0efe0b2419a82cb117a3d72165c0d1019e1dfc164833500d606e4030806f2536052472f82cb1c711dfe06780c100da01ac0eb81cd09961bfc08f81b900c24e0c8c088a88d2701bc036806b0046005c09489310dfe22bc32e84a903721a14a208819113a1e0487882ec868301bc0368edf23f9075e1a088690046005c0948061068203a4a2281d70efe009c9bc8c7b0d251dfe427806d00d612fc3074341912a0d64074944503ae018406780c10372213c0e6877f118622641a084a927351dfe0dc81d711b612d4349c69306822262349c06f00da0bb442d831103ae01bc19e877f10220974342865f11d50d0685888190f0252641a081ed05521a4a461c06d11bd225644a88c300da033c06081cd11a6237e33d969091a7033c44a88c301820734427806d00de3b7c03588e70dfe15a48fe48c390d201b40358023109e183c46188cd890259a2461c06d00d6325244ac06d00d62254461860f109d) (ReplayFast.packedGroup 6 0x844694cbd8c9a0972639c92b09152e9628c87db23ed2e6e30985c4972330cc2ec8b9896f72e0c2ec8c02963b286c2ec89e096270da401a4ac3824a24aa55ec13905492aee33c82990536370a47bc21504b923ce28392b8914b049401a4017824a005a44dc5090a0e2eca414c60321751d9ea1692312c2d1bb61c896710876017c6f746e588aa22f233fc0ab0715048e09f81228ae717f4705456380c215cc5cb80d1175a2c6c5648b9f0ac62e0433f8b8d113606f44ef467f8a4607dcae145638a0e1bb419186651586207c8f48b8d23f21484289856321c115ce03086d701a22eb458d832f15922e7c19186650a321bb433f84a90ae61d9c5c089df05fa35c489386e510511d9e254850b08ce2dcc8c081b9049d19fe03080d1175a2e7c5648323065e1bb433f82fd097e4132376c5f7175119fe0308b8101a22eb458d832f15920c8c5cf88f311ee2aec5c686970cfe142c17e8d6f209637e452e86e5174a33ec9c0875d031e0aac711467fab5a277a2b9cc7f0ae647a22b7c4bf2735093e36b85170af108360fb949880c303441278abd00c208342b7867f162626f425d8dd9231220342918abf162119fe33f84a90a3a477c08f86ed13ae22942a991808ddb4a840a391808cff42c47288767254a203c09f92e48adf2af4068824f00c2083428e86610dae45e425f811f0ade0b0c29086ed0eb108360688b1d041a2e6433f84bb13c119fe9ee81bd13c108368bc811f22fd018655e80d1049e2e6c0308fdb16f62c545c8867f1d6a1d9a030c0d1065e093c55e8b9b0cc232f41068b0f00c226f2106c20d05fa274c6b78d711bf229440fc949b105331cc0a3875c8ecf42c48c490b91ca24a944078819085a1dbc3c0953f2d1a32bc1408828841b083425484b52c623dcc81085cd13b61d9c281850b13aa406c4e8420d8cc242c48c48e51101e14840dc876f1c9e5a34374815712ce08346e34cbd8cc22dec03089d8973703445cd8b8299730c3c643c0af0a3e061a5cdc66113c2018625a8060957b03445658aa9157a2b0475a89a8957b2b2c55e851d15521b5c8bc84bf023e15bc29088a4957b197455e8a5500c226a255fc323216e47e489b8521157e0c22561c5231f5d226e44d91330a422afe0ab88e2905303b44144abb81a22eb43328b9f1702111428190cb0afe2ea252acabd096a26a23b3c6650fb247a43b388310a420b3416786b9041204ac30190e8849f093c6438aa8849f0c4c18c8aca841f4a3412740d1841e0344235c6cf2b91083e107846b13bd1c4e2be865f0e2525fe34a86cf224d083e23586cf01a21a544ec820f132655e42fe89d1061e34aa107c9d90bfe083c90e878313b524d62ea8b9a8f8f19cc86b446b926a11ac0688abb0d2a1b3c89387c7163629743728b97058206f43af875d0fe60c4464f93511752180c470c24327c91f1e34a86cf224e13fc47087c729363c6c25d857f17291f1e3678695224e238422584ff0d3207e4160921d259e1d7c3b187f10fc220643e391df091612a41ac86850c5a166a3e3c44b0f8e1b3c32c8125024e25fc8088e9b197a2afc1ea860327ce2e8a4bfca5512fe2afe36786950c223fc445e4a559582140455f48e18ce628ec52a81bd0a0223845294abb81a224d423586cf162a2e4465c81bd0a022e1c66f8ac30cea238629e937315761b1a3e3d2b50f8e2382235c9350d9e034434a9127198211ac6648cb90bfe297425d8a549993337c2ff8a3b14ba332452a4cdf962a2e7c5c88cc9837a4f72235ccc10d2a0344367912719be32e466484bb08d5337e34a80d10d9e449c66f869b0fb21d8c40790b1290e297266fd275173d330634a80d10d9e449c66086938cb61a4c52b4cc181a2147466084a92be6477a664d50b14b933060688cc10d2a1b3c893867319be542c6644cdfaa1628ea664cb6714a933063678b1515862e4433a8b6699732e7ca288b909957090c6dd4c9f96360c4c56445458a8a036a64acc95193e0fec1fb8ef6993f415c2018ef8992b3bec83283fd20b1186e33985450c35033e067818898f7549c7fd9154974b1b948fd4b8985820b0c0f68b79823e262a5b5c3592a42454a5b3c7d90ac12aee0ab83110b41262e8719497072125fe5c98501171125d6187926292d306c4253495f83be4fca4a9d55328f524d698d80d08dcb07e452e41338a321b9200bc017026524c600b927a89db005c27642a5802e0a92098c0170261045e00b81169257005c788491f802e490a47dc017224523b600b8caa91d7005c88e48e7802e3afa472c017123d237e00b8eb0840b005c10248db802e35da387c0170e1d236600b8cc891a7005c99f48c3802e436245ec0172be1003e00b800e9173005c79442b3802e0aca455c01726b522a600b914a913b005c4724899802e4b3244ac0171df921c600b961e90db005c8874869802e482229dc0170a75219600b88aa90b7005c7794857802e59ba42ac0172d0d214e00b91ae909f005c988484b802e49f2422c0171a91204e00b8d248fc7005c6dc47db802e441a3ddc0171e991ece00b8d0e8f63005c87740db802e036a01ac01700691ebe00b90b488d75244235477f898e359a38fc36113a11b9600b86d12c410836281850b16d10346372820d0cd2114c29e944901a24c7416d8c5a8dff1e5c52b46e5841a14b436784530ce614f40ae86e48dd3)) (q (ReplayFast.packedGroup 6 0x8446d8657201e323c2c286410c8e193432b81391ea24f6a6bac67b22b9359e42a91949a93193c6a44d5f8042169c2d183851151077632781dc9aa32554b6685a69a9b17542ef89da9a9319041784d0f86de444267cc02110a7169c1b7885283bb07742d142f185e633e41784d038cfa058a67ccc5d2a8932f633e816300f51ace2c186790cae0084955967b0d6632f2671c69d0d3e4894671862b082609c48cb4ce58cea0cac29c86c699bf45c440c8781101e1dbc18c92d31fa632ba662c5f907ae5212660c65f297e432c89284a9088657ea1e7c07d079d32b628385091769320e2fe85f717b5310690a862297a7282c25689f497870da442b43e38dae0f8a463c50d0d5d18ee0108b9080f7231c03d86030c76217c246824706cd217e36b865d0bb617545a983192c0a42ec0dc84a91c4918ee463807b126a2dec24686cf0c2e19d42ed863b090e17545a98c41037a2f0c24485090bf231fc42f92f0978701ec2ea8b530d9e0d9c010862b0f7e1dac4098bfd152a141c2fd94a29723204c31548c7a84e01ec5bd88c709192dee2ed863b090e17548094b1d8cba19f42ea8b5328da36f465749358bb618ec25d8486925f17545a9448d8bb61232419c4c519c918ee2ea8a148b7b112c253449d8a162fca246c5d5188912262ea8bd2890f1754616440dacb60b021e9c45319590dde2ea872c86cf176c2ef89348667114c29f966685c307dc2cd428b88960a2a152c4c11ce90a2e260848884f71964329869f090d068632c8697089a194a03dc07b093a19f40d0404f86f60f4c02784888343008422584c125a2509409d81a10c26185406d83d101f218446628d5e8343112c260848c825b2f0c5ec40ff8bb6300a03dc49d0cf2068403d8613173617042de8783092a036433e83030e0225ca03dcb1d042a085c0d08521054a12742d480210c761944325863d057a0b9416a82e1295a4b444198c5f0c0612a42af807b10d203fc061853f035e465c1878d3b025a080c8728477079a24bc2068a2513fa282450d89ef0bee0f92096c0ab22ce09ec09683cc81ff008471d8813125e4dec50989fd143607dc2ff8ee080f7008429086030abe2e4403d80c3035206bc145885521ca03fc1e6407b8c06008406d85210abe0af4327802100f6215409480ff079a0d5c1ec9475218503fe1ac836711ea29ac199862f252e29f4a7f8c0280f701ec1e6835900b20ddc07f88f514d60ccc0dc862f25e24a5c5fd463b893a2c740d086790c7617045bd8611042e19e433e83030e020bc25bdc217004204ec24c849501b656fc641463b83422c7410b849d0c7619e433e830305e21e0c3804b1d963a06825b2c32901b52c7633c849d0cfa097467c96230c77008409c849528ca230a199c8f5066516f62de83d128ca442c313407f803601fc7bb433394d6371a0d0c2a500424fec0d08f150c2659848d386270b16230cb3f86230d4a02ac43c8476834319e458e81a10ca20b9425341a1963a085424e8b65106616f433e8303042e4cd41ce802116f6068431d86490922045c8e69193066650f48b3828b079a04b48cb880387b23482145d1670c560f3435286a723b9068610a8833042e4cd433c80212cce129c19980db01ba320c39e8e3b09be23c46b78d831aea35ec6a68d07034201a4046828b1005320e90688f1173b1a8c3154b91861e14d25bdc021284a18ec3249465022d2d9658e8215042e12749fd867900421f346c880350c9a340cb3380db00f6469c31383cd0e7a3f54b349240963b12749fd8cf90cfa0c0c33c80210b8a097417782f30c2a230c6a8807b079a017c64142a5854a1272497c3cd2cd222ba491c5db16b10a9601084c507a20f24491946519ca494c03f90e500663f3422a80fb054a483417288bc8dd324bc3748b9c8b6b147432688e7090d14d613b929904f1127629a844b0cb2127433c867d0b6a180c308861316ca157c85d852106220c0c58e84a705ca23c487c84df003e020a58ec5b50c0612743088b650cfa0c0c85d83111a1d16d62da94ad0cfa0c0c29a849d0cf22c742908d49105a12548134b1d8a6a1f34a1385c5042a112c01093fb006a14748a68127091601648d380cf03165b04b3083ec8a6b14d4290849d228a1e0cb2f8b648b6b1e0c5b24535a66a2d9424e85350c0640748a245358a6a19f426985b491e7206c8cb45b5a66a14d424e91450cfa0c0c479917120de20643c085b491e72e4458e88f316f514d6a1386150c26180cb0986d7093a008466085210a6a14ac2af80db19be0f8e31580f707c5330666094269a071934253492f8dd217e45b6449d895219f4681892f093a352430886151abf19642258d670606357a6b3c5bd25a204ec17284f92429357e3808d0e9a93112c246c5c525a208543e6844b004204e42468034893b340c497844b095219e424e4d258a3a553a246c48d2a9d24be33e85df0bb624ba681c4a90cf2008436b8ce51a4a14547d0939b07163f343e682171a065a447b385789a4b584c5b284a919ca1b5c01094270c06184c30a96311a06148429a8fbd01b620c4472862b0af20adc27f947d0fb1343e33c8cf905dd340e30a8613004233ec06d813b094933ee36b93330c552d962ef8b6499cb1b5c010824f9d7a23941274cdf99be2c72664cfa1097e332266fcb7b298a55ea664c38b2735330630a86130dae) (q (ReplayFast.packedGroup 6 0x2afe44d8061154b34749e99563191d296e55f8758913701fc246889b00fe217e42f8603284d226e03f8b7a893b226c24e8bc8934f01ec67f85cd149924be60484b51441234e2ed892e906730242568c388d1b296c34642f180fe01ec94082f1154a175452d8ad28f5f344c5e945579b5212b46bd44878bb6121a03fc07b00c201fc1b1c51d01ff19dc260844b1c5a57a203fc78306c6018403d802100fe503c7618f5703da155c36b9427248a2e9425480ff293220ca2abc07f00c24c641b5940f06c600845d78f470f5e213a03fc36309fe018403f84a90aae47dc0e58cc08aaf01fc1b1820100f619f417d832f1bb2412c7f085572cb520ce56c850b15cd157e6f889a681ff1b5c30186130abe1484469407f80c203fc1b184ff00f60804419960f098a072c03f482990522b3c2858adc94732bd42838ae2905314242838acc8b8f2d442838b3a87bb0f4c229932d27fd03fe1b180ff1bb201ec41485c681ff0f7428380fe8b8f52ac6c843638b8e584c2e386d700c201ec0108a39281e3b0c98c8f57248a0d640f68ba509520d8a51cc5c70a3228e425491f7039612a4b14806097b701ec6714a398b8e28e4419806086c74b4c1b18d94947329ac67c45c780c2483c2e347af98ba370a2e3ca3914d6018403d8cf909520f241e8925300661f34a6f8fcc80ff19dc03f962b0c9a1ebc2e3801d191a3dda51cc07b0f060184a078bdb194e248c51c83dc994f01ec3c18061281e37846f68dc5194e12b46eb85fb0bfe30ba51cc0ff095a28e2653caa51bde4a02552d0b110321e0485c94a72c2d28e63308dc72162203c40690b714720aa43138603285a329c97685f7154928e685888190f02203cb0b833b194e4bb451c470d885a1c326f8c9cb0b7e26426f7cdef146217dc51a4def8bf617fc57d4de19bb2378494091e70c0612a42908ea29bdb390ca598b549bcf17ec6244de18cba37648af4d4d953a090c6a64dd980f6176c67f4dd58c2a17125edc07b153a35345ed85fb0bb637526ebc5db1515375657f8af1095a4a02568c07b0bb62b426e2d41d14ea17ec5ff4dc38cee4c0a6a6c07b0bb628c267ccdc70cc201eca9a92c899c7176c57f4cc1895258a25edc07b0bb62b7a54ec07b0bb62bea534d4270c321b5c315911b0572393c8d983e294b718042fc8a9c8d1b2f6c5348ad280c3296c67c867d0a3a353452d867d0042018446f81630d1a4c6c2ef8cf919c61424b654b6f972614245b7468d8bbe01ec52d80610a3a008446f8a4f19f21a345638ac50b023302346c8012bee445c326868c9a9b0c3c6a64b27a636058a534ca6917ce2c9a6a6c36716e34f040b14a5b99f2559c52d84b51a99296e67c85df14b6559c9ef81211a99296e03d85d51589293e5b88a4f0bf2296a5b8c5fb0c022dc25c3c505170d370628492749b7b146c2094dbbad5e399c1d8905c9b732acc5788aff1d6a26ca6cad49915cd0d8ea978362917b114c45e4cf980c219f43c18162997b0aa43018fee994f2d646248a9b17cf090c41f485b897a12c44fa406180f619f42ef80608f77329c17b46b39e6a53642818a7e8acb4a5435943cf879e4c0a250c05700b6062a1fcc5d513910bc670d92190bf22922119c51d0dc501ee65e8233094219d403d867d00421b3c3df8f2d1b06236c06d862b01f60f341be83f906060bc21fcc657004204e4454944d09220f421dcc84f263108ce65e84a10d2a01ec32b867d004208cc2258e5507720e1442a9195115204e41fc43b980f632f4119844b0942195c33e91110c9e0fe409c83b887f319d434a900e8773128434a807b0cae08cc22586750b4e3954010892b072508ce250802107f232f41dc956700f619f47a4856517ce1eec6da805d00a6134c6a681211bc208cc79247bb89423cb43df86cf00be18ec0ff4565997a3d2425086cf07720d64ab38f2d0f7e00846c180db00f619d434a86570cfa0e0c1b788550c56188c07b856503da167c42d8653280e110c20984ff2ad115962d18cf90c9a134c6ba43b9894200841dc83f998ea14cc3dd43b980f632f42508f2d0cae1a543678d830b4e44442c28d9507f21934ab386750cfa00847a483ad0a7a35442698d4d1aea0ee4090892b19c6159479e8b8507ae2e526cac62b249232fa6c1c3290c32576265ec78309412b0e29e8d948d67086c14b8276894301ec5618cbd0042360c47d86b30dae131422b8139094214c47974d9b898a0f426c1c07b158632f4a1386d7248a060c15c8d832d39357e36b8f2e98e7006c1c28c731abd338e2ea8b6e98e7395432b802122221934323864118e509ce36b8657284e18ac671946321d65a0c139894c99c7509c32b93191eae184c8f6836f129a338c87c4d99824a0e4a6bbc1b50a9132b642788a922212b0e65e807b0cae00846cd8cad06f246dc72a864d0c8e19045618392995b19f403d8cbd1aee1acc5e583771b3607b401088db0cf60c0c178813911f64b4ca9792c897972f2c2ea8cac9797366428585d5179536a62ea8c389b371acc33e807b197a366c2d18139060635226d1c21b2cea540a6cdc0210b4e450c4274d998baa2fd26bdc5d518111ace03d8cbd263219e47ab8d7b0042236c33e830309be1aca6c1d31906fa3d5c33c81ff18ba4c0a2e1c6790c2a085c2e14d7b80fa4c0a6bcd571095a55da6bbcc8f0c82191c3268d1d281e) (ReplayFast.packedGroup 6 0x47c0239179089225fc5c4812324ea17e4a3989e717b20c6c89a4123a9c647c42ac9441024606ec505401580c20fbc3308681101e1f7484c93210fde17dc40687650ede44fc6e389fd00290fbe030867d06020fbc4f18b3315a22c942fc8ace95a3112c4e3876b229a2c5404180771cd52b3e33e830107de1984340880f0fba44fc567830f156a37045a443ef8cc215fc2fb83ee959f530c55fd51d1489127e1e9852b0e0a127a55dc12127192ad64a084bf1b012a765db850917ed063654a818d15352936a1a8a1a93fb17dc858880d0cc20fe46e349e380c21984340880f227e50d44e3444980c2198434088190f02203c3b7913f08920b0c08f917909b7136c2edd0891339136e5f38313226a2a2a224c51d00c2176a00ac04b1e0215fc33082c303e2454c1688349020e005422484db01a515162a38544936b03445c1463b83da0d6431d46678b02199a444c297157503a625680e880df0c3c037436786ce2222088c0f10221269e31e8ff2905b00ac4164037883e00da373c0ef0dcd071607781c4926b039c6be492380623d1a46fc69f1e8923660688ba091a71b4467248bd8b0a343a175c08b05d50f6e22783da8d431a8423b4397814e0e5a44dc5f72939218e0188df28fa314043e8429d80a60a7242fc2971d5d20b600e88d881db03b471b403d832a00f201bc195006d1c0e95a88628dcf107469341c5832a0712370c50b1bed1a164bd88de8c7725d4b128e8a8bb71a1c407913f0fba15fc5b593208b9b416c830839f20d9156e2ad84b5096226f22adc9c1097a2c3a262d50f26421236a8494f4891301845d7923e890f424c2e2445f86be0d744f1443f91d248fa20cc4b1097a27f21fcc57f218a117c37043dd8d2e4a8c45e4377987a141c606433f9806141c61942f18026336c253422b9516141c53a4225a99254645fb4213a2f64e8a107c51501fd07860b28570831b181485c412f8a560f7208ecacf095a12ec4d64119948e01fe2c1957d1b85018608c807f12fe018408c8add023a196403f807b0cfa123417d832f1bb235c4097415b86f2169a08ec07b00c20d8c08cc11900fe0184a1b811d0b22123403d832f1bb219f417d8d711ade04be6fc8b7a823b0464030807f286e02bc1fa807b0f060cbc6ec8253073a19f417d904b1dea039405087030f5a10fc20e9046823301fc1298061073a01ec33e802105f60784109865711f6291c018821d1e8e0fc408e80d901ae10647968335002637e4097815b2492131482590491dea0fec0728119087d056e03d80d901ae0cd42d3837700f613148268ffd1fc20f1c1128e5e825f01fc0f0821300f604747968a47043a19f4107411d80c201fc010821311f600c47a3865703c201ec09786950d9e37e431d862b248a056c1548377023a49248d18ca503020c4408f85d5031a1984ab2903d15d5063634288190f020cec1fc8b4122922cd208ec15b061e4f043678a470b4611dc0bf811c825f01ec03f81e10426018401088fb00623d1c1f88a47043a040433e82fb061e3cbc6af832f0d4a08ac15a88130c420ddc0c6815b05e20cfc9248187035213148259049209e3e340978ef4867f01fc33e807b03c201841098a47043a0bec2d383c71b9d08ae03f867d00f6291c10e820f85f601ec19785d5041e08aa109c1e10cfa01ec03f82fb11a6084c15482b50912035c79683352a96123442f8bcb06ee121c34288190f020cfc18d8a9d2d162b4219fc33f2095122603f81e10426206c469807b061e156c34a86cf1bf21abc5e583770911156e0f08213055212346af85db16390cfe19f85551059084e0c1862b0c4e0ddc36786030ab612320f0c07b00fe0784523821318c6370a109c07f148e01ec3138615134d078603f806103c20adc66081e10552084c30187831bb242ec5ed86e712450786109861500fe1e0c33e807b05f60c3c0f08dd9065e08ae81c822b1ff907860f0821903b209da109c07f0cfa01ec17d8627056a24d42e2862700fe0ad43c185a904a601ec0f082190066073c1f68dd9065e412c824905320561084109411d8c9a193c320811d0366155e0d886c68913144c2ed85cd0aae226c24481ed0d0a17e44078819153a1dbc3c094788b9b2ebc03d89b50b9a320c96449b585821d8c40c86850cc2197c57c49a78432370a49acb9b0432162c78a468da8e630ba2adc9a7217513162ea820e85e30cbc803904d20e616bc107ca4d160901fe262865905e21b3c34a807f00c201ec33e931b15ba121c469868d14d619cc260844b126a0c04107902d1a9a41ac93a855b27b91a361b9862b248a451c15c44c585e201842628abf05e20184367807f176618ac07b916917960ddc339807b0baa1a3493a87d915e62ad42b089b497670bc43678021176649a43154bb38d9e3fec4368b2c96a3533c5d9850517d12afe1788f2d00f619f417e82f10d9e491403f821f157e2b661008dce95a72d242838b328c5f0f4c29e8c88898b00842998f2d18ea13146a78cfb056615c22abc62f0cc2197cab2855715a52afe010862b248a465c71d489b80f6371c31786610cbe55945688557a98e2be2178c07f15b2018444d8add05e22afca9788f500fe01ec2ab96a495bb008428e91b706f231cc3268d9911510bc603f82f115b3509cb5f818285e301fc1bb82f0959f26c425a8adc85e32afc03f8bcb05e1)))) (q (q (ReplayFast.packedGroup 6 0x198620b87948c771b7c84c462f8f421dec1cf878e8bb736ec2ed45959d8216547958e668bb739ac83683ab20c116de12190ec8b2b3e941cf8e608ae3418c80685b120ed157eaa282f28ab70e947ca452b8e7e08f226bc5330d91127e34b85131e39119e4548d6688cb1b5c12741e1a2f2259c29581e0802f113400b834d09f5112692388c311550d8e32f865d10650d2656193a707ce057c01a43258cea57720ddc1bb097612d459843238a56114ca1242ff945a141c51742fd953a142c2838bcc85a318c423942cf8afe431431d9098846b19cc317420f8bf22c92106c46717e5082e188910083e322d44098d4b01b504be47d8b70820f1ab4a1040ffa56a23a2035c50b14c900960758078802f1134aba88e2802b00540128017136e12f425a84bb158e2b8c57a876b0a2a15bc1078ad50dc60d64580946715f5005e012801509520184330806b13961a0c4068819216e1e0400b89f9095a283c07f8a25261a1ffc0dc85210ae103fe03085331a9e0c4488481b90ae101ae00a84bb096a12f401284a900c2005c59b8b7f17ee091c28c8c0d063644240dc91f6804b0054030802500d603fc08389b3135a12c44d4811d0952091c4dd812f279619f42fd85f9131e25ec4d5412f8a06142c4d789ab12ce14ac8b481670ae1041e0358025002a03fc4d684b11352047403082471ee626ea07fc02500d6005425480ff0c1a26ac2fc84a90c1a26ac225851d23be1b8c08f89a9224a12dc28289b1093e26ba07fc02500d6005425480611366112c28e91df020e1212035c015097612d425e802500c219f403580ff023a29540f8812f0bf617e4516897b159904be030824715ce1ef440893cb04162b8433b940f025e2b3499d8ada84171ef440690b7101e1fbc3028bd5297a42f41ea84d71b26517a0f8c061004a005408e824715ce2b7c2fb93cb2bea2b7a07fc061002a12a401284bd0976147407f81f10dc6477c98d8acb023e4e820f8c6e3158103fe00a84a90a3a018401284bd097603fc8ef811f0ade0d6498d932727422bfa083c11f06b24c9a07fcaf1158217dc07f93cf2c2a2bca035caa9155a2ac412383631d56552c1ac8379218a2aca012c06b002e0094330801500c207c4341880f101a1dbc85b820b020e4224b198247134a50b430186052902267a083c015004a005c03581f1041619840308683101e1dbc3ee8107041a17ec70684652642176a106c0612c6626741238f731349041e00a801700d6018408389f4841719840308683101e1dbc33e9089132d07c60358017002a156c0dd8247139e009403087bd101e1dbc2af406b83e20054030806a83e3005425a8017004a19840308a3f2d561a0a0ddc9c1095a2712083c6610d06203c89f82c323e620343b282d1020d009603080250cc21a0c40c8781101e1dbc89f81ba820f011c341880f0fde15fc78090c503e21c5c0838349064a3382035c6610d0620343b28313059e051c88440258cfa0bf400a8061004a01ac4e0855b095a2714123832f046a35bc6b88df880d719f417e866100d619644bf8df9065e08d46b8406b8a3a271425b89bd0dc63aaca7889c6804b198400a8061096a12ec00b855b1662091c59d93970d060c8c0a186ea802f005428e86610952018403591de802b018400a8025156e26dc00b88151469005e00a802500c226dc343880f227e228c33e938f15762bec00b8ae2804b005403086610d02203c89f820d004a54744d04025802a08344e5825300c21984340880d0eca203c3b7831301a616dc41f8025059e44c410582fe841b083403086610d0220343b2880f227e018418984488ab30cbc6b8420d80c21984340880f227e0054106951d1491136e1b788d6841b005446580610cc21a04407913f0cfa08345aa8017286a2cda091d13f271d005600a855900c2048cac1898e824700542ac88470cfa0c04030830f09b626cc09180170ece48fc2fc8595135515662ac801500c220a44f189fd0bf617e451586851415205634388190f0220543a08a2893fb278c03089fd14171a1c40c8781102a1d045058a29855e32cc0f9823d02963eb2505cabb145927f603088290d0e203c89f89fd058219f40f6815b164d27f691f8687101e2034a0681ed03e63d5c5198a2f0cbe160428487e906fe28aa4f1ca2900c2560a414c8290d0e203c40a88190fba44fc3a087812a6a426451882af19660b1c0a5823c9053136c55945598ab2018418780150cfa0c040919543002e1d9c41485f912f655ec566497b861e165628f8594905319f400a855900c20c04091830f2a86005c91f8767861e13fc4148595a86e2dc22acc01500c2156426d8abb15bd1566030867d06020054187897f156a36e426dc57f0bee07dc8dc44498cc20b04a6a82232ab10636042874b265656da091c6571b1237e200ac061031a005433e83011eae195c03085a31b12193432081228547049c09288a88247258c091421f843e4dd41518b2c87df42548e78127024a25ec454418d83da47ca00bc30f0a3a2dc40ad88fb06f2291c0fe8016824741c42d38d051b9d0056091801507de0184330868110321e0440690b7101e1dbc89f81bb09b61b5c0c6876714d22934601418d8cc251f46e38b510b2a04bc5f38677031906ee16081ed061e51e2091c45d002a0fbc03086610d0220643c0880d0eca203c89f82c10586) (q (ReplayFast.packedGroup 6 0x196445583db023e4e3261ec69d0e36442c31542078cb200cc78c8215040e0fcc227c6130b95081e0099671040e08042274bf380c24f2a5f5c37502c52f9e2828cc497b707b4964445183f215fc0ab8451061a539c3b84bd580c21a0a5e9c11d13712f2e24c849b03bd2f2606280c306592f0e1cf8dfa8853470c8d484291bd236725e0c1a7035251224e2c2af13892dae0c58b6b03112ede9a683ea97670f6451480848df71beca414ba180c601a4731473981be499c39c4b9b948a56ac5454b899e42268a5c0d001085240225bdc07b21791ffe3ff898493031ad44c042efa1ca01f48b582ee91db456c8ce8278882b4a4c13c436b86fa0dac476884e85470de4151911084eb1ab413a841494d3195c32686470b0a29a259eca47006a07f44294a698cf62154534803491db04e457188ed043516962c381fb0b4911be291912f08dd25f659e897c96d7068c9144b3da25a11ba571c67b15c52cb65c0850b16e52c9e32a86950d9a434258ec2bd27f12c161bc8cf2840b195c0ad844b1f8e13048ac8db703be0812580c6050bf6562a08bd1110b46017c08b4affa31656a21b7c36f0706215257dc0811b9d2be6605850718752bd621d967106b20f541e24af383f2571a578c30f1f652bae0fb945a95cf2cd42838b4a95c70af48a04ae1827606a483391fc95bf4d341f84add89820dec44a4adb8a3a049c648839286f7049c1bd839295ab30fc2838c0e95a330dc2848bdc936f2ce42838b4e80d726dc0358a72959f2a4c2838a7c90af2cf442b4acd966e141c5a64acbac9e01b212ece3f247a0972563c7bf1e5a1b3c5c840cf8156033a55dcc69247a0bba30fc0d501ae187a55bc50b166122565e18894956b147c05693e2953b02bc187851f21c62a740c34ab38a3e02b49f04857965e1404598453b8a76556a060c0c110ad2aa622685418a824972387d44b22a91b0e38786c2953b0434b344a67949a24aa532c63f27d1293601993ec94930b0c7528308935f33b4a72800e90f333bc43c44118bfe26ba1b9c2a90305071e28b83731a2e132c67981c70af237f40b9841094670c441924a2b901a206485b87811de21ae2239c36108e51c7e8c6862d2559117e22f871e8ff3163c3fc48c78da24b1a3f5c58f118d0fa601683e883c312fc0f04465a5de119200bc50f002d17a68d087ea887f1b5c21f444f8b1628ca060c44f0181133e2f484ce8e1b0a4c3864a0f81de3a3a1cbc51f072d2656339889e8fd70a643f5429d86d20a7245aca6b2af12176a8e8a668ff30d841ae89b48f4339b41ca449dabea1272286d68f269912266b987a1132910fe28693c286c70c3c24f41079eae041c1b188b511f6168c00a86570cfa19045264363820e08cc2d3801506c6041c33e86cf0b460df421f92350c5510fe33a8657149a22a21b1ca65020e0df41ac80610b46450c3278641087e2ebc1b18488887f195c491851305221cb2083cd03020e1a54367912722860c3c23b80ab1b69041e532867d0ff228ac21f85a5020e0a8c08f80ff1066449221fc0151a061fe45328695087e12a442e8a48887f19f4181838506e2340c532801500c210fc42a86750d2a195c2258a0f14d304e4709443f906610fa3fcca6500c21fe42d3867d13e60d6424447f98cfa299426993ab1a05122634387f90911299653485192cee2992534ca652636005453284d7003236d204fc0e5013d299628c867d02c61b5c3118f2f08664d12526c139060629321b1c3631af24632530c0d9229d295610a82f68547193415183928f773e643dd4a4d8c9a191c81145b78b0216da524c44b1aea28d61c2837108cd033e28e801b024e033a21fd2b5087d28ce15d8ea69463118432884a6945f35242d147658eca4552516c51d0b4a0a8ca104a2b8a3a056c5b84a2981f609f2512d04720960eac72f453b895a14ea509c67b0ca6128c16d80128f1f1b5c3c7441988322e0c25a89e0941f0e141b88467019248d450745459e5a1514409963a85970b2c91f4a0f817e032c066933921ca09120f5ca8f0bee2a2a098c8a903d604c20f2c1e51152032c10d472d915204c2165c2cb0e59282e352912a93fb31bc1e849e3805600b42c649d986562d924e7c67505ee125436349cb8d2a405a4e2c2612bce55524ddc1df1b0926de284850714c126ce12189b1a51e4bfc87649af83ea51624d6cc5d043926ae63785789353114ca2641618a860584b214997a87a464c0c3498f96be312a423c847188d1b0e21886c2924f33b463e858c91d332dc10386c491af069c363415d8a860572465cbeb0a06142c5e04349a54e0d22463d4711a8d228e5d48b7307ae2e32243d23d090d1c7e4e9871f13b121f6aa9849511c5211e1218a98907f0364a274463900e481494b87e108c520a600f8033012e04c43ca4815902a20a46004833a57a4b7c43e482986b60d7c5eb481586ba0d7c5dc47ff848622423d0c5ff1a5913f627e94b11c951e3e34b88c68a7712d450943e987a60fa429d4237846e3d52330c69f0d2e004caab86608ecf148c4934765835e1292372c4e11d25118623086e50069156e1db855a8e7f161c2d243e987d2036a371c6e31c711c5e28d84148293401c0a48f4e8b5b16b42d785b120c516b680085ad20191bae836905b08063bfa371d0010756401236fc05d07191a060708dc884b33f2477282591fe9) (ReplayFast.packedGroup 6 0xc3cb3c834904564e3c3ac91f90d32481c0fb86d301a65a348fd82ff159e0c44337878326f62a342758a7687071acc27f84fb2d021ab21a4d483061e01ac35996790da613fc39481ed0b4e3d5c68e85a3070620b43268e7d10a64cb421983491e5d1ca618786b300d61ab430184ff0d320b043af87f30e52168c326857b1cfa17b442983d510691ca6187806b0d66195427f8db712ee4b149e98cdd11520aa4b1f84f905fd1ab6547850714f10dbe33786550d2e4c642c1836f2b0d0bd642a82f484e7195c05782730d5a434432388df22211ab634e86ab8a3e0c3c911897a8c7300545b08313160d09ce057851f061e195c4bd922313963ecc8d688bd00260fcc139966088db50548ab425b8c721aac2a58b5d0c72096c581831308b22b445ee86ad0dbd096e31c825b18a21644236471f83da1e045bc46f98d4a0c3c05296371b0d11b66268bdd0bf218e4187825b18a22d742368d8315a24b240f686df0622576430b87bf03e11b7e34d8777259207b486a8307055208fc2e444598dbe047c1618759227e47e43be8459060d1b7e28f80af061e438c0c481b9239118e654f8b5d090e313212dc25b055218e4160913f0dbd18e612d82a916ba0c6431c83070ede1b7e3be86df030630da355c46d186d18e60f6825b055208fc12a85c9153d096e5ae831906761e045ae83190676428c3be81ed227e1dbc1618307023e08fc355869b04b62a7c4ba86388d5708fc0f686ab12ea2a7c1218c4c8d572f74568850b0d551b7e5ae8319226a287a31cc6ad17b9166e18c80af0b361df489f876f058650ac184459ba53e32bc0dc82a9190e0e440ab8d0c88db11b41888b5d0632353c628446da84e166c8a886390dae14646fc8e451886206c603961d05861d648fc8307047e172498981ed17ba4cdc2fe846c8c73166c32c942722a237e22cdd427061e1b5c0c1881b0b3637e4a3196828b37241c1818d6e88e714741518b70858b0b1499187610b360b463db82d088db142c3af87610fc21edc2cd863108e618e423646ad8bf23132355d179180d1a9e3f387708c934ee4250864915fe080a332c12118ee4ca2324c8790401190e00a8ab8885700ec6a143eb89e2266a082c041020a022c034842b050e1ca4926872b23d6056404e84d507ea0faa1a3c34707fa319437c809c8be314447594575886615d22edc1f70a691676af18a268a6b07cc54c44fd9bce2a6a27bcd0b05850b3633282cd0ed244da279c31b2b6913ae2838121095e4b942b044cb8a321dfa24fc5fb0be1121e157847888f701ecb13447983e61d4222dc6510c862952199c6830f7a0cca209cbad06322c6a199c65f174d0b7ea0b83f1282e0b7c640862685bf0ccc16f82e5053a33a4a0b8097265a0f84b3f83ec87c307f40fd803487030be433783028667168c9a194172906161c16f84f305ca0a7467481630b4e0df4a0942df87020ccc35386ad05be43821c0d4170c9a561450584fc823b2f4c08e8ae5095e2bda199c3330c42127a199d4172222025c31183ed0d4a0364063842f002e13dc90d845b11d60ae216fc4f105be13aca2386970c46491478e93430a7e444402f826f085e0a7404b86571c7625dc0ff8e412d5a0f440b142e58dae188c9a184312a66444214ed1010a7a5672117c069011e108c8ed41eb910618aa09ac1f703e62912056c1f314e9002600f851f015a104cb3f922515660e0420b8ab5026a0fcc029858f0dbe0f5400e92452236574c8b385bb09e64c7c14e86ab00a6163c00f86df06b200740048783064a19d4068858d2712176a004c6230c063cbc33c833303ee07ac47882d505ca1a3c00488af00c2288a0f5c1eb045e089e160875f0fc217742ce41eb8b1e17fc11381ea86674f9c3f887df03ee242214ed1972cfe318c935821528923cbc124c66b2c2108be1138b94826b007c8cb858f0dbe1b5c9148134842b0bec6e7420780c2033e00a86790105030602f805908ed020e10a82070cfa0c0c060830f0cb237e43c7864909be033c45680828183081c10a822f04920d644bf80c1053a1a5c060821512fe09241ac8207045e0a7426a80150d0e203c3ee93210cfa0c0c187851d0cb2163c357844b2bd23c64199830f0b52121c830853507c2222470c90691dce04d214ec687101e1f7499088170fae57d438f85fd124a2ca45e689eb17c606f4afe4249840e3772117c51d2bd508562c780c11169081e33e82070606163c18782010429081e0928127002a19642c7867d040e11ec181822f1ef63c641018865002a16a47f38249134e2aea124d07720d2109c817939d03a6165c124422f8cfa163c00a820708f60c0c32c81270a3a362478c8d3b04060a747f3903b045e39aa14ec12721ca020c05f829c840f469406080150b1e19f418184790a3a00b406580cd17a235841038569266911e623c80150996049c7bd81250cb23c642ccc7cd0069132e00a80c10cfa0c0c30886130c2a163c1038a4d042b07dc7f3420788f214741038bd109963322103c125024e19644738855006a22ac10a90f92d125292060c65901821a5c22692b5229a005410388ab07ce57e2103c0c1256a0054226914d1186239c0afc15f16390306060864d0af6081c2da88e71bca0d642548fcb03ee1662103d2ef2a860c3c43b95788183112c8a68c3d0a3a4b14225914d0b1e005410380c10952))) (q (ReplayFast.packedGroup 6 0x8e41fa83fb04ad0dde1128e39020a401c01c82fd1cde1bc41bad1eb1a124012112d00101e63b940829007006e40141128fff06ea0fd41fd940b20050dd6802841d01f23e8c082900705fa1b9c3d487a723ae47ac67582ff81e63b9411cc0dd0139089607c8fa301e63b9480284030bc21b9a082c037200208e47728225020a3ffc07d862700d2401420e840306ea3ff417e80dd05fe4eb42a5837708790dd607c8fa301f63fe404482fd200a0374142819319250bfe8028403083a01a417e84d505fe3de42788d1920050bfe0229005080603e47d180fb1ff218241428dbf1ff9041611280f91f4603ec7fc82391dca4014800803701ba031c02983c705fe0fd41fd9003069a0fac1c48f790902063c793810506ea403217fc22501f63fe411c8ee5200a400420e82fd01ba0bfc7e48c71088d0bfe112803705fa34dc69c83c700a6124c24a848f18fa0bcc329859f1a360e2c718851b2b96158a112d001006e031c06280bf1c720bfc7d1884b04490e3680280dd17860dde3d491d71ca50cfe1fd90030806502c7ff42ff9c72067c802425f9ef2095ea9590028473401401b900101e638e407a8fa3033f125449a8f4e815346a47294037a00a402401b85551f4603e407e8312813f094c12f825705fe3f2201bd009200202a4772819f1f4603e407e8037013e400a01bc0f91c7203f47fc8037200a107c17e80dd067e10f43d38e5723d61e6c129825704710cfe80280c707ea100ca998ffe833f0224034900505fa283c01b9005083e0bf40cf8e3901f63fe41408ff5067e1ea43d391d723d60ddc4ad900286ef401406e80c506ea111c7e48f0704a602821bac3f5080632041a68ffe833f0654802841f05fa0374063819f0f521f2421e83f507f6100c8018fff0a4a4d520cfc03900e206e417e900523ae1bcc7e88e6f1c22052c8038f270216394c088c8cd1ffd00de80681111ff203f47d1806905fa40140cf88250f521e941ba87c50c1600da1bac2fd05d3475c700419f9f46022480282fd141d04460448069200a107c17e80dd018e030c69b8d3905520a1c0888a0f0f4e1e947d191eb0f320cdc63c80f91cae067c7fe8f791c72027c7a780392006044c04e83f5080604f47ff82e91f9e077c45c40a9a0024024054900920060d2c07a8fa3032a03dc7fc8069200a107c17e80dd06ea3fd43bc923886eb03dc07980c51cae09b478340a9a00a107c17e80dd088203d47d18069200a107c17e87a90f4a475c05493b5007902a607b8ff9018e0a1c140900d1fea02a41f68033212502a607b8ff905023fd4143900d01e602a47ad8e56867f0bf480280dd08810c4e1128e38813f38e401c8ff9200a0bf4062809f04a6095c72b82ff9e0e3fd217ed00520020ea480542618786402a11ccf5b1fe908c6466930a8457125470842259fb23fe2106cfa31c7238440a587051e4d01ae3d292008013002403581f5041a1a5411280090592005403584ff159a26dc5698243244607e4a43875f0bd61fcc5378cbd27c90896112820d80d6002410685c7159a1a9c2df422580d613fc9e0820d159a1e0c23c8ae7055216047f78603093d0836035800903eb0c4c3cb400983ea00240358487147107d63b48009844a08e4004806b06ee121c2e3400989fe0a440fa86d305fa01ac129800906de1bea004c06b04620024115843515a500260fa8fb3273e469c0fa806b04a60bf43698d31014e00248a38e1707ce138c1c641f585fa01ac129820d00f62b5413082ff03ea090c57c420d85fa01ac12982ff041a0cfa17fcaa502c50836106806b05fe3cec57c42ff8b2e01aa106c06b15a60bfc18c93a11c0a083466f433f80d62b542cb833e84c30c644db41f580d61a644db82ff03ea271211cc225296e215c388806a844b01ac11c822500f60dd4130423984720984035822506eb219c27f8eb2844b215c243822484c301ac4db848715f108e617e83f500d607cc11c82c10ec620640ddc1bb0d0d08e60f98699055e5aac8c3951d0ebe1d042f58239047a0984132934b00721ce217ec06b0e5a121c17e423180d6094c0fb965b0a0e02b2115cc2f0a0e2ffa069c07b0b2d01ae069806b046208ac24e8375101d12765d78fdd0f7a1a1c47a844389524eaa1fcc189047e50ea1bad13f1fba0b040f68107093908ae069837500d608ac4db437581a601acafa827304622b4c17f82730f5e1a1c9c6940d0e3e206217fcc010a0e30c2118c061136e3f74115c30f09fe166c2c88ad482630c4c22c406b81a61dc4030806b01a60bfc1fc822b0ee21acc27f813106ea4c648a38e890e521ab400a8689088605742a0815f9b06036a098c0d30ee2005417f867509fe034c359806b0ee20fe41159697281a07b47ab8729271a047c32b86970d9e360c47486ad0d12110c73e823109b64f4c42a815f02610fe6afa877085ff034c3b8806b2cf22b3c18c865d0efe1f3417f8b7b00f61ef48b7880d0a9e1ab453986050e521f5c1fc822a8faf503c0b147cd859200523bfc0d30ee259e418c801500f64ea23b8ca7b0a0e2a423b4caad0a0e2ac2396d45d156e2c8a0fdc1fb03fa1cb21c1cbc103990d261c88ead2625034e32a86d301a60d2427f8ea90d2a1a5ca5b8857063211645d743499c561aca069c30f069208aca4186030d664e3c3af87f301a6055c22983828e532a342838a7681a7) (q (ReplayFast.packedGroup 6 0x10e800895b0732400c4b885ac806f3b940018fa3008606a4804803701363d3c71c81411e4e069c7fe808500ca03940448d371a72402c0cf817502ee34ea01bc0371ffe03e600082a08087026c7a780851dca000c7d1814d02fe401c0a481431c723c9c8f7900b073a010c7fe8299066a03e49144043a0020084021806501ca02240ce81b1201221a480685ad05d23a0a0d8d00101ca02242a8819f03aa400c1fd90da833f40342d6870c82ff00dc7ff808501363d3c0018fa31a6e34e46828e3902823c9c6c79228829b000c7d18d370bd20bb207cc1330042402a04dcee500063e8c0d280f90e0a3c9c0208085027a00a4021801b01ca000480080690136400c6d6839d01021b8a04dc0031f4606943828f270082554c7bc813d005e00040a68ffd03320c147fa8295013505360d2813d00520a644228d8b107e19cc36886c281f302140018fa31a6e17a477280371ffe03e4793804115c6000c7d181a51c8e0aec8059001075236b480188651172014c6e741119c7200e41a6900320021b8c6d640f9806e3ffc02e8ae3010a3b940018fa31a6e402c010807b01ce00cc1a69003200201acb3483fb0752202c44a836d16e5039e02e85e905e9037643190031b5a4002054c0971a6e34e419f40a1a552299a042c001006e3ffc150963c80d7042c466405181ca31c404e4037800200dc1ce83b7010a38e201bcee500063e8c69b805100d617a401b406b80063e8c021840301ca31c468440379ffa024c04a80371ef101461898ee500d601447e4900b0b2640042018045068a0d94054878480e31c840aa40438842107c80688692011000e00080031c72010c7a7813f18d63c9a035c00121c9018e20187888087402c0018e3900c6010c8024063800638e40009007029a1fec79340439a0a12548008fff20120e8c7388e52807b0f64772400380e206e40a890071c22010c00181b101aa3ff47bc8d371a72124424b93f1006d000e03881b902a2401c115800302963c9c708810b000234dc69c820d0cf61244ae0803d1dca024402a88a92b4e13045338afa807b2e0401e404380e206e40a8900704562e040a58f271c2205ac772803da002042c466806b1ffe348c1ba878c800701c40dc8151200e08ac804819502963c9c708810b01ce018c0008d371a72194432280031dca022401c804305c60aec7fe88cd1ffe01ac8008b81014200f47bc80931f320fa404d892b200a0964413403da0120654073803c814309fc8ed91d71a4500f60ab803c81370224125909304a6403404d829323c101ae08588cd2611010e0018ee500e206e40a89007045640240ca814b1e4e384408580e71976554c8008b81046200f60888f791ffa00e4044900900c60d1c691900323ae38d48ed8ff5050a0a4c7fc82692019000e03881b902a2401c1159009032a052c7938e110216039c0318003036206ac7bc8b812002022c7fe8055012234dc69c817f02fa00dc0f3803506861b8c1ca91d723b60a141498ff91a76403201bc3051fe9000e02a809104563844085820d05c60aec17a8ffd02d604a41a1900117023de4240808b26160e548eb8e3523b63fd41499093201900060008ee501ee3fe4001900901f23e8c8028555083e0bf401b8ee30e6d00de0008ee500d603dc7fc80f30006402407c8fa3032a40142aa803701ba030c0e281c306723ff4171820c8003000c80480f91f4640142aa841f05fa03740448257087a1e9c3d287ab23d61cd40e2809d0002010c01c803d1f9238e40e08ff90556028207cc0f901fa58f207ac4032bc23422035d0050006402407a8fa30aaa03cc06e8f4f1c22368439986f300d500361e3932a800740140068fff0006067c71c962f0dde08968d48e532001000e001819fa00200347ff80f31dca011480284031ca61e348f582fe800700347ff8037200a400420e819f022a125469f900705c620e47fe80031dc9067e0068fff200a400406380c3018a38443f18ee508060e32006d005001a027e20e900080d738e417e8fd11dca03dcb1e400d806e4014061806b013e401c24a90011e9e067c0068e3901da47d47d190fd0ad232c47bc92510a7a0e82006c19f20020bf406e80c301f603e47fc8fa3032200341438281201a3fd4360915a833f341401b8e3902823c9c08788cc813f01ac25480370c8a194425180370c8a194417181152c5501ae06380c5017e01ac7d180f910960c4a035cffd00d638e4029809f020b3414803409f80d638e407d8ff906720a140c980031dca022401b82fd200a030c05f855d013e05340a38f271e9e1c14800885500d20d0c3d0409f81122124340406b8326000c77282fd200a00e407690070aba39bc37a87350db1000e17e900501ba03cc07b80f51c723fe47d18339032603b4803809f000601aa076c19f2001027e2ae81511a7a39ba01bc0371dca03dc112963c80d7018c076806a806f0414803900506ee3ffc01b8839200100de12b80bf018e00dc06282391f46212c7fc82251c720bf404f437784ae02fc0638037018a08e47d1884b1ff2089471c82fd06ee027e04f8c9a86ef02fc0638037018a08e47d1884b044a38e408290071a6e34e40a4814f1e4e042c24d849918fa0cfe4958e5684af00dc80283f5067d08e61128e3900720414803803705fa40142ae8e6f02a21bc437a91eb0e6a3c3c7bc83771ffe) (ReplayFast.packedGroup 6 0x3c801834b004a40142aa80ef084a0fdc21e87a923ae1392003c39d004a40142aa80ef032a000c1e38007202900960079003004a106c8024025804a401c01c82611c72004401b8ee480734024021900d000200e47fe803d00a20114147893103663d3c0129007000640142ae8073200101460349000808b00e47fe8025200e064c0079003011e1e6439780030089010e01c8ffd05260094803900100d240140c9800f2006023c0018cd8807b03bc8024039804a401c0068f27000640142ae8039085638e201cc025200e4014000900900223b9404887b3201a00dc800800f20060d2c805923b23ae1ea46364037873a1d2a012d009006e009400886e30e963b92012d0092002003c801800d004a3c9a01bd001001e400c0068f27073a009624a895b1e9e43fc7dd400fa00a003c7ff8003006e1bbcb1780251c7100de00782251ffd0096008803c801f00440078ee480234014072800d1e4e01040018025200e00dc7ff83b308d2342403186fd0022497a01bc025200e40140068f27008240041d3841d00a20fd41fd9003069a56148029001083a401c0018001201215446a182a11c710096802800d1e4e01040129001006e34147ff4037883a100c1cf8050804b40140068f270082000c71c8cf51ffe1b8c01f83fb004a400a007c00f001a4204000805908120d341c78097252200dc133932d07c222a42d140378812502a007c00108124a44187800f244226bc261847d16e1003e800805908120004948834d001a3c9c001839d078e130471c900520160e3c01d80eb083a291c03c8007001e1bbc3d48101235200e40218f4f092a4cb2012c34d012e000c0008089004a0e741e390011c722e84802900b01d63f4420e80070dde1ea48d48395073200442d6803908623d3c24a900900da3e8c0358726804b401401280371c7100960728025200210740068f2700820d3400191f500f21cac37786f10dee46a48f587ad072a004401c8f4f092a40240368fa300aa3de40cd9353013a13541fa951680db15540364055869a400401280e500060034793804100f21bdc3d6841d0dde46a41ca801100723d3c0d58495201201a404480970002015421880db00d70acc13f83371ff90156800841d00060034793804101ca01e437791a9073216b48054039800647d487e841d196236747bc90091ad60faa01bc0011119009680083a7020a1b8a006cd391a6e00940068ee50002015401b800d1dca00940be8d371a72253201bcdf901610036012854b00d63ffc0068e39006e3e8c01c8f79021a401403683bf119a401a036c0df00063f4405486f51b56402201cc0371f46003471c80250a96000c78787330de61b8c7e84037801a38e401c806b1ffe0094001816512ce401408886e3007e0fd41fd83f12005003601b9005004a01ac7ff806d00020034803854b000640041d3841d00e61fec7a7407383223684042872e80db0394802406b80d6037c07080371c7101ae012854b000201ac98a900520020e7420e80f480d7000c71c8cf5200900fe7e880df1a890096035900701364014012855d13fa3e8a012c06d1ffe401401f80731e9e027c012407380ba042c094402580e640040128197028100960359007200a026c1ce80032206021437780dd004a38e206ecc6f00e701ac803900501360e7400180011f4601cc3fd90011e9e10740c880850f4a31b2042d1a923860e5400891fe80e738e48028fa300e640240368fff01360e7405480851dc902a6077800300723f4437886f523d61cd404e92711e1e0fd412f40859c7201ac8039005000605ac7bc818f19ee1cd48fa900080e700fc0398f4f021601b4b348ffe80e701ac0958521094901b60368fa318de000404d806b06b201b47d180731e9e40140018e39010a58ba036c35900d6026c000806d1e9e01ce3fd83ca80db0644802806b200e000c67b873123d63424772816b215a3de2003d00b1c72000c8eb86f31fa201e477280072c7a373c40285ad05364922035d005000201cc036800300d63ffcb1786f50e6a3e8c0778cf51dca05ac7bc818f03861554076900880d73e8c054806b1e9d02a604d9001078e24d471c4073a00a026c1ce80a91ffe0f1c8028e3901d64004001817302ca3b947bc80391fa21bbc378807323d6027493883f52006233403581011e9e065c21481592a464022054c0a918de38e2054c00302e602a204dd055013502a667a8ee48137026c01f84d28137401c01f880b13e502160b286ef1a023de2022ccf7200900fe800809b007e401c802845d000634dc1d3844b0286042c07c855d0aa23e8c80491ef02e61c1c24d8e391dca21440228039010a3ffc06e900301ce02a20a1c44b007e401c80283a701363d3c25284a30a4219ec33981431c7247bc7d1855d036e2e6456083270599050e00191f5126a43f47d18cb1028305947bc40f9807e401c80283a70136000c4eb40459ca601142018aca813700fc1e880f91d5500fe260803e80db31ac71c403fa00a026c80284811ffe050422e800300024c5471c803f2c5e1bc43c3806d200105061cf9000813712047ff811f07fe10048924085875e0d2c2118f6d1fa1000e0019004806f31bc7d14003806e000c7d1800102e63c9c0428e3902823d3c0d281cd006e000c7d181731e4e021471c814f200e05e40bd8d371a723352042c3d9006d))))) (q (q (q (ReplayFast.packedGroup 6 0x46b434b89790036439c38e803121f2036406381a30026334c55592371301052633b8a3082870c3c2a2414188aa128a095c2730dd904a618781f0822717e42024111879e546a086c09d0205042e2fb82ce820b01ec3de4103962a040c46c83190f2e295c22c86e90dbd040e46c8b150632040c5cf85630cba01eca88941f29aa07b411f82a904aa172452b410391b22c5418c86ff11b22c5418c8459061e2db47d98b8681fb1b4c12480fc8203181431940fd85f2291c10e8001002a4154b238af681f70a8c0b140f98be2316a071c44b15b901260fc857f0bf6090c16091292bda1d7c3ac80490bd61fcc8fc826314de17bc2f9830701c60ff414984270332478a07ac8e125fe3c7a078c8bd167903be33790c681db07dc1578deb0a5503ae51389b914b60b0a073c3030abd0396226834e816327544ee83d713a1027636b809d01624c7a070ca0717de12cc5c640dfa2c603769eb85a2816b17ec5f940b1a73214cc0b180031b3502a62c0849e813b027432b86d7015215ac31592450162446c13786af0e2a464c172801281631b5c922862b04e6446a054c09d0cae1b5c72c856711ca18ac3118097176234ec13792348147250c48685052591027636b809d242618ac07e85a30c8e15aca418ea91a61027e331937c813b0c0ca1381830cae17a40c185a31eae1904323829b0cae1b5c42f8e1906a606a4109861e813719eca7640858cae515203fc1f703e62a6a020c1f7008101f606b80c7019a1ec203cc1bf12ae55ca039c6cf0c5101b6367862a80d708440004069ab4658f2023c51f061e02bc1fc89748087011c598804314e6002422c956f0dbd011e598831917f6010c5398047062256c4366891d194a2e42033c9551765018e2ee968480ab1b4c124404797f200545988bf717f201ec004804717f64f2ca0f80518bca0112023c04716622fe403d87830d9e57645fa83110cbe524ca6a404796622fe4301804517f6010c539891d158d011618c8b7a80872cc42438bf6808307cc4ce403f969e30ec2438a90801b003402080012b3e370c03d825b0b62000c1168e62801b010401e80032c7a489c021813b0082000cb1e8e6b09be370c01e800d0002019c571867b0cae0e74817808d0512236c47d8e47040a0a642f4926d24923ed4798906d1dfe49e40a58a0f007e41d43758bcb06d5010e020800d0cf6236c179400d873a000c0208dc300860004b1e800d012e00848348095205e024477f80190056000c26f803d03da188418b906d03fe0fec1878f1d122213fc2f392c88087025c010906901223bfc43d83fb20d9010601e8003073a076402085a900fe0b245d0804301260254048809700423bfc735902f20d241847c780df29f2108c3c891d721fa20ac7af82e720a2066471a40438cae01042c1803d03b201fc00184df2cf60ee2020c03d276e4a2c06581d906d6444401e93b72516032c0ec916d252625cc534805700b60354062967503063fbc0e69240807b000c2d385a31eae0df401e80411b9e28bc09c81e48083567c181403d8b46161c7ab80032b3e087410a403b860629a201cc095012200844c28915254e252469083d70ffe40ca01bc5331cb1000e01b85a70b460df41e38e7321ce000c454810b022635b2001c0370052000a01bc03700fa370c66680fb0c561b3cb4e40378382189a012c01500230bec003c25b1572001a007c029005e2af2006cddf0ae1001ea9c90508007169c2d1837d054202fc454400185fa001c7d180111dca4014000800301d60092001c00f200640044ad92570dee001c7d180111dca00040068f2700061e7c012c7091c710006012800d1e4e3d3c081800f200640041a5842300d2001c7d1808f00721c6464b91eb1fae0f7c000900909c23de40b38ee50082027407180a30db63fe412981cf048254ec7fa4001804a00e438c91eb006e00ec0008f788077001c7d1800d1e4e024c0b388691dca3fe402080e3013900060038fa3035200044988ff5060a3ff41538cc6806f400400790030696108c7a7802500760e6c01c8719192e0f7c2c08fd712b60e7401b8001201a16cc2f18b091f9200f426e8f78807b01a40079003011e003479381030696011c36d800d1e4e011c8f580071f46059c77281ef014500e6007900320023d3c012803b12b60e741a58423006e0034793810300d2023c00180012ce63674658964d059240247bc8ffd16123f24023803907be1e7436e81d324663fd201cc00101261ecc0078038807700347938103001e400c1a58423000600043c68791192e43f41ef96731b3a32c4b2682c920123de47fe80930f6600e69199306806f3d3c800800f2006003479380031c7200ec371803712b500967a78025200900de3c8925721fa1bdc05a8f68804b0fd40068f270206003c8019001069601a40038fa3011e000c00083fb07ee3b947ff929102ce3de40cb802501d603c471c8ff918aa09ac13890071fea3f2488181d319e100960cb800d1e4e040c80080071f46003c80180250e32472c8d8822f02b209fc270900903521f8c219900d050e0a347fc826b1fe900960cb800d1e4e000c7b44007800600940ca900501de15540e18733000e00447729001006e1d2c3714037801e400c1a591d709ca4012003d001073a00948028195001e400c001834b006e3ffc003900709ca1e4439a8cf6806f) (ReplayFast.packedGroup 6 0x19ec32c89272329012e187844b0d3e1c6c245805300d900ee093830f256619ec22586590096017401d81e3114900ee04a804b232a00ec07c83031075017604a804b232a00ec187867b0cb2050423f86af00ba1a2c41d405d861e012c04a91950b1200cc2b2404b80760c3c036805d0ade0b243a3877b0e76012c03281e100660d0c23b816b0eda1c9441581090e321b6c0e881d30e9248f43a941e189be1a5c34e844b03c207ec879801305b236c405e862883f719ec2de41e189be19ec25386970c8e19ec879801305b24eb42e5405d8cf6112c24084a280770c3c9598173012a19ec2258659027200ec240805d00da05e463e838b006a069e946897482f31a5c0c6834d1e6500ee09c830f256605cc07c8095089619648cf8127092a01b40bc803b031a1124745830306ce173483486e9020655e4451418d89be482c009403b861e01b42b78173012a19ec32c818d015e2b7c31787470ef600ec38d418d8a3a04ec187827d1f3248a40c34179824e147409c8173012a19ec22586590d2e06841ee84f511c651bc0b5928d1a4105ce119851d061e03e45b8414989be45ac04040f9898619ec062869d2231039e161875f224a1f8426240c5861e147491140a38f2a10c4062409581460254a4f40a3812a039c75580a281cf0254a9240a3812a0af415d864f0c9619ec187844b0cb214741c9818d01420c0c05140abaa02449204ac64b061e025407384832445025605582bb057a025404880350c9628d452683690e96193c33d830f0cb20c0c28e80a3814615946e740a38e9e07ec2e040958146112c04a84bf195207846cf409581f2052470e80190129052615d830f08ee02ac10140f9861e11f405184810315025615e864b061e28d4064830311da0252055c2bb061e0302051c2bb014603e426184c11f420c3c06080ab08ee016c21b40f988963492062c2bb057a1662051c0a30c96449a051c64b061e250418780a32a862152051c2bb005a0894327864b061e196411580c502e6028c06a813b0352069c7fb82ed02921052062c6a5044a0c3c22580f902f2059c051c1cd24520314051422b8d4a0aec187844b0455089615e82bb061e550c1128034845711dc0b9816701f1089635282252b960c0a112c2bb005a1a9407182bd0c9619ec112836d146a12046e942258d4a54141814205837a1d720fdcd3b04ed05fe2fe86de81f35964b33953c81cf19ec22584c32d6605fa036c74b1452020201dc593020500e609c82bd005e19ec0738da6803300e479680f92a663a6c367862b0032057c07b86cf1e5a19d40f387bf042600e407c806d0f06168c2c3835103f657241c2803a83f7443496b965c80db1efc79686950cae017c2cf806d2cf6204c51a916281f319d407c889f1e5a00e400c85a70f2a08ac0af87bf0d9e084c34a865703f636dc116806d03ce03dcb2e834f125507ee79686cf061e204c2d280a5040903e66c1878301f207ec36788671c3a0b6c16b89ce83f700642d381391e5a00e40fd821312aa0c0c11241fb8cea195c14e96d10f2a0b8c0fd42258032084c2ca81ed00721e0c34a8e9b044a01ec11583e1149e08b400482ca845b112c1c9812708cd08ae2c28356844b1654a8092c90ada2dca07cc21b25161cfa051cff704f100e600c815f1e5a084c45e806d01ee32fc1bf803907e64baa01cc4530a7a03e41d640198d2a00e435580bf003200ac6c1821301024ac415c8f570436091201cc0970d9e18ac3118611007202fc1c189892469025e419830f2a8500e695380ff012e00845ed8038804303fc010810703da463432f80a2812b008404a80931011085603d868684274dbc181800c822319ec32b81111b86160ca40800f029e003442782d505b20b7406484f9094a317c90a420d8afa17442084205853e09e20ffc5071aa907ce28581f70bfa0d8416241f189fe121400441ef82424c920f3c845123d079655c8a2483b31a34a3985fd1799075622680231dce13ea0e7c52d07c50716368853911ae231a0e1c86d01b645dc36241c18d9a06fe15a86190c4906de1af86648363431c369863f224d06ae5eb8c1f188e2f9c62541a58586047c74a806e82bf3cb43df815e833f01ec341419b8cae0c3c3678e2a832f163c0fb82011fd5064e0fb82c70f9e0b443b040b1816227720c8d0d525921a6c15481ed0eee1adc13b40b18162180ca4181928163065c187819700ce02c406889e1137a0c6408185f7032619547d989d50336275c6fc8aab0e3a45441538701196a0644a1e87950ff9066e28085232b11065e05881030afe127c4c940b18326066c05889930bf64b2a058c193032e0274369819f18b24c64254835913c2275c0c9836304e6275405895c9078a274a0cfc19713c2064c36989db06c609cc4ea8be713a1065e0c98851032e264c62d8ac705f1065e0c98197033702744eb80090a1246fc4e841978bf61e0c2db89da8327277c0c9819701a2040c4f081998bee2fca0cbc9df00c2058c3c189db0cbe46342fd85f9132609cc4e84193832602740b1800912fe264c24389bc8327277cafa8102832302bc28f86150c260d244cb86611a75063e25c84b3008505feae586a518c1006e18c8458801f006c007417b8d2e11b20bcc1a715c1044e282811282ef12e4aaf41598a0635620a7c58b11ed05362888aa881ff03fc004414b82ce)) (q (ReplayFast.packedGroup 6 0x3b6c781855502ca2592062c0c50112034c04680e31f623264578830f2b1a051a062c0e315e2506ca4a814122b604e4071949515e2034c045808f01123b5476b8ecd0d6a024c062414195e25052071caf101a6022c044866d01c6030c06b81af035206cc1758cb903023b247628ecf2192132498a8dcd126a3b4a071caf101a60504ace866d0caa023c044808d19463bbc175915524a213bc017865301c61524366829e81c70224047808d1dde03642198e3f01c61afa0a0cb270a9210bc97540e39b2e086c77440d382821db406985131d51034e07186cd02821db40578149224e0024045808d02ce034c942890282cf022c046928511fd052607186cd02821db4045808f029224ec41e8775224e1f0427489208293038c0a080af148e1b34334808b011e0234aa4829f1f0d038e1878fb302821db436991270116023c07180c5929e031449940e3861e3ecc0a0876d0da6449c00480af02ca05240718903103e17e44a241658116023c04688bb126e010c88f830a829347e441e41479f3219543368fb9094e2edc06b8f64828305c40a040bd8a3202f40a0c11b1d5104e6a0a943f22a9046e0478089011a1a5c3b681391932046c65141398eda462c34b80af027231a4128801301b21e5209cc76d22fa023c0468ccb1aae2abc91b8d5a817b1b540478089011a02f43b6921f1932355c0b39237263d049626886d523ee239472c40bd898e582c09280bd0116023409c96bd10fd04e628c86d52b9605d42bc412581120234420883d0ee617ac131809d10c1046ea1f817a82133c0448587f681f302744b540eb8112023478091d504c5038e045808f0f8633f2069c08f011603163e184e8817b04848de40ab8bf2260a050c96b1e02260a04ac8b311aa14b445d4081840e2a32036cdd10a9a4e52029c0d30029005e015830f08961474029808122f2005c33b89532cb2129a00bc97f089602041c980530a3a0c3c0c480af002e00c41ac818522f2024c0158301002a54f45ef825b2a02187c04a8ced1ac608840364081889602f418780310a3a014c56d80810142047c049897f00562504180801501560cbc55c904d1cbe0f0c82840bd92fe00ac1978481061e00c428e805308962b6c040809312fe00ac1808b710ac6190c8228e5f07764142055c0b116362eb45cb84f3159102068f7808101e6061a050c09312fe00ac180801515721562049c0c50d3a5722029c05302d6049428e897f006200ac187844b0cb2024c15b811b262a0be46098b71002a0be426f8dcf014219dc1b3832f15724142049c05302d60c3c13e8127024a024c02e803504f200ac91980ab0da600c428e8b71149902ae893817b0025019600e80c080a700ac4bf8031061e019428e9179061e025402980af21c62dac5ef932f2625025628e95cb00620c3c5b840538a3a112c1c9917900620c3c1c5805329c22dac1de40658a3a572c00a830122f2112c1c983592aa6007c1ed83711ac601940c58bdf0346441419a81e50ac501b62d6964b0355019604c81670e9622bc05889ed14221424203405f90fa265202ed25904f900c61878031128206c402e8eab06f21304015844b2bfe25fc08f801516ae286457e8c3109e6312a02ec1b109821dac225805900ba57fc08f87eb015501761878f590d9e1304462811f00b23aac01583010ed604941e9813d002e05941978ab91f563d54826814701d501660158014809701ac453403b85f6096c64a806b15ad00c601586950ed61a5c34f93cf2a2e0cbc009402b8896025407c802b00621dac2608eab06d200ec34b83f10026016433d916d2c46017c33d804a80b3017c33d92d1009704e40bc82db05dd00ee015865902e600c4755867b0896257a018c659089619ec04a8173005600c407c803b06ce255438d403b949a26ea018c51d0062196433d802b0896077c0b994e1040500c601581730cf6112c323869f0062113c02c955d091500c6015844b0d3e05cc4aa84df0062557416c9557091500c6015844b0d3e02540b9803b0062255401986970c8e1a5433d830f0b9634bc8498daf04f245e42458ee7105e06342de403b88961a7ca7086470cb2012c02c90f9244a00ec25f8a130291016634b86470cf6031c58484df089e0b6416e82f080971a7c323867b089615bc245803b2aba113a01dc6970d2a19ec87c92251aee4fec2de8955031900ae0b980950cf6112c32c804b005625fc01d402b805602444f186a10ca500ee025803b1d560da4225837b00b2049407c867b0cb200d402e929503c60c0c40184de80bb112c01d84c1262e03e404a867b2c4600ec3b58eab2816112c1bd836900b2049401a84c101f2025433d865902760174946867b29da46742e4405d82f2004cb5c87fa80b31304840404b807613043b580950cf6112c96882a50272012c323869704f65674009818d22d61fea025c03b0896196478c80e302e6210a01dc03b08960e4c28e830f009602540b980f90896196402e827d0e960164032869d248e0e441c540659fd21aba02ec30f02e6196402e874b1dce019435784df017a0b640094065809605cc02c80950896196434e9247015e0e2a02ec04b1a420a5412e40538cfe0e4a025c03b02e6025433d844b0cb2014c1ed804b232a069c2c6404b807605cc07c804a80a700ec2258393007605cc07c809500a6012e1b3804a80a7) (q (ReplayFast.packedGroup 6 0x175c05c839d1aa23a742618bf1018b027460c8a09168e02f60de812101761c848da40bb82424b9205cca09097a12e46159399183102ce0fb845d12a202e4059869909fe00240928a0929ba58345c740b9985657d405bd57b141102ceacf8b8f06be17740c9812114110286625852d1861025604e8d62812717e4964408f806e2732024c005009102262fe92c8806f0254047830f012600dc28f80890d9e0282044c08f0112024c04a8037014710ecb38878b0c45024e04a830f01121b5c28c8a65012627b405796711b6614dc050c59b144d024e511808f14320224503850507ae523ca2b408f812a023c13989ec811f0224503809d1422140404a8a2310de17e41eb8821103e1f04187847313f611140ac859d0f06006412d8667137102260478a190112289c04980a1023e0b0c3ac91f914464dcc4bf8157061a268a050c52d1422143c011835906f20dfc05889ed158625fc21c850907aa268c99886010f46201a049c08f1432024c13980959346121c51140938a260224513808f143227b451180930336268a049c089144e14b400485f90d361ddc273408f8112289c2c7808f0a5a00da047c089144e023c049950b0129024e0448a27011e1134288869902ba024c4718a2308a202564bf89a28127022429e8a26811f288c0448a270a5a00242c785f70d361d8c3bb92c9058607b45c4808d823e011a044c3190f2e268c044845913d9022604485f91445022618c87971346022c28580890cb227ea045c3190dbd02262848a11061e1e3a01bc9ed1432288c044803713f5022650c8a230bee28444f685090d361d8c2bf801717120b1c645811f06b20d7414589de806f07dc370402fa0522c6a002d1d3005e0234002808b002900be0178037011a243c002801500c2014c4ae888b01d20222046c109005d00de0178005002a01840498f010fe220443ef81050d0e4c842548359274a023401b8933096a21ca046c08f011a00249444093800a00bc049805311162574030809523a61a1a04ac005002a12b40444093800a00548e8880f0117041401b8986811300ac494402f800a024c00a80890116023401780a1130d02260178005002a018404487f1102204140cf868712de197c35f80a309520014a07860d11fa12c44994089800a024c00a802f01121afc045808d012a028c4b780a1820a028440740a3800a00542c18f570b860014030808f011a46ac8198f89287a0b7a04ac005002a00bc04486bf012a25bc051880f0209028e049808b011a02863b7830a812b001433e87d68113023c04685810bea17cc4b785fb0bf2224c1398916810f027400c402fa3a6001403086870886001433e808b011a00bc04383031f01021e002801500c21a1c25480950d460282017c005002a19d491e8087005e035419487ba805f3e6491e82511fee00bca9382f6810f48f40438005002a067c32f86bf0112093471f80a32836508a051c08b011e0bac7ba8f7d04d6088c7c54089800a00540cf865f0d7e022c04780d9052a18740518f751f16088c7be4087800a00540cf865f0d7e19d4043808903b648f4acc91ab212631a413680d501b21eec17580a3a852508a044c6cf011102867cc800f0ec902260028015033e197c35f86950116023c044808d0c3602546738ecb1f0e33bc8b283f2812b001400a80610d0e12a433a8094810f001400a819f0cbe1afc0308687095219d435291d92356021c04acf991ea631ea043c6a9000a00540cf865f0d7e19d434a80870116023c044808d1d963e1c02b840b01462b7a01bc00500c21a1c25480368127001400a8093013a22fc36b854b000a022c04788c901d63c0443a87f10fea046c89388110f8222c408284e90129024e45d91d3109a001425d90d30d0e01ec44b4005800a024c059874d0fda027405040b3800a02cc4478093119e022404e930f12d502ce002883d0ee61fcc059891304e60282059c005012620f48fc8017125a142c40f85fd01f1024e00288cf0166223c4b0808b011a20f48de91290ede047c0f6877d1316024a055c923025d024e489850901564372002c0bd01720014049808b011a02ec18583190ede1df419d929f055e02dc44040bb81160234b5e88928173024c0598874816f06f442040b381160234b5e40058126195434a86690d9a0314aa380050166512495d88e9016e143494340b78656021c06d808b011a3ec47c080f301ee0b6411440b381c644840028093018a034c7d895470d9a19a434a8655011602340eb93572a4a36347b780b3280e5a3c87940b3811a022c7d8954703ae4d5c7c191210cd21a5432a83d91bfe02340458f81016602ec05b80b9280e43cc16b8f850ab650e4786921681c7001404980c501a63ec4aa386690d2a195404381b50a7a5524a0290f3014e2d94b4740d38d9a19a447440058d9a19a404988e9018a034caa38093000a13c40d7870e800b551c36686690d2a1954044808d2892525495d81ad0c060cb47b28eed1c920b4c76386530af61c3c715816d02d2001476c813f1082127c43540c581261b34334808b011e023406288e91f0d031604980c501a71b3434a865502de05c435740c58d9a19a40478089011a23a47774093811e022404680d315e2038c0628eef05d6024ca2492bb1dd6549a049caf101a603141758f9901c6023c0448f050cda024c253845712f2) (ReplayFast.packedGroup 6 0x316a034c54712d23fea02fc58101d5016e0738087002a19cc36782f90d1e016c3c1825b00960004796809d01020d6402f81dd0076002432b80691b9e08448cb81e703da36dc2cf8ae501264bdc4d480f7023e5972073c087002a19cc36782f90d1e016c3c1825b013a000401d8211023902062d392b1222236dc45480570c8257bc02d8783010e1b3c17c82350d1e56949e98080812757bc36781c280bf1b3c339800300be2284315405f8d2a195c2d391110c9a54b202dcc5d0d9e1e0c6d1404da32e18aa01dc05f1e5a5b4474d809d0032005402f95d52a52540401d92cb112100ee339844b013a006402d95d5007638b42408a2c8077112caff809d00320bec00a805f0ce61a5422586570f06258c049805b1e5a5b44367803b009a125407386c7026e330a026c10517be446c72b403b809a5b3401d40e7892a155c09e405b889619cc34a865703be36dc02d88990725024e22586730cae3f1c02d815a8103005401d405f8d2a1b3c695837f013a0064796908f0c1a017cad2817d0e2d016e02d86952a3d013e8ba800f801e1b5c03d86870952013c977824e809f039c084804f00f61ef4040800f013a1a1c2548323012604bca62813316ea1ba45d583e5136904ce2588bbb181a1fe48c8412f80f6033a084c04f001e027403d86870f7a040c25e8a1a81cf0204007807b0d0e12a40738e590a6258640848d9b08ca0274929802d1749039e6cd86d70a2a26ac8bc4081809e003c04e86d7033e197c316807b0d0e1ef46228c4f0bee02041ce843f006e24bc2b781c706b253ac28292ac8103067c32f807b0d0e1ef45d384b10b2e30240158aa0809f003c04e807b0d0e12a40cf865f0c5a14b4b0982470a664c6c0688ebd10b612f4465845f19064ab2007c081033e197c03d86870f7a003c61c84bb1441003e03d868709520204007867d0222058a007c0e7005601ec34384a9033e197c3de804f096e04bc0078aa100a63112097c10300a6297a027cc3300a62a4a007c44b0cb20a94968814f001e04ec02780cd256a1522027c44b009e2c4c1e440e780f61a1c3de853a810301ec34384a9033e197c00c8081001204bc0738c2d15d630d2097c009003201ec34384a9033e197c33e84ad01ce51b45758c0481cf184462f85c528620b9c9684081803201ec34384a9089600ac04084b7097603443b58eab2bfe12241ac811f2756039a040c02b0032067c097865f01022a2c6168c5f06221e5a040c053010104be00c807b0d0e067c32f812f005604cc5a48053148504ce25d89c9040e271a097c07b03750016002870a824b0014649411b97c2090c5364105915e023a041c1f70b1e034403d875b0106203c19940838cf2163c068807b0eb6203c082821501061062084c2171ba903e662b821a81e7114c04240ef9482568453f40e38b1e038c10081f701de1ac407180370bba0e74079819681df1ac401b81090b9e03e407181f71e2e03ba084c0f90212038c2c78b41150607e410082af1fbd042635885dd006d03e662d86690d2a195462f861128624d3a079cfed11060eac71940efa132308c9de8a8481c74e640e086b1061e25fc79680ef0f7e038a077c58f25ba1b3433481c3102603a609480a50b55038e05b86690d22002425486cd01c6010c4f88b2f02461582071c03701c602dc33486910952034a071c0b70cd21b344ff80e3016e00dc0ff85cf0f06280a069c1f7036d02ce0fc8462806f02dc059803701a2567c60f878304b60d0461340378d9e1a5404e8037171a2c445c294830c2e2e2ca0c80d313aa06f40748de30a121a145b440e98bf217ec5b48a531a560fbc1bf827481a72e1433486cf16ee13ac05840378ce6034cacf8b4501d200da075c5fb136503a604e8c170d9e13ac1518bee81c730545a18bed09d62812069c09d062e25244a38939120a19a486385f910b2372c48c40c58d9e06fa05cca4703d2424c15a8624816702e405980d116d2041c04e81ed170a142496485f9171502ce06280d30eae027449e8bbf00c2005460e8d830bf246340598b5081a7031406981ed020e2efc6089509182224f40308c1d0bf2463491f865f095212b460d8be90b6a563a069c2c10ec62064069881d17a9034e0628061002a503425d8213140103164929578817302e4068876b0b22005403080d30012031407184ad247e03a454085fb183903a602995d681c729c40298be881a7360c33a851f258a234c3648537039e036a062cc1100a629fa05cc51f0172323c2078f2d285102e61398b1114a6121c5c540b3898204ca049cb47012630ac05c8b8f018a02cc61040c5800a024c615866f01722e3c4a584cf141252345f88c19024212bc0de80bb0e421df43e98153177a0cf403c9573270a0674142841f0f9502de0498c2b0172567c5c740b3816603bc5f840938126308433e8951013a03ec00480b717e1024e04980531511024e03080c5184209cc0628c21020e07b406994c5178e024c61440d3817200c45c740c583ee02cc8f98bf100562bba05cc0b9018a30ac2ef8687101e1f740698c2103ee038a069c0c5073a058a062c0d317e2031407440d3968e034c0748a0900ee19ac05c8e4d099a2f1c60c8177037a1f5439195d102a903a661080d30166541c5f840d381a630840fb80d3184230942eb82c10ebe1f84071d0991851034e5048077184a)))) (q (q (ReplayFast.packedGroup 6 0x31fc932959b0dc21df43e9831f063a107c03c812480bf003400386928097014c01a8ba7158a2e4c02c8103162e012c00b831b006a29640fc82050161012e01a8ac500b2040c0298ba716fa00d40fb889b174500d6025805f006a16a4006830f000e040c0348c9d1c161ba403ec51f0b3501a60068007020617440258663006a07dc57586331631012e006804b00a62eac01a80e680bf00340038053006a040c02f820d14be198c0fb807d00d218ca03ec1f72146297a034c603001a1b4ca49405f806a28ec02c820d02050166003800c80a7003400380d0806b003401a804b800e040a01ac699240d0036006804b021a163c01a80148097014c081804b002a0032029c00d002a003c408806900a6200432d8015001e203c89f81a480a70034029858f00be002402c800c80d3003400a800f101e163c03086e90fb20024067871316dd01368c281b90099017e08180d1001a3f6c52f404d8632292201ac083020500be98d8012801b00d452e800d0006158a006c02f171a013404e8b970a0200d452e830f02c609cc0068a3302110136068803514ba2c6c209804d08b22dca026c0d108262c6c081803514ba00bc5c6850502fd012e0438162806b2c6c01a80d1009500d601a8b1b010e012e2098796806b00bc5c68563193e02745cb8501251e2ea2017c03514ba012c08181f9058244fc3be80d1005e2eb2025c03514ba02740b187830d9e00ec12d8ba90ce6002402f4035806a2dcc34b8513061e2dc402585730205012e5b98b2d0a1225045cb4035806a158c47c8cd700560f4c409812a806b23e40b1851101a21b3c00180f10cea05846ae8b90805b00a400984cb180100a607589f5008606f40148a7501ee5472014c9f5008606f401480430012004c6008bff29b6378a014c013164e3002012c0870029004e0098014803f083c5aa4013801e203c009801f010e00243ec8dc52af6009402985f7134100964ce85fb142d007e6c18013061e550c0af8f2d0f7e0adc07440198eaa1f62009c015001e203c0098d8311a619cc29b809d0a321a5418781291bf24b7440d87db01b61284052925a802714b426b92ef120220cc3ec400b8a2e14b49a087e31b6643aa003c00b000e1b4c00980c90186007a009c02500160c5400381dd00b6027432b80130a220a441b784f90b0e0062012c3150da6567c00381dd00b601349cf80132cfe1a5c07292ab1a51007e31591970f61004e00586d3013a3102005c00700b64e7c369967f246a0c54337886722320774264800b00264c0c79740138cae0b7462e82d91e2643e408b400b803e459472a88bd1b69001e005864100021b4c34782f9061e0274aa180068017575413985a322221b4c293865709c619b470e834f2436443497e82f90002129cb33818d0015004604e95d50012010c00885a3222207b41ac80fd058219bc3b0913b0f6e12a47a1833115e227fa008c30f013a550c04e80fd0002001e9fd8585148e0f8401a80c10b4d000e00a8001148e0bec08c825b043a012c001832f17921b3c339809300d2193422b845507c2168a001c2fb043a005488080068003291c32b8003001a004406480d501ae06cc0da853f2832004c0128029002a2ae417d821900024144016858301ba1182016c61f04b616bc82940298cae045c04d858304350096369866d1c3a4bf424782f9010a23ba008c00d0006027400885831e2a152434b80f2802300340018a4700320094006830f148e00a400a832f0aca0042014c30f148e009400680030aca026c8ce8db10c4d0096006830f0006291c0f681fd00320094014802d012204bc07c88ed01360052012c00d013a000c5238019004a02ac2a4402581b22984945809b00490066369866d1c3a1a3c6d1849505f20bdc8ce8db10c490036523809d0d9e031405c80190a8e005417c8219065a316c62f825b0096050a001c0030d9e003432295ef0a8e2e42006c003148e02740148019057d000e04e8003017e032406580cd0a92144c44e400380fa0c0c0b188fb001a000c0878115002a0cbc55c8237011d01f632780dd0c8a1b4c34782f910aa0b547e6807c826717e4892412f84b626344c288d10203198c080411d8a860c92084cb7316362ea42fc819081571a5c28986ab061e02aa082c97f007503de9168cb280fb1b4c03e8d2881d704740848b3301d604145568109166603dc59a82fb135a01aa082c11d020a042400c8b32823b04bc51f811d16722cec0828009016a2cda097c11d16722cec07b8b35025e07b42ea9510825f04140218b3b025e148c5978697023a2ce40998b330d56041a099c0f7166e047459c810500122cd4a349461101d04be08e8b39167603dc59a85d5203e4f6208ec11d166604260fb8108823b2cec082804301ee2cd480f811d0a42567c58789c11aa2175c03b8ea12d3a187c0e6893f1d31047607b8b35166e2cec80f8663020a0024580958b147e17e41398b1e821303dc59a85d11e6e2cda082d39902122ce207bc0f716720414084c09d16661e4c59b40f7820a2704335948d161e2cdc04e8b3324e601dc2ee81f721321f943a1823b041203da082cb370012041451f8109259217e42fb8b1f04e62cca084c1ed1eae4092082c5fb259207b40fc8f57166503de59b866f26063cdc59940eb813a03aa033c30f00cd03ae00c808081cf1744575408185f2) (q (ReplayFast.packedGroup 6 0x14f49d380a102ae142404980bd224a4b24188811f03da1f1c36586f910d902e65ab851301721ac429e93a70142055c10580bd8b4206f450c40b996ae312c4c7845915321c445ab4055a4222d5c34b830f00aa1b3c6258053012102de86a92c9103e1a6c63f91f90ec606e41838a4904aa0c3c54c40b5802e3002058cc4b1802152c05080110a064b8c34a805315324a3c623408d96ae024c6188a9917ae48bc5af808d0162300468890d50eee3f4c964408d98622f5c282850b0022300425f808c816357cc8bc4093a45e2f5c28485352591024618c830f002e002400d8d630321023661880a1118a047c0468759058502368fc896702ae5a345ab408b8d2e014a041c459012901f628981d5030101ee70184e11cf101a616082c303da0232031c4af024211ba020c0410c91017e02089ca80b301044144055808238aa029c0411bf1011e02090d0806f01046c6401980823c62008c011003201a401b8011001a018c5a1401180221c440294011808e006402c8055002e004402f80432b3e00340c780d280bf011c0de805303ee3d8a02ac0551502011c00c805f09521324261800d01a629c202fc05901de29fc02a804700322a04acf800d03ee080425c80771f3a43dc7174059a732006202ac58f0021014e00c80b701c60042023c01900aa011c4cc8a0500a607e421a405380a60062023c253061e0164023807d13c9011e4cc83f5140a005c023405980aa0062023c9e50032011c02ac0b701c6014a023c9f10a1617e4045402186320642008c019000e00440108a81140230740238055177e17e400b8be916a256b202ac30f0a32166a023c019099602da008c0210022011c02a8a81002e2fa405e8a0080ab017c00c4047800e0062008c01914fe00446084037ab3e0062010c019000e121c60e40198106008400c80b70026041401b8ae9001e203c3f7876f12fe2a0402386cf183a090c2fd8581060e4efc2f74037808e006401b80830ba602dc009897f020a165c0494047803202dc041801312fe00dc02385d9040e165c54140478042006405b8083002625fc0828b3f15d22a0460d800f18be203c40c8311227e1dbc3c090f480431f34041401981060054041804708f6006402385fb0d62020c05a8055013a058c00480fb28221a140104055808e0064121808300f6507c59f404780b201541878083001e203c3b7913f00f60b0416181ed023e01bc0838b3f008e1464026405980aa0c3c00c8083001e203c3f787dd00f6197408580190106003c40787dd00f64c841ac85f70afe1dbc89f880d0cba1f643f484ff009a024202aca410032020c007880d216e01ec8c28045272a180c3028a8300b2154c6e8948100a901660418a7f013a016454040198032020c00788190f022d0c8148a848033005c058830f0106003c407876f227e01ec16082c303da047c03780b9009e006427f804c8173020c05c8b3f0bfa2c8205cc00f101e1dbc89f807b0cba0c6402686a5145502c604180a5801e203c1398107014707b43ad4093950a020c00a800f101e1f740308a8126420d642bf913f0d62004c01b901914c6545416140918106270c075832116410166007880f0fba01ec2c781f721320162023c08300c230743de93a12a22203c08f81ed0ede011c5df848d010b17e43ec40838106307c0fb8c270106307c0488085178a1b8400b8bee8123020c60f8a8703f2024401b82c1227e1df48148b448123020c60f8a8703f202145e285fd06ba089a041c085178a020c2fc8c268107020c042809d0002000ca808b450dbe0c4418c8325016d020e042809d2a022c2c041825b17b63d5a041cb45012202dc043808281232a1c042809d2a020c648b08c26810b02145a28319012211645434091810a1c445a24085812202dc01b86cf020a25fc0428c1f150e1a640fc82c10ebe1d643f087f323f2256412d867101ea309a048c041016e00dc1ce869517de023c07080910da24344543809d1236307a048c009010b02dc2c88a87168a020c043950b183d020e54381f515d901e61af800c80d3001c59f405fab3e003202cca8508f6307202ac699033253ca029c007140101065ce8041103623cc32a82fb0cae19641008d1f0bb604d4a9a80132c3601fc18d8d6e808323cc31a863d0caa010414c829729d9010640d967f223648d471d865704021aa432a830318ce32846838135008205140a881bd199e35fcb2d849527d5012e34b869d014500d618c8c7e801b00349cc803500a62c5c02595070019014e029804b006a003400380d102064e3c058913f037a1df494f9507174d014e0258035001a541c5c9404b8096010c02c8103001202c40908b950bee4492025c059020603440258b83175602c42fb8dca8097014c02c804b001201545bb8523020603ac0068c5916fe02c425485f72b35015602980590206012c004800d00aa23745888c59171602c425481f70bee01a202ac05500a60164081800d18b202c425481210ece25f40f983d5037a59c4586405580b2012c004810300aa542c5284055820602c409084af00aa294c4be81bd147501562ff8af280a702c402c80d100a9012e029808300f2003402585130522017c98c8f570b060dbc06f405f820607dc004805f2591020e578800c80f302c402ac035174e2e4c5be8b17024238a2025c00d00aa012a034c1bd0fb2) (ReplayFast.packedGroup 6 0x79c00e808700160c9401382d9005d009e100868f007e02dc013402f8d9e18ac0018d830cea35749538325065638ec00e808715b234d444f401d8d9e18ac00192a7056e19d46ae89d9023a204a00ac033003a54dc676400381021e0c367800326ea3aec2bb4003802a1644001401580261e0c05c801500ae00ba00ac5fb0f0602e4903805b0009000e3c180b90006024c00a805785f601aa00ac783043d000e00a800300b5005600281f7000a17f43c192030171002e0058014809b07e42fb94e928fe0d643af90df0bd602641b98264802b4c6c265852d014619cc04e8005009a005404880130afe17dc36780bd13610136265852d0022004c1eb84cb0026027400282472c2631d4006804d0172180c2e7863a809b004c006858f0a5a31d4b09931b0022180c05c85cf002a002c05385b903f20242005cc750c3219cc7968517038a002a01ac4390019009602281f30075004e0348017002601b4012805f006a0044030808b009a02c405085110632058c3eb8beb191e347405c84170b0e015c3318cad265a148435d8ddb106d022e0308035002201b4009802500be144c18780ab0b3602d2042c08b002101860308069809a01b4009802506321e5c036406180d2004c012806d06321164042850b0dbd00d601a806100d2015685f808e806b00d402a809d016101560348503006a013404e94ff000900d60348503002601b40128319061e146402a881f0d3600d48fc87630372292202ac013004a01b418c8459012900160028054812b001404a40bd800a046a047c005011d00fe002803e8173001412d40b7800a176a05ac0051ac502c60029210814f001440a40a5800a5ad2051c0052c05028600295288137001448a4097800a2ee2049c00515ad02460028a6c810b00145f0407d800a2caa039c005179d01b60028b6080d300146054061800a30ea02fc005130901460028a7a809f0014525404d800a2a8a025c005154d01160028be480770014607402f800a28da012c00518a5008e28092c8802700144c280130046021c02a950b158e2a8a011c00516c218e401180030049008e002801316c20154a858aa30b22358c36f4013800a2d8400980230c7200963cb8aa2804700140118b611876004c2848b0702622f82011c519004a008c0e488c6804b14640e59340804700144c28870802b1a540294013800a005461d80130a02024a00ac005130a135a009c0051876004c0028985002a2b1c00fc005010e484200ac0050dbe4b24551808703f20152009c00509fe1404008808f274e06f48e4400fa65a0042002c013000a19f40b18023002a003c407913f003e009401d802f0172347201dc005014a0052017ce95020d009633e8163062e025a011c0150cfa004c00f800502c6013c00480b70ed603fa00fc09d000b00540118013004a014c02580a10026008c00a8005004a0c3c007880f0ede44fc28c8061005e04b4026801e805f02840098011001e203485b880f0ede20443ec933b01222c940588bd8804b0284007880f227e00bc05a8024800b028400980230d2e014c01784d5002a003c40c8781101a42dc407913f0a9602840128caf008a4a7c9ca9029055a0ac42168195110a0012017cc491536121c5ac402581422afa011c025061e004c03080a1002a003c407913f0ede008c6198069007613fc0268b48804700540178015001e203485b880f004a004c050805f0046014202fc015004a0c3c009867d015e25d428f8477247a345415d809a80a301445aa808516490146007880f01421f64096800f101e1dbc89f830f00c20c649fa80110a260132011c0a10d32008a01dc013014230cc32e806103b24632017c00f0146203a012c013004a002400a800f101e00ec3ec4025802a003c407913f081a203485b8013004a1dac00684b7005e00ee6f6800f101e1dbc89f80a12a3a2a6c54b80512cd500be050801300c200bc5ac81352a2100be0508dd11892121c54d4025814229ac3ec80238a12538c0368b248027004c00a800f101e44fc011802512fe00bc2064023802625fc00a800f101e44fca8e803b004637b400980bd0ed6003400a80a1110e42cc08f83db00be01f406380a707e601cc65f407d8142221c0af405f910e017c0af407380261dac367800f10321e04407876f00e60c4419288e50b7501ce184833d02ae06e403e4023802602f43b5800d002a360c367800f101e1fbc4088675014234cc3ec80110e0611340ae814d0046453406d836d10aa029c6de81a107aa15ec05f8a970bda42cc301811f00e657646b481e70b7502fe00a96ab001d02f600a800f101e44fc0508a6b0fb2142442e403b8076004a05ccc8f1b6e4f4c45440b7820a03ea05ac6d7001e20643c08caf24620112058d68d272a055c29084d911c60042050c1230141017e0538dbc8047147402f8e2100450286407800f0029024602795f516a102361ad800c81071a7c23b918b030d01565ab808d00aa263c625809101410156046898f00aa004428c8083016e14142818bd7180211648bc811f108e13da041c08d131e020c046898f01431e5c54c409380220c4436787c6811b0234358931b01610236046808f00aa004461890bf016902366238b57090e2a6202ac51316ae015405c8bd70126312c4c7808d016e005c2858c00812702e45eb805507a62d5c289896d0d62))) (q (ReplayFast.packedGroup 6 0x286c0148b5900fe048415782c70ebe44fc3a0877d177a30cc027808b000900de012805f005a00dc18c80230cc6027c35c82af106202ec4ce405f804a00b4522802301522d5201bc037002e00b401280ac806f005c07580230cc618ca016c017006e03ac0168663004607dc319402d806e00b402f8003002e183c53e402d806e005c001802d1775017e00b85910ba25a146064037807e163c0328003023e0484036860f134a0c3c01689ef0a3e00dc02380af00de438c0c480592772072402f406d80da008c3318065024207dc16086330ebe53444c8406d807e019408f830f00da147c02380af21c6052c0c4406d8046198c032812103ee174416086330ebe26fc3f0882280cb00842e8857d00f21f3a030c03f03d50176291959680b70164036403ba9fe264201bc0af061e147c871806f03122dac5ef9661277201741cb84ec802b005c07580670e363a0402380148067021cb42402f802e29e2016c5fd240d008e01f948e803b005c013800880330e040194001806601340098bdf0002446c345862a801b0f3400640018066013400996610d16000c1d080010876555c02340018066004c0268003074259845ef868b008a000401b864b00463502000c033008a0134345802500262f7cb3082f900060e84000830f2a8618ac39e8661005e016c00e847708b6006200ec033009a004cb3080610d1618ac91481a311ca181c01d801c80030c3c000955700ca094401b92da8047008c87c4013805a0132006c00d002501ce0fc8da480db016c03640718bfe02ca00fc017070d004e0388013003d01c673d908d012641f200ac079011a2c92000c015000101b6754800080ab58240004051a38e0002027d48d0001013662c8000809719bc00040458cd6000201fc6d3000100ee2718000800f000402c8007007629d201ec4a92276000201dc05b1d5100e617c8033a0aa0002017d223000100b62638000804f4e640004025800e0002010d59f0001004e03680811d0d00360068099010602c473b400d80263a040068e8c803f425c0558e98803b007400f8021004a01b401c8e06804b42142708f9080430264041807a803f007c04c80831cfd007e74b806d2115007606082830146030a009c0a3014e420a007c121017601c2002c0770479000600b8013003a0004002801f00a10016001800100760074052879680030074007800100421d643b1913f216e1df404e80051a221a6c281805900a6009418c929f195e06e415480cb0122393c35e802c804b027400280030196012a010c2c30242023a00ec0eb001e004c04e8005003a140c02c80530196013a00ec01300021a6c3b1809d0039004e00080090d361d8c009801da71e0012009c00100121a6c3b1803d0581003e0078013009e03ac000801d0a520024010807c8027003c0758359000254743af87630fe6344434d807d0012359404e83d5000a32ac009400f8006003c01d8319003e1e5c028401f800600ec18c800100361b7c04b80090a0a0212007c0030002003c187801d001214a400f802186b20d840028bdb0b4d007e0108044803b014c02c808f0a0656b2007c3590006000400e800f003e0014013808f0242004c012804b06e6428a012c003009a10d4012402780020024013401f813a00fa00ecdcb011d003e0f685a7016d000600f80a1003e00bc00980b50bf2026c000800f11f60072017c02f003e031c04b402f803e0154063809500e5007e00f80050bee004a00fc033005e09cc001801f009500ce139801f009d00be01780330026169c05c81ed020102f600b8008806302fc3da402b811a01a41984017802e00c4100802b2baa0c0401880030c860cbc05e8fe081873e5c85384e1214100c601895d5003900c6aea844b0ed600c426080c3160a0de47e3815b03e2047c0f680a11aa5030eaea8031016e575400284c108963aacaff8359023e53a400940399d22138474b402b8056001c01c8127007200ac1c28ddc807300ac00e844b00562c1426081111f8e0de401c935c8057147401584c3227900ae064802b023e030c75583590026001405b94e8818703240158303011e02dc100932b0185032e0fc95ed00250326ae5844b09160d64002801303ee57b2063c5f9002500f60f6803d003903160348af4818701dc71340c19d3e1b9470440bf8f46044a05ec017016d00361cf800c81630ea400640ab874a0032053c3ab0019028e1db800c81330f0400640938762003203bc0770019022e2eb800c810f17740064083876a0032040c3a3001901b61dd800c80d712cc006406989560032030c4d50f29017e26a9154802314bc008405b8a26004202cc69700210056003801480af0c3c041403380061f5a017c00317d500b636b8628805300b4601402386aa016200fc5fb00250076001816280172d4cb428b5a80071b3c3158003010e007400880030cea1e0c00586cf004600bc00f9119095200cc014805700b604848e3405b933a121c4e34057942e42fc617403380ae07dc004805b05821d7c3f0803314f242fc4d040338bfe4ef40198a1c80b730d43078a8e80af00240fb85f7259100ce5b380eb03de560200fc02f0016008c0048003003e02dc964402f80060adc18792dd02bd008e4bf800308d6007c00e8011001602dc011803e803b14f400e4027acb64b2200ec6cf000619d46ae862b254e) (q (ReplayFast.packedGroup 5 0x16009800480030014000800d061e147c01c80af0076015a006c01f00ce0032005c00900f2001402684a90016016c19887b90ec64e3a005c00900f2001402684a900160074038400b803a001402684a9001201e423a812100662682004c003001e0024019800a801f001c0078019002200c401e82af0ea100460028007004e016c00c804d0952000405e80170a46018401481bd2b361d1401c8036801f001c0028001001e021c03b80ed006600bc033871b1c3e014c0de8016801f021cb42802a800b001401f802d000e001401f8003001e0044043807701da005400d8aeb0045006e02d80050a0a006c01a403f8006001401f8079008228840fb80870086009c4cf80bd141a016c044806915ea27a2021c5ff00e5010601f807900d6048416184750ebe1d8434c87e10f6e11c431882e0807f001450a806b024200fc81e805a807f001462280070e222a5200bc017008500f600b80ac807700fc00b8040807300fc0234037802e536a01ac017176900c600b8a74805b005c4fb402b802e27e2014c01713e9008e00b8c048033005c5ff4015802e29da008c01717f9003e00b8c088017005c6064009802e00a2003c021002e001c0fb80eb00f2021c0048ded1b49002600b803f000e021c00580090002011c54e80750029002e00280070042021c00540098042009c00b800701d601e4004800f002201a401a8b290bee0064a7f8a3c8033005c075805b03ee3212008c017007e03ac03c800516962c8c02684a9169a0044311805b0c06021c2dc400f802e001c0758079000a003c5a58b23009a12a45a6801100b600c41984011802e2d3445b800901d6290c0fc804925ed003e003800f002e00240758b290bee56b44df400f800e000c007801701d601e402d801701d601a4004802b0f6a1e8c089805d16c5003e00b80070bfa002400b80eb2b5a00ea003c00700062d62003c9c7002e00fc0758121000a2d4c00080451182001c00780190a2e060ca138e4f0aea204c02880108033005c5a48007001e03ac01080c500b5003e00b80eb024237b400780092249003e002801316a5001e00b8b5501d60484592850b0265001600b803f005a001400380eb004a000c4e38b590242198c0078047164a142c02d80531692018c0108034801f005c075805916aa1114161858119a1001e00b8005005a00640018025009600e40038029186606f42578037001d001e00b82530cc6008c0278043037a00f43e88006809f008c05d883106324a0a01cc039000a014c02a808b00ce1c6a025c025000600140168a1b142e016c5f3801b13cd00de0108076800b005c01680370072012c00180251536) (ReplayFast.packedGroup 1 0x8401280070012000c0058001000a02f40068121224a13f418c918109ee56d431b8b9a801b286c50b96c31339)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38205 : (runProg 6 (evenMask 217) (s38205,get4 s38205 0) p38205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h96 h99 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s38205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R (R Z7590 u28 28) u99 99),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4877 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1936,Z5777,Z1936,Z1936⟩,⟨(R u62 Z2792 62),Z6770,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4227,(R Z7800 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),Z5286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z6022 u116 116),Z2177,Z2177⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6861 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4516,Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5499 u117 117),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2351 62),Z6300,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R Z7016 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z699 78),(R Z4714 u117 117),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,⟨(R u57 Z2518 57),(R Z6556 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7333 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7633 u28 28),(R u65 Z24 65)⟩,⟨Z969,(R Z4897 u76 76),Z969,Z969⟩,⟨(R u7 Z1987 7),Z5827,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2913 120),Z6793,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z271 u14 14),Z4352,(R (R Z7835 u104 104) u116 116),(R Z271 u14 14)⟩,⟨(R u71 Z1171 71),Z5306,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),Z6078,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3199 126),(R Z6883 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4567,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u29 Z1564 29),(R Z5600 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,⟨Z3433,Z7079,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4780 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z5697,Z1820,Z1820⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6610 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3670,Z7412,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u76 76),(R (R Z7725 u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z1030,(R Z5239 u96 96),Z1030,Z1030⟩,⟨(R Z2055 u56 56),(R Z5853 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4448 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5447,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2270 107),(R Z6152 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3257,(R Z6899 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z548,Z4631,Z548,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5627 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6428,Z2441,Z2441⟩,⟨Z3512,(R Z7168 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4828 u76 76) u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1837,Z5727,Z1837,Z1837⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z6684 u104 104) u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3739,(R (R Z7481 u104 104) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4027 u76 76),(R (R (R Z7752 u28 28) u99 99) u116 116),Z88⟩,⟨(R Z1098 u30 30),Z5258,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2143,Z5980,Z2143,Z2143⟩,⟨(R u57 Z3022 57),(R Z6840 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4484,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z5468,Z1378,Z1378⟩,⟨Z2310,Z6236,Z2310,Z2310⟩,⟨Z3323,Z6950,Z3323,Z3323⟩⟩,⟨⟨Z638,Z4667,Z638,Z638⟩,⟨Z1729,(R (R Z5648 u96 96) u117 117),Z1729,Z1729⟩,⟨(R Z2477 u64 64),Z6500,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3569,(R Z7263 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),(R Z4848 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5748 u117 117),Z1897,Z1897⟩,⟨(R Z2687 u56 56),Z6744,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3780,(R Z7522 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨Z917,(R Z4882 u76 76),Z917,Z917⟩,⟨Z1957,Z5782,Z1957,Z1957⟩,⟨Z2842,(R Z6777 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4235,(R Z7808 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5291,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6032,Z2186,Z2186⟩,⟨Z3107,(R Z6865 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),Z4530,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5505 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2362 62),(R Z6312 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R (R Z7029 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z703 78),(R Z4720 u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1760,Z5682,Z1760,Z1760⟩,⟨(R u121 Z2547 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7341 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,Z7639,(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R Z5209 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1995 7),(R Z5834 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6797,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z289,Z4366,(R (R Z7848 u104 104) u116 116),Z289⟩,⟨Z1182,(R Z5431 u96 96),Z1182,Z1182⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4575 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1597,(R (R Z5604 u96 96) u117 117),Z1597,Z1597⟩,⟨(R Z2427 u43 43),(R Z6384 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,Z7098,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R Z4801 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,(R Z5703 u117 117),Z1824,Z1824⟩,⟨Z2613,(R Z6632 u99 99),Z2613,Z2613⟩,⟨Z3691,(R Z7442 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3997 u76 76) u96 96),(R Z7735 u28 28),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5243 u96 96) u117 117),Z1046,Z1046⟩,⟨(R Z2105 u43 43),(R Z5859 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2959 121),(R Z6816 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4455 u96 96) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨(R u107 Z2276 107),Z6184,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3261,Z6917,Z3261,Z3261⟩⟩,⟨⟨Z555,Z4644,Z555,Z555⟩,⟨(R u1 Z1668 1),(R Z5632 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2451,Z6448,Z2451,Z2451⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z4833 u76 76) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5732,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6708,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3753,(R Z7491 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4034 u76 76) u117 117),(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,Z5263,Z1104,Z1104⟩,⟨Z2151,(R Z5992 u28 28),Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R Z6844 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4492,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z5482,Z1386,Z1386⟩,⟨(R Z2320 u61 61),Z6248,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,Z6965,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z681 78),Z4676,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1740,Z5655,Z1740,Z1740⟩,⟨Z2487,Z6524,Z2487,Z2487⟩,⟨Z3575,(R (R Z7276 u99 99) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z4854 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z5762,Z1908,Z1908⟩,⟨Z2735,Z6751,Z2735,Z2735⟩,⟨Z3789,(R Z7530 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z7599,(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z4887 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5817,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 Z2856 120),Z6782,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R Z7815 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2219 107),Z6046,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3120,(R Z6869 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5590 u96 96),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z6332 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z7043 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4771 u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1764,Z5687,Z1764,Z1764⟩,⟨Z2566,Z6580,Z2566,Z2566⟩,⟨Z3647,(R Z7372 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R (R Z7671 u99 99) u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),Z5216,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6803,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4431 u96 96),Z296,Z296⟩,⟨(R u20 Z1199 20),(R Z5436 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,Z6108,Z2256,Z2256⟩,⟨Z3211,(R Z6891 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z517 u43 43),Z4586,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5610 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u107 Z2432 107),Z6400,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,(R (R Z7135 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4806 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨Z2623,(R (R Z6646 u99 99) u116 116),Z2623,Z2623⟩,⟨Z3708,(R Z7449 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4004 u76 76),(R (R Z7739 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5248,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6821,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4464 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5458,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2285,(R Z6196 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3293 126),Z6926,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z564,Z4648,Z564,Z564⟩,⟨(R u65 Z1695 65),(R Z5637 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6460,Z2459,Z2459⟩,⟨Z3530,Z7218,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z4838 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5737,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2670 20),(R Z6724 u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3758,Z7501,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4046 u76 76),(R (R Z7764 u28 28) u116 116),Z141⟩,⟨Z1114,Z5269,Z1114,Z1114⟩,⟨(R Z2160 u58 58),(R Z6002 u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3055 121),Z6850,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4498 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z687 78),Z4692,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1746,(R Z5659 u117 117),Z1746,Z1746⟩,⟨(R Z2502 u104 104),(R Z6536 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3593,(R Z7305 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u26 Z873 26),(R Z4860 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1922 u117 117),Z5767,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2743 u61 61),Z6758,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3805,(R Z7564 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,Z7622,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z4892 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5822,Z1977,Z1977⟩,⟨(R u120 Z2860 120),(R Z6788 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z247,Z4322,(R Z7827 u99 99),Z247⟩,⟨(R u71 Z1163 71),Z5301,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),Z6056,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),(R (R Z6876 u104 104) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4560,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1557 29),(R (R Z5594 u96 96) u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6352,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3424,Z7069,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4776 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z5692,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2584 u58 58),(R Z6596 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3661,Z7398,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3895 u76 76),(R Z7688 u28 28),(R u1 Z36 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5221,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2041,Z5846,Z2041,Z2041⟩,⟨(R u121 Z2951 121),(R Z6808 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4442 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5441 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨(R (R Z3233 u61 61) u64 64),Z6895,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4624,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,(R Z5615 u96 96),Z1614,Z1614⟩,⟨Z2437,(R Z6412 u28 28),Z2437,Z2437⟩,⟨Z3500,(R (R Z7156 u99 99) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4811 u76 76),Z758,Z758⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨Z2635,(R Z6668 u116 116),Z2635,Z2635⟩,⟨Z3715,(R Z7463 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4020 u76 76),(R (R Z7743 u28 28) u104 104),(R u65 Z68 65)⟩,⟨Z1082,Z5253,Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6830,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4472,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,Z5463,Z1372,Z1372⟩,⟨Z2299,(R Z6216 u104 104),Z2299,Z2299⟩,⟨Z3318,Z6934,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),Z4655,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,(R Z5642 u96 96),Z1712,Z1712⟩,⟨Z2467,(R Z6476 u104 104),Z2467,Z2467⟩,⟨Z3563,(R (R Z7250 u28 28) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R Z4843 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5742,Z1885,Z1885⟩,⟨Z2680,(R Z6738 u28 28),Z2680,Z2680⟩,⟨Z3763,(R Z7515 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,Z4206,(R (R Z7780 u99 99) u116 116),Z163⟩,⟨(R Z1126 u118 118),(R Z5273 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2166,(R Z6012 u104 104),Z2166,Z2166⟩,⟨(R u121 Z3059 121),Z6857,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4508,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5494,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2345,Z6284,Z2345,Z2345⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z692 78),Z4703,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R Z2506 u104 104),(R Z6548 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3613,(R Z7322 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4864 u76 76) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1927,Z5772,Z1927,Z1927⟩,⟨(R u62 Z2780 62),(R Z6762 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7578 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4878 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z5778,Z1937,Z1937⟩,⟨Z2825,Z6771,Z2825,Z2825⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4228,(R (R Z7801 u99 99) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5287,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z6024 u116 116),Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6862,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4523,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5501,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2354 62),Z6304,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7022 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z700 78),(R Z4715 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1757,Z5671,Z1757,Z1757⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7335,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,Z7634,(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R (R Z4899 u76 76) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1990 7),(R Z5828 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6794,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4356 u117 117),(R Z7838 u116 116),(R Z272 u14 14)⟩,⟨(R u71 Z1172 71),(R Z5308 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6080,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3200 126),Z6884,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4568,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u29 Z1566 29),(R Z5601 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2404,Z6372,Z2404,Z2404⟩,⟨Z3434,(R Z7080 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),(R Z4782 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1821,(R Z5698 u117 117),Z1821,Z1821⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6612 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3675,(R Z7413 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u76 76),(R Z7728 u116 116),(R u1 Z41 1)⟩,⟨(R u29 Z1032 29),(R Z5240 u96 96),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z6813 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4450 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5448,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2271 107),Z6172,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3258,Z6900,Z3258,Z3258⟩⟩,⟨⟨Z550,Z4632,Z550,Z550⟩,⟨Z1659,(R (R Z5628 u96 96) u117 117),Z1659,Z1659⟩,⟨Z2443,(R Z6432 u104 104),Z2443,Z2443⟩,⟨Z3515,Z7189,Z3515,Z3515⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4830 u76 76) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1838,(R Z5728 u117 117),Z1838,Z1838⟩,⟨(R Z2661 u116 116),(R Z6688 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,(R Z7484 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4028 u76 76),(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z5260,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,Z5984,Z2145,Z2145⟩,⟨(R u57 Z3029 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4486,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,(R Z5469 u117 117),Z1379,Z1379⟩,⟨Z2313,Z6240,Z2313,Z2313⟩,⟨Z3328,Z6955,Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),Z4670,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,(R (R Z5649 u96 96) u117 117),Z1734,Z1734⟩,⟨(R Z2479 u64 64),(R Z6508 u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3570,(R Z7265 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R Z4849 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R Z5749 u117 117),Z1898,Z1898⟩,⟨Z2722,Z6745,Z2722,Z2722⟩,⟨Z3782,(R (R Z7526 u28 28) u104 104),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z7595 u28 28) u116 116),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),(R Z4883 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1959,(R Z5784 u117 117),Z1959,Z1959⟩,⟨Z2843,Z6779,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u117 117),(R Z7809 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z6040,Z2187,Z2187⟩,⟨Z3116,(R Z6866 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z415 65),Z4535,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5508,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2365 62),Z6316,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R Z7032 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z704 78),Z4730,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1761,(R Z5683 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2548 121),(R Z6568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7347,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R Z7643 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),Z5211,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1996 7),Z5837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6799 u99 99),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4422 u96 96),(R Z7851 u116 116),(R u78 Z290 78)⟩,⟨Z1184,(R Z5432 u96 96),Z1184,Z1184⟩,⟨Z2253,(R Z6094 u116 116),Z2253,Z2253⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1598,(R Z5606 u96 96),Z1598,Z1598⟩,⟨(R u107 Z2428 107),Z6392,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,Z7104,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R Z4802 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z5704 u117 117),Z1825,Z1825⟩,⟨Z2618,(R (R Z6634 u99 99) u104 104),Z2618,Z2618⟩,⟨Z3692,(R Z7444 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3998 u76 76) u96 96),(R (R Z7736 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R Z5245 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5862,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),Z6817,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4456 u96 96) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5453,Z1358,Z1358⟩,⟨Z2279,Z6188,Z2279,Z2279⟩,⟨Z3263,Z6920,Z3263,Z3263⟩⟩,⟨⟨Z557,Z4645,Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5633 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3525,(R Z7200 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5733,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2665 u99 99),Z6713,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3754,(R Z7496 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4035 u76 76) u117 117),(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5264 u117 117),Z1105,Z1105⟩,⟨Z2154,Z5996,Z2154,Z2154⟩,⟨(R u121 Z3046 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4494,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,Z5483,Z1387,Z1387⟩,⟨Z2323,Z6252,Z2323,Z2323⟩,⟨Z3339,Z6971,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z683 78),Z4687,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1741,Z5656,Z1741,Z1741⟩,⟨Z2493,(R Z6528 u116 116),Z2493,Z2493⟩,⟨Z3579,(R (R Z7285 u104 104) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z859,(R (R Z4855 u76 76) u117 117),Z859,Z859⟩,⟨Z1919,Z5763,Z1919,Z1919⟩,⟨Z2738,(R Z6754 u28 28),Z2738,Z2738⟩,⟨Z3799,(R (R Z7550 u99 99) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7612 u99 99),(R u1 Z17 1)⟩,⟨Z943,(R Z4888 u76 76),Z943,Z943⟩,⟨(R (R Z1974 u104 104) u118 118),Z5818,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 Z2857 120),(R Z6783 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4251,(R Z7822 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5297,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2221 107),Z6048,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3121 u116 116),(R Z6872 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4547,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1554 29),(R Z5591 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6336,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3415,(R Z7046 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R Z4772 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1768,Z5688,Z1768,Z1768⟩,⟨Z2576,(R Z6584 u104 104),Z2576,Z2576⟩,⟨Z3649,(R Z7375 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R Z7676 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z986 20),Z5217,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2023 71),Z5842,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6804 u116 116),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4439 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R Z5437 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2257,Z6112,Z2257,Z2257⟩,⟨Z3230,Z6892,Z3230,Z3230⟩⟩,⟨⟨(R Z518 u43 43),Z4587,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5611 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u107 Z2433 107),Z6404,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,(R Z7138 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4807 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z5711,Z1829,Z1829⟩,⟨Z2630,(R Z6652 u99 99),Z2630,Z2630⟩,⟨Z3710,(R Z7450 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u76 76),(R Z7740 u28 28),(R u65 Z65 65)⟩,⟨Z1076,Z5250,Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5871 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),(R Z6822 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4466 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R Z2294 u76 76),Z6200,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6927 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4650,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1703 65),(R Z5638 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6464,Z2461,Z2461⟩,⟨Z3531,Z7224,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R Z4839 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5738,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2674,(R Z6729 u116 116),Z2674,Z2674⟩,⟨Z3759,Z7508,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4047 u76 76),(R Z7765 u28 28),(R u20 Z155 20)⟩,⟨Z1116,Z5270,Z1116,Z1116⟩,⟨(R Z2161 u58 58),(R Z6004 u99 99),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6854 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4505,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z5489,Z1391,Z1391⟩,⟨Z2339,(R Z6268 u99 99),Z2339,Z2339⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z689 78),(R Z4695 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨Z2503,(R Z6538 u28 28),Z2503,Z2503⟩,⟨Z3594,Z7309,Z3594,Z3594⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4861 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1923 u117 117),Z5768,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2744 u61 61),(R Z6759 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3806,Z7567,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7625 u104 104) u116 116),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z4893 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z5823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z6789,Z2868,Z2868⟩⟩,⟨⟨(R Z268 u14 14),Z4326,(R (R Z7828 u99 99) u116 116),(R Z268 u14 14)⟩,⟨(R u71 Z1165 71),Z5302,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2234 107),(R Z6062 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6878,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4562,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R Z5596 u96 96),Z1560,Z1560⟩,⟨(R u126 Z2391 126),Z6356,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R Z7072 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4777 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z5693,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2585 u58 58),Z6600,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3663,(R Z7401 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,(R (R Z7695 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5235 u96 96),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2048,(R Z5848 u117 117),Z2048,Z2048⟩,⟨(R u121 Z2952 121),Z6809,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4443 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),Z5443,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6136,Z2261,Z2261⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6896 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4627,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5616 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6416,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,(R Z7158 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z775,(R Z4812 u76 76),Z775,Z775⟩,⟨Z1834,Z5716,Z1834,Z1834⟩,⟨Z2637,Z6672,Z2637,Z2637⟩,⟨Z3733,(R (R Z7469 u99 99) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1083,(R Z5254 u117 117),Z1083,Z1083⟩,⟨(R u121 Z2128 121),Z5968,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z6832 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4474,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,Z5465,Z1373,Z1373⟩,⟨Z2302,Z6220,Z2302,Z2302⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z626 78),(R Z4658 u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1723,(R (R Z5643 u96 96) u117 117),Z1723,Z1723⟩,⟨Z2469,Z6484,Z2469,Z2469⟩,⟨Z3564,(R Z7251 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),(R Z4844 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5743 u117 117),Z1888,Z1888⟩,⟨(R u20 Z2681 20),Z6740,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3775,Z7516,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z180,Z4208,(R Z7792 u116 116),Z180⟩,⟨(R Z1127 u118 118),Z5275,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6858 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4510,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5495 u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2346,(R Z6288 u116 116),Z2346,Z2346⟩,⟨Z3373,(R (R Z6996 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z693 78),Z4704,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨Z2507,(R (R Z6550 u28 28) u104 104),Z2507,Z2507⟩,⟨Z3614,Z7323,Z3614,Z3614⟩⟩,⟨⟨Z897,(R Z4866 u76 76),Z897,Z897⟩,⟨Z1928,Z5773,Z1928,Z1928⟩,⟨(R u62 Z2781 62),Z6765,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R Z7586 u116 116),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R (R Z7592 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z4879 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,(R Z5779 u117 117),Z1945,Z1945⟩,⟨Z2836,(R Z6772 u99 99),Z2836,Z2836⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4229,(R Z7803 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5288 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6028,Z2183,Z2183⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6863 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1461 29),Z5502,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2356 62),Z6308,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z701 78),(R Z4716 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z6560 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7336 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7636 u99 99),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R Z4900 u76 76) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1992 7),Z5831,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6795,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z287 78),Z4362,(R (R Z7844 u104 104) u116 116),(R u78 Z287 78)⟩,⟨(R u71 Z1174 71),(R Z5309 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6082 u104 104),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3202 126),Z6885,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4570,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u29 Z1568 29),(R Z5602 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2423 u43 43),(R Z6376 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,Z7091,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),(R Z4783 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R Z2611 u118 118),Z6614,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3689,(R Z7418 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u76 76),(R Z7733 u28 28),(R u1 Z42 1)⟩,⟨(R u29 Z1038 29),(R Z5241 u96 96),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u57 Z2089 57),Z5856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6814,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4451 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5449,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2273 107),Z6176,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3259,Z6901,Z3259,Z3259⟩⟩,⟨⟨Z551,(R Z4635 u117 117),Z551,Z551⟩,⟨(R u1 Z1663 1),(R Z5630 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),Z6440,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3519,(R Z7192 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4831 u76 76) u96 96),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1844,Z5730,Z1844,Z1844⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6696 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3750,(R Z7488 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z5261,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2147,Z5988,Z2147,Z2147⟩,⟨(R u57 Z3031 57),(R Z6842 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4488,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨(R Z2316 u61 61),Z6244,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3331,(R Z6961 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z679 78),Z4671,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1735,(R Z5652 u96 96),Z1735,Z1735⟩,⟨(R Z2480 u64 64),Z6512,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3572,(R (R Z7273 u99 99) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R Z4851 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨Z2723,(R Z6746 u116 116),Z2723,Z2723⟩,⟨Z3783,(R Z7528 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7596 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),(R Z4884 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1968,(R Z5785 u117 117),Z1968,Z1968⟩,⟨(R Z2848 u56 56),Z6780,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),(R (R Z7810 u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5293,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z6042,Z2188,Z2188⟩,⟨(R Z3118 u116 116),(R (R Z6867 u99 99) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5587 u96 96),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6318,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩,⟨⟨Z705,Z4732,Z705,Z705⟩,⟨Z1762,Z5685,Z1762,Z1762⟩,⟨(R Z2556 u117 117),Z6572,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z7353 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R Z7648 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z980 20),Z5212,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1997 7),Z5838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z6801 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4428 u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u20 Z1187 20),(R Z5433 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2254,Z6098,Z2254,Z2254⟩,⟨(R u126 Z3209 126),Z6889,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z514,Z4583,Z514,Z514⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5607 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2430,(R Z6394 u116 116),Z2430,Z2430⟩,⟨Z3449,(R Z7128 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z4803 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1826,Z5707,Z1826,Z1826⟩,⟨Z2619,(R (R Z6636 u99 99) u104 104),Z2619,Z2619⟩,⟨Z3696,(R Z7445 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3999 u76 76) u96 96),(R Z7737 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5246 u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z5864 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4462 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5454,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨(R u126 Z3291 126),Z6923,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z559,Z4646,Z559,Z559⟩,⟨(R u65 Z1692 65),(R (R Z5634 u96 96) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,(R Z6454 u28 28),Z2455,Z2455⟩,⟨Z3527,Z7204,Z3527,Z3527⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4836 u76 76) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5734 u117 117),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2668,Z6715,Z2668,Z2668⟩,⟨Z3756,Z7498,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4042 u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R Z2157 u58 58),Z5998,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4495,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨Z2332,(R Z6256 u28 28),Z2332,Z2332⟩,⟨Z3341,(R Z6972 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z684 78),Z4688,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1743,Z5657,Z1743,Z1743⟩,⟨Z2499,Z6532,Z2499,Z2499⟩,⟨Z3589,(R Z7290 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4857 u76 76),Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5764 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2740 u61 61),Z6755,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3801,(R (R Z7559 u104 104) u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R (R Z7613 u99 99) u104 104),(R u1 Z18 1)⟩,⟨Z958,(R Z4889 u76 76),Z958,Z958⟩,⟨(R Z1975 u118 118),(R Z5819 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2858 120),Z6784,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4318 u96 96),(R (R Z7823 u99 99) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5298,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),Z6050,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1555 29),(R Z5592 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 Z2386 126),Z6340,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,Z7049,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R Z4773 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u43 43),(R Z5689 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2581 u58 58),Z6588,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3651,(R (R Z7378 u99 99) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R Z7680 u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z989 20),(R Z5218 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5843 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2949 121),Z6806,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),(R Z5438 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2258,Z6116,Z2258,Z2258⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨(R Z519 u43 43),Z4622,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1604 u96 96),(R Z5612 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u107 Z2434 107),Z6408,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,(R Z7145 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R Z4808 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨Z2632,(R Z6656 u104 104),Z2632,Z2632⟩,⟨Z3712,(R (R Z7451 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u76 76),(R (R Z7741 u28 28) u99 99),(R u65 Z66 65)⟩,⟨Z1077,Z5251,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5956,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6827 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4467 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨Z2295,(R Z6208 u99 99),Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z6929,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4652,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1704 65),(R (R Z5639 u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,(R Z6468 u99 99),Z2463,Z2463⟩,⟨Z3534,(R Z7248 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R Z4841 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨(R u20 Z2675 20),Z6733,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3760,(R Z7512 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4203 u96 96),(R (R Z7766 u28 28) u116 116),(R u20 Z158 20)⟩,⟨Z1119,Z5271,Z1119,Z1119⟩,⟨(R Z2162 u58 58),Z6008,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3057 121),Z6855,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4506,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5490 u117 117),Z1392,Z1392⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨Z3355,(R Z6992 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z690 78),(R Z4696 u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨(R Z2504 u104 104),(R (R Z6542 u28 28) u99 99),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3595,Z7314,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z877 20),(R Z4862 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z6760,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3808,(R Z7568 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7628 u116 116),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z4894 u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5824 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z6790,Z2869,Z2869⟩⟩,⟨⟨(R Z269 u14 14),Z4330,(R (R Z7830 u99 99) u116 116),(R Z269 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5303 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6068,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3195 126),(R Z6879 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z436,Z4564,Z436,Z436⟩,⟨Z1562,(R Z5597 u96 96),Z1562,Z1562⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6360,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3427,(R Z7075 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R Z4778 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z5694 u117 117),Z1818,Z1818⟩,⟨(R Z2586 u58 58),(R Z6602 u99 99),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3665,Z7407,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R (R Z7713 u99 99) u104 104),(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5236 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2052,(R Z5849 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2953 121),Z6810,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4446 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5444,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R Z6144 u99 99),Z2262,Z2262⟩,⟨(R (R Z3235 u61 61) u64 64),Z6897,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4628,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5625 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),Z6420,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,Z7159,Z3503,Z3503⟩⟩,⟨⟨Z777,(R (R Z4826 u76 76) u96 96),Z777,Z777⟩,⟨Z1835,Z5725,Z1835,Z1835⟩,⟨Z2652,(R Z6680 u104 104),Z2652,Z2652⟩,⟨Z3735,(R Z7470 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u76 76),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z70 65)⟩,⟨Z1086,Z5256,Z1086,Z1086⟩,⟨Z2136,Z5972,Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z6837 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,Z4481,Z334,Z334⟩,⟨Z1375,Z5466,Z1375,Z1375⟩,⟨Z2304,Z6224,Z2304,Z2304⟩,⟨Z3321,(R Z6944 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z629 78),(R Z4659 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1724,(R Z5645 u96 96),Z1724,Z1724⟩,⟨Z2472,(R Z6488 u116 116),Z2472,Z2472⟩,⟨Z3566,(R Z7253 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4845 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R u20 Z2682 20),(R Z6741 u99 99),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3776,Z7518,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4212,(R (R Z7798 u99 99) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1128 u118 118),Z5276,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2173,Z6016,Z2173,Z2173⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),Z4511,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5497,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨Z3375,(R Z6997 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z695 78),Z4707,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1754,Z5667,Z1754,Z1754⟩,⟨(R u57 Z2509 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7326,Z3615,Z3615⟩⟩,⟨⟨Z909,(R Z4867 u76 76),Z909,Z909⟩,⟨Z1931,Z5774,Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z6766,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3825,(R Z7588 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R Z7593 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4881 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1950,Z5781,Z1950,Z1950⟩,⟨Z2837,(R Z6774 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z194,Z4232,(R Z7806 u116 116),Z194⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z6030,Z2185,Z2185⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6864 u99 99) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4528,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5504 u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2360 62),(R Z6310 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7026,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z702 78),(R Z4719 u117 117),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1759,Z5681,Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,Z7637,(R u65 Z27 65)⟩,⟨(R u20 Z974 20),(R Z4903 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1993 7),(R Z5833 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6796 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z288 78),Z4364,(R (R Z7846 u104 104) u116 116),(R u78 Z288 78)⟩,⟨(R u71 Z1175 71),Z5312,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6084 u104 104),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3203 126),Z6886,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4571,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1571,(R Z5603 u96 96),Z1571,Z1571⟩,⟨(R Z2426 u43 43),Z6380,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4800 u76 76) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,Z5701,Z1823,Z1823⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6622 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3690,(R Z7421 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u76 76),(R (R Z7734 u28 28) u99 99),(R u1 Z43 1)⟩,⟨(R u29 Z1041 29),(R Z5242 u96 96),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u57 Z2093 57),(R Z5858 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),Z6815,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4452 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5450 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2274 107),Z6180,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3260,Z6905,Z3260,Z3260⟩⟩,⟨⟨Z553,(R Z4636 u117 117),Z553,Z553⟩,⟨(R u1 Z1666 1),(R Z5631 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2446 107),(R Z6444 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3521,(R Z7195 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z783,(R (R Z4832 u76 76) u96 96),Z783,Z783⟩,⟨Z1859,Z5731,Z1859,Z1859⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6704 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3752,Z7490,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4031 u76 76),(R Z7755 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5262,Z1103,Z1103⟩,⟨Z2149,(R Z5990 u28 28),Z2149,Z2149⟩,⟨(R u57 Z3033 57),(R (R Z6843 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4490,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,Z5472,Z1384,Z1384⟩,⟨(R Z2319 u61 61),Z6246,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3333,Z6962,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z680 78),Z4675,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1739,Z5653,Z1739,Z1739⟩,⟨Z2484,(R Z6516 u104 104),Z2484,Z2484⟩,⟨Z3574,(R Z7274 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R Z4853 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z5761,Z1902,Z1902⟩,⟨Z2729,Z6749,Z2729,Z2729⟩,⟨Z3787,(R (R Z7529 u28 28) u116 116),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7598 u99 99),(R u1 Z15 1)⟩,⟨(R u20 Z924 20),(R (R Z4885 u76 76) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5788,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2850 u56 56),Z6781,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R Z7813 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5294 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2216 107),Z6044,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3119 u116 116),(R Z6868 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4539 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5588 u96 96),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2380 126),Z6328,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7038,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R Z4769 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z5686,Z1763,Z1763⟩,⟨Z2560,(R Z6576 u99 99),Z2560,Z2560⟩,⟨Z3645,(R (R Z7360 u28 28) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R (R Z7650 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z982 20),Z5215,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2018 71),(R Z5839 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6802,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4430 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u20 Z1193 20),(R Z5435 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2255,Z6104,Z2255,Z2255⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6890,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4584,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5609 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2431,(R Z6396 u116 116),Z2431,Z2431⟩,⟨Z3469,(R Z7133 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4805 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,Z5709,Z1827,Z1827⟩,⟨Z2620,(R Z6644 u99 99),Z2620,Z2620⟩,⟨Z3703,(R (R Z7446 u28 28) u99 99),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u76 76),(R Z7738 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5247,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5865 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6820,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4463 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5457,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2282,(R Z6194 u28 28),Z2282,Z2282⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6925 u99 99),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z561,Z4647,Z561,Z561⟩,⟨(R u65 Z1694 65),(R Z5636 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,(R Z6456 u28 28),Z2458,Z2458⟩,⟨Z3528,(R Z7217 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R Z4837 u76 76) u96 96),Z811,Z811⟩,⟨(R (R Z1868 u99 99) u116 116),Z5736,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2669,Z6722,Z2669,Z2669⟩,⟨Z3757,(R Z7499 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4044 u76 76),(R Z7763 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,Z5267,Z1113,Z1113⟩,⟨(R Z2159 u58 58),Z6000,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3048 121),(R Z6849 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4496,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z5487,Z1389,Z1389⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z686 78),Z4691,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1744,Z5658,Z1744,Z1744⟩,⟨(R Z2501 u104 104),(R Z6534 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩,⟨⟨(R u26 Z869 26),(R Z4858 u76 76),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1921 u117 117),Z5766,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2741 u61 61),(R Z6757 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3803,(R Z7562 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R (R Z7616 u99 99) u116 116),(R u65 Z19 65)⟩,⟨Z961,(R (R Z4890 u76 76) u117 117),Z961,Z961⟩,⟨(R (R Z1976 u104 104) u118 118),Z5821,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 Z2859 120),(R Z6786 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4319 u96 96),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5299 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2225 107),Z6052,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6875 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4551,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1556 29),(R Z5593 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 Z2388 126),(R Z6344 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z7051 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4774 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R Z2582 u58 58),Z6592,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3656,(R (R Z7390 u104 104) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7683 u116 116),Z35⟩,⟨(R (R u20 Z991 20) u28 28),Z5220,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z2035,Z5845,Z2035,Z2035⟩,⟨(R u121 Z2950 121),Z6807,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4441 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1224 120),(R (R Z5439 u96 96) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,Z6124,Z2259,Z2259⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6894 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),Z4623,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1605 u93 93),(R (R Z5613 u96 96) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2435,(R Z6410 u28 28),Z2435,Z2435⟩,⟨Z3475,(R (R Z7153 u99 99) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z754,(R (R Z4809 u76 76) u117 117),Z754,Z754⟩,⟨Z1831,(R Z5713 u117 117),Z1831,Z1831⟩,⟨Z2634,Z6664,Z2634,Z2634⟩,⟨Z3713,(R Z7461 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4018 u76 76),(R Z7742 u28 28),(R u65 Z67 65)⟩,⟨Z1079,Z5252,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5960,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4470,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨Z2297,Z6212,Z2297,Z2297⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6931,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨(R Z1706 u99 99),(R Z5641 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2465,Z6472,Z2465,Z2465⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z827 1),(R Z4842 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u20 Z2676 20),Z6735,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3762,Z7513,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4204 u96 96),(R (R Z7768 u28 28) u116 116),(R u20 Z161 20)⟩,⟨(R Z1124 u118 118),Z5272,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2164,(R Z6010 u104 104),Z2164,Z2164⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6856 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4507,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨Z2344,(R Z6276 u104 104),Z2344,Z2344⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z691 78),Z4702,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1751,Z5664,Z1751,Z1751⟩,⟨(R Z2505 u104 104),(R (R Z6544 u28 28) u99 99),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3596,Z7320,Z3596,Z3596⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4863 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1925,(R Z5770 u117 117),Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6761,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,Z7569,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R Z7630 u116 116),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z4896 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z5826,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u117 117),(R Z6791 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z270,Z4342,(R (R Z7832 u99 99) u116 116),Z270⟩,⟨(R u71 Z1169 71),Z5305,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6070,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3198 126),(R Z6881 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,Z4566,Z440,Z440⟩,⟨Z1563,(R Z5598 u96 96),Z1563,Z1563⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6362 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3430,Z7078,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),(R Z4779 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨Z2596,(R Z6604 u99 99),Z2596,Z2596⟩,⟨Z3668,(R Z7409 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R (R Z7716 u99 99) u116 116),(R u1 Z39 1)⟩,⟨Z1023,(R Z5237 u96 96),Z1023,Z1023⟩,⟨(R Z2053 u56 56),Z5852,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2954 121),(R Z6811 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4447 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5446,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2269 107),Z6148,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3255,Z6898,Z3255,Z3255⟩⟩,⟨⟨Z547,Z4630,Z547,Z547⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5626 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6424 u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3509,(R (R Z7165 u104 104) u116 116),Z3509,Z3509⟩⟩,⟨⟨Z778,(R (R Z4827 u76 76) u96 96),Z778,Z778⟩,⟨Z1836,Z5726,Z1836,Z1836⟩,⟨Z2657,(R (R Z6682 u104 104) u116 116),Z2657,Z2657⟩,⟨Z3737,(R (R Z7472 u99 99) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u76 76),(R (R Z7750 u28 28) u99 99),(R u65 Z71 65)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨Z2141,Z5976,Z2141,Z2141⟩,⟨(R u57 Z3020 57),(R Z6839 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4482,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,Z5467,Z1376,Z1376⟩,⟨Z2306,(R Z6228 u116 116),Z2306,Z2306⟩,⟨Z3322,Z6948,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z632 78),Z4666,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1726,(R Z5646 u96 96),Z1726,Z1726⟩,⟨(R Z2475 u64 64),Z6492,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3568,(R (R Z7255 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),(R Z4847 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5746,Z1894,Z1894⟩,⟨(R u20 Z2686 20),(R Z6743 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3778,(R Z7520 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4215,(R Z7799 u99 99),(R Z189 u76 76)⟩,⟨Z1129,Z5285,Z1129,Z1129⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨Z3079,Z6860,Z3079,Z3079⟩⟩,⟨⟨(R Z386 u104 104),Z4515,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5498,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2348,Z6294,Z2348,Z2348⟩,⟨Z3376,(R (R Z6999 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z696 78),Z4708,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1755,(R Z5668 u117 117),Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z6554 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7332,Z3616,Z3616⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4876 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1935,(R Z5775 u117 117),Z1935,Z1935⟩,⟨(R u62 Z2790 62),Z6767,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7589 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38205 ok38205)
