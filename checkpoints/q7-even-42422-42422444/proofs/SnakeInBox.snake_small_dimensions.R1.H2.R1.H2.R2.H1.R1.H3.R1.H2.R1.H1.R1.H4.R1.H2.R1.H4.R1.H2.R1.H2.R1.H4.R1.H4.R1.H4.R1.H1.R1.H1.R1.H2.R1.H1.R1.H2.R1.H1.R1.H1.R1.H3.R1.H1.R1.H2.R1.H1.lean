import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40116 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 8560226073697495678984) (lf 155653)) (node (lf 10847144907794593103878) (lf 864776897878818844) (lf 8191237178713918963774) (lf 10847144907794593103878)) (node (lf 51132727140365) (lf 116554273030198) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117020816129425608) (lf 16845283398) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 352267) (lf 1105978) (lf 7453340366678639755276) (lf 352267)) (node (lf 16040452267) (lf 126455380754476) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 1008923970718318650) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 137998776188950) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 112159514787898) (lf 7674638250666331865110) (lf 10134659219)) (node (lf 4228309039) (lf 14227996756) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625000986) (lf 954873079279550536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141303889002688) (lf 1130507971886301232) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85837127663780156267462668) (lf 9329049706) (lf 1044942872669356064) (lf 85837127663780156267462668)) (node (lf 56630151028807) (lf 9150503889449974857772) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 1008922871877861460) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 6051207670890045292552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3424627) (lf 7674512144379207122956) (lf 1204359)) (node (lf 783720904639398026) (lf 918820093004709916) (lf 999913472794427462) (lf 783720904639398026)) (node (lf 121509793800333) (lf 136347495645238) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742821) (lf 1130511267736879112) (lf 7315742821) (lf 7315742821))) (node (node (lf 6346382602072256233604) (lf 1138778) (lf 7010456383720266088468) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 12885426234) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330785989) (lf 1117019159478976570) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 1130525562596212762) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 105560230330379) (lf 1044917583901933590) (lf 14295474325)) (node (lf 106115691389105) (lf 126458870415456) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 1026930673720262728) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 138001460543550) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 136349911810076) (lf 828755801064947750) (lf 6375596059)) (node (lf 7047028807) (lf 1008900881645305900) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 1008923971389489238) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 855758700152094728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 6493947545257412608012) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 9150548916650155622428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 918839882200645690) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929871) (lf 1130500272888872972) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 16644137080) (lf 8560081965106489327636) (lf 1302667)) (node (lf 34638307581975) (lf 12885639232) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 918839884214009920) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264583272) (lf 1130494776941264932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 270359) (lf 116555749425163) (lf 7010555466210603302938) (lf 270359)) (node (lf 15235326147) (lf 963864884029079596) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 8412679180088710447180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 138004682096710) (lf 3293463) (lf 3293463))) (node (node (lf 6510092321) (lf 864776894657511452) (lf 8781559997477323096102) (lf 6510092321)) (node (lf 128107132035209) (lf 117653516009526) (lf 128107132035209) (lf 128107132035209)) (node (lf 108203214782563847118798886) (lf 1117018059967332442) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 7231871349203642138632) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 864776894657298439) (lf 6272640659568023879692) (lf 319495)) (node (lf 3288719403) (lf 1035913683316555804) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 109958276907066) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946225) (lf 1130507970007253012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288473609) (lf 94567328989228) (lf 828747003898052630) (lf 3288473609)) (node (lf 11584825526706189451290) (lf 136352864600136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 991319) (lf 8486511185782886891584) (lf 991319) (lf 991319)) (node (lf 2056413) (lf 1130517866820010022) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 126453166162010) (lf 1044931877552914464) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 864785693569187884) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510223393) (lf 1035940071998275660) (lf 6510223393) (lf 6510223393)) (node (lf 3326247) (lf 6493884492663606050824) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 85767947239452) (lf 999895880608301104) (lf 15235080355)) (node (lf 113813212455107) (lf 105560230330422) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642343) (lf 1117018059967381604) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178845) (lf 855758700689211400) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 5534689831825006821388) (lf 286731)) (node (lf 1035923583015338118) (lf 7896107269240841109532) (lf 1044939574134489150) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 116555749425206) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030211084331) (lf 138004682154094) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1400971) (lf 12885426187) (lf 8781559983183671934988) (lf 1400971)) (node (lf 8781505959783715651750) (lf 475190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 126450683035706) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1130534358420930582) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 123151745236999) (lf 101165136658454) (lf 10403111059)) (node (lf 12886466718) (lf 125358687682646) (lf 12886466718) (lf 12886466718)) (node (lf 1810525) (lf 8265105225299742343240) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 1130517867491098672) (lf 3219847) (lf 3219847))) (node (node (lf 86321998758028) (lf 10469425180) (lf 1044949469739221024) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 8412670155297269645356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 9150611997831264501844) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7010438362724686807048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3424633) (lf 5682272791614206427148) (lf 1335435)) (node (lf 1417261) (lf 954848888949997596) (lf 8781650089261079969866) (lf 1417261)) (node (lf 8707800064226900869260) (lf 123152819290166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 1130517864806744072) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046286980775231620) (lf 15436144742) (lf 101165002129428) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 14362001466) (lf 3959873587) (lf 3959873587)) (node (lf 120960574963908) (lf 7527172407557188288576) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121147447) (lf 137999849668640) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 963880280748900424) (lf 765696601867157530) (lf 5838921751)) (node (lf 140750441922736) (lf 126459138850916) (lf 140750441922736) (lf 140750441922736)) (node (lf 14832803997) (lf 109958679838792) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 7379472334386467536924) (lf 101166210400294) (lf 10671579287)) (node (lf 57729796874309) (lf 1026915280557473836) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062975421309026468) (lf 1026938370301657174) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162439) (lf 936823494652723208) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 7453178237092054122508) (lf 10000343173)) (node (lf 95119232770189) (lf 85769021243420) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1008911876090232890) (lf 14966989007) (lf 14966989007)) (node (lf 7584210991) (lf 1130514566540247052) (lf 7584210991) (lf 7584210991))) (node (node (lf 1433735) (lf 94561892663307) (lf 855765297758978068) (lf 1433735)) (node (lf 16644571321) (lf 12885770304) (lf 16644571321) (lf 16644571321)) (node (lf 1108007568553951382) (lf 8486457142587358347328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 137999715713060) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 172041) (lf 117653784674315) (lf 7453340374375221149722) (lf 172041)) (node (lf 1613893) (lf 1008900880973905964) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 1035940071327088716) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293467) (lf 1130525566220091472) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 963856087936057372) (lf 936849888971980842) (lf 2885984291)) (node (lf 127556839309448) (lf 126450682773558) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407143526567) (lf 7517061210) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 7010555456314998652936) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 963856091493089308) (lf 7010528436916257636364) (lf 1368199)) (node (lf 3154468903) (lf 1116978477548781596) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 112156226453562) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 1130517865612050452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 105557411676171) (lf 82468069965846) (lf 5436219409)) (node (lf 4094124061) (lf 123158993305676) (lf 4094124061) (lf 4094124061)) (node (lf 991317) (lf 1026926275271098432) (lf 991317) (lf 991317)) (node (lf 140754267504860) (lf 1130500274902138922) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86871888846986) (lf 136348770959450) (lf 12348604448) (lf 86871888846986)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942032) (lf 1117004865827897420) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309867) (lf 8559919828922833928200) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 85769020981276) (lf 999903583229689918) (lf 1351717)) (node (lf 113263389532298) (lf 963880277192015926) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129454227529) (lf 1117019159479058534) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490145) (lf 8781505937789120135176) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 6124985642184786214924) (lf 548899)) (node (lf 58827831877675) (lf 900805694495195164) (lf 8781650082664010203198) (lf 58827831877675)) (node (lf 130305886871749) (lf 1026938369496236086) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 1130488177992351752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 13691314252) (lf 6493929535256949604372) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 14362001462) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 1026943867054456890) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 765696606900404250) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 9329000506) (lf 7674701301061115166742) (lf 14161240211)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 9150548940839411433544) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 104465953628222) (lf 3293443) (lf 3293443))) (node (node (lf 120956816359564) (lf 112160655638556) (lf 1071984262045827104) (lf 120956816359564)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 1117009263874408532) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277119) (lf 8191029983444245594120) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3187075) (lf 828744804203675660) (lf 1597603)) (node (lf 33538124898341) (lf 954848890023739420) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 125351842578486) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 666609718516678668) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 1106026) (lf 6272631656766815633428) (lf 647199)) (node (lf 12416606357) (lf 15435874362) (lf 12416606357) (lf 12416606357)) (node (lf 120960574849172) (lf 8265042170506912530496) (lf 120960574849172) (lf 120960574849172)) (node (lf 7986798679) (lf 138001460477984) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 1008918476045942860) (lf 6272631660065350516762) (lf 963857191810515078)) (node (lf 5033730115) (lf 15435907174) (lf 5033730115) (lf 5033730115)) (node (lf 6510338139) (lf 954875277229064268) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 138001863196740) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 774704903854850076) (lf 1071957877524906022) (lf 14966579351)) (node (lf 57729259970569) (lf 9150620983040286703660) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 9150621006130030886998) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 6272631650169745866760) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 94567060045835) (lf 765688905285763084) (lf 11074117765)) (node (lf 130304007577741) (lf 8486511165991677591580) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 105560632983610) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 1130534357749841932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 954857688331354156) (lf 8560145015501272629268) (lf 1695919)) (node (lf 33539064422427) (lf 116561655005256) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510272597) (lf 8265105220901695832128) (lf 6510272597) (lf 6510272597)) (node (lf 136905708339384) (lf 1130534359360454692) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 32437539397651) (lf 1035945568885194763) (lf 1044926379994693664) (lf 32437539397651)) (node (lf 55531042086981) (lf 1116987273641410604) (lf 55531042086981) (lf 55531042086981)) (node (lf 122609909481630) (lf 8412724216084984234060) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178785) (lf 1130534363252768862) (lf 3178785) (lf 3178785))) (node (node (lf 3422904355) (lf 1035913683047727132) (lf 855785096081817648) (lf 3422904355)) (node (lf 50032947060803) (lf 900825483422728246) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071984270166999206) (lf 1026943867859796064) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391829) (lf 8781442887394336833544) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900799099506311300) (lf 85771236016156) (lf 8560054939110678544396) (lf 900799099506311300)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 112157300195386) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 137998775877654) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456905) (lf 123151745204235) (lf 6493992586751244533782) (lf 11879456905)) (node (lf 1564735) (lf 13691125836) (lf 1564735) (lf 1564735)) (node (lf 991305) (lf 7822338331533634011208) (lf 991305) (lf 991305)) (node (lf 7449862207) (lf 138000118366250) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236565) (lf 123154631360608) (lf 130854232637472) (lf 18143888236565)) (node (lf 125907840311429) (lf 900814490588217388) (lf 125907840311429) (lf 125907840311429)) (node (lf 140752589668560) (lf 963886875604074580) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 666607513789169672) (lf 3211569) (lf 3211569))) (node (node (lf 15369281699) (lf 7527136358968959959068) (lf 114361557975110) (lf 15369281699)) (node (lf 44535388921925) (lf 109958276907062) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044872) (lf 137998776573974) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424613) (lf 8191237149027105013768) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7010429357724455305228) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 7896125283639350624284) (lf 1044942872669372484) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1117010363385823286) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535279146) (lf 1130496974085505032) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293082253) (lf 14362402902) (lf 693635708623208468) (lf 95118293082253)) (node (lf 106114751766673) (lf 15435874358) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 125351842578490) (lf 1744981) (lf 1744981)) (node (lf 1126035161941164210) (lf 1130511268944838682) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525670547) (lf 963875882433953856) (lf 882787995034877974) (lf 117108525670547)) (node (lf 1441187619047702576) (lf 868442) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 8412724213885960978504) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 138003608961118) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 125354795368476) (lf 7010555471708161441828) (lf 4228128799)) (node (lf 40136939708425) (lf 1008900880974168108) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425509) (lf 117654858448982) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 828747002958528520) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8559964867118130970636) (lf 2483101701)) (node (lf 26941055082509) (lf 8265105201110486532124) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1117019159478976566) (lf 7449747535) (lf 7449747535)) (node (lf 130307430383788) (lf 137998104789004) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187975) (lf 1138800) (lf 6494019607249497178132) (lf 1187975)) (node (lf 12349489300) (lf 109964048269376) (lf 12349489300) (lf 12349489300)) (node (lf 5839052823) (lf 7822338327135587500096) (lf 5839052823) (lf 5839052823)) (node (lf 16712130775) (lf 138002668584992) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214780949) (lf 1008922874092453972) (lf 828755800259641370) (lf 2214780949)) (node (lf 5570650179) (lf 16643981418) (lf 5570650179) (lf 5570650179)) (node (lf 6376087639) (lf 954875278705459276) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 138002265882694) (lf 3260687) (lf 3260687))) (node (node (lf 6509830173) (lf 774704904928591900) (lf 8781505954281794551846) (lf 6509830173)) (node (lf 7047028745) (lf 105557411708982) (lf 7047028745) (lf 7047028745)) (node (lf 65428391780423) (lf 1035951066443415642) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244363) (lf 738665110377365512) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 774704906874748956) (lf 76970511826956) (lf 13221798021)) (node (lf 1062946280693907596) (lf 8486529180390187106332) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 109957203165242) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040706222) (lf 1130493676355878932) (lf 16040706222) (lf 16040706222))) (node (node (lf 2214731789) (lf 94567328858156) (lf 8781650059574266019860) (lf 2214731789)) (node (lf 32439015923739) (lf 125357748158536) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510272585) (lf 9150548936441364922432) (lf 6510272585) (lf 6510272585)) (node (lf 761917) (lf 1130507971215212582) (lf 761917) (lf 761917))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 882802288551657504) (lf 50031738707987)) (node (lf 117111478853827) (lf 864785692495446060) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690051105) (lf 8486529206778466173004) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 5682227753418909384712) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 900805692213379100) (lf 7453340386469849055280) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 105559156588598) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 1117015860944175200) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 999900281473581064) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109960827576452) (lf 11543085067) (lf 8560081960708442816524) (lf 109960827576452)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 116555346772026) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 1130500273559961622) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 105557411708935) (lf 6494019608349008805910) (lf 1812111379)) (node (lf 4362592287) (lf 123159530176596) (lf 4362592287) (lf 4362592287)) (node (lf 52232909905995) (lf 9150503904843137646664) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014103650366) (lf 1130531061228175402) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 1044939574134423584) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 116555346821204) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 666607516339306504) (lf 3326257) (lf 3326257))) (node (node (lf 15369281669) (lf 8265006121918684200988) (lf 1044949475108126800) (lf 15369281669)) (node (lf 51132458688581) (lf 1008918473160097846) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899593) (lf 137999850315814) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424615) (lf 1044909887320539144) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 8781587002582412951560) (lf 286725)) (node (lf 10847144912193109417990) (lf 9150449837458353291292) (lf 8781532989073698357310) (lf 10847144912193109417990)) (node (lf 100344827939109294114947084) (lf 1008922871206674486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 138002266234954) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 614411) (lf 475147) (lf 8781505939988143390732) (lf 614411)) (node (lf 12819226791) (lf 11543593004) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 117655261069370) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 1130514567211335702) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403094675) (lf 117653516009483) (lf 8191147084731138834454) (lf 10403094675)) (node (lf 96111964126363120197550110) (lf 136353669906516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765570287955624935450) (lf 954873079682203720) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 1130511270421233712) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 136348770959466) (lf 111055641034784) (lf 85837127663781805736230924)) (node (lf 56630687899719) (lf 7896161321232462676012) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 9150593983432754987092) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 6272568599774962565128) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3252619) (lf 8191020978444014092300) (lf 1335431)) (node (lf 95669055742090) (lf 918820093407363100) (lf 1044949469739221062) (lf 95669055742090)) (node (lf 130305886822541) (lf 1026943867054456886) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742797) (lf 74774642999304) (lf 7315742797) (lf 7315742797))) (node (node (lf 7526974222789667537028) (lf 15033491552) (lf 693635711173345300) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 13422362682) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510330785941) (lf 7517061178) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 1130531060154433562) (lf 991351) (lf 991351))) (node (node (lf 14295408773) (lf 105562176880704) (lf 8560226081394077073430) (lf 14295408773)) (node (lf 141300197695665) (lf 15033253984) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305037) (lf 9150611991234194735176) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 1130514569895690302) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 774704901438930972) (lf 828759099599880230) (lf 4228112407)) (node (lf 4899528713) (lf 9150593961442522431532) (lf 4899528713) (lf 4899528713)) (node (lf 1062977070778040516) (lf 1008923971792142422) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178821) (lf 882780298318970888) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 828747003226963980) (lf 4630683653)) (node (lf 97318390292645) (lf 1008892084881145884) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 954868679756480570) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 1130507969470382092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433739) (lf 94561624227851) (lf 855785094202769428) (lf 1433739)) (node (lf 11437512784544503578662) (lf 123158187999296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068439) (lf 7896161332227578953792) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956300009) (lf 1130496975964553252) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 188425) (lf 116557561593940) (lf 909828290133966874) (lf 188425)) (node (lf 14161633475) (lf 864785690750566444) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 963882477557563468) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 1130517869235929162) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972919820304) (lf 900805692213346332) (lf 7010555475006696325162) (lf 87046201075363972919820304)) (node (lf 127557309112516) (lf 6040272950) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407277777123) (lf 126450951569498) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 747672309632122888) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 864776899690758172) (lf 828753600296828940) (lf 581639)) (node (lf 3288719399) (lf 1035913683719208988) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 109958679560250) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 1130511268542185492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 94567329038380) (lf 792716001010778134) (lf 5435957257)) (node (lf 11584834533905444192282) (lf 116561923440716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8120967253) (lf 1008911876761583680) (lf 8120967253) (lf 8120967253)) (node (lf 2105581) (lf 1130525563401519142) (lf 2105581) (lf 2105581))) (node (node (lf 87421711769747) (lf 7114276871) (lf 1071953475719790624) (lf 87421711769747)) (node (lf 117111747322053) (lf 864785693971841068) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600452128) (lf 9150621000632472748108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 7231754255613330292744) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1008892084880883740) (lf 882809992917844030) (lf 12013887651)) (node (lf 113263389532354) (lf 1116998268757737526) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454243913) (lf 1117018059967430756) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 7674701293364533772296) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 5682263784414951669772) (lf 548875)) (node (lf 126455045701766) (lf 900805693421453340) (lf 1071961172301365310) (lf 126455045701766)) (node (lf 130306155323595) (lf 1117009263874179126) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564976683) (lf 1130480481410842632) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1663115) (lf 12886040640) (lf 8781650055176219508748) (lf 1663115)) (node (lf 1450033) (lf 12885426230) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 7114276922) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 137999044313114) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 126452897726522) (lf 936849887629803542) (lf 12013723795)) (node (lf 105565935485086) (lf 126458199326806) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321755) (lf 8412679177889687191624) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 1130525564072607792) (lf 3227907) (lf 3227907))) (node (node (lf 120956816408724) (lf 10469457948) (lf 1071971067906097184) (lf 120956816408724)) (node (lf 98531217821732469624815622) (lf 954857686116761644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1035944469642133588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 7231799291609604079624) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3449251) (lf 6051207673089068548108) (lf 1597579)) (node (lf 26941055131685) (lf 8265096193911231774748) (lf 8781695125257353756746) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 1117015860944044086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 1130525561388253192) (lf 7584194605) (lf 7584194605))) (node (node (lf 253969) (lf 15435874315) (lf 855765297221861396) (lf 253969)) (node (lf 1466531) (lf 737338) (lf 1466531) (lf 1466531)) (node (lf 120960574963860) (lf 7822320312737077985344) (lf 120960574963860) (lf 120960574963860)) (node (lf 974951) (lf 138000118136864) (lf 974951) (lf 974951))) (node (node (lf 84023517546408279781031942) (lf 109960491647048) (lf 101165404782618) (lf 84023517546408279781031942)) (node (lf 140750441873584) (lf 15301689444) (lf 140750441873584) (lf 140750441873584)) (node (lf 14832738461) (lf 1117002666804592712) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 1130531062570352702) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 7527046286976412385308) (lf 909828290939273254) (lf 12819095707)) (node (lf 44535120437257) (lf 9150611975841031946284) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070777794724) (lf 9150611998930776129622) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211591) (lf 999873890375434248) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 8191048000041778364428) (lf 11074084997)) (node (lf 130303739125901) (lf 85769423896604) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1026926274868150330) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 1130517865075179532) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695879) (lf 864785690750451723) (lf 7453340371076686266388) (lf 1695879)) (node (lf 34638710399027) (lf 12885819456) (lf 34638710399027) (lf 34638710399027)) (node (lf 135254360342678) (lf 954868681233039424) (lf 135254360342678) (lf 135254360342678)) (node (lf 140754200477928) (lf 1130514568150859812) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 270345) (lf 117657073041494) (lf 999889283538255904) (lf 270345)) (node (lf 46734412161093) (lf 1026915279751823404) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269340830) (lf 112157300310092) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326235) (lf 1130531063778312272) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 85767947206684) (lf 7453340383171314171946) (lf 2886000675)) (node (lf 127557309112456) (lf 7114014774) (lf 127557309112456) (lf 127557309112456)) (node (lf 135805726941351) (lf 136347495776346) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 7231916385199915925512) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 765688907164893196) (lf 1122313)) (node (lf 4228243499) (lf 1116978477548830748) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461164236816) (lf 1008918473160097850) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 1130525562193559572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731940489) (lf 112159514787894) (lf 1044917583901622294) (lf 9731940489)) (node (lf 4362575917) (lf 125358016593996) (lf 4362575917) (lf 4362575917)) (node (lf 8120967241) (lf 1035933474525855808) (lf 8120967241) (lf 8120967241)) (node (lf 7986864223) (lf 138001058709546) (lf 7986864223) (lf 7986864223))) (node (node (lf 85772310036618) (lf 123152416636939) (lf 111063023042592) (lf 85772310036618)) (node (lf 125907571875973) (lf 7896107278036934131756) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709958095056) (lf 963886874530332756) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375405) (lf 8781280757807751200776) (lf 3375405) (lf 3375405))) (node (node (lf 1315075282931302404) (lf 85769423634460) (lf 1044939579503476798) (lf 1315075282931302404)) (node (lf 112163810721930) (lf 109957203165238) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500738633) (lf 136347495825514) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 882780298453483528) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 6272559594774731063308) (lf 77978150488493595035746308)) (node (lf 32438747488291) (lf 900805694897848348) (lf 8781695118660283990078) (lf 32438747488291)) (node (lf 112713566560397) (lf 1035945568885194806) (lf 112713566560397) (lf 112713566560397)) (node (lf 58830516477995) (lf 137997836353544) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 13691347020) (lf 828744804740546580) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 737334) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 123152416636986) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1130496975293464602) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 7516667915) (lf 8191210135125922136086) (lf 1220629)) (node (lf 35738356260913) (lf 15033172058) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1008916274136957000) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 16845832262) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 116558702215196) (lf 828753601907441700) (lf 1302559)) (node (lf 44535120453701) (lf 8412679162496524402732) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678058756990325784612) (lf 1008923970718351446) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 8559964864919107715080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7010438364923710062604) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 954848890426392604) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1117018059967332406) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 1130484879725854732) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 868363) (lf 6493992585651732906004) (lf 647215)) (node (lf 12013838485) (lf 868410) (lf 12013838485) (lf 12013838485)) (node (lf 1761367) (lf 8412616123096857378880) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 138001863180320) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657878806662) (lf 112157300195339) (lf 6493992588950267789338) (lf 117657878806662)) (node (lf 5570601027) (lf 15435956326) (lf 5570601027) (lf 5570601027)) (node (lf 6510338135) (lf 8265096220299510841420) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 1130517868833275972) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 8264916049926136627228) (lf 855775193363628070) (lf 14966841503)) (node (lf 7047094345) (lf 94565517049900) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 117655261233238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 6493992579054663139336) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 105562176487435) (lf 792710503452639244) (lf 13221601413)) (node (lf 130303739076749) (lf 1008892085552283676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065200842) (lf 1116998268757737530) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16040902862) (lf 1130485979774369812) (lf 16040902862) (lf 16040902862))) (node (node (lf 7600842271574581133446) (lf 963864887317676076) (lf 8781505944386189901844) (lf 7600842271574581133446)) (node (lf 34638576115755) (lf 117661166649416) (lf 34638576115755) (lf 34638576115755)) (node (lf 5839167561) (lf 8412679173491640680512) (lf 5839167561) (lf 5839167561)) (node (lf 140754200363192) (lf 1130496976098770982) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 50029725442067) (lf 117657073172566) (lf 909820588183601184) (lf 50029725442067)) (node (lf 97926090784102505085681668) (lf 7379562415175108132908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 1008918473831350348) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 1130534363923857512) (lf 3277089) (lf 3277089))) (node (node (lf 6644129827) (lf 85769423601692) (lf 936849889374634032) (lf 6644129827)) (node (lf 58829979623499) (lf 918839882200645686) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108013067185963174) (lf 9150612004428334268512) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424597) (lf 855785093397463048) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900799099506311300) (lf 1116978478823964700) (lf 8781415867995595816972) (lf 900799099506311300)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 112157702848570) (lf 123709085556881) (lf 123709085556881)) (node (lf 958563) (lf 1130493676490096662) (lf 958563) (lf 958563))) (node (node (lf 14026940553) (lf 9329000502) (lf 7010501420816051503126) (lf 14026940553)) (node (lf 35738356244535) (lf 136353133035596) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189259) (lf 918844281186779208) (lf 52233044189259) (lf 52233044189259)) (node (lf 210014640652382) (lf 1130514568553513002) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 1117015862219309152) (lf 909831583300042784) (lf 18143888236557)) (node (lf 125908377182341) (lf 900814490990870572) (lf 125908377182341) (lf 125908377182341)) (node (lf 140752589652176) (lf 963886876006727764) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244337) (lf 6493920521460625080328) (lf 3244337) (lf 3244337))) (node (node (lf 11611185285) (lf 7822284264148849655836) (lf 122058139484230) (lf 11611185285)) (node (lf 51132727140427) (lf 109958679560246) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835916005) (lf 137999045009434) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 8560172030501967134728) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 7231790286609372577804) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 918820091930968092) (lf 8560226106682844512324) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 126450683035702) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355929156955920744490) (lf 1130500272620437512) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552868493) (lf 14362435670) (lf 6125012668180596998164) (lf 112711552868493)) (node (lf 864788446912544912) (lf 868406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820741) (lf 1117018059967332410) (lf 6241820741) (lf 6241820741)) (node (lf 991349) (lf 137999044624410) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 963875879145439243) (lf 8560172038198548529174) (lf 14295408787)) (node (lf 1441187619047702560) (lf 917594) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820701) (lf 9150593976835685220424) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 138004682702958) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 126454307012636) (lf 8560081973902582349860) (lf 6375612447)) (node (lf 5436416071) (lf 94565114265644) (lf 5436416071) (lf 5436416071)) (node (lf 125909316706469) (lf 117655261102166) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 738665108095631368) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 6051225687487578062860) (lf 4630585349)) (node (lf 59926672416805) (lf 8412679153700431380508) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 136347495776310) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 16643981319) (lf 828755799856988180) (lf 1302673)) (node (lf 11946721428) (lf 112163071557696) (lf 11946721428) (lf 11946721428)) (node (lf 52232641470535) (lf 918839883140268096) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 122053643190304) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675913) (lf 1026937272601968724) (lf 7453250302382673575962) (lf 1543675913)) (node (lf 6644392003) (lf 16643981424) (lf 6644392003) (lf 6644392003)) (node (lf 6376087631) (lf 9150539935839179931724) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 138002668585030) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 774704905331245084) (lf 909818389160575014) (lf 53328528777233)) (node (lf 128107132035269) (lf 109955995090998) (lf 128107132035269) (lf 128107132035269)) (node (lf 65428391780391) (lf 123152416637018) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260747) (lf 8781388844198808289288) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 909804095509102604) (lf 1105927)) (node (lf 1062944631225090188) (lf 1026906484061798428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1008916274136809530) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407076245678) (lf 1130494775867523092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 8781695095570539806740) (lf 3288473613)) (node (lf 11584834534455804051498) (lf 126457259802696) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 794711) (lf 1008911876090445888) (lf 794711) (lf 794711)) (node (lf 1711431637323710524) (lf 1130511269750145062) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85231410240267290920763402) (lf 123151745499143) (lf 96761721258016) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 8265006130714777223212) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338129) (lf 1026932872340865100) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 630578716770140168) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 918820090991296540) (lf 8191210149419573297200) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1008911876090232886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 1035953266137808996) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473755) (lf 1044936277747367944) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 11543863340) (lf 855785093665898508) (lf 1138699)) (node (lf 16040468655) (lf 11543461932) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 116555749425210) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 138001058545686) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 105557411708939) (lf 7010555464011580047382) (lf 1812127763)) (node (lf 4228341815) (lf 125358553464916) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 7896161336625625464904) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 1130534359763107882) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 126453166194790) (lf 1071961172301299744) (lf 33537050976269)) (node (lf 8412670170696942895236) (lf 8412634126500250615852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 116555749474388) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 8559955857719852957704) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1071978769453793374) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1026932871938015286) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 138000118751274) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3228009) (lf 1071931485487415304) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 8781650052977196253192) (lf 548869)) (node (lf 88859811120685952352403462) (lf 7527172387765978988572) (lf 936853181466984510) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 1026937269984591926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 138002668888144) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155211) (lf 1138746) (lf 909804095509413900) (lf 1155211)) (node (lf 16040452263) (lf 11543642156) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1117010363385823290) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130517865746268182) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 9060433978) (lf 8560081966206000955414) (lf 12013707411)) (node (lf 105565935485086) (lf 14362034262) (lf 105565935485086) (lf 105565935485086)) (node (lf 12765561280206010400794) (lf 9150539933640156676168) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 138000521019440) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 136348770959472) (lf 122052099489824) (lf 86322065875085)) (node (lf 56630687883331) (lf 954857685043019820) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 8486529211176512684116) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 6493929528659879837704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3375481) (lf 8559955859918876213260) (lf 1597575)) (node (lf 94569476931722) (lf 9150503880653881835548) (lf 1071971067906097222) (lf 94569476931722)) (node (lf 8707854109071898132676) (lf 1035951066443415606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742765) (lf 137997836664840) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046280383705464964) (lf 15301927012) (lf 747678904554356756) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 13690830906) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 136347495776314) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 105560632983563) (lf 8781650060673777647638) (lf 954848892909928580)) (node (lf 1153027620231119024) (lf 15033303136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101304989) (lf 1035937872975020104) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 936853183950094398) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 774704901707366428) (lf 855785095410728998) (lf 6375596055)) (node (lf 57729259986953) (lf 8486529189186280128556) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062977070778040484) (lf 9150593984532266614870) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195205) (lf 74771488571400) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7010456379322219577356) (lf 4630814725)) (node (lf 97318390292621) (lf 1026906483659063324) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 963875879145439290) (lf 7449862223) (lf 7449862223)) (node (lf 7584211047) (lf 1130511268005314572) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695883) (lf 94567328563244) (lf 936849887495585812) (lf 1695883)) (node (lf 11437512784544503578646) (lf 125357211287616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830145746) (lf 8265096213702441074752) (lf 135254830145746) (lf 135254830145746)) (node (lf 141303956299961) (lf 1130500274499485732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214764553) (lf 1117009265149542484) (lf 936849887898239002) (lf 2214764553)) (node (lf 15235375299) (lf 900814488306401324) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 963882477960216652) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 1130525565817438282) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 918820090991263772) (lf 8560081977201117233194) (lf 1335331)) (node (lf 114362699776136) (lf 123151745237046) (lf 114362699776136) (lf 114362699776136)) (node (lf 128108608643239) (lf 126451354222682) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 6494019600652427411464) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 900805696709787676) (lf 7453232280287582666764) (lf 1122439)) (node (lf 4228259887) (lf 9150620974244193681436) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 1117002666804314170) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913457) (lf 137998641971220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 101165136347158) (lf 3288604689)) (node (lf 4362575931) (lf 117661435084876) (lf 4362575931) (lf 4362575931)) (node (lf 794709) (lf 1008911877164236864) (lf 794709) (lf 794709)) (node (lf 2105565) (lf 1130531060959739942) (lf 2105565) (lf 2105565))) (node (node (lf 711654513434574986) (lf 9329000538) (lf 104465953177632) (lf 711654513434574986)) (node (lf 125907840344261) (lf 9150449846254446313516) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212113) (lf 112157703094348) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 630578719320277000) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 1026906483658801180) (lf 104465953243198) (lf 15235113123)) (node (lf 927853687049044106) (lf 918844280247222326) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500755017) (lf 126451354255462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 8191210127429340741640) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 666609712812425228) (lf 286739)) (node (lf 126455515504774) (lf 8265042150715703230492) (lf 8191291221909447508030) (lf 126455515504774)) (node (lf 114912724082829) (lf 117653784674358) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076801099) (lf 1130484879457419272) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 13422878792) (lf 5682272796012252938260) (lf 1155085)) (node (lf 62126769446957) (lf 13422362678) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 7516930106) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 1130493676758532122) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 7114014727) (lf 1071957876451164182) (lf 14161207443)) (node (lf 105565935485086) (lf 14362165334) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869909) (lf 963880278534307912) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 1130531061630828592) (lf 3252619) (lf 3252619))) (node (node (lf 120956816408716) (lf 105563585773596) (lf 1044957166320730144) (lf 120956816408716)) (node (lf 98531217821735768226848774) (lf 9150539918246993887276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930162274341) (lf 1035944470044786772) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522875) (lf 675614715594063880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3473785) (lf 6272568601973985820684) (lf 1335443)) (node (lf 33538393350187) (lf 8412670146501176623132) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 1035953265466703926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 1130531058946473992) (lf 7315693645) (lf 7315693645))) (node (node (lf 385041) (lf 15436177510) (lf 81368558338068) (lf 385041)) (node (lf 1466515) (lf 15033172026) (lf 1466515) (lf 1466515)) (node (lf 117112082825364) (lf 7896107289032050409536) (lf 117112082825364) (lf 117112082825364)) (node (lf 974935) (lf 138000520839200) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 109960491778120) (lf 855768595756744730) (lf 118208171532435)) (node (lf 1597507) (lf 15301738596) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1117002666804641864) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1071961172771455038) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 7822194192156302082076) (lf 936849888703545382) (lf 14966579355)) (node (lf 7047028805) (lf 1035922479409578028) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1035945569153761366) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 1044909887320227848) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 8781343810401557757964) (lf 13221568645)) (node (lf 97318390243469) (lf 1116978477548650524) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1035933474257109050) (lf 14966972619) (lf 14966972619)) (node (lf 7449960527) (lf 999876090942701580) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433759) (lf 900814492802809900) (lf 7674701299961603538964) (lf 1433759)) (node (lf 34638710399019) (lf 136352327729216) (lf 34638710399019) (lf 34638710399019)) (node (lf 135254830145686) (lf 9150539929242110165056) (lf 135254830145686) (lf 135254830145686)) (node (lf 1153058410315186360) (lf 1130517866685792292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269787) (lf 1008923970718318603) (lf 792724797103849504) (lf 1269787)) (node (lf 55530505183301) (lf 1035922479140782124) (lf 55530505183301) (lf 55530505183301)) (node (lf 123160269275294) (lf 112157702963276) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375389) (lf 1130534362313244752) (lf 3375389) (lf 3375389))) (node (node (lf 3422871587) (lf 1008892084880850972) (lf 8191210146121038413866) (lf 3422871587)) (node (lf 1044949476249731208) (lf 7516667958) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1108016365787996386) (lf 136347495825498) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3293521) (lf 792708305905909768) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205138888510980100) (lf 85769020735495) (lf 7453250294686092181516) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 11543167020) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1026932871938015290) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992432) (lf 1130534358286712852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 6040240139) (lf 1071939182068498454) (lf 11879456909)) (node (lf 4362575901) (lf 126457528238156) (lf 4362575901) (lf 4362575901)) (node (lf 794697) (lf 1035933474928508992) (lf 794697) (lf 794697)) (node (lf 7986864191) (lf 1130507971483648042) (lf 7986864191) (lf 7986864191))) (node (node (lf 86871821664394) (lf 123154631311456) (lf 114361557975072) (lf 86871821664394)) (node (lf 125908377247941) (lf 8265042159511796252716) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668572) (lf 8265105231896812109908) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457325) (lf 5534689829625983565832) (lf 3457325) (lf 3457325))) (node (node (lf 11611185315) (lf 1116978477548388380) (lf 1071961177267748926) (lf 11611185315)) (node (lf 113263322349706) (lf 1008916274136809526) (lf 113263322349706) (lf 113263322349706)) (node (lf 66528037642313) (lf 137997837049864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375461) (lf 7453367386077380771848) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 6493920523659648335884) (lf 1106053)) (node (lf 58827831894059) (lf 9150485866255372320796) (lf 936856480001867844) (lf 58827831894059)) (node (lf 130305886871693) (lf 117654858416182) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164705535475786) (lf 1130493675550572552) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 7010438369321756573716) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 15033172022) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 123152819290170) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1130500273828397082) (lf 1859763) (lf 1859763))) (node (node (lf 5704491029) (lf 136348770959418) (lf 8560145016600784257046) (lf 5704491029)) (node (lf 35738356162593) (lf 15301640282) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321741) (lf 109958679707720) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 10469720092) (lf 7010528450110397169700) (lf 2214846491)) (node (lf 4899528773) (lf 963864885774172204) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304034852) (lf 1026938369496268886) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 8781325793804024987656) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3375485) (lf 7231799293808627335180) (lf 872488965)) (node (lf 59926403964941) (lf 9150539909450900865052) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465223) (lf 126450951569462) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 1130485979237498892) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 1138794) (lf 7010501419716539875348) (lf 81605370723245044590002182)) (node (lf 12416491669) (lf 917562) (lf 12416491669) (lf 12416491669)) (node (lf 6376054855) (lf 900825485704495168) (lf 6376054855) (lf 6376054855)) (node (lf 7986667575) (lf 16844898336) (lf 7986667575) (lf 7986667575))) (node (node (lf 117658348609670) (lf 112157702848523) (lf 828753601236353050) (lf 117658348609670)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 8412670172889455689804) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 1130525565414785092) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 8412490002516081475612) (lf 8191210143922015158310) (lf 999903581552459926)) (node (lf 5436416009) (lf 1116987273641803820) (lf 5436416009) (lf 5436416009)) (node (lf 61029808365607) (lf 1117010363386036310) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162443) (lf 7010501413119470108680) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 101164465258508) (lf 11074183301)) (node (lf 792728653582860428) (lf 1008892085954936860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 954873077803057210) (lf 1712209) (lf 1712209)) (node (lf 16040902830) (lf 1130488178797658132) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 963864887586111532) (lf 1044916484390305812) (lf 1187857)) (node (lf 34638576115739) (lf 13422510152) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120885333) (lf 963875880487796800) (lf 8120885333) (lf 8120885333)) (node (lf 893021) (lf 1130500274633703462) (lf 893021) (lf 893021))) (node (node (lf 50031738724379) (lf 117656804786262) (lf 999892582073188384) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 7527136367765052981292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338141) (lf 1008918474234003532) (lf 6510338141) (lf 6510338141)) (node (lf 3178789) (lf 5460866824533992112136) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 1116978477548355612) (lf 1044936280431722544) (lf 11208532131)) (node (lf 58829979639883) (lf 954868679756480566) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365787996326) (lf 1035951066711900256) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359067) (lf 101164197134344) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960357789828) (lf 11543085063) (lf 7010555458514021908492) (lf 109960357789828)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 1117004865827602490) (lf 123709085524113) (lf 123709085524113)) (node (lf 958547) (lf 1130494776001740822) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 7516635147) (lf 828753600967917590) (lf 14027202705)) (node (lf 4362592315) (lf 117661971955796) (lf 4362592315) (lf 4362592315)) (node (lf 52233044189211) (lf 8265060189303468556360) (lf 52233044189211) (lf 52233044189211)) (node (lf 210014640652350) (lf 1130517867088445482) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 51129505521691) (lf 1035953267949748324) (lf 936853181466918944) (lf 51129505521691)) (node (lf 8412670172896167502018) (lf 9150485875051465343020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 9150548947436481200212) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 828743704423596040) (lf 3260721) (lf 3260721))) (node (node (lf 15369347237) (lf 7896071240443822080028) (lf 127555697705030) (lf 15369347237)) (node (lf 59928820162635) (lf 1117002666804314166) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608659657) (lf 16845283360) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506533) (lf 936823494653034504) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 666609715362562060) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 8265060165114212745244) (lf 1044946171204288582) (lf 90068884532267569981440010)) (node (lf 121510062301325) (lf 7114276918) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 138001058430984) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 737287) (lf 6272586620770541846548) (lf 112710479093893)) (node (lf 105564995961004) (lf 917558) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704818709) (lf 126450951569466) (lf 5704818709) (lf 5704818709)) (node (lf 958565) (lf 1130514567479771162) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 105559156588555) (lf 936831191234428950) (lf 10537312389)) (node (lf 1441187619047604256) (lf 16643981402) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241755165) (lf 8486529204579442917448) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1130511271360757822) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 10469851164) (lf 8191210142822503530532) (lf 2080595991)) (node (lf 57729796874311) (lf 94565516918828) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132933) (lf 1117010363385856086) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 792708304429383688) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 6125012663782550487052) (lf 1409392645)) (node (lf 33538124849165) (lf 963856089278496796) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989323) (lf 136347495825462) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 1130494775330652172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 16644104312) (lf 7453250299084138692628) (lf 1433745)) (node (lf 12349374612) (lf 116561118134336) (lf 12349374612) (lf 12349374612)) (node (lf 65427317907527) (lf 8265060184905422045248) (lf 65427317907527) (lf 65427317907527)) (node (lf 136356019618006) (lf 138003608223776) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 188437) (lf 1035944471856726100) (lf 7674611231267590848538) (lf 188437)) (node (lf 13624713411) (lf 94561892745260) (lf 13624713411) (lf 13624713411)) (node (lf 6376087583) (lf 963882476483821644) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 138003608223814) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 936839987327451174) (lf 53330676293661)) (node (lf 114912455598217) (lf 112155286782006) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 123152819290202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 6272640657369000624136) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 85771235541020) (lf 7010501415318493364236) (lf 73735)) (node (lf 1062946280693858444) (lf 1026906484464451612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 1026930672914726970) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407076245678) (lf 1130496974890811412) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 1008900883859898412) (lf 693636808134836246) (lf 5435957261)) (node (lf 11584834534455804051482) (lf 13422641224) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120885321) (lf 105560633196608) (lf 8120885321) (lf 8120885321)) (node (lf 2105595) (lf 137999849930790) (lf 2105595) (lf 2105595))) (node (node (lf 85232590831888008332066826) (lf 123151745499147) (lf 936845484885409824) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 8412580083304722071596) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338081) (lf 1026932872743518284) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 6051162634893771505672) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 954848888547131420) (lf 8560145030894435418160) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1026926274868150326) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755045) (lf 9150621013826612281444) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 1071957875511640072) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 442379) (lf 936849886958714892) (lf 106507)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1117009263874179130) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 1130507970141470742) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 109960491499578) (lf 7231916392896497319958) (lf 3422773267)) (node (lf 4228341807) (lf 126458065109076) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 954873078205808712) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 101166881873968) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 1117019160754192486) (lf 107756837699616) (lf 85837127663781805736280084)) (node (lf 8412670172895966150788) (lf 918828889097732140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 1117009263874228308) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 5682272789415183171592) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 8486367050803601473564) (lf 1071984267011932264) (lf 1368103)) (node (lf 59928820162629) (lf 1035940071326974006) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 138000521404464) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309929) (lf 8560199052099731406856) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548871) (lf 3506539) (lf 8781695088973470040072) (lf 548871)) (node (lf 95668720124038) (lf 7822320292945868685340) (lf 999903577189695550) (lf 95668720124038)) (node (lf 100344827939109294114897932) (lf 116555346772022) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030211084363) (lf 138003608412254) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1269899) (lf 12886007872) (lf 8191264172823892541452) (lf 1269899)) (node (lf 16040583343) (lf 136350985551916) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 123151745499194) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1130525562327777302) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 9328869434) (lf 855785094336987158) (lf 14161191059)) (node (lf 12886466734) (lf 123159664394326) (lf 12886466734) (lf 12886466734)) (node (lf 12765570287405265141786) (lf 963880277460566088) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 1130514568956166192) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 94568469331996) (lf 127550328717344) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 8265096202707324796972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1035953273856082082) (lf 1026937270387376212) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 828744803935240200) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3408249) (lf 8781316788803793485836) (lf 1204363)) (node (lf 95668988559498) (lf 7896161312436369653788) (lf 1071984262045827142) (lf 95668988559498)) (node (lf 8117504253868195217548) (lf 123152416636982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 1130514566271811592) (lf 7584194661) (lf 7584194661))) (node (node (lf 7527046286980976582794) (lf 15301959780) (lf 765693303332274196) (lf 7527046286980976582794)) (node (lf 1466419) (lf 14227767354) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 136347495825466) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 137999715434528) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 918844284475113544) (lf 747682203089240090) (lf 1237015)) (node (lf 140750441922744) (lf 136354475212896) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832804045) (lf 9150620998433449492552) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1130517868430622782) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 7084324429206577840156) (lf 882806693175001126) (lf 6375858207)) (node (lf 5436416069) (lf 1026915280154820652) (lf 5436416069) (lf 5436416069)) (node (lf 1044961022799544484) (lf 1026938369899003990) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227973) (lf 909801896485847048) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 693631313126834188) (lf 9463472261)) (node (lf 130304007577771) (lf 1035913683048022044) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 105559156588602) (lf 14027448523) (lf 14027448523)) (node (lf 7584211023) (lf 137998105100300) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302663) (lf 94561892663303) (lf 7231979442191768993812) (lf 1302663)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 122060220809366) (lf 8412670166292385923136) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775456441) (lf 1130507971080994852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270357) (lf 117653784674311) (lf 999900282681540634) (lf 270357)) (node (lf 1017928978064244931) (lf 94564040261676) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123160269340878) (lf 1008918473160212556) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277083) (lf 1130534361910591562) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 954848888547098652) (lf 855785095679164458) (lf 2617548835)) (node (lf 1044949476249731208) (lf 125351036928054) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407277777063) (lf 1117019159478976602) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 8560054936911655288840) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 918820095219302428) (lf 828755799320117260) (lf 1237127)) (node (lf 7449485359) (lf 85769424027676) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 954875276826345530) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 1130514567077117972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 3892756491) (lf 855766396733489174) (lf 5436088337)) (node (lf 4094124077) (lf 13690945612) (lf 4094124077) (lf 4094124077)) (node (lf 696393) (lf 9150593972437638709312) (lf 696393) (lf 696393)) (node (lf 1941725) (lf 1130534359494672422) (lf 1941725) (lf 1941725))) (node (node (lf 711654513434574986) (lf 9329049690) (lf 107764488110112) (lf 711654513434574986)) (node (lf 125908377215173) (lf 7527172396562072010796) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490641) (lf 1117004865827848268) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 7453115184498247565320) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 1035913683047759900) (lf 936853188446388286) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 954873077803057206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642341) (lf 1117019159479009382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 8560145008904202862600) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 6051198665889813790732) (lf 548883)) (node (lf 1400875) (lf 8412616103305648078876) (lf 8560289153779092930622) (lf 1400875)) (node (lf 121509793849541) (lf 1008923970718318646) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801067) (lf 1130485978969063432) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42334217805837) (lf 13422911560) (lf 675621310113693716) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 14227767350) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 136347495645242) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1130494776270176282) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 7114014731) (lf 855766397270605846) (lf 12013756563)) (node (lf 12819218590) (lf 14362214486) (lf 12819218590) (lf 12819218590)) (node (lf 6241869901) (lf 963880278936961096) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 1130534360165761072) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 109961632350236) (lf 1071978764487606304) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 963864884297777196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280644) (lf 116555749605460) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244351) (lf 7674521149379438624776) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3539321) (lf 6493929530858903093260) (lf 1597587)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 125351439925302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 1130534357481406472) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 868359) (lf 909808493555613716) (lf 385055)) (node (lf 12416606373) (lf 15301640250) (lf 12416606373) (lf 12416606373)) (node (lf 990909030104334484) (lf 900825484630753344) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974903) (lf 16845832224) (lf 974903) (lf 974903))) (node (node (lf 86871553228934) (lf 112159514902604) (lf 84667093221402) (lf 86871553228934)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7896161338824648720460) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 7895981168451274506268) (lf 999900283486847014) (lf 12819095703)) (node (lf 4899512329) (lf 1035922479812231212) (lf 4899512329) (lf 4899512329)) (node (lf 61029942616135) (lf 1035945569556414550) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 1071931485487104008) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 747674506507845644) (lf 10000375941)) (node (lf 130304007577765) (lf 8412724189696705167388) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 105560230330426) (lf 16040714443) (lf 16040714443)) (node (lf 7449960495) (lf 1130525561656688652) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695903) (lf 918828891312324652) (lf 8191210134026410508308) (lf 1695903)) (node (lf 34638710399003) (lf 112163608428616) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108007568553951382) (lf 963875879414054976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477880) (lf 1130525563267301412) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 50029859676187) (lf 1026938372113596502) (lf 101166210138144) (lf 50029859676187)) (node (lf 55531042054213) (lf 94565114003500) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926440472734) (lf 1117004865827717196) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490077) (lf 1071978764957499486) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 1026906483658768412) (lf 8781505956480817807402) (lf 6644097059)) (node (lf 1663051) (lf 136347495383094) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1026943867457142880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 8191147077034557440008) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 85771235967004) (lf 8191120057635816423436) (lf 79174032212100)) (node (lf 4228243495) (lf 11543199788) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 1035940071326974010) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 1130488178931875862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 9328869430) (lf 6272631657866327261206) (lf 14026940557)) (node (lf 4094009373) (lf 13691076684) (lf 4094009373) (lf 4094009373)) (node (lf 991329) (lf 105560633327680) (lf 991329) (lf 991329)) (node (lf 7986733119) (lf 1130511270018580522) (lf 7986733119) (lf 7986733119))) (node (node (lf 1286173) (lf 123152819290123) (lf 122058139484192) (lf 1286173)) (node (lf 117111747289221) (lf 8412616112101741101100) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 8412679184486756958292) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178801) (lf 5682263782215928414216) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 7379562406379015110684) (lf 1044942878038360132) (lf 125905692565667)) (node (lf 1679437) (lf 1026930672914726966) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 137998105485324) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391845) (lf 7674728314962298044424) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 828743704692031500) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 7822338307344378200092) (lf 999906875724578884) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 117655261069366) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535475754) (lf 1130494775062216712) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 81000834017453136398098442) (lf 14227767307) (lf 675621312663830548) (lf 81000834017453136398098442)) (node (lf 106114751783085) (lf 15301640246) (lf 106114751783085) (lf 106114751783085)) (node (lf 963886882651390098) (lf 1117015860944044090) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 1130507970409906202) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 918839882200645643) (lf 8781505945485701529622) (lf 10537312403)) (node (lf 35738221944865) (lf 15435874394) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510321693) (lf 1117002666804461640) (lf 6510321693) (lf 6510321693)) (node (lf 3416479) (lf 138002669437008) (lf 3416479) (lf 3416479))) (node (node (lf 2214846487) (lf 123155772080156) (lf 8560054952304818077732) (lf 2214846487)) (node (lf 57729259987013) (lf 9150548925446248644652) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 1035945568885227606) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 693629111553441800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 7453160222693544607756) (lf 1409359877)) (node (lf 33538393350181) (lf 963856088204754972) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 126451354222646) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 1130488178260787212) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 1106032) (lf 828753600833699860) (lf 1187979)) (node (lf 12349489316) (lf 16643981370) (lf 12349489316) (lf 12349489316)) (node (lf 6376054807) (lf 900825486107148352) (lf 6376054807) (lf 6376054807)) (node (lf 16712130791) (lf 138002265882656) (lf 16712130791) (lf 16712130791))) (node (node (lf 963857191810515078) (lf 1117004867103031372) (lf 6494019610548032061466) (lf 963857191810515078)) (node (lf 5570617411) (lf 917610) (lf 5570617411) (lf 5570617411)) (node (lf 6510338079) (lf 954875278302806092) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 1130534361507938372) (lf 3244303) (lf 3244303))) (node (node (lf 4362346525) (lf 8486276978811053899804) (lf 8560145025396877279270) (lf 4362346525)) (node (lf 57729796874249) (lf 1116987273641852972) (lf 57729796874249) (lf 57729796874249)) (node (lf 56631493189671) (lf 1026943867054456922) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 7231862342004387381256) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 855760899175350284) (lf 13221666949)) (node (lf 1062946280693907620) (lf 9150593952646429409308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434569) (lf 963880277192015930) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407076245678) (lf 137998641659924) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 94564040146951) (lf 8560226080294565445652) (lf 1140957193)) (node (lf 34638576050203) (lf 123158724870216) (lf 34638576050203) (lf 34638576050203)) (node (lf 712789) (lf 963875880890449984) (lf 712789) (lf 712789)) (node (lf 892989) (lf 138001058676774) (lf 892989) (lf 892989))) (node (node (lf 50031738740763) (lf 117655261069323) (lf 855780690384781344) (lf 50031738740763)) (node (lf 112713432342723) (lf 7896071249239915102252) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690051153) (lf 9150593979034708475980) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162407) (lf 5534653800828964536328) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 864776894657544220) (lf 7231979457584931782704) (lf 11476967587)) (node (lf 58829979607107) (lf 963875879145439286) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846502) (lf 123152819372128) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 936849886690279432) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576454) (lf 11543830572) (lf 7453277316283856453644) (lf 109960827576454)) (node (lf 11879702695) (lf 116559775957036) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 963886874261880890) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958515) (lf 1130496975025029142) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 136348770959414) (lf 7010510428015306260502) (lf 1204243)) (node (lf 4362592311) (lf 14227816532) (lf 4362592311) (lf 4362592311)) (node (lf 51133398212635) (lf 918844282260521032) (lf 51133398212635) (lf 51133398212635)) (node (lf 210014640521278) (lf 1130525563669954602) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944730714125) (lf 125351842578443) (lf 999903577189629984) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 918828888023990316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 1008922871206723668) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7010429355525432049672) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565637) (lf 864776896402423836) (lf 130854232637510) (lf 125905692565637)) (node (lf 44535388921869) (lf 112156226453558) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 137999716098084) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359079) (lf 999873890375745544) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 7453151215494289850380) (lf 1138823)) (node (lf 96218878664867) (lf 8412634117704157593628) (lf 1071967769371164742) (lf 96218878664867)) (node (lf 130306155323533) (lf 7516930102) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194667) (lf 1130507969201946632) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552966797) (lf 737291) (lf 828747003763834900) (lf 112711552966797)) (node (lf 97318457409680) (lf 16643981366) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726246480931749908) (lf 126451354222650) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958549) (lf 1130517866014703642) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 1008911876090232843) (lf 999881586957139990) (lf 117108525670533)) (node (lf 1441187618913386528) (lf 125359358771296) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105180088500219139439820828) (lf 1026930673317609544) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3383707) (lf 104461456949310) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 10469900316) (lf 8781505953182282924068) (lf 4228112411)) (node (lf 44535120453641) (lf 8412724198492798189612) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 8412724221582542372950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 101164196823048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 6272586616372495335436) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 963856089681149980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 900825483422728250) (lf 7449731147) (lf 7449731147)) (node (lf 7584211051) (lf 1130496974353940492) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695889) (lf 16643981323) (lf 7010555462912068419604) (lf 1695889)) (node (lf 34638307680295) (lf 117660629778496) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 8412634137495366893632) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 138004682096672) (lf 2039929) (lf 2039929))) (node (node (lf 2214780937) (lf 116557561544788) (lf 8191120065332397817882) (lf 2214780937)) (node (lf 14161584323) (lf 864785690750533676) (lf 14161584323) (lf 14161584323)) (node (lf 6376054815) (lf 8265105227498765598796) (lf 6376054815) (lf 6376054815)) (node (lf 3227927) (lf 138004279394374) (lf 3227927) (lf 3227927))) (node (node (lf 6509830161) (lf 85765799723036) (lf 8560199068592405823526) (lf 6509830161)) (node (lf 128106595131529) (lf 116553870164022) (lf 128106595131529) (lf 128106595131529)) (node (lf 65427854647335) (lf 1117015860944044122) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375437) (lf 828753600028393480) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 85771235573788) (lf 8560027917512914272268) (lf 188423)) (node (lf 1433647) (lf 9150611967044938924060) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1035937872303685690) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1130500273425743892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2214731785) (lf 1035922481624170540) (lf 6272586621870053474326) (lf 2214731785)) (node (lf 11584834534455803985946) (lf 13422690376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 712777) (lf 8412724209487914467392) (lf 712777) (lf 712777)) (node (lf 2056429) (lf 1130514568285077542) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897477251082) (lf 123154631229530) (lf 999895880608120864) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 8486367059599694495788) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 9150611993433217990732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 6272523563778688778248) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 963856087936090140) (lf 8781505959779352690736) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1035933474257109046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273498697) (lf 125351842627684) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 7231979435594699227144) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 1138742) (lf 999900281742016524) (lf 221195)) (node (lf 12819226795) (lf 125355869110316) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 117653784674362) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811091) (lf 1130511268676403222) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 112155286781963) (lf 792716002487304214) (lf 5570256915)) (node (lf 4228341791) (lf 14227947604) (lf 4228341791) (lf 4228341791)) (node (lf 12765570287955625001034) (lf 8412670170690432434248) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17248821441) (lf 855780694075883568) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280076) (lf 7517061131) (lf 999906875724562464) (lf 85837127663781805736280076)) (node (lf 8412670172896167501956) (lf 918828889500385324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 8486511196778003169364) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 675614713043927048) (lf 3424567) (lf 3424567))) (node (node (lf 10846928735012479320070) (lf 864776897476165660) (lf 882809985267433534) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 112157300195382) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 138001460928574) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359083) (lf 8191291192222633558024) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p40116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3af2975c02d25fa00c406781b3035e0fb473c8e731cde3a0c743822b0c2213ec5cd4007800e1d0a46bc2110c962ac238bca830c962a02003c02d25fa00c400d86df05060214987825703fa0bc418392d1061e0c4405280a1019e064c0d981af07de05bc1f680071cf239dc7388e871ce639bc74182670102039422284fb0456235c97140078dbe095c02f800710ea184438b8a9a90eb09b40408f071d963adc7a2822b01ca111497147178c222a0c5598b1905ce0aa435782c30efa1c5c3c282dd09f63b3c1158f0a800f3aac7748e931dee3bcc072826700fe03ec22284fb000d1d0e36f88750e86021497592ed05064be412b930f83ba089a985c321060d4bb6976930b1e1e4be697c8306a6174bac7738743010a21d411486df0516095c13f8227005a4bf4752807f26164bec0728ebea61b1314098530b84fe1d0c042822700464b4421892d501a606cc7a852fb84c6018497d52eb8e8621d41148249049a3bec787808104c24bac0c981b3035e3d447448ebf25aa017c07292fba5c60c4418352eb9d7e4bac06492fb261638ba97dd2eb01924bea985c74300a24c06968806ea5d71d0c02892d1260249dc71747438e860304975474390ea4c2475f86df0e86096c97581af1d1204fc09c930aa5d721d4984827925d54c2e7368e2f00aa4a8a975d2f906151d0e728887526123afc06c92eb04f201f41148243044e3b440168031007e4bf4752817301221c9c382874326160c2c06781b3035e0fb47a88e891e8e03ec27d815ca61721d497c93098dbe096412e808904fe4c12983c25d260b075c113526787de104c2068f411e6e3d340318435065e0e4c3dd8f51089a15342a885530966499a78dc8310f511eee21a8063034202d439987370e0a1c343e387ad08c614bc1c3470f90661cd2003c15d0e8a1d1c384870f0e6a1eec05a800707b121d643a8f1aa5bf02d496f8750a607021c0b452d9a5b205cc0428e50a6030c3c0d792ff827e3a2297ec1ab24714bee0a2813f1cda4bcc744487590ea4bbc77d830725a24b4c1908ebf1e1e08ac1178ed11ca20ad40288e6d00de051471752f986423c6a977c08925dd4bde20683e8a513022c94452f58e261d7a972c2e50db521d6347868514f64b9443a81b31ea214e42678a7890eb21d418352db808e01ba43cc839100121d678d8311150629bc43d92ef1df6085443a887914f64bb41908ebf1e1e4b740728f4d25c610c496a83d525b63d447a3854d08e60fa2972ca6f10f621dc53d86e1035e4b947528155130e062c979c101025d4bc63af80b50e261cea977c27f04454bb675f92eb832606540cb8ea51d124ba604392e4a5cf072c0ff52e5821205b2971c28f25c302d43b792df90621cca96ec0e9051e1dbc3828733016a10d47a052db81ca0a3c3b787750e0a1c3c3998753016a4b547a8854d0aa6070c0b792d902d23a9296cc16f02e205cc7368e5125af013c05052d588823d02969c0c701920c3a968c0bb017a0c3a967c06905064b360ea820680eb019403a48178cda1c6e38d8816a5971b7c346804b009a16a2964c04d24b14b1e370868f06ce12a291cc08702d90c263519238860f0c240668306a58b0d8c3c0c52709511c7638e878083c3077c0f08698a58717dc365417d82aa05f238fc8250e3e210c960c6a30ded1f9e36d85630fce20da95fc7950e3e210c95e52b7891a4ada95ec6af0ded4aee24692b98a524ade09084aaa56b1e543bdc8450ef51f9e41c87e6904304a416247d390561f4a3fbc7dd0fd61e2a3eac8450fa91c6638c877f05891f6628086830fb220ac410448b805a00bc2c343338db620d441d871f0e321f543fb87f109fe163c2c8867b066601142e081c709154ace13e8220a563149c319836d08494abe37d86ca8917121c245835300261e8c4188702a55b1bcc335848190862114408447788ee02fc24052ab8b464aa637384a8a54f00640178376a54b09fc11052a380ca4a86078806ea53f1bec369529da52a40041d08ff4a5370a4494cc75710621dba94bc0bb017e153294ac3b307363fe2949c0c5019600ca948c627251f1a742ca928d8db61fc4415883a83b307640ed8698a517022c7159289889a0fb2943c6b90a8d4a1622880d2a507041c24b52818a4610aa93fc6870d26132293ec6fd0da549ee35b86d0a4f314c42b1527780ca01ba93ac101024949ce291842ea4e301941e08072a4df18dc374526d80ca03c4039526b80ca49a61df8072a4cf0e1c23192658f52498e41887c6a4c309ec32d44cd899a1a24263525f8dba1b842b9525d8ace1594374454b9c4e13ec71543e581160cf41f245478a96033c2a3525b8892153292cc06501e60ef403843e58812111c1f252578db60c6441b88390f2d49560fc81f10065494e31b9252a067050481952538d1e494629586e8a49f143c1e98623249b13fc36d87d52497211441a52498d361b042c89247904e1fbe41c87ee847f143c318823f0db61db440c883ca48b1a3c921c6372483148c374523f8a1e0f4c282523d8a16140291dc46f08ea034a91cc6c10dea209491bc8451085059e0888166a46b1a4c34485d30b9a0a141034b6385da0bbc5b1523394020bac4dd5231891e124401946438c8648be3128b368c8707d454246418c82190c05a521185520bcc17282daa36b484490385bd236948b622d845f1aad) (ReplayFast.packedGroup 6 0x14cc37b53e1a71a3c8a9efcf23087e3cba9edc08727b54f760d5830ea7b70894111802d019a48e29ecc5dd24914f5e0d492e8a7ab021c081818502d54f4e15482fb05b94f4609f93cf8276395a9e6c2872797112c32c53c99d26184474e53b380964eca2a5c54b1c214f1e0ab853d1d414f162288658a787112c06953c1866a004a9dfd3af061d4ef60d7830ea77703ac9b047178e2e0a2c03d93bb050e4e3a9ddc717051601ec9dcc2870cb14ede08192fca5af02ec06092d6a76b4ed49db8e3302e238da9dbc17902e639529dace571d1605dc71c53b380ca01bc05f8658a763019c0d7812ea75310c432c47178e2e0a1c9d493af819e19629d4c717274b0a1c18753819d6e065c741530183263aac0ca81971d264ba473b47178e8607f434686850bae1c5a436c28b10d91c3e05a870f0ec921b63a180070d1a1a1443685d72602011c025930925de1c5c999d333270238fa980c86d00ca4c0298ec4cb0aa14bee221843908624e3498c486da63a1d0c03d886d274a4bec2218e24a5f71d0c03d886d263a4e9407292fb1c32020438252fb811209fc1118227045200b497e92fb00fe38429d2c0e5274a022413f8223044e4c24011802d00624bf49d493a700fe04fc73753a9886210e421f844507da3d0c7a280ef0366034a9d2d3a9274a4eb622193ab827e3a029d4c0810e194e9607287050e1b04fc73b470580c2099c05a87370e1a1d6c39987050ede4e9298ec07b00c21d0c13380070d1a1a1498e93890bae3ad422185bd11562cc49d3863f1d56235c97053a7811209fc111822925f54e9699f8645060e0c4414a53a387d24e341f7803501254e860e585bd04094e7e03092e7040616f4778539790461d6a999c239045e3b0a98ec06500c2099c999806f017602f407580f306164c2471c8eb906224bbc03e931d045e3aaa999c6e10032011c025804925fa4c2471c818d1d4e395c74581770472261a436c1af25a20c3c06180d104fe019c4368eab025e0064080806f1cba051470c531590461c92436d2e910da3a2c9748067025e0064080806f1caa0514708486da5d2019c370812f005e04041f6818b262a051c4368e66a62b3adc436c61115662c640aa899c80f71d0c1338007272e01ec98a8067035e0c1c18783110186034413f8ed3025e4ba47478ea9032a4e64370802f02020fb472d818b1dbe05c4308886d149202d427d87331dc61c142a687510aa6070a03dc07b00fe02047478ed303564cca9cbc0d501c2385c0329396a73b184476f539b81d601ba98ac0071cea017c3a1939904ce4c54769808904fe088c11382292612006c011802d1d524bf407281971d1e01fc09f92e11c2e199c33280eb00e63b841e08ee4a62b001c73a805f0e864e6413380811d5203940cb80b50e661c143b7830725a20c4498a82950456199c3328ec11dc23b94994813f1c2d4e662218edc8e7f017c05a873f02554e5e07080db1c2e4b6c71e539581d202d29c9c8450f054e462d885bd1e7d4e3e067830ea71b022c1f48e47081a3cea9c5c5af1bc94e2607280e11c254e1e675864519d94e163228290a70719942d88de4a70308ac71d537f9dbe16f479c47718ee202529bec8330e514b869708290a6f73a3c9bcc5bd1d35492e34186db249620729bbd3730ded4dd634d92c126e71b6c9258842a6e348dc3f6536f81de4db602880a0a6d7020403081cb267e08643ac936990661d92990d3210eb54d9e030933ea6cb06540b980b501264d8e39988310e4d4d86042804701414d7e31f8c9ca6bb371464f815514c54d6e033807126b31b840238049031d4d5e01a871300da080439080110e0a1ea41c452f7888e4bda98cc43f08863ce238ac7b3016a1c5439e47138eae1d7c38287130e421ec498c53558e1a4d4e39b80b4a6234c4413393131d263bc477a8e190886199c6e28c9f02ae4d4605a87330e6e1c1438687210f5a4c6698c806ca69f0cbc9a6c0b507121cdc9a5c8230f594d261248222a68f1d7c3f287b0a68b01840318edca687020413393430872199c6f28dc5193e0844148876f0e0a1ccc3ab80b5267e055c74753439dc23cec99f84430ebe1c4c3d88389071a0cd42598f43089a15429a0c1c5044d4cfe0e58200a67b3c1499dc5bd26730cd41c752f7810a4bda99bc335097e0e3a99ac5bd07114cce91c827f266300b4113532f84fe089a996c4431e091c26308833509f60f7a003c743000e1c22995cb3704222ad2994c04b24e14c76074843926390a4e14980b4a63f4c7c21c8e28a64f01bc024804b1cb14c9604892eb851e1dc639488330ee121d6024806e8e134c24977828300d21b84183830f040e0c4406080cf032606cc0d58031038a07540c683ed25d61c247568e951c823b147748f0b1e0e05cc27d823313611c2602f932510ea1c24115822f1c7521d602f8874a64b1b840c68e3f1d863a4c7558ef31dee08e40b984fb13614bae0d780c125de4bac73b4007850601a4966800699db33bc3258ceca6472b2431f8aca8e7f1cfc990c8230e6d4c7e13393111c524c7605a866705271cec14987778e261dda98dc611166d4c660028388a62f184458c531584ce4b8c02f80631d014c4e03f80811d254c4607480e11c51001e003930f85064be603482068e8f20343a3470984da020421f8611173608643b287090e6a02d40728e8b09f6)) (q (ReplayFast.packedGroup 6 0x17403f80b50e6e208c3ad87ad0e6a20cc3db87650e8a1ccc4188727067606bc06780c106720fa41f683ef065a1bac19e845525ee37c49d693351c8e05cc9d153ad80fe3b6c71e803b02e6024a99ac05d25cb16f499f4df180ba3aa475a8eb3159316f4a2746eb8182033c19d81af088a064c02e807f016a1cd441987450eca1edc19c83ed065a1cdc41187ad0dd63aa475c8eb5073e4cd2375c33b0182033c0d784450326017403f80b50e6a20cc3a287650f6e0ce41f483ef0e6620c43e386f11e4e3c842af839f08c50ce603f8445032619043788ed927da37fc79184fb0c22322c10c83dd07be0b4416c86eb067119063208eb08e5f0cec0d783031caa033406f80e101ae038c7458eb11d7a3afc7568e391d7250a497b8eab0c833adc16b861109f6322a19dc30325ca39540c980cd00ba39bc73a8e8700fe1904a1c833b1cee51ac74482710e5e1e3c07080d7287639e23c7d2f104010cee97280cf019a2b249728e7504d20c0c74394390c823954737807f1be2064c02e878f1d0613ec3088c8b0dd60b4416c8e7101be02d439a88330e8a1d943db821907ba0f7c19cc631001e0ce419d924b02ea05723c7ce551cde01fc0c980cf018201741f68e81065a0cf42de8e7f07320e243d688230e6e02d406f8e708e771a3434285d719390c0e97281b11cea06cc73e8e71019e03341818ac90c823954737807f04de037c0c9805d0f1e1d7c3f2873b275a02d23c7c26f05ee07fa181d2e5036239d432081b31cfa09bc06780cd00ba0c0c10085ad0cba3a24397c5bd1d01190606680c1038a072c1138e768607017497281b1036639f472a8e6f1cea39c406f830300fe09bc0c980cf019a1b743af87570fca20c439d876f0e5e50cc194829527e61904564472f83624b9473880df1caa39bc03f8e75036639f4137819300ba1d7c3f2873b016a1d6c41187670e5e033c066878f1cee072c16b821d0c9a2b223c7ce55036239bc03f8e7101be03340608223285208a4a318e34860701fc1378193019e033406094370ebe1d6c3f288230e761e3c05a830305ae39dc113803107da3a0c21f8ac8a90f110c75a54858452088aa41c6111dd94e1e138805d01c202d439987371062208c3b7875b052a080431e85ad270d52060d98eb0a8ff20e440f8682a8fb0bd454452e5824e01ac972547b83960b5ca3cc229042d51de17b8bc0a88b0bdca22547597b20bec62354738de23b62a38c22925ad51be31f8c36a8db0b5c181546b819e51a60668658a7db033406081c503964fb2a33c4b30aa6151aa31c03528c551962d6865ca8c705cc04854619df65074768545f8cba3c3aa2ec6e10d0a1b74347808100fa020c7558e3f1de63bc497b84bf099e15bc77a855f1299516e13582611e0151661358f20a8af18447a2545584e63beaa29c3150529514609f8eb6a89f0e641c4544d8b5a0822a25c55f08d1512606780cd0b8e1972a1bc0cd01824b9c0ff93411ced395672a81ad286e511e09f8ebca883111496a5437a86e04fca205321a642080aa20c0cf019a5102a1bc1ab286d511617a8bc2a8871bc477d54418de2196475f543f81760334151543d85f623ea72ad3d7035639f40668e54a87750a471a543988823a02a1bc13f1d6150d621e80b4a8673c041608e78a7bb09e49ee5305a7d6313a3b4c7e50ed13b167628ee901124c12a18d4311d4950760eb941ca8630b5c77d542f87da3c1a3d3c8230f4d50b608093b0a8571e4c3d95429810a0914111542784f619629b1d3630169509641994238e6a02d2931c0b508d2498c39954219dd20b5c780541f8112501214dc0ed0535507604482430449396601a80371cb238cc9b68e5ea8374c54395541985ae085aa0bc069115d505613c830aa827020410b53f9a7f202d2414c69b1051504691c81030321503e13a8226a81b211c3c2c8390f09502e91c810327ae4f4472981451ce1141e03285068e631e4c39854098ed21f94397536d810a03b4126936ca80f1f7c3cc540583ba09f411347118ed2004c3f287109cab4f5c72a54039d0e1bc4744540184ee081a9ffc6c10db6209c41c8836a7fb006402393fb832205aa96fd2df03854fe64068738a5cb4b949fbce710296383a972c1430282384a72bc0bb018e21d272ac0cf035a3a1c3788ac98cb23a22457c277259920a635186c080f701ec76a47d790721f5a3efc82b10511f4639d80b482d33a5c9eb8e7c812f2acc04b82fb1535025e45a86e1012e1f4474593d7276e06ac97e81691ce2395c00c819111624e6c09d8e128fa3050404b88b1028e1f440d793d7025e040472a47d19cde4edc729478390721f4204bce971d624f5c73e8097116204fc09c8e1f1cc2141e0788874812f3ac474b93d71cfa1b741948f011592025c11493db1dda08bc2838e42812f3c0418b80e51d2e4f5c73e81970dbe2a0c04b82590a0f4f5409c8e60812f2acc10782df0f1a1e8442780970dea1abc54d40978f1a1e8442787df0f06211441a8b19012e111421f86f70cf6141a04bc267150637fc5598b19116622bc05a92e10e66198441892e50e4e1444287899d15de025c04f8e42a7eb0fb479153ed844e3bb29f5c31127da4faa5b0cb4f05ea2d829f9d3ed189d4fc675293ef8de23a829f6c2fb05ea2f829f5c2f717954fa610e876710461d6c9f3d33f27cb16b432953e38d5a) (q (ReplayFast.packedGroup 6 0x1cd4419876502aa4b34a52816f294606c4a3c94a7279e39c2a53c171027e394aa3cce550606507c98994a7027e38e475594791d4d529e73b8e351ce651e696b81c928f152960b98eab1d4e07241198216a94751ac97f8e550606507c989819300ba515405a820702aa054c0b7873510661d9438382f1019e031c06086e10dbe1a3c0da94a302e205cca5381011c8a529493a84a906ba0fb4019842b038a4b5c0098229066a085c77954a79cda1bc473554a5819e02ec06083e90146392427d8e4e9c8b0c0ca0f946b28aa4bfc72a9313032603340638057009e527c72254a38606507ca35945505e24bfc72a93130326033c06680c701823afc7558ebd293e1904759833d07d94b3618180cd018e4b32103c303283e51ac1039439a8723bea3d1c39900d9081ea3587a3292a3954181941f26264bfc0c9805d28aa02d439a88330eca0b5c10382170452528a103c303019a031c0e28206a947191ca50c0bb019a0a7aa4ece550606507c98992ff03260174a359455016a1cdc41187ad019a031ca4e549f80ba02d439b88230f5a0e64197949d8712526e2d6820ca933006c104549783a60744318924aa92b0c0ca0f8e552927025c9e48ea4a923392472884fb291f18441ef548d85aa522e167924aa8730c0ca0f94391d55515613594548f474bfca358e550606507c9898193019e033406380c100ba0fa41f6840925ee0fbc3d18efb1dde09cca4480b48f470cb400e802f25fe51ac72a8303283e4c4c0c980cd018e017413580b50f4652243788f36a9131cdc41187ad065a00c402e8399289a0e223d1ce550606507c98992ff0326017413580b50e6620c43d187270dc20634a448eb31c7200ec1cc83530126126409293b4a91309ac97f8e550606507c989805d291606c47508f352912393aa45c26b25fe3954181941f2626017409f8e7f1c6a39bca44c03b26c94bfea35844308823d440d892ff1d7d51ce1f68ef2a4c7157c9315463a9023af2a2fd30b1e313c369858e7a8c8f191c7868f01035e518c7564f0d8c8e033c0668f0d265a1964787544982e62762786c6471e1a3c12a17c2ef24950f5e13582d7001e00440b083d704393c3672a8303283e4c4c3238ee904d6064c02e80b50e6e208c3d680cf0182512478683a528be0e241968335285d517e06780cd0b5a16bca2f54498c8e0c0ca248f0f1d5a1bc478581b128c704fc73c544f8de23c2a323c0cf019a196432353e1874a4d4602e93508c8f191c75f805d1caa0c0c3238007283e4de4758931303264f847558611290e02d439b88230f5a521c06780c100ba192c75b83ed1d6a0cb419e838907323acaa1dc35f0b514f8604b93e11d554fd63788ef6a7c30b5c559532b897e1cfa991c303283e3bb472a9313019e030402e80390392004c10c832d0c224fd2323c303283e033c06680c10dba1b7c32c800706524cac9918647062a3cbc776943b006207541f682571e46184454146478606033c0668659000e1b74194932b2646507c9bc8e550dbe4f843238ea51df64e1412b81d528770c0c06680c7040d191e72a8303283e4c4c0c9805d0c8d4f8672a8303283e4c4c0c9805d1e5e191e32392e2a647033c0668659051a4f849918f2ea7c30a34550828d019e033432c8e550606507c9919430a6571b7418180cf019a19640038329283e4f849958c5119de084477d8eed28731bc477b81b10e194caea0f831526563bb29f0c303283e033c0668659000e4de436e83291caa064c02e86e10dbe50e418a93e11d2e02340b9818d04b226eaa1cd31305263144677864d28623cba9f0c0cf062a3cbca1c8439087e110c9f054399caa0c0ca0f9313032601749705319a6323d0421d8f46a86f3ca40d88e7ca75b1ccc05a5387a5ee3c8a9c2c31505ae2d0a9bcd45b04ca3bb2181c0cf019a19641815335a6263a4c96ac1cb0f1d37c62208e9a8e5f0b5c643433b88823c82181c33b035e0c0c19cc33904e209cc76c43399dce09bc79743038e5e0cec0d783031caa064c06680c100ba0ce47738ea51d7e3cbc7a892d500fe02d439988310eaa37c477d8227044607140eb82291da207ae01c81ea9be33954752807f0326017496a80b50e6a20cc3b28745019e02ec06082d70396085c11492d902b6057c007800109f63d1c1f483ed1e820fbc19e93651e6e39441cc92f70f763d3219cc72f067606bc1818e5506723b8c7948ea11be23bdc16b933508863cf299acdf11dee072c72a8ea100fe064c06780c100ba02d439a87371066208c3b287ad043a18447a283ed1e7a0cb419e85bd289e3cd26f8ce551d4201fc0c980cf019a030402e8227006207141f68f45087e1e3c2de8f3c86731cbc19d81af1be20ce499a947326f206bc37893eca6f311140c9805d00fe02d439988310ede06bc3c786f1019a03047768f01044608a49c25335867606bc72a86f11d2d0ce636e833b035e37c419484451caa064c04083391d1e3a5c7458e9503960c549c34df1888a1cbc72a8193019e030402e8df1012e3a3c99a9313279202d41f6873726f63a6c196833d10463a643d6944ea66b39540c980cd018201741139429038a38dc03e93790f1d37c619d81af1be21bc47584df1888a1cbc0c9805d00fe02d419c873310621c9c19d81af0de201fc06680c11dda088ca14822928c6390a375c6f11dd90ce6222872f0326) (ReplayFast.packedGroup 6 0x52a432c807f09f63d0c07181a100ba10dc05a873710461eb439a88330eca1d1439988310f8e019c05680c5017e3ce41cf87bb042e029c0ad80f7001e511e1c393cd896604c23ddc05d038a00440e58389289a3b7a053c16f0dc21b7c11487bb0142029c02984248f773d0c21b8e49011e14c4231433b89f6068403f8213293a515c77842139e8610dc9c38f3882b3056410994471d0d084e0aa815700fe017410987bb08aa4f3412f827b050e0a043208eed06763c0406b8035045e4d8c04853bd804a034a3ddc21300fe1b8436f93bd0116113c1f483ed07de0cb419e842f011a4f3412f82870c821eec79053cda9524ef29e0c22b0e2d4ef627d815928a2398a109c4fb05ae5254011801f004a0324065822728e505660ac815704264f049de8f28a78301fc16b8ef701125014140949d044e3b8c7a281c503ae09bc767803927824f2c7a453c180ba038c21980b50e6a20cc38393c11e79084e033949504263c8414394aa8427019ca4a84fb02b205540ab807f00ba1104a5294ad08aa112c9e686411e46035c01a808b07d20fb41f7832d01261cac394882310661c2c39a8013042602d2a56c4fb00ce525437086df294e022c22783e907da0fbc196833d085e0234a55825f050e516432054ab89f6529ca54c44f0cb1529e9de8f22a94b5294a4e8eed277b0a1c9de54a59de63c8c13f93bca92b13ec16b94951de2527479c54a381de0972a4ec0890502089c018844f07d9525e2d6878ea92b0b5c0ab9457888213ec03f805d28ae115422594811de63aac181808b07d2037c01a83ef26ca522612f8658a903112ca38c2810cb1515e22084fb00fe02b437086df270e022c22783e907da0fbc018832d067a10bc046945728b20c0c1408226a8b301fc3ddc0e3073e1eeaa2bc25f04ca034c11380ed1dd14e1e02e8eb71de63d0c06f8089280a0a04113839f1dbe075c1378ecb1cab02d401c81518e6e4c5403640ad819a033c72a815101ae038c0568e371d3e4bdc32c94949d673d4425f8e889d4f393c97b8f48915f394497b8f4c8e233c347a346419e523c9c72184fb270d0c0e77b8e3f1dea13ec97b8ef2815b054407080df1d5a02b49858eae815b054406f80d71c72038c75c92f71d6e0c0ca0f8eab28d63afc3088eb1015a0b5c1988c8b1d660f4420d8c70815b054406f80d71c72038c75c92f71d6e0c0ca0f8eab28d63afc30880e11d5a02b472a9313018e3ac432082d71d7a06c473880fb0e2222bc753471180ba00e40e48711043950e67448f2f01f6500e16b8160a7eb3d0475a9319087205cc9c653cfa6163baa9d5c6f128ad4c8e75f8f2f25b20b5c1148161001a085a97fcec31dd94b5e39e80b49e1b1bc47a24e7f8a220b5c30884fb09fa0f5c10d821d07b6381c37682ef292d398e74384fb1d051c367a087098de23cf2323d459283e3bc2103c8230e1506d6a2a932282a306d40d8815127563ad20dac2070c8e39540da930b02a23c4a103c151035e51ac79e8f210de23d020a8ce550606507c989819300ba51ac97f81511d4a3a4c731826d01690546103946b0606507c0a8870d19161c240d98eed1e5e4b5c3088f228e1305443868c8b0e1251ac72a81b50e86193e31f8c8c82a30544384820725fe51ac72a8303283e4c4c0c9805d0e1a39fc05a93cf0d0a1a3c26781b50c9e1d0a73fc709040e191c72a8303283e4c4c0c9873510661d140ae80fb1e1a39f2386c709040e4bfca358e550606507c989819300ba39fc05a870d279f06cc991ceed04da3cba386c303283e39540da874304da1c347554e7f840e39fc29681b3290204fca1b4e7f8e12191c72a81b526163abc09f870925fe0c0c06780cd018e030474384fb1d060fb4a44833d1cfd1c2610392ff28d63954181941f2626064c02e8127035e50dc7768f2f04da02d439a88330f6e4b5c3848f22a5af3954181941f26264bfc0c9805d040e51ac7978eed04da02d406780cd018e030473dc3ed29120cf478e415182a239ea327c26d1cee3bdc25f864f1b3139ee96b81af0c8e4c2c757813f1cf54b5e0b7820725fe51ac3238e550606507c989819300ba3bb47978eb104da05c40b980b51cc2390c39a936d25ae20cc76382290e0e1d949914207a5fe51ac72a8303283e4c4c0c9805d28aa02d41038e62a59b4c4c966816101f6500a966d43105ae4fd2761d3f51df5398e97f946b0606395406780cd018e0304a4a83ed29120cf474c42078606507ca359439040e3954181941f26264bfc0c9805d28d6515405a873510661d943a286470176033416b815b001a085c114829e9cb30fbc1f442079caa0c0ca0f931325fe064c02e946b28aa02d439a88330eca1d1405d80cd018e03040b78e59040e4ed472282d7293e058400680f9042e398c11480530141391675581711cb9081e72c816f040e3954181941f26264bfc0c9805d28d6515405a873510661d943a280bb01823b0c16b92cd02c25294007800d1c8a085c11480a1293a0e7c7254ec382de081c72a8303283e4c4c97f819300ba51aca2a80b50e6620c43e380bb01823bd4755839f02e638fc02780a307de06e42314e5982de3954181941f26264bfc0c9805d28d6515405a873510661d94323828b02aa4b34a5293cf000600e472c8ec31c7651c410b547987de118a9e7c303283e3954989946b28aa4bfc0c9805d016a)))) (q (q (ReplayFast.packedGroup 6 0x119c3b3807b1bae3cbc136805d016a1cdc41187ad0e6620c43e380ad04ee531aa57c08b00ba0e7ca3c863d295d51e61cf808b00ba51e2a57c46908ca14bc1f78387065a0faa6ebc1a100fe375c13b94c91bae09dca574dd7a98a09ac6eb94af8de252baa3cd4b7071a0cb4297947907d552bea20826b00ba02d439b88230f5a1ccc41887c70e4e3d0478793e9011622bc7a694ad845e111c9aace592985375e37880ad28b2510402e80b50e6e208c3d6873310621f1c7a093e91e992b2605f82a280f71d9c0538dd7295a01ec07080d701c6190413c94ae80f7029c3b384671bae52b4797808b01a20fb419e832d04be51040d0807f00ba02d439b88230f5a2b2413c94cd26aa16f403d4ac9814e3cbc02e8f211db22b2478e54ad811603441f6833d065a097ca2081a100fe0174a5680b5298b035c07186f1115d52b6378873710461eb4a20805d1e823cdc1cc8539070d375e3b380ad1bae037c07080e3295e5256a2c8eb89baf119c05394951e5e09b43b39441034201fc02e80b50e661cdc41888230f8e532ca6687ad04da022c056853127d253141f2844707d20fb4012832d01a652b4239864b0c8a375aa66cf2f1e423b743828f04a997029ca20807f0342119ca4a8f2f04da017405a873710461eb439988310f8e1d9c05694c7a8b2531405693e91e273c8418583211e253b5e0568ed91dae0c2aa2cc08b28b15316056830f1e4d5256053876708ce068403f82d70de25252a5fc33d01da10baa4ad49501ae038c45754959dce072c135808b2882017405a87330e6a1cdc418883310461c843e387650f5a085ca4a8f0f0f4608bc19e8e5108260faaa4acf410116510405693e91e9a516622380f5277b4ef41f653e980ba0e7c04585390a620e1c231832d07de0faa233c0ad27d2119ca0f8eed26bb0a0c1874467814e4fa47978767011651040d0807f28b2119c068825f04fe09d41f68f211db23c0419e85bd01c2525478e4467a8b2029c9f48f2f0ece02b418184670672099c138830b1daa3b5e1908ed688cf022c113803107d60fbc1f68447044608a4342868d0bae51040d0807f00ba02d439988310e4e1f1ca6194bf013e14c4a52935d08ce3b842de8f3aa94b18fc322935f02aa2982797c7431e5d51669f48eed2966029c77d8ed304e23bc43b3808b01a20fa41f683ef065a0cf4a2c94a4a7d31d9c9f480d104be531413a94c72993038407194afa95e4bdc78454c7814e1d9c04583ed067a51040d0807f00ba02d439988310e421bc43d1c05d1e823cdc01d87a2a98b029ca2153e98ece029c18193e9283e510a181c08b015a035407080d701c60c0c113802301a6111c78494291c954fa605382f106721d9ca2081a100fe017405a873310621c9c37893e8a98700d404a54bf9c9638f4723839f297716f49a853e9811601fc0568efb0446089c114803103ae0fac76883ef24ce00e404a8e508ecf13ec0539441034201fc7a394bb0ece3bcca618f23050609e4a5f93e8a98713ec0538150a98312cc09a4767a976029c27d8766a97f037c75b54bb814e13ec056815129630c3c79153e99dbe1c1478347679e8e09fc3788f2282b34dfc3c741518de23d1a053c07f00ba056405393e90116113ca4e83ed1e7a3bdc19e8f3500760e640a88f4925ee393c06b94a904be09ec1428f0b1dc608bc0e5821700da4c543b3415180fe017407184350cb2097c1438f29033e05429f4c0a702b201fc02e8f452962112ca5d825f04f60a1414382811e163b8c7948ef701c2072c0cf94bf07aa4fa2a5fc44b297b0174a2654bba79652c2a5cc0e108764f82a58c0a71e8a01fc02e8f4901c610cca5880d104be0a1414382811dc63ca477b81cb033e5132a58d4b10cb152d6219805d066a52d2a5bc05d296b0e7c1c454b1814e3d147a494b129663ca278cc3211e3152ce056830ea963029c79e839f066a031421980e300fe01740cf82131dee09aca55c0b50e6e208c3d6838925ab16b432a421380ba50141138ee303ae09bc72a8ece814f084c22a80a705020a1413d825f01a2030c27d81a100fe52ac1f492f708120fb419694a5295e017432985ad26aa4b5476e535580ba11049aa94aca95f038406b8e40a95b01743d6875b07120e6499f8edaa94b068403f805d06063bc477780d7006a1104a5254ab85020a1413d825f01a201747798f071dbe038496a54a7845a492aa28c0e1088216cc9f052d58396194c2d6853b0f1d084e053828704be034406184fb04263c847918f2707d20fb41f7832d28b1084e053828504f6097c06880c309f6068403f821328a20fa41f683ef065a0cf49f292d4a94b0e640a8c1510169528e3e38464a5ab068403f92d51e123cec79980e1088252561cc9350a5ab068403f805d01c610dca2c92d51db9514602e8f431dbe038c21b81cb289b4f943c740a7a79619640ac80a709f61b8434286dd0d1e113c79c94a7099e398c25f85310ade3202053d3cb014d0cee044822700465142053d4a9042609aca2684fb0342056403f805d1cc63d0c07d80e3086e02d439987350e6e20c441988230f8e1d143b287ad02b619647a1843701c6031406580bf1e720e7c3dd80a7042d084e27d81a100fe084c19d808b089e00941f6544da7965132a39ce4904b2515e1179384a8a31b7c0448223044e034c0eb94a2a89b019c0ac833b04d6) (q (ReplayFast.packedGroup 6 0x85c99f86250af618542df8801900220e476dc8470de53a9e03481eb04d601fc0cf805d016a1cdc41187ad0e6a20cc3b287450e6620c43e382d700f602b41eb8ea7073e52d43aa83870b5a0fbc1e983f709665264488821b0aa208a405f8451014a3942767c1eb04d601fc0cf805d016a1cdc41187ad0e6a20cc3b287450e6620c43e382d700f60f5c75380ad00ba0e7c3aa838707a612cc10e8551039611447734ea7815a01747678771889211447a6475580ba0e7c1c3946708c507ae0cf807b00fe07ac045844d07d20fb41f78031067a3a9c764949d044e089413a82291db63d047828f31087200ec9c687710ea93b6e22184351e6e22bc3d1803b28360252764c08b089a0fb419e80ad0a9a0fa4178814d0dc21b747788eef088610d41cc8efb1dea4bdca5484711c7e063413d8eab065205cc774831513dd3a9e056844d0aa212cc04583ed067a0cb4012803105e201747539405293a089c19c8275016a1ccc39b883110461c843d687a31db63b2476e4edb80ba0e1c1c783990b7a3b6a753c44d01160fb4196805d1de253343d688230e6e02d412f94a928a907ae03d8ea72632522c139819f00f601fc02e80b50e661cdc41888230f8e1eb40f5941f1de63bc4a63c335298e5336056805d1d9d531e19a941f00ba112477a839f298352d41c384b30a8e154c322846883d7522c139819f00f6531c01c94c1033e01fc76e827300ba02d40f580c91d93022439b88230eb61ccc418876f04e602b402e8f050eaa08a4112802d038a07fc160812f1d011d56139828f062a3ad20f5c0890446089c11481c503ae1ccc418875503d63b22a60c08904e601fc0cf805d016a1cdc411875b0f5a02b4a658edf26fe080410181c500220b04113838f1d060324a6054cb80fe017405a873710461eb4056833508ce38eca64c0d11d9f154425986409c77022439988310eaa088c1138229038a075c0f58ec088cf0cd4044805d016a1cdc41187ad015a16f41c784b30aa2034411383d1838a1e3a01cc08900fe017405a8275283a16ec1118227045207142338f390e6a20cc383873310621c9c03f805d1d92391c01c83d088cf01fc02e80b50e6a20cc383873310621c9c71d80391d963b7c71e833508cd3b2e02e8ece9c771cd441987070e6620c4393807f00ba3b2c71d8335006a119e2338090a98f09cc03f819f00ba02d439b88230f5a3bcc7698ef1298b02b402e83350b7a0e3ca5a84b31dea52b62248550a91701ec7538f4726323bec044940505e20ce40cf807f00ba02d439987371062208c39087ad1e824d2619a83a3011202b402e838700da12cc01a80390aa2394476880d12691517e39b88230eb63bec04494051dce0bc419c80ad00ba518413a81c7044e07fc011802d058204bc7444ea788a23a9ca14c2850cb13a9e11d93871d4e4fa69e38f391de210cca408f3aa78f10ec21a8ef329023d0a9c3c26504de3b52753c451033e01fc02e80b50e6e208c3d6875b1d4e3bc478c8f358502519278cc05d1dba3bc40448281044e07141004ea7815a11442a884b300ba0c0c19a864187460e1a181cef329024e1a11dc451284d073e07d80a785821cfa03dc0a700f6073c79e83031d4e16d4794823b1ea21904136844300fe01740e58ecf8b7a1e3a2dacea700fe067c16b85b49d4f035c0718ea68b6b3d441368ecf1e7a110c045805d016a1ccc41887270b6a3c2c9a8890b1e924bdc22393551c9d242e333864b194516d67678f511e7a110c136805d016a1ccc418873710461eb43ad85b500d21cd441987650f8e02b413b94591e92242ca5b85ad04120714325821c921709b4045832d00220fac10e83ef0c7e11922dacf5104da3cf422180ad00ba1a343428ee30bae072c2de820512160e3416084b3026a3a1a181c0a700f63d440e78f3d0886022c03f8ef7280a3b8c13885bd060616d4794819f1e310c0e03d8ef7039e038418182751e153c6676793511e793b3e79e8399073e3cd41f28f48839f01ec0e780df1d7939fe2d78c9c9baf191465147679dc63d4434686851e7a1c162eb86618b7a32722ddc2752851073e053807b1ea23d1421f81cf1e5216d477b86110b761906771945f000d16ee053807b1ea216d477b807f029a16ec7858705278e2aca2ddc0ad04f23c6418545b5815a0c4e13f830e8477065475e41cf814e01ec7a8843f00fe01740cf8273016a1cd441987450eca1edc0e7941f1dee184416b8e7f043a00340ad41cf814e01ec7a8843f00fe067c02e8273016a1cd441987651dc6073c77b861105ae072c10e41cf80f63b8c0538f51087e01fc0cf805d04e602d427b84fd1c0e1904785823b0cc2073c79e42bf8c1a492a0e7c43f00fe067c13980b50e6e208c3ad87ad0d1a1a1419a85bd0bae1e3c1c7820326be07340e786b5291508ee0448273016a1cdc411875b0e6620c43b78e07052a4b841898229044a07140eb878f03fe3b3c2dd85b5057e08ec925464181121cd441987070e6620c4393807b00fe017413a94290446089c7278229038a00d41e8d4c301220f44233c153002501ee05380ad0ece119c03d8dd727d2037c06b80e30c820a0ca4a8006a7d3119c053876700f6375c797826d011651040d0807f00ba02d439987371062208c39387c70f5a53140038f011e424fa479394ad0c814d561179354a98b029ca20807f0342) (ReplayFast.packedGroup 6 0x191464f403982a601ec346868508a23cbc01c8f21115e086c78280070b73199c2eb83f59666192c59b421b815a03440a98f130073054c03d84511e5e1124346868500723c9c10d80071dc2175c2de8b310c7e2cca10dc0ad01a2054c03d844900723c9c18583211e2d00e60a9807b08a23cbc22684310a5a01fc02e839f007209b410d8dd7000e3c8c6ff8f0109ee18443338ca302ae0b4405a87330e6e20c441187c70f5a1194a5a83f50b724dda6ebc07b08a2112410d81531e5e00e4136839f089a10c403f814d00ba1a3434285d71e2a18440e980b502ae375a78ac0ad00ba3c1c9bf934283a71cdc41187ad0e6620c43e3839f00ba0cd4a5a83870b7a12cc76a85470cce074a10dc15300f6113410d8f2326163c5210dcf3302a601ec2288f2f007209b405f80d100fe184410d8dd79bae327210dc5ad296a1eac14f883304521d9410d4f3380f611340688153015a52c4218807f02a601ec2288f2f007209b402e8157016a1cdc41187ad0e6620c43e3839f066a530201cc07b08a2054c01c8f33283e001c7764f3380f611442248039073e054c797844d08620344062814d0d1a1a142eb806b044608a47758157193e3c0e2de890b1da93bae1ed807f00ba532c783866725c10f6e13382711da901ae02e806b1dd23b4c2de93108073054c01c941f279e3bb201cc15300f61144797844d089210c403f805d0d1a1a142eb83db1d9e1ca401c85bb1da609c4a6293010e2900e601c81951c711ca637086df011a0fdc2158c710c9631ba1edc15300f610c4068807f015a055c0aa872907b600e42dd8eed06160c84775403982a601ec2288f2f089a10c471f80391c791ca60a9807b08a23cbc22684311de63b7c01cc27100710f6e01a833507ee024c3958729104620cc3d687c90ea9054e0a980df07b63ad25a2c2c113d718445e548af88923cea1edc15301be035c0718e39010a0384756870505ae0354056806b0d1a1a141ed8763284e1c9445785d725ee0fa477084130b7a0e8c1e28c5e8ec701a413b80d287b701ec22683da8e4b1a3434294270bae3adc75f8ea90c2219820f5cf431e9a18440f547059d5616ec71c46419c9616ec77a446b9df616ec72843db82a6038c06b80e100f611243b88f431e12392c2dd8ef506670b5c3088ab283a31d143b287b703a107ae34686850e0a3b820a9c07b015a07ac13582d707b611342a681530c820ccc9d19429283619347a04333811601ec22683ed067a3cc470080ad0a9a154c19683e907de0f3c107852d00fe053437086df1dba27ac31d94271e0a0ccc9c6808d045e096475a818d02e62692199c1cb007601741d5806d0e421c8c39288311066208c3ab87630f4a1f2c100821d042e0d4c1aa846b0af61894116850d0bb60cca4f5c44d029a1b8434686851e82175c21c938d011a4fd40c694a513d519060a9807b07b611340f582d704d6110c21a864128521c0e045844d07da0cf4196802f004a02b42a683e905ae083c17886dd0dbe509c38192f708e209641948f030746318c5a2828d187d3c0e370814d031a3c0c7208ead07325122381c07f015a01747708f33039600ec1cc806d0e4220c4381801301f604bc7424641811601ec22683ed067a02b42a683e900fe05343708f3724ce22bc7a6839908e23afc0c6944882a701ec05683db089a15342a985510966022c1f6833d065a0fa41f781eb04d6067c03f805d016a1ccc39b883110461c9c3e387ad0c823cc401d81531dba4e8c782948b271a08bc04a548b8756118a9d1c08b07da0cf401283e90dbe09dca2c80d301da49ca0a9c3db011601ec22683ed067a02b42a683e907de0cb42a884b303d609ac03f819f00ba02d439988310f8e1cdc41187ad0c823cc401d873510661c1c39385530396004c0a993a3076a118a320c05d0c810f6e1ed8df91e7207ac1ed8df905ae0f54218941b28cf509c98c541b85e21b747828eb50652493e18a8c4e9bf310ec0a58eb687b707ac135819f00fe017405a873510661d143b287b707b637e40e88f389bf30f6c03d8def1e8250a46fc4ea784ee19626fcc07b1bde07ac135807f033e3b740e594bd1e8137de02e9496839f067c03f81ce9bdf11447a043db83d609ac03f819f00ba02d439b88230f5a1cd441987b70eca1d1416b807b0a5a02b475381d11c060f6c2a884b307460e1c3ddc7650e8a01fc0078011066e056c10e82170a220bbc304924c87b707ac135807f033e017405a873510661d143b287b71d4e07447018df900d21cdc41187ad0e6620c43e382d700f614b406884491e860e7c3dd821d042e08a41ed8f07121608b4333838908ca0cdc92743db817e034414f41d38aa611a20e8c2d704d6067c03f84fd09ee0f5c30883db043a244410d83ef0c6200340e481d303a208a4376815b02de0bbc047924b1bde37dc02880a89bf33a9c31d81eb04d601fc0cf805d016a1cd441987b70eca1d1416b868d0d0a175c6fc8ecfa6fe327e9af8c9e9bf318ec342868d0bae0b5c135819f00fe13f427b83d70c220f6c10e8c9d043618c400681cb03a607442dc815b1bf250ba753c07b1d9e3a9c7a3940588a250a2753c1eb04d601fc0cf805d016a1cdc41187ad0e6a20cc3b2874500f602b41eb94c91d4d3b3e0f5826b00fe067c02e80b50e6e208c3ad873510661d9416b807b0a5a3b3c76f81cb043a))) (q (ReplayFast.packedGroup 6 0xe141fb948f1c8e16ec778475580ba0e7c3d943dd833e084c01a807f00ba11442268339016a1ccc39a8737106220cc41187c70f6e1eb41ee8edd1dbe3b9c19a92cd0ea90f7603f819f00ba02d439a88330f6e1d9439988310e4e113406880c5006a4c441cf8def1e72242c1ee83d90c220014969531180fe067c02e80b50e6a20cc3db87650e6620c4390868508a21a342eb844d019600d49888f3912160e141ec531180fe067c02e80b50e6e208c3d6873510661d1401a80ad26220b5c0b08c8901ee003c07d85bd070e4f34744531180fe067c02e80b52976517a109c21326223c82a3dc4371e794c469888213284e1c32a24c05d016a1ccc418872100da000c3c7531184264c44790541ba91e0f6477683f70b76390a988c21300ba00d4988870ca79f3b8c9a1c6f11dcd4c460cf843101a2031403f844f1e723b7413780b50e661cd441888330e4e1d143b287b712160f6400283d725a73bc42dd82231c8e08a404a490b84de02fc062807f07de0fc41fb8f311c8e16ec0298ef128f602921c2c05d1215084e01a807f00ba1a343428435073e084ca1383390bae0e147948ed91e5e06842de80b51b861ccc39b863f1062208c3e387ad08d214cc3d943858426509c19c843500fe01740cf838501694b36a4783f71c8b3b4c2dd8e3c870b017421a839f284e1cdc41187ad0f661cd441987b70e8a1ccc41887c7033e1a1434685d70e5e0e1404583e907da0fbc19684650c8a52da1c2c4550dba1b842b7839f086a00d403f8385296e4dfc2de83df1dc63aa431e944a8e5f115436e86e10ade00d47a88ebf28be157c3974385806a01fc0078335070a057475b81b91b711ece1c3838d065a0cd4799937f1e8d084e1cf8435006a01fc02e868d0d0a084c7948ed903421ecc79783390bae16f405a8dc30e661cdc31f883110461f1c3d684690a660e323d9c0d1086a00d403f805d089e3c8c19a87b325aa52d23d9c7ab0f5a20cc41187b70e6e0f6405a83f704d21cc672185bb1dd9084e1cf843508aa01fc02e819f0e620ce422980b50e6a20cc3a287b30966084c0658035015a3912109c07f033e017405a873510661d1406880c5006a05349668eb30426089c25f81c51d9639d23d9c73710461eb439a88330e8a1ccc41887c7033e03141cf8435006a01fc02e8387071a0cb400783eb02c205741f782d708c6517c0dc85bd1d511cc60cf80d10196031421a807f015a017439884b325a602d4135826f1dc63b4c25f82271cea00b40984731889e067c06880c5073e10d403f805d262202d4135826f06063b4c19a85bb04460e1c71e82290f660fdc39894c2a623017439a87371066208c3a287ad00f60e1a969c44f01a210d439a87371066208c3a287ad00f64b54a5b4f15819639160988153833e0344062807f005a03dc080822702c2057416b8e4480f7067c01a807f001e0cd40b082d7060500d6056807b02a600d406a80df01c2035c0718eb11d5a38e413c80851d72112478a4035806a499e0a58eb49e274ee479745b982ae2ad21f1c68d0d0a16e47824039a4be153201ac03902a600d41f19429000e3c0e0a58eb087c700d401c815300f601fc02e868d0d0a0f8c79785d70886375c1ed87ad10461cdc05a819502ae3aa439ec5bd193d0f8e1d18039006a0f8ca44873d087601ec056854d02a6053437086df0cb2030c14382811e4e3c047918eed25ee0fa47218259031a3ac42388173045e26a239ec3a300f602b401c8551096601fc02e873d016a1ccc39b883110461c843d6838712170014036473d82a6065432c82871d610f8e01a807b015a00e42a685530aa212cc0a9807f00ba10d41cf83e3283e50a479780071dda3c04136866708d21f2c3e788230f261eb439e838d016a055c48543e3873e10d401a807b015a00e42a685530aa212cc0a9807f00ba3b5c79783db1e06055c05a81d307c53c0e342868d0bae3c0c7894ed7873e10d402e865904be0a1c1408eed1db2072c3928387065a0cd47998f228e4b1ec43f2875f27ca080201ac07b015a00e42a6855102a601fc02e8035274609dc7538f2f26321c941368f17016a3b5ca584f17832a0c3c7584ed7866a09dc03484b3015a017437086dd0e6e208c3d6838f0b5a0824014876301ea15ca392d41f061e3bb210dc5ad1dad00d601c815300f601fc056805d284e3cbc221821b1e2e375c3d688230e6e02d40ca80351d6e3ac40a7c279292900d60a98039284e3cbc221807f015a086c78b805d00f6375c3d688230e6e02d40a78157032a1ea44188727029a1b841e787250e0a023401a809307a606344f44dd7888602b42a884b300ba375c19683351e664dfc1d1838c9e67022c1f64f1784be09b413883391da63b8404480f51e2b4b4c0694dd78886533210dc1530072509c797844300f602b42a685530aa212cc03f805d073e086c1f18dd70b7a3c5413680b5032a3aa26ebc05d007201ec0568551096615342a98153284e3cbc1cf821b07c6110c342868d0bae01fc6eb8f129e2b4dfc2de808b07da3b4c018940e9e27110c9af8ed7871a499423443e388861ccc39b883110461f1c3d68463070e0e341f7832d07c64dfa10dc39f02a600e4a138f2f08861a1434685d700f602b42a685530aa212cc03f805d066a0e1c3d487ad1062208c3e3873708d2086c6ebc157016a097c1388ed68437) (q (ReplayFast.packedGroup 6 0x10c413b843b088231fca2c946698ff3d247a193a30a99191e2188435086651ec2a693a31e7104de1098277015a191c1098277015a0c3c63f8137042609dca0f8069006a02b44578659285e3a9c73d9402a85f3c9c79780f528b2517c06954038dd63bea457c8af1e6e1c247904f379e823c5e2258f3a98ff084c13b80ad061e31fa704c0b5259a1cd263fc137042609dca0f803500fe02b402e8c7f0cb206d405a873510661edc7048f170746500a78bc07f00ba084ca0f8277026e31fc32c81b5016a01a401a80ad292e39ee16b89070de2034c07a8f4c98ff04dc109941f00fe017463f8e05036a02d473d8f2708923ca273dc73510661edc09b8e050426507c01a807f293216d4224844d0ee231647a14e0588a2112c7a44c7f826e084c13b941f006a01fc056805d18fe06d405a873510661edc7028e099dda3c9c797945918b23c8a702c07f00ba02d439a88330f6e1d943a28137042609dc0348035292e0b5c645949f02c2057c37886ef1e6e003c00680ff01fa38247a683e5042e054417786250c264c441ec4c7f80fe113c2258f431e4e381477a833504d60b5c05a8c8b0e6a182c30986ef10661d143b287b702c250bc0af4137842609dc05681370c8f067c78b413798fe04dc1098e7b0c8e50a47538f20a8bf499c7914ea7a83e00d40568f3d0a9a3d049d18ef105ae322c397c6111e71191e03f805d042639ec32380b5291e1cbc7904e7b826e084ca0f803500fe02b402e839f1cf63a9c0da80b50e6a20cc3db94031dda3cbc7948c590a9a4e8c79154038e6e208c3d6873510661edc3a28213283e00d403f80ad00ba16d42a8854d09664e8c1c3945f001e500a2dac03500fe3d4477b85b518b23d1273dc137042609dca0f8069006a01fc02e948f036a02d439a88330f6e1cbc7768f2f18b23c8c0458e7a8e5f14b4378872ea91f04dc753cea70425506e296821524c504de09b8c7f842602b413b830e98b30cd4a4747b9990e14cc63f42fd833e3c8209bc1371e42084ca0f82fd026e00d47a08ef105ae06763278c8a826f0bf4109803500fe02b402e839f18b2067c0ce94951e5e39f42268f23066a506c3dc88230f5a04da62cc213283e0bf40da803500fe017405a8c590e6a20cc3db949b1e523cbc2268f23066a506aa4dc213283e0bf40da807f00ba02d439b88230f5a1cd4419874518b209dc034803529320b5c0b0800f293652daa4cd41f1dee1134a2fc73710461eb439988310f8e507ca2f94c71de531661cf82fd042600d403f80ad00ba02d439b88230f5a316479781370a5a1a1434784cf1cfa12fc6cc864b0719316603f805d016a1cd4419874508aa14b4229839f018a084c13b8069006a525c16b949f18b2057c0b086f11e6e05bc07b80f9067a39b41f5805706c60492a4bc6f128bd04de13b80692802083401685ad026e12cc1c642fd8426507c01a807f00ba1144227949505fa3c847008ef11e7a3ce416b826b191602d430586130dde1cd441987450eca1edc0af816107ae50be1ec851d001a03fc07e942f042d52560cf81a11e51085622a86e10dba157c2b7821485fb113c2288213283e01fc02e82fd292a02d4758826b1d550bf622a8213283e00d403f805d0dc21b742b79495016a08542af8f2904d63bda10acc871b76085417e8eeca92b084c13b948ba5aa520e39b88230f5a1cd44198745296a52dc03d8f22a7eb1a6c18453cf815a09e418583211d5d4c8699080b4a68309a4973421384264c8e056838584f20c3a109c385006a084ca138f151e414c4628e924aa4cf0224a4189649e2b3cbc76c870d8d1a1a1478a421384260e147938ed9006a1a34342844b1e42175c9698f2e870b084c1c284310e1a509c9338f31886202b42a68035029a1b8498c8f3b01160fa497b83e508e2063479893f5075e282a933c431015a153401a814d08864c647a6808b07d251642388275074650c462c470da4ce51047a884430e19499e2189426870b0e141099311033e01fc02e9427067202d439b88230f5a1ecc6eb92668f6702b42a884b300ba3d041d187b2a62300d43468685089211443b888af1dc23c562eb92d2870b0e14a1393cf033e01fc02e8385284e0ce405a8339042600d434686850bae1c3478a92d38b7a370c31f8dc49e2b1cd441987650e8a067c01a807f1e9a517c07a82d707bb4c8c0af438584260e1419c83dd0e191ea67a486f11e990f7634686850bae4f3c0cf807f00ba02d439b88230eb60344062803507ba16f464482d705f61bc477b934104090f760cf807f00ba02d439a88330f6e1d943a280351ea238247a6945f088e054416b81cb07ae322c0af8161042e0f6430586130dde147407f80fd285d0e16068819f042600d403f80ad00ba113c2258f431e923b8479d833504de02d439a87371066208c3a287ad25aa4cdc1c78e8509663c52109c3dd070a3b641098035015a4b4c2a8854d284e12cc2a98f2f1e421a34342839f0eaa16f42eb87a91b8620c431f87c708d14b4e01a807f08a211347908f2f1e4616f419a94b528361eac966c8330f6d0e161c283dd886210d421c94271e810e1610983dd284e0ce41c24def811209d40694385815a1544259942700fe067c02e80b50e6e208c3d687550e6a20cc3db873310621f1c390854d0aa63d041da846307de0e1479c890b81160fa21c2c03500fe) (ReplayFast.packedGroup 6 0xce405a873710461d6c056833707c60cec05e86850d1a175c01a92d3006a01ac0ce807f00ba02d439b88230f5a1cd441987b70e6620c4390821b0f661e8c7a883e528a23d1c7a983350776191a1f1cefb273e16f417d8c88866f00d4035807b033a0c0c03f805d067202d439a88330f6e086c06280d108920cdc1f18222866f3bec37585b4833b1a1434685d71dc24b4c7a6407b80d60c0c09b807f00f63c5c19b945b0e1a18240ce8ed88c1301fc02e80b50e6a20cc3b2874500d63c5c10d803505ae241c0b0815f001a05bc10b8229045e08aca5e86088e1b01ac181807f026e0cdca2d807b1e2e0674770433780d60c0c03d8f1728e23bc2181c19f032a3ac203dc07b060604dca2d821b006a01fc02e80b50e6a20cc3a28765066e3b6416b890702c2057c006816f042e08a4117822b0c1338f49b78ec0866f1cdc411875b089601749f3430380d600d472a8f2680f700d403f805d0c12112ca4094891dda067c05a83370e6a0e441cc88331dde1d143db83e500f6196418180bd0c8f0f641f7847a8c13086c0358ee11dea3c9c13780890502088c0cf83e384521d5210dc137006a086c1f18f05000e3b543868f0e87c7086c178806b026e3c2431d844b1e25086e09b8f05026e3c040cf807f00ba0f8c7878273016a1cdc41187ad00d61824a0f821a8c133c3c78486470892375a1f1c1371e0a04dc780819f00d63c24a40821b9dd20e8c304406b80d610c421a84391e824ee421c843508663d04a3d80351e423ce4a4e8e551d91084e16b82c1178501ae03581370426086c00383e325d90bf617a82948437086c03582fd1e42507c109806b006a3d04778866705ae323217ec21b042601ac01a82fc9c031bc4771475580fe017401a944525c50bf634686851e82175c767421b826e01ac7824213815a4e940358137006a01fc02e82130436507ca14937908a2113ca4a8e011e723cf47908ef1016a0b5c39a8c8b1066182c30986ef0e8a1d943db83d702c20f6400680ff01fa0fcca538216843701ac17e806b0426086c03f87551db251c4131819d1dd91d5603f805d00d6084c13280b50e6a20cc3a2821b006a194c3aa82d702c200346fb8edc8eab01ac10d86530b5a01fc02e80b50e6e208c3ad8f18843701fc02e80d108a2525476e8f2104de02d439b88230eb64b5476e805d267e3c62109c1371e0906760e594bc80d704dc01a868d0d0a084c035800725da175c76781d31daa16f431f8dc280d704dc109806b073e00d4056805d0eaa507c0ce8e59033e525479785510a9a199c76784b30aa6086a72cc2130eaa507c0da8035026e0674035839f00fe017405a87330e6a20c441987c70f6e39ec7978eed0cce31644b384651cb23c8a73dc2130eaa507c0da807f00ba02d439a88330e8a1ccc41887c70e4200d409b819d00d60e7c0568ec505ae39ea762cefb0cce11a437885530a9a3bda3aac137042601ac01a807f00ba1a3434283390bae1d5405a819f1e5e3b3c78047558d0a1a342eb80ad0e6e208c3d68755096615443238ecf1d66019c7624ecf8cce074a762c4b3015a04d475946479e02183ea278f0e842701ac9dc806b285202b4109819f292a15442598ed6842701ac1cf813700fe02b402e821328b602d439987350e6e20c441988230e421d143d6875b1cf60b5c76c944925ce01b42d680050cba0e1c06484b3025204d473e460980fe017409b945b016a1cdc41187ad0e6a20cc3a2820f006a02b4a10890502c203dc00780fb070e4f3473c4213826e084c304938704c63b62304c06b073e01fc02e80b5066e5274140946529050cde03f8ed327ca5122109c1371e023ba4a4e8281280501ae09b803500d6507c1098007033a0cdc0cf94951e5e3bb422686671e4618446e44337806a04dc035941f0426001c0ce81b5073e01fc02e80b50e661cd439b88311066208c39087c70e8a1eb43238e7b05ae0b641688f2f1bfe199c6e4846908ca183c304864b0a2a52dc1c686ad066e492a73dc03500fe01740b0800100d90676a10819d1e1d191e7768ee91df6199c6e486f10c963bdca5a844d1de5084e06880ad08a250bc06880ad061e084a1edcf0b097e39e2109c44f01a204dc03f805d1cf6113c035941f01a204dc03f805d1dda3ba4132864680d704dc01a868d0d0a084c2eb806b033e3cbc0e9866727463c020e9cdc90c963712035c0d1015a0c3c09b821307b601ac107807f00ba02d4342868d0bae0e7c7758ec51dc63b64773844d05ae074c7674eeb841e04dc1ed8ec526863b62762c07f00ba02d439a88330e8a1ccc4188721006a0534a24806d0b7a0004797943102c10f6e19c83db25d901ae36f813701a203140a68455073e084c0358223044e075c12e8229006201fc02e80b50e661cdc41888230e421f1c3d68ec528be114c77593491e8d517e1cf83eb07de104c23286670f4501ae342868d0bae01ac77d4ec59daa3b1478781c71d95084e06880ad08a2084ca17c30f2929084e06880ad061e084a9d1c0ad01a20c3a72ac2d71555084e22780d1018a0e7c09b807f00ba4e8c109822703ae500c76c8f011d8e098c72a5403826e01fc02e93870c8d4e8e22780d1026e01fc02e8e7ba8b6191ea4580b48427034409b807f1dd23bb4769826525aa512209bc0ad042609dc09b84310c8e39ec32c94411d4f3cc479e4e7b8c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x397432385bd1cc33a246cbc13b1cd9003e0718431001e206e40d8e82814f4f5c342868d0bae034406280ad02da00b41139455020603dc017839f01c611542188007012e0174347806b08a6133c1f583ef1caa029c97f8081016a1ccc41887c708ca118c2af8d970c7a3afa6cbc5331b2d3956743813b1cd5029ea2a839f01c6001c04b805d1caa397404080b50e661cdc41888230f8e1eb423194af0a5e3a240538ee69cbb3bec2de8ed29cab5154071805d2886020472a4273800e025c7528273283e398225ec4bd0976492a139c0071d4a09cc1cf80e30862025c74785bd1cba39869e4844d27dd3976003805d0b764d5c71b4e59800e4fc272ac0b50e661cdc41888230f8e1eb4a3c4dd7800e03146eb47058e0a39da725c26f1da504de09b8f029c7705a474b8087015a37e60b68103027639823d9c087260605b401081030f66034a09bc27b0676241409b8658920b037c0718eb8826f001c228806b089e10c4062813704d60cec13d80ad1bf2241474f93d702da3a140818e01827639a26fcc0071baf02b463fce9b27ae05b47408103120f04ec7324905800e02b401a8e9d27ae05b47418103103704ec73347a385824caa09bc33b026e507c3d147b381da06423d1c0071d261c369eb8e77010e02b40b681030e0b04ec72e4703870e190678d87208677112ca13407b810e01ea09bd4270c8209ec00380c5089e114419d8703026e01ac13787048c83035c07186408e0b020c218827b000e017405a873710461eb401a8e9f1c0a4b549eb93371d091c0e00380ad1d3601ec778433b800e02b4747807b1da504de00380ad1d3a3bcc03dd33102d901ae0d181a71d0e4f5c7504035a5aa003e02e80830e2a52d2003c00701be0384756800f000e037c9e7400f80f602b401a800701c2035c071800f00d604dc7218f2f25ee4c5c79143379db23cbc34686850bae3c842de8dc2833b206c3d0879f063d04de01a8e5500f7001c07080df1d5a001c06b80df0e0901ae34686851e123c9c7a6864105ae1bc46458f490c22192c7a18c89089a31fc2eb400f801e112ca13800701c202b401a80e300f63954780400f800e038c06b80e1006a3c247938e550c81001e01a813700d6003c3a180070339003e035800f08624ee2035c00f026e00d436e833b066e16d403582d7191619341948ebf0c130c54623406b801e0cdca20806b1e5e18247944337801e0cdc14293a8866f1c0c19b8f208e071e8c386833b001e10c401a814d015a1b8421d84410e063ca4791854d1d62022c97b83e908e2063472183a302e6282a381c00f088210ec0358137006a0b5c3d987031bf11ece10786df1e8a4bdc12c8e4f045e2d1a3d1c33b00d63c9c79d800f086250a4035843b08823d0c3818f488e1b003c2189429026e3c0419d870d1e091d56a2294748e1b003c03581370876110478387031e150cee007806b026e00d419d94410b6a193c2218ea68c9f1b7479783291d7e0c54560460988863cc22dad32d1e1d0cee007821b1dda3bc422093c71d923bda10dc43128e101ee7848ee905020cea007c137001e01ec0038743006a067634686851632192c2eb8b1680f7003c14394b2801f086c0358137006a01fc02e830300f6507c9bc80b50e6a20cc3a28765033a1c340078f21115e4de4181807f05ae322c483816102be193c00680f902de085c114822f04564e343978608801f1c340ce806b060601fc02e821b026e01eca0f9379016a1cd441987b70e6620c43938035001e3c9c7978c591e46022c97b844726aa390a007c70d033a01ac181807f00ba086c09b807b283e4de405a873710461eb439a88330f6e1d943a28035015a0b5c645890702c2057c007800d01f205bc10b8229045e08ac32787550c121bc432585b5071e12cc2a846099cda394476880550c111d5601a82d7120e01fc05f8449088e16d4a4886f1014239b402a8ed08c9f322c3278f4c8e1b01eca0f8eed066f04dc01a86dd05fb51141949474833b01ac181807f00ba086c09b807b283e4de405a873510661d943a28285033a0bf4793844b0cba16b42e38f2127c23caa17ec28500d600d403f82d7120e05840af800d01f205bc10b8229045e08ac9e58e691c963b34a148055017e02820cec285283e3bd4225865d0b5a171c77893e11df101ee181821b00fe017403d8339016a1ccc39a8737106220cc411876f0e8a1d943ad819d066e3c8401a806b115e0ce4181807f05ae322c0b0800d042e08bc9c682fd0c8f4e7477342fd860601fc01a82d702c203dc48280ad00ba4cfc17e812f28710cde0ce8f21033a3b740ce830300fe017403d8339016a1ccc418876f043600d432383371e820bf6325864505fa322a323c19d1de10cde04480b50e6620c43b7878f038a51141128229051d0676035830300fe017403d8339016a1cdc411875b0e6a20cc3b287450e6620c4390821b006a067419b864705ae3b649728f2e8c8f1a1434685d7006a01fc645890702c2057c644800d01f205bc32582171cda1e8c114822f00ae3944304c0ef01410cde342807b0d1a175c19c8303043600d403f805d066e3b647768f2f011216f46e1878f038a18fc11283e384524b8219bc07b060601fc02e8339016a1cdc41187ad066e3b9c76983e31bae38021f1c0d11c750cde01a813700d601ec0ce86850d1a175c181807f00ba) (q (ReplayFast.packedGroup 6 0x22c00380ad02b23d0474d816d005e0fb4226870882b3022c056805d034605640b6870d005e040c1f683eb0862111c22683ef0c1e398413980b5010239dca2e8ef684e71ccc41887c704e60e7c17ec66708c9056600380ad00ba3a5473793131d4a038422180b50e6e208c3d681591e660cb419e8e9907320e1c25984bf0aa23a820d1c007015a01749eb8e9526263a940708443016a1cdc41187ad02b23ccc017832d067a3a641cc944682d3113ca1440a7801e001c056805d014e02ac058806b089a1544799872509660cb419e93d71d323a6c1d1803b0e0601b2053c00f0116001c0568c7f026e003c9c38035011602b40b4816d005e0fb40538447089a1ea20b4d387006a001c02e8ea51d2a3a3c9bd844301c20564799833d1d320e64a248713001208020acc44d1cb100d600380ad00ba113ca4e8f33005e0cf491c8e991d2a3a6c7478e9300760e64070806d0e4220c43ab93e6801f00d479c800f02b2507c6eb8087015a05b408193d7006a001c04b941f0256365c3088ef082b300d473393d7034600d47338087015a05b408193d71036003c19c8137006a399c003809705fa05642da843f07aa193a0acd3db010e02b40b681030e1a4f5c730815902d2020c02e80b50e6e208c3ad873310621dbc3938229000e025c14892e30c7a51143c7820307a6000c0e382c1012a39cc1248e3482b339e409d8e5e806b003c01a941f02b10bf6003809727ae04ac04380ad02da040c9e841599bae021c056816d02064f5c734412b9cca3a2201bcf071dd218447874035801e04dc0038339006a4f5c01b806b0e4a029c73d4037826e003c19c8035010e02b40b68103005a1a149eb868f02564c740078339026e00d404393d7015a05b40818169001e04dc19c803527ae0bfc04380ad02da03dc3869319006e05649ed822905f90bfe3478685099e1a342eb80831e8e3a0c7a2937f097e254217ec6850d1a175c02e8eb325c64b842de935f05e64c820accf07286639e41ed80830e7d00de01a870d2632017401b8ec31d9202040e581588257034473540358d0a1a342eb9319000e3a946eb8e9d1d1e16f401a82ff193d00d604180071d2a038423393ee801f003ca1480351cce4f5c09581a383460664738412b806a399c04393d7015a05b40818169001e194c00780ad09f215442598137006a399c04393d70e1a05b40818659050203dc9c3805d0b5a1c1499f808103961d7c6fb87e50e820bf474182c102550bf609b8007012e1b741ea82fc89f300d4733808727ae02b40b6810302d204dc00780351cce021c9eb80ad0e1a05b4081865905024e1c38286531036072c0408df7087a3952279c4f909e6492a01ac00f2852003c01a93d70e4a04dc3868087015a05b40818659050200dc40d4725800e02b4342868f263a01aa386c0df01c23ab201bc3350876020c9c38087015a05b408193d700ba02d439a87371066208c383875b0e1a00dc0b4ce750276396a01bc087015a05b408180f727ae01740e58013006e394c16092e6806b003c0038e9d28520cd421d8137000e3a541328e8f0cb20a0474981cb006a02b42a884b300ba0e8c3928386806b001c747865905023a4c0e5843b01060994070805d00d65132007c137015a03140b493d702da040c483813701a20314056816902da00b411383e902064f5c003845100d6112c0658035041216b42e3800e87d3516c9bc8ee8801f003c7a58ef51e863c2404094b8806b0314056813702d205b408193d7089609cc01a881a84e738047424035886204dc9c3800708a201ac225890501a200d20b4c00708a201ac22589050862034474a8e9d1d3e3a6c1328034826f001c05681371d2e05a40438df8826f04dc05686e10dbe09cc397941f04ee1ecc7538dd708aa022c1f483ed297e1d8a397c273000e02b4762872f01160fb474d802f02d91cbe762813704e6001c04b80ad1cce021c9eb816d0f66040c13a8e610e5e3bcc04380ad02da040c9eb8007012e18443824ec9810e02b40b6810327ae3982762c137067209cc00380ad00ba3b142a884b31d92022c1f68031005e0cb491c8ea51d1e4dec221838f0f621f943af940f000e017499f8e929d9309cc0568ec50aa212cc09b83390d0a1a3c76493d709953b2698c800700ba3a947478e9d1bae16f419a941d071e3a343d881c70fca1d7c1004ec5826e09cc00380ad1d8a022c1f6802f24724fc2762c137067209cc0038097015a4c6472c87b304ea3b0c04093ab1d67021c056816d01ee4f5c003806b1d123acc77382c10e7e037c75f47b38dc21eca6ebc007292509ce1398dd701a2032c09b941f1d4e0314056816d005a5002753c007012e02b474f8ea528b24f226ebc00704e639ec06880c5012e02b46eb8f371d3605b401682271de2184479c94591e7539ee06880c5000e025c05684490ee2113474f8f4302da184401682271de9375e09b827301a202b46eb94590f51375e003806b026e0ce406880c5015a375c9eb816d005a040c735c2271cd1375e21880d1018a001c04b8ea51d1e3a749e480830b76089c71b81c501ae3b2a139c2731bad241e4838e809cd3001c04b87051cc2184440d4e67800e3a6a139c13704e6191e056940a814f034406280ad02da00b4113810327ae001c04b80a7089a191c0d18e891d0639963088e768c8f51540038097001e) (ReplayFast.packedGroup 6 0xd4a49819f1e463b647768f2f0c22175c79083370b7a055c64e4035806a3a5c11d806a806b08eca4a400f842600d4a498685000e1a342eb800f1c3e3c8c76c8f211e5e019407881ba801f1a1401a868d0bae084ca49800f05ae02ac76f8e831e8e4dfc1608bc88157084c01a9493001e02b498980ab062611240d243138d0a1a3c98e42ff937e0bdc4eb42d385823a04744812b0cc1069616b81a519162f0c30882ff1dcd069616b827326324d1416982ff1dce3b840d28ea885ff0b047408e89025616f439d42d3817e032c342868d0bae1b8436f8bcb179218441e98ee71e822ef42d9842b084a3d4c023926884e7001c70b8e0f168a38ba055c0ab00ca054a109c0352926003c7768ef31da639dc16081eb9df637ec34686851de2175c72e8bc9183630d407fc2d5059e13f427b86ed0c1a181c9254035801e00d474b8e9d1d263a3c73782c1012e184c3058df30d0a1a3c11d8e9b099e3a8425f8bc1181a02c637782cd05a613ca01ac00f006a1a1405693130d1e08ec26780b11e463c847948e7d097e13ec58240b18476509c19d82d70d1e1a142678431268a1b8436e856f03d6398c05880fb1dbe3ce47a280ff0f4507ae5e187b91dc60b0474340b1886213ec7318ee31d7a381407d82c101ce2f1405a873510661d140dc815a8157001c70b8e0f1c3e152c10940359dda3bcc7698e77058239dc342868f04763bc42678ef7097e13ec606400f816200d4a49800f015505a67948eb10dc21b742b78f270abe36ea0accf510dc21b740ac40ab8d0a1a342eb80ab01e2019c0b48f231db23c8479781bb9e2a16f43088c9d02aa29849ac806e82d31a1434685d705ae05a476f8f390e7a3d1a0b4c2d70d0a1a342eb80f100ce1b8436e81530a9a15cc0a781690c2232749c88edd0b5e3b920b4c6850d1a175c7738f411ea60e842d98c89193a317c1e9847118dd054e16b81530c221bc43b341538d0a1a342eb80f10dc21b747a08f5109f6054c0a781598ade05a47a6400f816200d40558431017e019c05693130d1a1a140ac852d08924d142eb81bb1e46380c76f8f3901fe3d1c16b85bd016a322439a87371066208c3dd87ad001e0e220ddc685006a1a349898067016202ac0ac85d7268a112421880bf015a06ec76c8f2101fa3cbc19a85bd016a184439b8337193a208c0aa87ad14c20e241c8935a83774d1421880bf05ae06fc0dd8c8b0c223afc07380b50e6a20cc3a2876507b906fe0f58f3a83770b5c342868d0bae4d1421881bb0c22074464e88330e6a02d40738ea90b7a3ad20ddc431017e019c7738ebf0396039c05a873510661d143b28217043a08a41e992d902b6000407c93651cda3944027939a834b039c0d1d42503a105a616b86f1190e157c75f4159817e1a3434285d708a611540a781590e223c8a0acc1591e523d4416b86110ecd0566342868d0bae13ec4578153066e1844797415385ae1bc46448ee70b663d4a0a7c3c10bfe4b2c03940ab800e1a343428e171c3e389c71782d70c22175c3308e24806b0cec05680ab1d3e3a2c0738035284d02aea13833b016202b4989843108a200d407e80ff01563af40738e0481ff3d0c0738eb681570b5c9a286dd0dc215bc27d80ab190e20cc29987ab037e3ad475c833508c20e1a07ecf2701ce3ac2055c7b70eca1d1427d82d707ae02ac10b8c87043a05840af83d90dde189430980ff01fa147417781bb1bea492a09bc0071c26039c71440b19de602c477d843f1da601840038e1901e2019c05693131d5604dc0a780b501b24b6c71f414f9df610fc76980610e6e208c3d692ff0aa23bc425983351cba0e3a09bceab1de63bec21f8ed300c202b409b80b501ce3bd422486eb1ded04de77d843f1da601840038e1901e21cdc41187ad0dd63bdc7788449066a397477a838907220e4c7778079809a01e2058c067284e3bcc19d8ef508663b4c03080071c3202b49898451016202d406e8e3f01c7011c9cd40b19de63bc419a8e931dee13ec21980071c324c4c39a88330f6e0f641f883f71dde38fc026939a815b02b413582691db102b67258eec806b4d142189313016a1cd44198745006902ae00681cb02c23b7c27d8ee2806b114405f8067000e00d40558e10806b02fc0338007006a387c055c06f003204ba01ac0bf00ce001c097801902a601bc2a5400f872201da003c0ad001e4d7405680e30116001c0b6802f07da11340a74007801e001c056803506263a4a01ac137000e3a3c0718e9b006a02c405580af001e025c02e868d0d0a05643a185d726f6235c540933f26121c4c97b839f1d3d056600782872951038e00780ad01c6021c0b6802d265e038c9eb800f02b21d0c01a8007012e4c04308938082b3003c14393c5029f4f5c01a814f027e069475e414f9ce2066c74340e3801e02b4189800f015a056201ac0ad02d2003c071935d0069038e00780ad01be038c0a7870c806b191c0b48137001e001c02e868d0d0a3a3c74d8e9504c600d43a185d7088616f499a88ab274d05a60078169015a4d720b4c00f02d2068c9ee870c8347037c0038e8a82d3191c09b800f05e2001c74a8e9d1d1e05a4218843f1e2505a60038e9d0106003c05693a702b34e946eb4137a646003e003800f1c75029e21d8f20801f04dc003800f014e01a4a0f83e902d205640cc806b089a1c949eb8e8a82b3))) (q (ReplayFast.packedGroup 6 0x4e1c0cf807f09e64e6c27cc0071c2e384c9c48061062a4b8a279c0070dc21b7470d8ead1e1603ac27d80d3089615bc784855f19b60bd46434071a8d601c2056cea928ae38f2038c00f00e23bcc16b80071c4e019478386e10dba0ca475b8315015a03ac023846708a215342b9807303d71a3434283c103d5119e62386e10dba3d14298856d189102b67798f070dbe51ca038c0ad0896003c9c3819f00fe001c36e832908ce385c7698ed51d52019407982d7062a039447c8c4f188e0f4c1ea84fb188202d477187330a9a20c42a984710ea2070c0b881731cb638f4027807088cf1b740078329015a112c9c383dd0a9a154c232846705ae13cc07d84f88a9711c403944f9800e384c18a8c4f188e0f4c620841b08e2388461f83951c4913ce00780ad07ba4e1c36e8329089615342a9846508d7001c07d8e1a88cf001c07d8e1888cb01840cf807f0dc21b7c12c818d08c20b5c0e5846507da119c71c822f01b62d3c10b83d50e1d119e23382d707da1b8436f8315270a313c99983d30096310492c842c88cf001c70994571c15119616b806100fe001c70d8ead1c82019407980d902e626944f489e104660f4c1ea9365007a4c9a230c19f00fe3ba471f8eab02e6036c18a8453838627fc4fb875307aa4fe21fdc73901690f7636e800f065206ec07d83db8dc21b7c12c818d07b60b5c1ee83ed09f63af4a2b8e4e87db311c5a38315045e38e21eecead1c823c2c0b984fb13c10f6e7748e3f1d563bdc0b9831509f627da0ddc0071c32386c709854b05ae1822056c0ad1da60b5c0078ed50dc21b741948ea9062a311c27d81bb1dc50b3e219939483d7174c329415f872201c207dc04700ca4e6a056c00f03d64e1c37086dd065202b40dd80eb00c2067c03f827305ae072c19b873510661d143b2821704524d84167816f02be056c07d8e62866f0b4c7848eb91e920394a1a42d3886602d407480e71d590b3e07580650dc21a1434793610316040498642738dba1b842b78ee91d563bdc77a831509f6157c66d40ad8dba003c19486e10dbe10ac0c681bb0dbe096437086dd0ade09cc16b80ad09f627846348c87188e2d1c04781bd1c7109ce36e86e10ade3ba471f8eab1dee3bd41fb83150abe32f20f5c0071c320b5c37086dd015606ee22880358ae61532007c00f018203340c980351d2e3a74747808300c209bca3594931d4a50742dd8223044e10fc7468e370452006c01f81bb00d6036474541bb800e38441fd83f71d32496474f41a39e4e3c8c37086df1c8610ac0c683f702e628820acc04b2545054e31f8bcc829f13ec3788158815b393c75e8f4902e60fdc4ed40ab8dba1b842b780070a9638ac7148e130abe321a01ac07f001e064c0679345284e4c6419c80351e463b647978f2127da0cd42de80ab1cfa03ec05686111dda1cc4a0e8ec7007e004c38388330e6a1eac05a933701b2518a056c6851db2033ca138f2f1e4216f40038e1f0d1a175c3708337193a05545308e57031502ae76c80cf284e3cbc79085bd0d0a1a342eb86e1024e50dc75884fb066e184477687310b7605cc0c68a46806b1a1400780cf284e1a342eb80ab006a003c067942706721a1434685d726324d1403f81930176033406380c10dc2054c0d180ad041e50742dd8223044e063411481c5029e07ac76e8e751d523914760833501f605cc01f80d9002606ec04841eb85823a047388e350b7a03643c7414f800e09cc0f58edd1c2e16bc0a78ee483d709cc0f5814f272109ce5e48c1b02aa27420f5c0071c4a382c70985bd02e62742056c6850d1a175c05681eb029e09cc76e8ed31dca0b5c3088e7e83471a1434685d7000e1b847178ee71d123d040a782c11ea616cc5e48c1b286205542dd818d13a100d6342800f019e509c34685d7006a02ae76f8f4726fe02ac74182c128de30d2055c1b11e1900d600780cf284e0ce4342868d0bae4c649a2807f0326054c01a808d0b7602ac0f582731c8a3b8475482d70c22039c0d18c8a84e70b0416982d71ced07ae0f5815785ae27aa056c0071c320b5c13940ab8d0a1a342eb931900fe001c37086df1c5e3b9c7448f4d1e823afca1882c101f6039c5e58bc317921cfc1e985b307062ef47a98bbb077e109201ac6850d1a175c98c93450dc21b7c215818d006a02ac7708e3d1d520fdc394817305f62712055c6df0dc210ac16780ad015500d67738e891e9a394401a82c107ee0b5c5de4153801e033ca1380cd018e03040d8820702a6055c97f403580fe3d3423594611d7e0fdc06e803f26c9003e01a8007001e384201ac035000e387c007c00f011209d40abc157044d0b3e1608e851c6a0bec39440ab8156306a056c5bd1e76391c1fb864b17fd02ae61a83d317f900d6007808904ea089c011941d0b76088c114803500fe067c05580f1015908ee16a82cf0dda492a055d319268a001c71380ab040e084e07a844901a5055e0788156840f001c71781a58de238aa01ac00f011209d41138007034a02fc01a81571c2100d600781a5017e022413a8227000e00d40ab8e1e834b09d432c403580fe00d419d800f011209d411182290b765074107934527d20694a1380bf011209d40ab82268377081c39541a5800e02ac7134157804602b600d806e8157001c70b8e291c2a382c137803f07ee0374035d3630129003e3468685001e) (q (ReplayFast.packedGroup 6 0x514c02f94931d4a02240a986651d45017e030844b0cb2194c14085ad266900e67508e8b000e38440328e9d012e1b8436e86df1d3e15bc2af8cdb07a632f4071842a806f00dc0078f2300fe1b741948eb1032a017c9ef807102ae3c0475880e51db2018413180b50e6a20cc3b28f2f000e387c032803901e60f0409580731dda005c0a941579e5e3c0407281951db2098c0308dff00fe1a3434285cf1e56055c33285b1270613f427b8ced0f1e4c843068607062e0734357924a8257098c0038e1f00ca072c3088219045608bc7638e4300964e6a01ccf011d62039476c806104c63cbc79386670256022401c83e3044500e606680d1007104ae98d8eec80e33cbc79180071c3e3ca427d926700e204ac0a981579e5e3c0434686850b9e3cac33281d282a703cc03286df07824ca4039801b008e0974112412b9e463ca427d8f2f1d62065403f8f0101ca3b64030826327be02d439a88330f6e3bb462c8f2080e33ca47978eb11e021b8436e8f270ade157c3338dbc80bf3c047588ed9000e387c02f812b02a6029c0038e1f01e6054476381c708a203940ca826300c201fc3c78f3500e10546032815080e33bb4072819504c6018403f80710169054e22881ea82a3012c03940718e6e208c3ad845100e104ae2289469007102b6259933880bf3ac40ca807f1e5210f402f94811e0203940308263016a1cdc411875b1dda112c780807184c601849f3405f9d62065403f8f0101ca01841318f29087a02d439c880d0fc61ccc41887e109f618ec36e8329000e387c0328dff0dc23c9c2b781690abe257c66d8c870a820c5c35686f51086211c4228839106a207c02f8eed0502089c0df801b2735017e305861305b21b6c341817507e6121428f403780e2003c9c3819f00fe1b7419480ad0182033401b8edf1e0e3d1c75b8061062a03940a88f4503623a0c9f982c117720b5c326863f1de652141494037815a033406086dd001e0ca40388217036200dc111805f1d5237d475f8e71058204aa02fc2290eaa4e1c0cf807f02a60c5407293f307aa055c11d8e7500be073a11dd3f300c2073e31f829282af3b9c03092e282a73b546fe8f0f286604ae09593eb05ea054a095c75509ee13f411d93f2806f1b741949387006e04ac7548eab1d7e39c4160815682571d5427b84fd033e01fc18a80e527e60f54095805f016a1ce440687910512184430686071bf63b4c16081cf17721ab4a464289833e3b9c77d82c128d900de01b94212609085e0078071042e183a10dcc47189e13ec3088f50815b1b74007832900e24e1c0cf807f000e1b840568e271dbe3c1c7a38eb700c20c54072821b011205447a28289011a0afc2a68573059e1d4c406873925f602d215fc43105a90a267838eb701ca01fc3708e49031a06fc0b980d113fe1534326855325bd086e7838eb7062a3d1c36e83291de60b5c62781d18c7e3142056c6dd001e0ca403880ad03a2085c10d8289000e03ec709423b8c1a181c11d8bb8851302249c3819f00fe001c37086dd062a03941448ee71c2e4e6415f854d0ae60b3c3a9880d0e724d1405a42bf9dce1a3434284491dc2175c15f428981ca0c54044819f00fe1b8436e8061051210fc05a873310621d4416982d50a9a0b3c2b942d580c20224068822304524b8a169c19f00fe0394030843f016a1cdc41187ad062a001c169855109664cec71242d38112001c0688449044608a498f428980c2039418a8089033e01fc00386e10dba38bc144854d0ae60b3c3a9880d0e7202d421d8f40859f154c075804700ca070c0b7854b01450a26030808901a21dc4111822925b9086e9c3819f00fe1b840c681bf01a215342a885530966086c7548ebf290e38e403080db016a1cdc41187ad26763ad210dc19f00fe0c54072821b1c7a05cc43084528437067c03f806108a605cc728843f016a1cdc7238823066a16f43d6838e842f003c038821701f6081a10bc6dd06521b840c682171d7e1bc475e4217862a085c3788e071c9e05cc4fb89d701fe27fa10bcf511ca213ec0b989f683a34e1c76a8ead0b6a3c3c3788f0b08d601840cf807f1c82036405a873710461eb40df80d10aa212cc99e41bf81121b7c9838222815b1b74007832900e24e1c0cf807f0d1a1a14144821b07ba13e403280ad010a03ac069843108924d142eb82d305ae06fc167873510661d143b28217001a072c0b081d11dcd085e0758047010a1b8436f8217043a08a430880a51d7e109418a926b18a219a47a942d39df63aac77a8315057f199c67640ad801e01c436e832904361b8436f8259031a0afc05683dd0dba003c194938705a611242a6855308c90b4e00780710dba0ca410d86e1031a0afc16b86df04b20fb41ee80350396018416b9387033e01fc21882d510661cd416981be85ab0b5c03f876503a2085c1178e50857f1b7c12c93871df637ec7698eab1c7e018418a817308c227dc4d389d713fe142c27e862505ce0b5437682be89f3001c7178e191c26184416b924e84374e1c01b8ed51dd250842da8f0f121a322c62782f703a220cc3ac93a11e0901c603882810112088c114800f270e067c03f84f91dbe3c1c75b8061062a039410d92e289f3003c0388281275e1b7c04482810446089c0eb825d0046006c1149387033e01fc003821b0b76114406980eb09f2386a2ddc6dd0652) (ReplayFast.packedGroup 6 0x20121f4c8190f850f9e40c87f2857f211415f43e3908a1ffa1eec7930f9d0f6e3f2880e87af1f943fe43d5901a1d4a1e8c8330f490e3e42086da866f20fc36d4333906e1b6a16ac8350db50b4e41e86da859f20ec36d42bf903a1a0a009c70b00250a4e0309340851f01a4a0042898d6e4b0a139c6b90d9d08ee04492b2844f022495240a9810a02a2052c0850149089604583e68447022c1f5420b80d2082a104c06904110836034820c84430224113421b8112088210bc089044508560448224825f019c097413580ce04d203bc06500ed028e04280a281430214050413380ce04ca098c067026101ce032807282cf021c0b34165810e05920b5c08702d5081e044940e840b012c93641eb81e64ca20e9c0071c5d07460038e2a839f001c71441cd800e389a0dfc0071c4906ee0038e20836b001c70d41a5800e38620d1c0071c2d05d60038e1482db001c7094169800e38320afc0071c15055e0038e1082a7001c70f414f800e38b209bc287278504ae03392f281fb20643b640e38dfe490205ac63704ad02c635c86ca815b02b40b98171203d02b682d8177215d02ae13280e5062a0a3a053c6ff248501be05e865a80bf1e4c3de403780724c2c007403580fa036c11c803f0121003e0078007014e003c003806f006a00dca0f86dd0652003c02f93d7000e386c7078e13062a02ac09c8e0c8157001c70c8e1b1bda1b7c9ea81031c16096491c822f16c22d640d68b430c16184c0588e2a806f003c0038037014f017c70f406f80be389a01bc00f0dba00d4194803700bf01c405380650dc201bc9cd80bb00bd01c60818e57247100de9eb80071c2e386c7078e1305820c545454035806a003c01b80071c3e029c03492a0806f00d4034800f029a025ca00801b005a48e405d806f006a507c00780071c4e386401b86111c5d00de0038e130332020c13b941f00d2021c19d803700e216b432e8209019e00b40b64039800e387201ac00f006a001c01c8e1e814f012404386e127f9017e0c89302806b003c01a803981e2019404386e100de4b6c00c804927f500d60a6809727ae021c0038e171c4e384c707826f03320b0401a8e2f0c22386413a8227005a48e40d681a4806b020c030800704f60cec7148137086602d439b88230eb600d410281c50396089c70c403584f64b52007c00f283e00d4a4980391d2e3a2c74a83150dba0ca414280071c224ecc74a941f1d261b7c7468257045629c201cc0351d3a003ca0f94931d360cd421d82851d2e3a4c1359313067600dc74f8ea3073a3a2c031819901ce52aa01bc2770b8e195201ac00f283e4c4c03480070dbe00dc01a8e1f1e463c0477680391e5e184402f80f3014e01cc024804b008e4d6412b9333276a26e2053cf2f1e02001c70f868d0d0a0f0479585cd1e4219949c5405f806a3c8c007941f1dda4c4c01b80391e5e184475880071c3e01a407181a280730a149e580a71d62065478080e5283e0fa47908063016a1ce440687e30e6a20cc3db83351dda37fc36e86e11e4e50a4228856f1e5213ec2af816907b2321c2a0860b0c260fcc16882d9097900d636e80370652003ca0f80351e0e3adc779831505ae313c233940503a23d1a01ac00f006e1b74194803900be00d407e82d7015a01a405540ff83aa07ea07ec6dd0652507c1f48efb283e3ba475583150de23bdc22480e5087e067c98986850d1e3bc403180b50e6620c43a880fd010a0b3c2a3854d0362132a07ec43f2626067c7748eab01ca018c05a873710461eb419a83150de23bdc370818d1c7e11840b9855313fe151c32584b3071d00d600780370dba0ca401c941f00be03fc16b80ad01fa01a403786e10dba02ec05f803481ff3ba477d8dfb1d563bd418a866719de337407f8c5081fb09cc0a782d71e163af418a821a80bf003c14293cb00bd02b637086df0092011c9ac804d276a10b44f089e907a6276a055c0f300dd017e0078285006e1b741948039033e507c1f4931300d250a406280bf019e11441ed827300be13cc02383370e6a1cdc41988230e8a1d943d683d70caa507c02f819f00d216b42e3815f01560e2479e8f3b1d6a3cfc27d80e90cd2506a01cd41f000e386c0dd940509f100de01b800f000e00e470f4037806e001c7138039001d00de00780370072001c7178007283e0ccc70c4037806e003c13b93c4815710ec2198f3a80e3001c70c81371c523894716826b0866018c19a839d269900de007941f262601a40039495006e387c7918eed1d623ca4078843d09f601c479781b50c22258c7908c590f6e20cc39a80b501b24b6c72140719e5210f40038e1f01e23ac4a0f806906763c9c07e8f21042a018c19a80b50e6a20cc3db83d907e23c74026806e806f003c01b8039040d00de007941f067600e401b405f8dba1b842b780631de23cf479d8eb505ae157c484403982b203c413b941f00d21b7c14f92db04b500de0038e1905ae02aa007c0371d1e018474e8083001e3a5c9c38e95012e3a2c0cc831501ca00e402f94931d4a022421f80b50e6620c43b792e328a608a431e83d10449017e74b8e8f00be10ec74d405f81ca06640308083016a1cdc41187ad08a2196432980cd0b5a15440568e9a8073003c01b8e970dba0ca474793871d2a3a2c0728e9d010606640308ea11be202d439988310ede0c540038e110072)))) (q (q (ReplayFast.packedGroup 6 0x39848988239053e44da730c089010e44a415a81392139397e0428087046608ac8204e5da0ba08bc8cc4e5b8af2152a72cc2111c41395637f82291ca7030c06080b7053e394618783289c4302247108e5102e605dc8534e519c420214044901302e24142727c0c30182022c725c30f001d391e1148e049c8702140438e431c8b14940c64e439c8a14a47214e45810a021c0c781211c8713a427789389c830f4c27f48218d6a208271ec027002e049271dc0850112021c81d9131045e44ca71cc0850112021c12d8e378dce0632716ce2d0582423486e8179205138d627e8e2f824e0b12716c085010e449c84d8179207938ae169871b0cd51ca6044808705c23a443944e2987d61e2240bc81705a5389e047892e9c4b0b4c1f3858e9c4302140448087207e44a40bc909c9c3f0fac30b4e1d85f623ba70dc2591c33030c70c4e138af2384a70cc0b70545385e0fa825a8fff1ffc30b4e0f858a383c2da4e15a6e61bd20f2c2e703c9260634a82ba91c7238c4c0862b11c1238e30f862511c5384e2a58e118bce22e2701c085010e38067018e01215605dc82b47198e322122701ce032259093e127829e9c1f1c744174e0d82aa1ca416e4e0b88fe10aa703c027018204ba702c0c3016e0a7a701d0a102f24112700c17102e6406213ec27d03ba08226ffc3b10b162b626fcc2771bf137f602980a4869b2bec571834d15a10796312821105aa4e4c16d41e383c6079434c4dfb810209843e84df983aa08226fbc54f017611f26fac0f508f937ce2de838c9be3036c0728f5a9bdb1aac37a4dd784ea0a7a6cbc5eb0bce3492677c627168d33b62f085e50bba348266dc5e70b22327e92385b4993b0bac18d4c8980ce1332643c525256d31fe1fb83f12035317e175828d24ad31663368c518e3620b2627c4fb07b131061178c40988f0984131906098830244a0494129837022413f80d2821f043c91c4bcd80b200ca5e5c5a90c6618d40544bc3888616bc1c44bc18cce0a525dec1a9021204c25dcc1ab101d2136229884d0fb60fac31f86150cf21bca152c0ed01490a7615280bd05391936108863f239d14ee29d864d0de52d8e295809f03212d86195875f0ae52d664ee82ed18852d1e2bb854a968b11844264a478a421f924fbc521095127ae081816492c718fc37a495186c612c2486c6850dd1242625486930b45210e1728842920f03bc23e49058b1e23e627c880286ff207c202437586ea00741bf48d785a61c6c33848af81de029243ac6cb0d0e1692430c6950b51211637d86e88fd318843f4482b8c3e20aa421c2f505bd21060fa82ba907f0db425746198c4a0b541f18618907b0d9c41dc48d095920e61b384b0906f1bfc2b44835891a12aa419c36d0b5120c62f385b4905718fc30c48238dfe0c9a40fc3e30f7d20761b392aa9037160401948198a62140a407c27f061520361e887c8880711743148402900b16042bf80328fff0f8c16a47fda80e0c6a3fdc1e90ff3048415d4241851a09023f9c61d0dd11d369c9874c8fe3075c10d47eb810601f43f547e9810602043f447eb88ba100a3f4c5790c351f9637f86e885c70aa417d82e28fc701843d8934b25ea4d4c00482008fc3014c05147dd92163ccc19e92728f9f4df43d546418712190402e47c582f202423e1c52503211f0684485bd21091ef602380a28f7709ec32bc44b0cad1ee60d4810902c91ede31b842c8f6b02fc05e86588ae3198c2d786508ad715c4372856a8f6703c4026926a8f5b037402083ff01291ea614f80d108f51e960d9854e8f47161c34c47a18a521ba23cfc33f06ed1e4e24684a88f230c8c374478f81ea0a8a3c6c43709791dfe0d8812e8ee34ad418c476d803249da3b3c01724ed1d9629386e88ebf09e40d982128e7f06cc39f475b824a041415b4757891a4b123aac56108c51d4e19783868ea312cc0984137835e019c09b474f867e0dea3a2c519071d1d06100801107111c4622887108e7f0a1c942473d8366154239dc5990d311ce607992708e6f0efc03a47358a4e12aa399c0f324ed1cc615786988e5f02f405d830a84a7094c374418781de061c20e80a28e534e4c16a472780620de2392c1d903f51c8613185b10cca4a6c1004713897a528a388c2870cb51c3e02592768e1b0cbc1c4470b88ce0e3a384c62706651c1e143830a8e0b1f1c231470381de106c05246ef871e1bb6233831a867f0d0419f86988dd70144129842301491b6e02492768d07036c01f82390d051b069a383888d0701f4992406b80fa01aa330c0610f1d193e03187128c8f0204a0c4613886e512a307c52d28b9183613294528c13176494e4607886a52da2ddc26926d501b61da929480bb017403645938d3a164a0adc07f02b507fe03081fe812b01f404a4219810208620aec07f02b9058603f81608717018c1c5438980c60e22048c07d01210e1e0318386871b018c1c6420180c20802101c06104050f6604183d8812701f4049449f8d3e127a10ec08104390f7e04183de8b6b1a6c360459596c648ca2c8c69d0b29163e34e858e8a971a742c8454180ce21d228fc82b0ff113f6415877e89f320ac3f8433390720cca27bc8390f81004e411801289e7208c3fd44bd90624eb2235c8310f69119e3d0879e88cb1e843c644618fd61fa2229c7eb0fb910fe3f587c487db1fac3a743eb9032) (q (ReplayFast.packedGroup 6 0x8ac7af49199d6a10642048eb711a6246492e4955845e08e47d849198192031c185800e91a70e4406580c9017201947ec8ff719123a2c1cd83951ffe3fc415a8ec71d8a1b8c37f878f123211ec4aa8fcf08360a3412e88d29d8f009400a8417094e0dda762c0651fee0e547f8839b1ffe07441c880cb01723b0e3748ec1883211ea75fd3c103493af60658065004a3ccc01b440b819602e4205847a9d1301a474491bc9d730ed41dc92229d6f13b44514eb580ca3ad47bc80670286425a75ac3a300ca019c759cf6d02823dc2758c3971fdd3ab62bc86210a953aae2be85a49d531a4c34384ca9d4f1814301857d0b513a362bb858e8bab1aec74645d18baa1a1c2e84ea38a4e20d2750cea1225e05dc82c4ea182f205c48234e9f80ce43a409d90ac907f1234293883e9d331a8c3794e978a9a0742320c6411ee23d540b98f6e8c8319047ad81771f2d19060bc81711eb1000e00880030c813a5631a86e89d1301a4032839b076a3f0a743ce871d113a467c2813d1ee53a36033848d09953a2674484db11453a2e03380651f2212e47fb4e8980ce133444c4e878196031c2a64e819d02019c0328e8582823e1a741c1391f0d3a060328f9e9cff39fc09f8145212539fe854813b21c939f68f985bd23f539ee17b92bd1cf30c6473ac467109d39ce20b86e89ce3032405c82a29cdf18d40fa8861056d39b631a85aa9ccb15f42e94e6384c61982327c64f0401394e95a831a9c9f1a4c34b81e69c770cbc1ca83869c7309c41004e218a5212a2620c0471c4101be05f806e82b70cf4112400d83c24be2000c2d7045e38e40ad8001001a310271cc7490e8e1da4396864700060242716c4fb02c131061308c409c4f0d1434c4e2181d601ca3edc3eb0fb5387641387ef0b1d1f6628882a902aa1f624b9c04900e920062bc858e8adf14942b7467b8c3e14c44b9867f0cf6200430a4e138e860a1c32a49738a62187c4268972993b0bbc64e494f8afa253a64ec631011e291e16983e9080d2416313863f0af2241430a4975855a046c15d49738a1614c427f496d8c7a15ec30a49458c6e027c12c48e186b60dac01948df85ee327246cc05301512356192828b0cd9234627c8814915b17844564729910a20c406180c1061e22e406280c310fe0bec45a86590c7e47b232ec6b70dfa1b3211ac885106221fc39486ff046a234436788e1018a030c06086b711be1974187864b05f647b2468c8311c8a030c060808911a221bc108830f05f6471a468c8310dfe09cc06280c1010e23440aa8551228e2354108853912a5235604480872271234641882fb11a208444b248d181860304044830f238d08d643f8235018a030c060808911ca2614187865911b2260a394c23511a220c443f82a911aa1ca44b488e5010a021c4a28e6510e5251649b8085010e023c0aa90428e5325cc4c189690a16239431282110a4e25a41738085010e1ca40aa8e6310e5235611a88d111ca25cc43f88d51289253e2fa85a291ab260c289869f11a9252e2d28695056d24fe4b6853112c923be22d866a91a31bf4729486b818a02dc23f47f38d2e0ae211ac8310fe613bc468823510ba23bc0aa8089010e44e410888f2846b381c72788310fe613bc468893f10d6252c11a8a4712bd08d634d80c3010a022401480870a22055415482e72272410c8708235071e119416e82c125f244d24a5c7f309de20c4468886b05520b9c34d861d0dc6252c2888155071e119416e82f1064d252e41887f309de24fc468886b010a253c27884e11256252c2468e1d258a389c83d494f81860304187493f8fe613bc41888d110d6030c060893f129e0c3c17d80c5018602244a186590c99235615488d4929f084431282a905ce021401380170112146c394906702ee049485d493f89d224fa49cc4710ae5237691b86f491b30bec32648d585f60792468ce671c8a13a449c48c58a5610aa435c0c501860304044830f0cb221c417d864d10dd1fce72788c511aa23444ba885b09c6237437f87f310d5233e854909f02e6405a435c8d1119e21ac28d82e911b11fce46e851b05d2148c3f988d9929e055446c49759c8a138c46e48d5918a20c470388d911aa14a4290885b02aa384a46ac8d901160214043897510b60554821914321c204a446a848d1c2627dc2788143119a3e6496283bd119e0fdc8a24e1390b6021c46e81b9225525d604280871cc520c670382c7118238ec442883110f5253e34d893b871e11949e9486b8c462382418c87f129e22e4061802925f20c8470b8e390d521a6c435861d0c6e215c174893b0666229c413883092771474288892e90d71aa4042808904b607a415a893b104e1fbc4ba886b0c4e384c4374e17810a022431a8e1692eb388470182d71c59253e042808904b2095430e8635117207a445a88a710fe15e42f386a9249124ee2da85e70bc225d427084e9129e398449d4e399c720ad4735c085010e0622734c6e704b138ee71d88849ccf02140438e658a52398e090818e9c8b02140438e449cc3123472fc6bb0995395629088348ecf02dc3b34e478d360bec1844e2d810a021c7168e029c8708cc11590749c77381c16388c11c86395471d885702aa228271dc0b7002e021c73082111c8e397c71d82b524ee21bc4b681b921ba426409d8f969cc3030c11480b7010a0224043903f21be) (ReplayFast.packedGroup 6 0x146c50e4fbd80a2028a69dca350a3a34ea7dcc1bd0ddd3ede17b831a9f530a2c12b4fa58c4618846a84fa381de028a7cdc6230c42287a7ccc44704493e462ee85b49f1f18b44ac4f8d8d7617327c5c3c3009a0f2a376c6ed109d3e1e2bc86211ef34a342a54f738d6e175a7b3c6bb0bad3d96356853926ed3d8e2f385eb14253d6e7998447085d3d660dc89fa9a3313c468c4f51819e0c327a6c5331b293d2e40184f910013d263fb82e09e8f033c0974f45805a00bc11080d11e653cee06680cf1e753d0e0a6818c9e831a4c2e64f3f8d5e0bdc37a4f3d8d76131279dc2211e7300c47994f378bc23c9c782cf0510913cd6349868709893cc61b2894e9e5f179c3364f2b90f23ca6409866a9e4f1aac32286f29e3b3c746c74f238d721312790c6b70b993c763228d8a9a4b18fc3258d249e3318fc3258d8c9e2f14c42998d6a8c13125434c406d8c1201b22c6d14b0b1a45fa78ac53923d13c4e06480329e1f11c42b44f0da46e37b2785c3650b513c261f5884b0de93c1e1b881f70b513c163ef88289bdb19146f64f0386663c0641388289df7189c1c74ef98af23bba77ac8f90a953bc630f8de29ddf1a8c9244ee58c7e391a764d40d0de939766f586271bc100061328000993b147464e471588821c524acc5dd12b1390e7218e5c978303a45e04df7889237da2b8c4430ae13a9622a8ec882fb0ba40be4095807e0252491c3a5124507fe1d181fe8cf718fc33d4e2d834238b2426c61f109937ce2218df29b2f17746cb47c5807a1f1240cc50b10311fae31487ea8c8f09ac323461381ce184a307c1270c1d1836072860c9d3b142c93c433188660cc274dc1ad1d3d3a4e0d681649be300f46f8496d8c3e25b2677c5db19dd3a3e17b92bc800f001c9454e4b80fe020c74e8e9b01023a4ca0f8e8f293a3a9434686851dc9031e0b5802f2606033c79981ab001d009606480c7004a032c7998e4a9ddb06b47584eeb8df609ca0b3c1ad02cd061e02781869dd316f40014ee78dce1b8c2b44ee58b7a175c4554ee383aa4be2770c27704193b7e0808019005e0dec75183789dbb07541054ed98c4e163a76bc0e10005193e197838a8007000c3274ed588a206cc2a64b5996b20b9417489f29da70b9417489f49d9f14347674d5d9aba3b4c31486271ab53b4e6ae8ddf0c5a35926aec61f0c4618846ae4ecf8a36146450d4ecd8a4212aa765c0f50ad53b0e2f48ec29bbb17a42f185ed1bb93b261cf83aa9d732b842f08ada8c133ae43044ec781e20a8a036ceb900da400275cc3a31d713b1656c8ec38bda2cba693c351069e2b3a68ec5db0bd2179c6934ced9a4633b468e47bd81d61ef2760c04924e93af60d689ea9d6f037421c806a82fb14440be4eb58b0a00ca198c33107e20f6211dc1dd04753ac608892389d3f11342a64e8b82124ec271cc5cd0d7604c232ac1af0619194e32980d10ca920361d383ff0082037421a832f101a38ec3d5934b07a21f2c1a984e508c520361d383ff0082037426b84db06a620342314e1d89ae136c2708d828e2b01fc03184b503421c5471d4c478c5a163a4acc6a50aee38742da49198c5a4922184c5bd1c71016e623805b0746019c03293f707220e6c1ca8f8f1f160c2475b89191d1632247c884b509e221144ac4e8b80ce01949fb925c9d1314ac0c84e818a4e12ba6fdd4130ed237ea731c54d0999016e09e805a9c4718cc92843b1851a0bac18f43ab9c460eac1d892229c4748541db9218988f016c6238e2302263a7a711cc47028a016a6f8c17901b2024a48cc025002a148448c4c4780b601940338f8d02723e924aac0690d76174a491c39d1d61025611c809490a7191417b8dec8acf1a5c34584ce80b7159c1d1856700ce016c0a590e880b7016c2968c8910a5159e2b3805a91a70e841d68fea8acf14b4644806700ca159c7c68853896e22622b3c52d191212d444c456587460ed48f841ff875e0ee490c405b80b60e8c0ff4457839619820ffc05b00ce07fc1da814322390c4e13493668613032c05c8ec083ff016c1d781ff22fa019c09f911883ff02e41c880cb08f63adc75a805b061215940ff8419000e1ba2184c1ff000e0e4406580b9075e0ed490b92211d8e3b0a0ffc3a30286019c88f83b50ace447202dceb71d6a0e440338065062618244698c471d123fd47c683a71fd60ad47dc81c712aa1bfc37d8e711f4a3f3407381ff062a016c22b892283ff01947388fcd1c4622dc45e86670611016e131819700b60b0418a81ff10a64bc2623c06500ce0e6c7c781411f511c7e38f882892ab15cc0128015094e2466291837691a70194428cfd507363f5a189ce810722032c05c831308f5102e7fc83951fe50c4e75b8eb511a6214415a85670aca0c4c205925d00ca032405c80230c6e107c14f821b1eca3f344aa887688170e4406480b900d2019c032839507423f047c58fa31f6e3fcc0e381970dd2102c3198637083e3fb42ff829f1ec6020c21d85ad1f96036473143138196031c033831290a3106420d840907de3adc75a88d3056a2464428925d00ca3af40da485186220a2c12e8e8b00ca37c406480670046086c4288c471d8a3b247c081411f353b2601f92eb01293b16034806504c609847de4c4780ca37c4034806700b63d947ad8f671eae311c0cb843b25c53a2e0648065004608a410d89551eba))) (q (ReplayFast.packedGroup 6 0x940c68191010e4d6c08193b700ae003c9b1c33d00654d86111857f067a16a29afc27f04414d7617d8c549d7f4bbc75f42198c2208629adc031005a48e497e80cf26b33ccc007434386860892978c0bb25e1058e0b1818aa6af0b9417a831a97c749549a09356979f2f3c5f15357822e0ae29aac2f517754d3699f947d15154476277911ca693043434c43b7873a0edc7ea53478b4a1a542bf858105764d0e08b8032a6830aac15680329e2f0d8478b470380a61c0a99fc2f705f62a8289bc05b11193c5e090928097c7314c17d8be29beb14cc6ce4d779e2e35da6c1d1371bea360a99ec2f505ca1bdca0682dea50325d415d82ab00652f865f0864b17bd1f7694087dca67714a49188033023212aa99cc1f504b9231604f88c4a66f0bd4a3b4d779ada14e46bb528b89ca4a2a99ac5330a622c12999cc4305f62f525e7c2f705ea2f3a998c5251089041608281070d314c0e35193028f6f14ac3db4f65a472062275cceb915bd3c1608584ca91af116c46b4ccd8a1e3d9246bc62911ad330e7828e98995b330c2738cac9987330c26f8caa8fbb1f74666528189d24a02686c4e91a1932b626b8caca65f1a8c64f532b89d24cba940c4e1198534362708d6a9a0334346804d91a656139c26b8d1087c30f849404cd99b22135c6da47dd89ae33621f0c7dd07c24a225b4c4e909e22da25c1c4e909c22e0a997c4e11ae14cb691b8f3e8b9f1aec2e74d0d89ce135c6864d019ae2137c680532b9aea137c6824b97971a135c5cb532989961dfc2624f8b87963e2c93b53278a4a0d8c23892c5091e4c4c3718425251215aa992c68909514c8e2bc8614a57f113c95f53218bbe37a298fc5eb0bce2b7a98ec48516094c6e0f49304a6330d244ac52eb86a24baa986c6ff26193ca63f78f28a62f1bfc989c5250ae54c1e35782f7260d4c3631c86e8a41b483416a530b8a5a15b2983c63f051a39e2982c2c9056d4c0e35686af18314c061638326a5ff39d437a52fb8db20bdc3768f3ea5871adc37d92c2a5e71bec49c52f1817e1542976c2f726e637b2975c34f19f108b62ed863d045934662708d9f0eae346291fc52909551f6e3ed923e9e8f491c7a352e78a1e354a972c6bb0d323ad62c18eb4a5bf14e45c850a78692429a96ec35d095d4b6e02c8379006207ea7c3c5e71e0a437a72dc51315ed1c9602c872484630a0c2e8422d8c5e1a74116833305aa3e1c40983e30cda08ac952422d845a204c3f788791cb608c49524f4b9e964a926fdc2611bf54b66074866704ce4b8296ac2c90571237646e88109f9f0bdc31f8fcea59717dc93d409d813a3a2295fc08b27794ade27c8ceea4f349e457c52b38bee02c277ac6fd058e09ca5d4c4db1a811c2e175870b11bd08b62bc866d045a08dc77a92a4974f2e9c30f86250c422ea2955c5310a66366a784cf09254b15e430b52a1a51a20020cec19d0ce14a764688670a53704a48824e1f85a615e470f49518a5604844a84fc38fb618527e0cfc11f854a56142800ca51713b426d8cfaa50b14b438f527989ce135c684454f817e153a6fac4ed1a091e6e38d879a88f3033c23c42a19bea03d406882a0a4e317e4058526d821a04ca935c0cf08f949a61468abca4cf124c1a3525989c62bfa927c28d1581491e226890aa443111c48544eb89d64882919c63f214113ae27184eb15a148862748af8a42f0f3c1a48424902f0a3440b520d8faa14028f9c11d03f20aea8e3c28d0cd946f61b585a6a33329f41468ac2a2fb07542e94edb86663b6a8a3c44d04493e362be8f8ca2870a1497c4d478afa169a5d0cd47174144e600d803106ed2e865d085150a1634c25d0cd330a1e35da5bccba10c4618945bc4ba19aa618c45d0513789ca139c68d4e0b810a022c05b80c51c1544ce2bd863d0c2d44c609091298a5212c288fc4db172d447627084f11a11446688c920d0ac245da88cc55d0ab645d2874c58103cd3d1e4858f47099d3d6e7ad842ca1c31a9c3548c0ea1bf18fc74c50dd87a619ea5d9cbb30c46189430f8b7e97372e6c6e4862517392e6e30f862b17352ed65da86230c4a2e025dacbb50c62359a85dc6e30d9542be34486ca9cf339e437a50a7890612a2850cc591051427e32285e10cd53cc63198f30a13b18fc30a86790de942661998797063d3c8e9dd83c69acb144c2858d7897673c8c6b286311765425e28b85151441424e19e82229e4718a43158b7c9bbf12347914ba79bbe18ac3138ba69bbf377c3178bb2a11b013c05050858a2a142c6a54a498a2e142c5244f4d8a623d3283ac5390a623692833d0671b7e144452b50678a16145c52650618a1626521d6c3b3075a0e8490a505d8a72367a82cc349193d415e67385171405414635d86989aaf355c512851514ad355e28e85171aad411e95f831aa05340a428a8517143d41068208cbd0a3a27e2820c5150a2e27c281dc51d132d40a66a8851d149d405e17b92569e833d042624c9f8c42327c4004fff8c5e0cca7fbc50d0a2636ea7f8c05906f5351e28685190a26351a379c5330de53fb628c82d29fb315dc35293d8903716ac2d2837110353f3e73c8f3e9f231a947c84fcd80a202a27e5c63b1e7d389e1a18e269f8318847e04fc39f8618bc3168b7c9f872e9c3188d5a9f8318943118b7a943b28747e08a170a2a28aa7e0c5170a3a34ca50ec5190a26) (q (ReplayFast.packedGroup 6 0x21404486e30df619642a682a304b202dc06182a31116221443d864d11713d7e0bb904e9d433a847be4f5d9ebe3ecc7ae822b1ec13ece11782331f6524fe04280892329193617a8089051a193449f91da9f77403c2c5901a9f634d2c1c44f5f9ebe3ec411c8fc49ed73dac7e882391f75206e319881aa8671a2c15b52e78c66168a842c6230a3a0cca482c42f08560d241e789049b7742149738dbaa863096ca17c0ed014529265248a530a2236ea97fc2f525fe4d5aa14c2ef0a2e0ccaa13c35110013cbe3138f2ea84b05641954cdb8c4e336aa10c41b0fc1506e31393a98aee3892950c62125411ff635487fc9aff13bc6bf404380864ea29b8c96326e23ab27d4c2e505e6484418c820f1f51495e1729256a7370a2c9cd54199e0a4ca2a08c10500654fc60f686388e4f006c39353c5809e02a2956c28f282e4a7615582b6a45718d40fa8eaaa43f18d42d2521d8a4e0db425451c3a53a164275fc6df04ae3afa74cc5311d31470629493c4808f011c8e151bf80a222ba8ddd359067a003a856ce550a42429602b84a89c8312247204dd78c7e185a628c451277105e60bc8c511bad428e31985aaa13714a4257503d8bb6191435592ac82f305e46eb4c4d82f205c481e4bdf989a0bec5ef4ee988863ba2821c28104413e1629384b09f071a7c28d83329f033e048df921d0b7a48aa7c0cf81237616bc8e04f818b6616c490f4f7d9efa40727b6cf6d20213df6856817321453db684d817321493a1680d9011203a110c0e3832f072a1b026ebd05502e2410a628c1772255216e0b38b2f1676176c59a485998a219c20b3c167165a178459441678bba179c5994091856a0caa01acf6d02424fc47b694110ebe059c1888553006a08a40488f808eeb070c1ea87748123036401f80910e5a0f540e18193032a27ac7be4035a7e250443af80351f0a02ba3afc14b1d0900d62a9831127e2059c37f85210ae615b4a088035007e1d7c11980f50282052c6eb8f828ebf036442c885b01221d7c39683d5038606640cb814b1f1100d6a08816727e20c442a98683006a1bfc1958f85856a3db27c0c2b5015d1a0e0a581411f0900d601a80af82963e0201ac0d9006a1a0c39680af07aa070a7c0c1411f01504e0158378a82314847b686ff0ada04043bf50d783c6086a7b6c1471ed9435686b839f21a93db69f886ff0296503ca0881411ed9504672a8521036212ac2488130a81f14842b645c783ba171c104512187720e8c890434186820de2a05c30f281302f423d5407818e055a75ec6e9083250120b3c17302de4fc437f852102ce15b408d8ebd0efe3df2a02c0f508f53df60a581411ef92dbe315862716dd059e0b38ecc9edf02ec067847a82cf4fc40bc817302de1bfc290856d02ce052c7b754038dfe50062908572a7e700649f953fd85520b729fdc1b102694fe6040807f207d4fce0178378a7e31bfc29092c90ae5294652881c113f94fbe506853114154fb637d8572a4b706c492d53eb8afa17cc2d253e98202395c0974ee39dc6012c05e9276a7cf033409753e58d6e1ae410680cd02691f8e3f183890016004433053e1838206e44fa475587361d52328c62b0c4a19429efc33d228d0cc6335833126454f763718256a7b3040409953d5850a08329e8c1af02694f3e37d80b0a79b1ae43684fb785da3eda9cccb8d09ca2e8a5c3c4ef09d22e1a5cbcb83172d2d1e32285e11c8d23563228b4719de1fbc178881311a9324664882fb184542869fa939921414f269cc8962a78f18fc64f932307e219aa9ccc2f127314f1691884a88603069c18092e2a78312542654cef9bda4dc467753bd85d20cca9ddc69b05d2147478152e381d210dc971539b8af20f9c1f5939b0a954dae31f936b06520a2c8504f2b9e561852483d2890989103620689068fef1fdc2804e1f8d3a387a9dacadb15ba18f456f4ed784c63b5a38cc6af0e324af29d9c63705390bf607482fca75f0224042825510f54eb621a84b91c754eae21d8335070d3a4e0848e92a7530cbc1ca849d06a54e9e8af915b097e438a9d2c0e100b94e8e73a9356a74347b42de91e4a73f0e6490d528da51a311a628cc510b694e7615482f305854e6e95281e9041e095a9ccc28b0649253e1b3894ea72b078c1104f0f8a463c3a5e0c26717811ede04f87b6a723148c97953238c424c8a952c62125493c1e37f856e9beb18dc78348018c422002419c6331065025606d80948f8b03643e247eb8a2a1faa214c6351be9109e21486e7084d1b062de86c106113ffe34e8ffea71b0a6414b80d2a717143c167538980ae4a9c0925387809201ca1bbc05706ed4e1615682b88ffb1ff42da4d67a70a37ac3148d66a70b187c3118d68a707097412d829704414e0629892bc885b0214045842ca38703ac052511f8afe0d842d1400181b60002789c0c31e2524a627084f1125141d62e586989e2f0dcc78b4df58b0207bc2d24dbfa0ea37d46df4be383f22f8a7bac191031a045c8e14d3389de34ca741d11f174539fe73f8f9f1d063dd238bc1b50e2e057a9bfc361091e12ba304c6bb0c11470e0438032a32b390c8e19069047246529b1c08b26c54dee17b82f516793afe0da800f1d7e05d29bcc275042d4dcea08818ca6df013403a4479817611e29b5c2f127e93d961568f64a6cf0bac73c4717a5de1c5c11781a4a6cb) (ReplayFast.packedGroup 6 0x11043b09023285606c41c584b920112f363b982031ea92f0e0d8900897831dcc7aa83c1040702ec03b40b38166077c80885b30882080c81181b10366402416090189017404c807901504aa08ac53747798b6640723b9c14b2019077e06681df25f117be121829e804707748098029004609b481385ef0e7e408c25f901c8bdf09842f790148e27113481146c18ca24022022c045065e10d403187cb26964eb471d8389201212cc25a85ad204609f40d890130102072400980f702610a4e16082930ec250ac25c864e8ca3050480645f18262042c9a445efa01a03c409f8f548b8f066c8064571886e498a29fc017011602dc00f901f204a01cc1e090210a6f01e480e453580ca03c406944f38f863a4a234c165201509ae040826b26a5115e19f8bcc80f30f5c07380630866020c0328457202a111403c87cb26a606640cd81952032408c8058943010e199c81387b50e7d115e22b90230f6631fc80d80f101ce10cc93b80190eaa1f2c9a593ab275a12cc80481b10261115e3d98c7f01ce10cc2af84630f964d2c25a93aa877f196c8134079a6964eac2598079032e06548048bbd201501e62228063010610cc07384bd0f8e0cd49a583890b5a039c2198755128631fc33383bf00f201bc813444584be09841318267202640442e3902687af0e4c80d804d072201d20efc1d503be0aea17cd013201e405412a822b14fd0a463b18e84847703a4334846881c3020422b400981e600241c8815080130f6c0f590250cca09c422185bd00221dcc079806505161f8c14a819305f24064004829120461b0422483351836038480f42278b7a110c0748667201a250c1cd87cb26960e241c6832d066a08ec25a901f204611341eb8224802316f4221934b272e0e24008830881c340548098269044e3d540708ee907320f9480d4227a02a404c13481cb0b7a08049cb87730ec207ac8128665044e4064306900c844f50ac2de8443044e408c25a83a10719089e2238227201a0f5c48542278b6602043328443044e0f6e072900c8013098c2d8829104021d84a158445001214fc1c6901c8523199413181c50022072c809827f043608a4148877326962f0c80e40098cca16c411380810012404c390827f0452085a113c26300c2198497081c5039608a4113901287af065c0ca900920163a2474942fda0160654806423b866a407c197901b0016099c33380e9086a018c96b871307ba0fbc11d93df204508ee07486670ab611a202ec77917821de42d7839d04ce199c074843500c638c414882eb00ba0e243d8934b07ae0f6c3e585ef0be215c432882fd08d214547ff82d5108e0f8c3f4935305f214dc960405d8cce099c074877905220bac2d7839d086a018c005805d071a1ec49a583d707b61f2c9a985f10ca20bf423482f90a6e14549ba405d8016199c13380e90ef20a4417585af073a10d40318e3100ba1f2c405935305fa11a432885150a6a1ab417c937680bb0cbc80d8011000a199c13380e90ef20a4411485af073a4c549cb84f300ba08042f78f552022162402680ff201e08ac11d90128ef316bc1ce866701d210d43b9877926960f745e1838d05fa11a419683350a660fbc80f91472045360e0d7812f00320e6c1d183a120423d5439c902497bf40340ca93d720151dd63789022815702ac18a81990ee92f262fa86351d4d2f1e04c819089d713ac6c148cf80aa04920bcc179119d2f165e28bdd05f6312a5e2c2f705ea2f1a5c3cbdf05ee0bd45e44b3fa6f62cfc17d8b42968b3e7c0a190e493b32f6c17d8c4892e3050c0a4814b211d103e207879092cf259c119822b205d259e815822f21e125865c39398928710d42b0839b08d124f602c837c91c70bd417b8bc4916b144c28b8992914f229c0e081b91319229e56181b7132d224e0799386910b221451384e71411221626f84d7140d21ee17b935490e30bb417289d890af0bac17689a88c9b0e7c1c98ff2847f03c403b4181891a4142015cb451d39007e00f88a70c9a02140138017010e1764015823f12ce17b42f0892b12c23aac6a38e3706ce0492015c8a71c2e00ac442401f910a007c4538e1700570214043818910ae21ec72c88b4803f193400f80850056005c0148181112621c47ba81210a4a250c271897091270604453864d010a009c00b80870bb2178444981251c6e08fc75584e9127908fe4538e1703d208fa449c12110ad060608988a70c9a1a6c013801702de14441748155024a385c471833707da06044af8f61011e224a7b0ce1710f5257e319895e9e2b0844708c08b010a0224043808f20da40fc1e981551221257e293836d085924c61b38792915b148441c46198c3224c4285892e8c33143c28a895e847f193434d88a1116a22e4442887b042222b42f682e7111e3cc444983d3047e143c3328618914f229c708864c9c070f4c3118fc309fd317e119822f216524fe31b925091831a2c34a85cc913718ac62f488ba2ca04fc883487f8276430a1d5c5d9074a0eaa326c8c1110a1ca4326893f10ae21fc44580c301820bcc182889b056a380a44dc0c30e520304182888b10fe0bcc05b889a927f21fc44580c3018202dc73582b5060a2214179889b854624fc9d7464d8182030c39485d9061a193436686b9018203142a880c3061a222c43f88851142226c1798f148c9b031406180c1016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1142e8805d20424b246a3941f008a409402e902125923eec807901d0886406c1cb832f07121eac9b480f3003e000c80982f903921d8c13b8447203e0a7c114821880bb0174455901d008a40941ce86630166110c031801f201a250c3e583dd26960e241c68335096612d425c901f204640240e1844d03524b5a02ed01d008a409402e901501e20e7433180b3088618ec00f900d000617443b189430f964d2c1c4838d066a12d4389901e8333098c21a839d0b6608ec3e5934b272e1d02022d00d038e011481081098782077a022d00d0022000c02281952472402a022d00d0006042480a87b301e214fc1018201008a409c811844d03320a44102900e8407403429b901e808b042480a900d0a7e000c1009027021240543d9901b01e2403402280768403113c13d853483874034001819b032a408c805844d09e61522084d01d0212406c0b0c04d0e6d04de2b0900c82130cbc1c9900d086a1114059856100c64034008800302624ec42599019070e0c543d7934b07aa4d4c0e1807f02de11a207bc43507261c3203cd00d086a113c228901f204601e41eb855f04764092070d01d2022098c03180b30862089c813844f08a2407c8118083066a0e6c2e39353269612d41c340df8ee63d5201dc0f50ca10046360901d000604d406f8011204e0a1480881370502404c0e5825f003209ec80a82010b664094030810920160a1c80c82d707b6042c070807f021a03dc0168e33101600ec0b087490e8e1da41fd8647088208a481181fb09861cea01dc01901be02f40089027050a404413d90150502404c09b81cb04be080493b8f5500c20f6c0708109201601fc01d8723284610ec21a8381203e40849d283e5040500ee06f8011204e09ec14381090502402c80c901305ae006405e82852022202c09b81cb04be08042d9902524ee3d54068802f005a4da41e88647043a08a40fd8f330b12167c80f901b066a0f4c1cc803b06a904de06f8011204e0a1480880610212402c13d901507b60384068807f04be00bc9cb8bcd26a50046134875901be004480a8277202209d409b42698212402c06f8011202a09e480c827520260b5c13b90110396034412f802f26d208743088bc280234074008901107b609b47aa81092016042c086825f005a09a4105426d81be02f43b6401184da01841ed80e101be0424805807f04be00643e8877725ea09fc80c80111eaa403430686650cce409439c9020802303840308109201601fc12f9353203a0e8c008427f84fe04de80981cb06124072070c10905f9037e80e8137204e009c010800301be034c06a85c520321de480881092016097c2de8443201a0654070413781be1962070cd830fc5037e80e813720421de480880df0c92404c0e5843100c20424805807f04be03dc71880e1204e11442279023203e068427d839b066a0fec9a992d70cc21d1c9a5805f0b6e16fc716815d27560f7c1ec82d105b212ec305931081c3072c21881092016097c00c83090b7a1d84070942b0342181c8118335089a407a09bc0df0c92404c21880bf0b8a40643bc90110212402c12f8027026e112480e9027204616f40d080e081bf1de408487750e2a3d5406f900c8e2b402c0599021088e407c224902309f6409c80680e5202a1c543a985d08e2b4044969901c8c0f10c405f83890c0e3d541c880728b8b042480580f7005a17143ae8747129a11442279023203e38b416b8714929b17143ba810920161de4808802d129a16b480e8715033e097c01780e1179b10ec5e1cf33203d253632d85c48ebb1714084900b033e01fc12f8779202201843ba83fb08621d74016865b0b5a0c4c38a47758042009c00180d50166034c22590208b8b00840138003204e171406a80b301a6408422487748e2b088480945c5a04e0424805819f0ef24044030825f005e00b4110901303960b5c2e2821d0c22407c94487748b8b01fc12f936904da508a134ce330e2a409c22185ad00fe000c09a86bb0d32171481283a517be4d4212fc26904be1de601692f88e2b172483a4269a02209a4809825f0c9300b41104571833615c2136c4432039011680e839104da16b42de90111bf2403c02286450c2509b62af852d203a0cbc21a839101661154001838926961f2c3098663204a15ac25a864904da1c544a6900b25d213320ccd01b203a0cbc21a806301160e440598003089a1de4813900d1782019407885350ec637bc13c9011202640642de81991f6209aa5e0c45507891de62268455000609ec29a83c48ea70f0407a80768ca309ec9e1426d8166018c3d9900d2036066c1c9934e843309b410c41df81e601da0d4c00304be099c29a90148167039c8064003a03a077c8088651201206bc80c826f0166408480680e703523d541cf8435000616f481380cf019a5192101c03b203506a60d48202877f0e4c3a941a98166408421a8651201206a4805807f0326077c8088061201a039c0d7901904de4d4c9a581b12046033c0668391096a0e346f985ad077d02ce80680b3038f050480440b3816640543b98f5517862f0481281df202206bc0ac9019201e09bc0e3877904012f0e3b0942b179a2f0481287731eaa077c8088391077a407480d85b30c9e12d425c8bc3204502ce5e090250ee63d5480681df2022064c13180e5179a0e441de901d203616cc19787e30166) (ReplayFast.packedGroup 6 0x123485647b181de50823d7c6211e1110e621c92d88f57187c84e46138c2636423c6c5231271100e28a84028ef318847a547779a0e14cc68947758ab6479a3b9c5230ae61b8c212441380a60cf420983788edf06ac60d476d8eda0e8c1cd83951fdd1db63b683af074e3fd23b6d215076a3faa3b4c5210df615a208cc11f02323ad2303c6fd0c0d1d8e0dc81c113fd1d86179874c8ebb14cc3914417882e1e420ebc1d720851d6629487928ea71914323465d8bee19723a8c63b19851c8e0de8722868b18a41a2474d855220823a5c6ff0a4a2d8441147498a220554906474798b216d23a1c6bb1e8119be0db935689031bd4240866e898b1aec24684c48e831a6c781473b8a4a15b239bc2ef0c560b3a398c2a91c191cb617682ce8e473a3c73a8fb68e2b04a481847138e2637a43258dea8e2718fc3228de68e1b222c7e946c1889611fa330c69d0d3e33fa328c5850441193e31894288c93189c31f8f291001191e46e866a843b191410e461389e213842748cfa89874a2c93c43858986259c816422f8a1e08ba14fc4cb02024ca213cc279053e02ec1c2460d860e4742305c59d0bfd181e16385f082fb055417481b705e605f43a693fc8be30adc2f7c68b0d9d17ae34784a30dd1172e78687ec8b930f4c3ed86148b8f15dc16845c5891a20d4254805706f200bc99445bf855251fa2dbc2f527c5157e28c93768a9311ec2b9453f8dfa4c0229bc365214514d629a89a705ca269229ac2eb05ce275a279c2ef05da2d6a222c2ef05d22d4213bc44d04ed0d36222834d15d5130e046896721de08e487c44bd803600b409244bb805a00c489c881b06f50d361a6844506962b62234c11d022e3ad222bc0570e9d1116693834c888318fc952443d887a313a21dc54309990fee30b8e2905b50f7e40281f503850f760fa928087b7013c7d140a3809e028a1ecc2ad02650f5e0fa82038dce080c43082ba87ab1cc436643d1a6824d6434c4397a66e2f5a1c9c3930bb6178c56c439395b617a4594438d8bbe2cb2008c0111bba0e342f585e51bb50e366ee838d1bc500263428008871b16246ee9320871700c410a4389805a00640fd4381809601d21aac8050b4d0d1622e866a86270d1411143098c42387a17ecb190af22c5217cc2f3036e1ff216cd34105750b5e4c085a685a30d44623429586de3a02149c57d0bea46f2148c6e5085d09fe08e82ba84fb06dc18d84670a3a0e3a13bc33d1e6509b628d8a0a84bf387412f84e909de35b2135c4e91afd0116022907920be08ac838425f9c3a097c6d2426988e249ca12fce1d09ca35d211dd2ab1b7908ce0d69238845f0f4c4268502844f31443a1421d8c4e176c2bb866b11a2163a10cc75f16890816246921c84070d841b984a72501080615681171081077e30f9132838f0d8c7c241c38c6a16a20aec6870d12207209bc349079e1eda07bc21105520bec17382da81c30bac7ff40df83e6048c15d40dd8c6e2312059c437034e12f203cc4132125017621b80dd07ee13ec0ae874b0e8e017c39683d9000a024a022c045238a08cc8cd4045847208bc8cb403b8dca0642011c0e70f1900466768d971a3a34b2005c2af08ad000e00180de801318dc3f24003807616b4005800301664052001c00b007616b480e8009204e0114812801f00ca004400180232042112c96480d320360a141408287072e0cbc808901320320c4c3b08293285640243a8838a8047002c01d85ad203a00248138045204a007c0328003086a0e7433480e1050a034c2278079203e1f2c19a8fb0801700ec004902700ba40442e585c9008a4094078901501e6408480e839d086a16b40018e330016402409b823b0f964d2c1c684b30be1002e02e9011008a4094078901501e64084334901d073a10d406a803b0b5a018c80680650022065c0e1823b0f961f343e3934b0eee0e2407b838d0c1a002c19a901b203212f480f804d00464d8a0e1c03b0012409c079902101e2405406a85ad203a0114812900d0aa6157c81181c304ca3b5480c41c3832e0e7421a806303863c6c25e800b0711070e334876f03820a5202ed01d008a070c812403ba03a0114812805d202200ec0e1c0f101e640548108137033100ee80e8045204a017480885b30012409c00f900d00ca000c0e180e1202a00ec13d82012042034c80f8435073a114419a90230712499430940e1a02200248138045204a007c0328003038e034c22580e12041071e0229025203a16cc0049027201a0a04143901320320c4c94c860c83874074022902500ba40442d98009204e007c0328011000602cc80a86692042112c96480d320360a041438397202640641898761052650ac80487510c9d02ce80e8009204e0114812801f201a0194001803b04f6080481080d3203e02cc21a839d08a20cd481183890abe4d2c3e5846318fe06a6026927680bb00249ea90268013011481280090b5e4072004c05d20424b240d480091d0a403a004c05d204240742218045204a4b2480d8397065e0e243d892f5035240440798009202a070c1899012838709d42f741a9835209f48098ee11dba405412a900f04562a020d4d01d08860114812805d20424b2480d8397065e0e249a580630c76007c80680650022000c2e881a90096075401985831c724024a0b941f259e065c80a901320320f6c13541a98c76)) (q (ReplayFast.packedGroup 6 0x235600a9234863f0bb40db831e84fb0bb413e485790ae27bc1778b52917b18bc3138b72916f0b9417489ee9163146c28c8a0491533dbc2b7426d8a1a09b2452cc5d0bce318a451c637013e096a44cc71b0c4e4e6c336489597e6179c5fa48918d521f12446c3d311f1221e22a852d1e0d220617387c481df03bc23d48778152236402784ae8feb180c2d2479b851a29ca379c3b10f361bca3a8cc6b18b10d761ae878086a712fc1df4067802a04749a1405b820204c200ac067002a181c02d401580b6019c1638014804b176c46a40159d0e016c03386fd0d9e1a2c02d80670dfa0ae401286e70a42005206bc27101ad0cbe1978352817307d431a894a80cf22f43a888bd00ce44dc05c84e9112902e645e85210172138444c406780ce22dc270889919123aa429689551e6e22a23d0c63301c51d4627788a28bab1bfc19544ff8a5a1cea1f8c3f109fd01a603482ba849f04843fc86972135032609087f90d2e12aa05cc9310baa17f2012c05b004a032405c86e9049e0caa1f9c3f30575196615a82530f85060e3fa808f07da060a1f9c6971d990e167ce814321c50c567ae81430709032e95786891d9901a634b84ae80cb18d43d0405b80b6019403488a9062a032c034805b00ca22a42708315917a17dc44640cb9132019c6448ea90a5a1d42034c315019201a42e880cb0cb10c5645480659c72229403283f3019216b4065865b062a176c45b431580d231fa032c0c901720a8c1f9888700ce019489b88b70d060f2c35586450bb6189c18a8c4687e721dc1f988bc87f33dfc09e8f7087e744dc1f993911d0d0fce89b88911c72229445b88870bb222c41f982e511010fce313869d00ca18f41fc88130cd611541e2834928360fcc47c4e3990ee016c71c888d0bf222f271cc877117a44dc03283c906ce0d941e580b9019611f49e7889509ae2262719d213237216cc90548779ce21a9445b85e10b6a20bc233882710f238e4719887703ea18d412b820f03be22c2719ce33114938e6443806700ca0a3434183b09c6722dc02d888d1f22209c3f785770bba3b641a485890d7e16b403285fd079138c630f924a9adb35b48894e2d813e18dc12e4e298c6a4cc270fc62d0aee4a3270ec1210fe6426a010c6b70d9d00560128021002a4cc40924e0d8c3e18f43354df98a224ef23a8c06912aa3d9c2ec87509be715dc2ed858e8a03027c295852d0db23d0c2804def85ce0ba44de439d873a40049cf9222967b1c4c90948c18d2a1a2c34886970ba64a5446049a985ce0ba44d4439d9d4a0e747fc49bf967a0bbc4df4de986ca4b9a484c5f906ce1b2c37186e51211379e36586870b4d0ff61fe866a91df18a447748f9900223e49914a43948614e451c44978a42125a6eecddd263e3b145964ddd96763b0c5704dd780fa020c8244dd3a5e215aa6c4c69d0d3e36226cbc08100fa020c8364d91851a261a6c1c521096135fe91884ae9aeb12e425b91e09adb12dc25c92068cf7374c6f18de10cf6370269dc4b5221134ce12c86e30ae5349e2718b009a3b18dc1344d1389d228aa688ca17144a135450c4cfb85ee0bb43774ced96762a1c1468acc9993040472b813098ff46448c385bd22a1317e3c780d118fd089e113800e8e8f16d441388790e8e08ac30b43f98fde21e4199880107f225b24a6c4210fc121fe28a903a8fe321fc7e947cf929a288c28b8d548f8b1a6c9ff47ad889e08921dfc3bf0f9e1eb22e7d27f0b9d035e06b8ee88f7302ec067847e87fb0ff41f886148e5701940249410865b0d348f741cb8a3a146450341779a76146c28c8a24807b023c81c401398be000a000d0c5199234443dc914501f201fc15e82b91c0e0ab400091d326da5074a0b907d239246b40e58061002652840974013807a019c11481f326820cb4009872b0f8a45b2000c2b9055a344400093b123cd000615c82ad057a43146648d110f7245146768cfb20fa05dc00091c927ce1fc2676c2b9055a0af468890c503e604bc05d927719d933ee664805119f60282688d0c5221604e48b64cc9a18a45b466481392215332666480fb1a0f4f5c0c44cc9a2da33248624cfba18a03ac676d16d199305147eb4c7f81ea11fa635c4b3223a136c68d4c67810201f483546ed8dda37b262cd11d1a2213b46d24bab896a12dc887444d835a113491c802f1e652e065c08d5f0c622eaa5c0c62f0c5a2e02627c62d14e9311e22a864690674874349883297bf1aac29886f6979b1a7431393bc8d031a7495042dd8f0a1f5c16e8681247919c622e8670978714446894b61802e504a5a8c5f51d552d167bb8143212927fe042825493af18fc30f8e2a8fef1fdc9fe43438686132a4e0c2f7208d0bfe17f82f505f627024d2c48d13ed131e24684c69303145c7dc496785e61bba4a6c5150a3a29524a1c2a304a924e60de8fb68cd307049ab46638cc64574332918a8cc719a4331916291bb319c2718c6a81b713a4699406b81b601aa468ccc90c96332a38cc52d024e1c62462d0c322ca04e488347638ec6338c0db8a5291171a2c34886972729218617d92bc8de718ac8e3438d8bc60e32326c6ad0de50e761ce864c9047187c6eb480b8a1e39020cfc627207900060cf80008e771bfc39d40098a4600221dfc435077d1f8e29392dc8e2f4c2438b440d888e10323edc6fb1e1d1f4603e93f88f9b) (q (ReplayFast.packedGroup 6 0x4dfc06484ab092225525b8c5d90bda13c435f826d1eaa22c42788cf716e22dcc34d82d5272613c45398add01ee2a8a67bca7305de263a5b8c4f115192d9e67b8b670c462dc267bc6250c6233da7dcc4e115a53ece31b87649a9b3534511850f1495353628e85111a993d562be8f549f630d841558be892470e847f043ab8a8a503a1d4c3ab12463fac1d48ff4876f0edc7eb83a523e13e8e38b83289efb14742888bf696bb0bbc5ae45ed89d22b4427485ed160134a64cf82ef15092dce7be8d290c4a2dca7c8d3130e061f0a7bec61f0c562dc27bac51b0a32288a289c51b0a26265a282c2a90a090b765918ab3133a0b7458c4f7185d20b9c4c34f6383ea16aa7b0c35f25cd03b612d825701da028a082c10502493d760288055032136de17582e514dd2eb65d68db69eab0db49734f4b91f212a27a4c6350fc92eb630f862b17593d0e2b984750db5178627485e09e832c0426a8b0e8bc32bf42f08b009dc713a4762c4e115e92b8e571851d13253b0e15a84ac9d6b18d499c4ea58b4e16ac34992a89d3b349c2f0826a9a4f349c5924b7b803e17642d382d70afe2dea742c0bd0fc137969178a849b6f37943128bae9adf02f4068847c8bcb179435f8eb88bcb17b42f28b32878f0f1c2d346c18f6a1b021eecbe907b9356e288851d1a911c1e0db8a50835706ac3834d359f7a0962636c10112a92dee2c08be88917122c08246179f8235645bd8d5b0c9615ec30b821118d9348627084e91add32be17582ed13692d0e1ac8c7e8a6b14d465782e905de2d0a68fc031003a07ea68ac51d1a69342e24684ce9a1341746db4d058a1e28a22a7c0bb0a9d340e06f8e9c99ff1a6437084aa99fb0bb44ef4cf186d233c41e64cf398c200ca678c0490959336e1769084878f3b8c1e34cb78d26160c2558be982462fa208cc119095532be176853498c742149c58a2898c342942554c5d89de2c9262bc4e1161d3156081816a97eb13bc2708da297e713a457d4beb89c236a25f4c11b00652f9e2708b08978713bc58f4bbb938614745f24b7585da3e0a505c4931ce1281647c835c916333cc5028a0a839722c40e58cf096df39045034a138d46149437f8a13140e0a2c42cc85908aa15ca509c2f109fd0b7617482fb270214c40aa82dd108d283e1a489a4914b0bbc7ff48958a4615ca3bbc2e71ffd1cc63bb85310a72342227ac1211d0a3b3217cc09f0a560632136cae11bba22544528aa30e6209b417c82fb09ea283c5098829104e1e149fe81551a29283e3138a0f0dfe2dba49dc1550a2224ea5b7c52126161c7a27acd211c8e18fc68f42f9912a229455187311d860be45098ec5196d0be6794862710521c7c3a088270f0a4ff427a8a0b05f232ba507c71f0e8215545e193ee912b22943988bf317de22543138beb0e81229613681210a52229425591291d4a20d475a868f08461f943a848a584da226609085291d0a12aa398c8990e6222941748a13141e3d8c5ba8e46914b09b439886a918ba229427784e118b6315c4d28349193e3182503c6ff0651226613685290e621aa4090889915460b9c06491291d4a3ad40f48349013e336c5b94899824214a427088351a151cc61368b6f0a52048441a8be88a0318fc44c426d8a0209b45fa8c65142a0bec174873084db37745dd850104da198462a8be718c613a46818cfd140e189c0aa893a98c713a467f4c5598ba318c3138740977714045dd82e909d2281a5ddc4e918a92dd631f8a1096df2eec17489c28a03377433085011e8634146918d2d17ea319468b86af0c4e0aa4243850d05aa0afc2bc8d2a8e9739143a5873a8a031b645b78f431a0a348c6968bf518ca345c35782fb05ce0aa42438b751e92211c42487830fae13f41628f410a024bac09e849e9e931abc4b18d2a9e873d0c5f384e926b92f9e2748be69e872dbc9428f418e7613aa27fc4ff0e3d09b61368f41140d1cc63308d051a4634b45fa8c651a2e285413686270e612dbe79483071bba181416491ea917b22f45b78d209e83146c2888cfc9e5321ec5e8887b05f630fa282c2110a093c6e0f182149c4b1a747124715811e1c52282c3d3091205547a485049e2f145c3e24f0f80b223e2786c4e118ad2fa65fa84e117d13c262468e709e0723e42554ee98dce097276cca1509de2832679c5110a3a33ca502c50f14093b1669682f917e52fae4e1851117d53b0e4388c5d1a4632cc50782f917dd22de25780690922123c0f981ed006521c643888b7187d3ad629481909d4b14a425584b1091e0de402981908fcf22bc2b9452f8a5e1f9a74ec1ed11f13a4e69184e11a15394e17981c11ca61d32742c1211d0922964528c649d130a748ea4e878d26175a454c1ab115215bc20f8e369d0b1a5c96a4d7f897a0aea00ac0151afd046600a81188edf00543b7474b802a1d2a1eec01507b90f5e00a83d686ab00541aa42d9802a0b621efc01507bd12ee00a84ba9ceb005475a4e71802a4b92234c01508d1080e00a820287a300541e8400b802a002a402c0151009396600a91c09c8300549c64e3b802a4d1a71cc01526c5322600a8f7497c700545f14c7f802a4cea635c0152681316600a8f16988f0054940481b802a206a470c01511c1306e00a8c1a8e7f005439f4213802a084a4aac01524a9034e00a80d29297005491d4033802a00ca47cc0152461) (ReplayFast.packedGroup 6 0x278e27784e91886278c66284e909de28ac17681b702ce1ff617b87fc93c713bc27884e118861aa40b3869b189245f42da882713c607d44198fc519ea336c50649e38d5216d4417846713c641c450649e38d52278c64087571f4a2244284902920b21e4a4f1c2ed13c5312627784f109c2310c354816719a231246584fc583ea0d9c7ac4c498eae410465e862318921f12723d0ad2609310e3548c4302ce45f427485b5104a48dc35f889905ee258c63d4c438d7e22642748abc91a31aa40b385b5104e1a6c2bc8c43266616fc723871f09063f1446851878c461d028bec6a90b6a20943bd82e505520bcc16281410ff9454666889311961283e5078c9ea28f16d4413869b0af2327ca3f90f1869243c28a2c29505712bbe577938b1631450e5958627166d44e663582b6a26f06e45ad5133836e237a894c57d0301449e0db8a00a22707c49824e1da15a0ada5f1ce1d1cce0d845f150f989c233f2878c48313ed43be1b08c6a9117222c12b50e1a0e22982245c48b02491cb630f872ca18b3d7c44850b38c7a0d12856c68b1fd538ee70b86350b4a1a5471d50a5977a4f640c54e3ba3e638ea84ec6252851423e5ab89f519a622942888cce940328040e08a549eb325d41ef81c30d2a037a1eece170c6a447c21485ab06e60f7266fd08f036e3d6466f509b8d7e09b2729c2e51ca5039601480e48eab039c3aa481b9ec2206a62ccc591eab399c7aa4f8d8bea3e32804ce67201139962fa8e6499ef399c67b4df38c4e37ca064c529019105762fc815ca12f1b849b24f618afe3d826ebc07f1bad362634d8d889e570974103825a8663189c19845c58d7217122e4c61f1e5512ee31185c881cb006c25d40238336008a055c0e5015501760d0805c9c07143c7014755886a1d521ebce1707ad0f7e70b83de97c72f8c7eb508f93f60704527475b80ae1d6a769d3d9270a04ca4f4ced305de0b9c4f4507d85d2268a769cb4f05d226e267eced319fa41f2655c4e909e232aa5aacb5509c2423a279c4f313f1423e5ab82ef13e931264fc82e9189141f67698c4498b3399c62c4b5585d60bb427089ae93e341f44f882ef16a941f617582ed135541e627484e118ed41d65108bff20e306dc7db506b8d761a542eb437d80ae0df282fc8290a0220b282ec44b08f5414635d904f891a4ca21bbc699067e12941bb5049a07227da823c48d1caa1f3408d8e709fef399c6b5c24f1fea1fe2600c63f0f5d09de13b84ce944f289c2888d6a8fc71f8c28d850d13951f8e6008511138d0a5634b87e3052935967fb8d64a07f22446114493805e124a14ac2ab17d20a546354d659aca360281ec63f1026211c9e4866ca0771f1427790e09f7b425c7de851d1aa540e61b4835917d223e4766502b82ce1d02812c4a9204a12c2813c6bb091a0a7c41d5025891e2fa2811c4e915f940861e487330785407e4c982ef14ed3dc67b8898b05de29ba5e3c5250f86040c0c64b7f94460bbc5bf4b89949e0bbc5cf4b4b971227941778b4a97130b9c17489b4945b2e241778a2c8bc317844f282ed1895178617282e913f50f1e2be922112160f1c22785d082cf059c2f08bc70bce2f0a40ec63f0c99059e5e3881d0bc214842f381671fde2f9a40ec5e1178e179c5f945e1903a178280ece6522863e3280dc4e909de2be2697c4e11a5d2dee00f8367115a27dc5bd9011823617b624789548bc317b42ec8ee311aa17827e2c52d1e79315e1b188b6978f315c8088bc70a52048441a8bf49eab0484127909b03f23d525e3d01118ae1afc375c529024213d40648ecd1b061bfc3e1868f1f221ba45e386ea92ef25fc3f4897691ab3e347e287b51f150a9612682a4822304444aa803111a9315e62b901b103b17b41b38b7b03e207e400f88f90bb20d9c256881d0afe2fa280dc5e118ae17647a08e651f1a0a1497c81d51afd315e8088c5d0d7e216c2908fef18ad406609993d909223b3280ac4e1147d1d2624485390e91404e30e87651ab940462748b00a01f13a4604500da4d229da149c1f905253c16782869896bf13bc5af4d059d9e341428e900b8a2234c27bacf751322143c4ca4f758a3a14445734d119a2228c428c8a209a23146c28e8d369a0b3b3c6828d109a133dd46844fc59f1a39947b6c28527953d7e4cc851d15d5291686e8a449e9b0ba449d4c1189c2304268ac4e1182d342669c851d14650d4e8b7916d20aa459c8b4835321c932be7a68d0881730b2405c4c4d9eda31347af9126969b3f145a64c138d4a304a601c2fb15552d7e2748c0296bb2abc2ee8ab0969b345451649e7995e2d744fd49b793ce26dc1748b4c93cf0bbc17389e693fb2d7c4db82eb13f92d7e17682ef16bd40260908e1d1ff30ae47fac36906b231aa7f7c6bb091a0a7c41a449389264ca27f5c69728313f5e15b82bd023a31aa033c06705753f460338c6b057106be0d981af0999145628a85170a3a2fe243fc87f15d2145c4c84fc58a36146450f48cf856e0ae41c488ce9aff0aac6bf4fc3a2fa235228ac9c50a2a27327ded09714a52b8e7678ae29ccb1aec73248b595de14744ce45138a2622d457c45ed8bda17926adcd5b1335304e35386a9182534d669a82568bdb1afc2ec84f10bda48ac1364fbb8d76123414f8e549eab07c447c4b7186e60d8401945ed96e217b427886bf04da007c67bc5290242)))) (q (q (ReplayFast.packedGroup 6 0x1bfc30982c71da61b3c34586b70572194c4b9897b1a4a44340a18fdc92f7278c4bd8fdc93c718fc78c864b09a636ba4f0ca9f02522c424efcaf307a62c724eec51b0a1a29324edc4591ad125ee1d191f68477368c29c823a8f0703449c7465d86ce17d4149894f1a8e1b9c15a878280132ce459b82c70cba1bf4139860724fa17e436786890d0a25ec0f48009258a404c4ed84db164614844fb87e50c7207b4394903880131a2c57f88cf09ca2c8c0048d5d09ae276e0128da692f736b44bd84d709b6362c6ea92c513ee148481c93f10fc927364ce82e91565272e30e876517651d6e73781f50eb60af213cc32b04f20c9a4e4c47700012716290848d106a1ae414f49c39af6144451949af9a7a144450c46238db2188c8058a16935713846a048df91be147428789b091bf26ac2888b7691a3234428e850f13c12346634851113b522b64ca850d132522663f788791002485c9914891932e144458948719efa271428789ca8f0707c400a467f8112021470d458f8fde1e0c2c7867f093d20be044808504b50b660fa863705760b6434a943a85b307d470b82bb05b21a546fa47fd8bea4072311c62318c51f8e34a82ad055616a41af837100651f769bf806906e6311a3b1c0bd04411cb662087b304b91a960f682d8857f15e42c790a7057d0f5e1eb8e1703ea3d64420937f06e631aa28acf6112aa206a27acd83207207b41f941078c663a9c85140e181c2041c27084f109d213bc60a8bf1180e309c3ab8521134a3eec5ff8931069230d47c78c2e820f03840b384e9020e13d46658a31036e0bb43fe44f5820e13d427784f101c21aa40b385150b6a20bc23386a50e5a41c4508472d934a0d2429086a902ce16d441784670eae3eec498907521c23e3c8388a5a8d4b1aa40b385b5105e119c3b18fb714a514560708cb519c61d5c7dd8521134a3304675893106921452083c4e901c2059c0838ccb22fa31e228acf8f19d113d627484e101c21aa40b386bf19aa35c42da882f08ce22648388a3c81c303840b384e90e5a13d45ea87dd138e0bb43f1874089eb1cb427784f109c203840b384f510e2224410285150a4224c44e18bbb17ca0bb48c34515840a27345f6851517f20bb41b38623204e1f143528c24912313844e482ed181a144468a861f0e8121c65eb8bd117b621a6290893089eb1cb427784f109c203840b3886910e213d44d2834911224cbc5f74891934a0d2434d87570d4616d464f8827139e336c5fd44f59846273427a862105da142434087c506921a948138c2490e313844e488710a223032438c2ed182218843a0486997ae2f445ed8bdd134a1d5c7dd834917a62f844468bd88e5b13a4083872c8fbb187c807472d81c22a3a27acc23181e18847f7879326323092070c1670fba038462184f50d5216d4417846709d21cb40b386a90b6a20bc2338825246e0bdc46f8963036e28ca396c4e920e226b227ac4e901c22af2279c95f106648741b690111f09041e35f889881c31f7435481670d7e138427884ef01c213cc8be88710a42041c102893116ce13d442b88b10f89041e3ee84e109e213bc07084f302ce45f443886a90b6a20bc23386bf020e2dac27a8a09036e0ec468741078fba138427884ef01c213cc0b3917d10e21aa42da882f08ce1f7c34d88ad06ce27dc083848f11222d5439686250f8a21a40db85110762366a434c869146e25549c5883314311cb65c789af172a144439648918d7e13d2438c167190208145bc8c5b06ce24c43ac850911220bb417589b28c2f21c451c44f381c213bc27884e10fba1aa40b384f30a42185c4988b530b6a209c3c280f7187d185e35486bf0d362d5c6678cd70b6a1f7c44c89f50a221cda279c16716b6454431285090a5213cc3e240e189e21f7435481670d7e1a6c2da88270fde22640708617134a0d24400909b13ce1d5c7e08f5f0665185e35f88990d52059c30b85b5105e119c27087dd11a22e4c51d81b7076236a2468c6bf01c21aa40b389ee81c31afc44c86a902ce185c2da882f08ce209c27784f109c21f7446880e116da44cc76c40e182ce1d5c7e080e113ce40a481f40e18d5216d44138c9f06921e4c28480e111220bb44d948d197222f0c51c80e110e314446c9461789de13c427087dd0d52059c35f869b0b6a209c3f7887910e222644fd908f134a0d2440089e7196642143ab8fbb0c2d21c66588cd10eae4aec65e84f3210a27e23eec7dd10e213a462186a902ce16d441389dd22fa1aa42da882f08ce23424eec6bf0d3627cc6558b59210a32e41b282c91cdd1f760b387dd22fa1aa42da882f08ce21c42748c4311a341c44ee47dd90e213a435f87dd11a2331a438c9e30d7e21c40fa8e1707e63d647d8930490e313c484d86a902ce21c42da882f08ce41c44ef49ef8c4215e48a39249054e4c6a4efc6a902ce21c42da88270fde45f44f184e1188627bc4ef89a50eae0d247cd8801218927be354816710e216d441387ef22fa278c62189ef134a0d2440089e493df310c87c487189e2310c35481670d3616d44138a0d03ea20cc7e28ca913de21c48424a0d89e2426c0b386a9188613844f189fb0b6a209c3f7869b141a421450789a50eae0d244008cbe941f278c27086a902ce334c8a382a9188928360b389fb0b6a209c3f782e9188a26941a48801189527ee4fa8a0f13f5) (q (ReplayFast.packedGroup 6 0x28635d829e806b0b1c01a82b5014209dc0b4814f02ce031c0ab816d02e2268213bc30f006a0ad4163835504ee20fc205c7a109d509de01a82b5058e0d5413b826d1caa1c5a13bc035061e0ad416383551d4613aa050c0350c1207e40fa82770dba0ca42cc92d1014107fe0ff88d308151f366ee814e86830b1c6ee840b04d909de01a860903e207e41aa82af106209da187c0350f9a07d41aa82c7055e07e40548599106207c421d87f5073a0d0437f83291ede0c3c3c194088feb0d544188035055e1f340fc81f103ea02a42cc8277887609da3e6c341006a0ad41aa8e55058e09b438bc4f109ce2c0a1a0c2c7068213aa21dc57d08750e76036839c80a74b6c0294341858e00d41a081f506aa0abc0fc80a90b3244a4458839c8b331b747d143418e2e00d415a82c706aa0d04008883b069211dc03693b52136348c68b8d2b111a33e21a0c355091a00d415a82af0d760d022a4c60903f207c42cc85488e2f0b1c27580350c1207e42cf859903e20ad41578831058e0d5400a86e10302180a304c2c70c090d062568cff00b20d022a4c603087718245058032873b2b842f289a884ef0b1c30140538c0211dc3e6403586aa1c5c1ce80350f4218cc419868f0d0a1a343488d7f0b520aec1b88125020209dc007935f1d7d00d61ce871706aa152401a8e55057635fc348868b0d2a014c3fa85a4806b0d5438b839d0a920ac437f8831058e0ca4a168ea90876169c2d2921f02b64e2446c861d0dbe503c8238c5112f62d5401a8b9496ab0b1c5aa85e513be3e0459a403596d200d22a4c2c706aa180c35d85491fd60aea2a4c717073a152416386030afa4e242d48bc90feb1b9c210454986aa15244d2439d8e2e0b1c3028ddd029e1bfc1ce924301c60d545b685231bba181437f83290ada15cc2a2854308e6107c1368c1b008a1fd25b6c0e3058e0d545b689a48f9b0ea4136439d858e3774302871706aa1f3415d82ad04da39541ba86ff06524ec42b3843b073a1514a0547cd858e1c5c37f87cd06ea37743028329285a0d345ec47cd85620b1c3028ddd029e1c5c37f883106aa25d41d587cd134a3c240958bdd0f6200d41368b69828644823facb6909ce2e3238bc2c70e2e2fbc41984ea820f18cc083835f06e231ac01982bb02023aa430487f497e31a4c34a8687053e0aea5f7c2c717db22c413647dd8c42187c596445f84061f7222ccbed08b2117c5784bed964a116c5744be18d1641ac76a8d0a8e2f0b1c27583550e2e0aec156869709561b94194868b0d2e4ec4265471797c21c5a5f2c4a90dce16a25f0c2b110620b1c1aa86e30dba11dc275848d12ea048c738860317ba20142d24bdd8c0624aa5ecd1811fe604fc88d4717858e13ac194871725a2028a38bc12312ea0d542468329285a0ac441882c70e2e39c4301897b17aa3aa47528eb506c22fa497781e697ab11dc495497b85060832458c4f109da2c9a454c1b311510d561aa88b1058e1bf4367874b0d160ae409084c291630d545ea8bd912f622c41aa82b50ea21bfc5b18f9097b30d54064861292f722c41aa897b17af125c1ba8b610e4e04840648f0f09552f563a5875092f733dc309492d8a662b5a458c3552262184a428cd2d19f2117468d44978a5214ac1ba435591620d54428897b125a125c163826d08520db44d4816715c126a65b98b9491630d54428892d058e25ec2a48ae109de2b5a1aac851092e24b416388b106aa07c41364355925a00b400d8831058e0d5413648b190a2125c49682c712f618140f888331162180c5e48b730bb22a3457086a90f8a26a47864b95959e29cc570898f0a3a2dc617787408a930b1c2a4449792f624b4418849710a22dc402c88f9056a2e525b8c97b125a20c4163897516e209b25e9c36f08ed214649682c710a12bbe4e68aee972b0b1c7668750892f24b44bd8831092e2e525ddc99f0d362c6c6fc8ab4972b2eec5ca4bd18a3a22925ddc697091e2fa415d4b95925a0b1c4bd89f70ea12e3e0918f4a892f24b441882c712f60ad45bc8019003a12b425884970ea12de647c84ac925b27d4496456588ee159250ccde114d2329450c8dca96db10644954b6b8ca60ea49da8eb923f92d9e9b6832a96b71e044af88f896b30d844f34b578c0a230250cc69d1e9921462788a188ea321443a849e798d6279a54dc6e5065524b6769821890a3447442840218dfa0082140c2810286442481880d722190a060a190f484370a0410d492b80da09b2493c0210bfd23f6147930f0651233602b837a90cb24b449388fd119a219478a892a85bb0b7454d497b92f634025aac16716712d4e1748748929b10bc485488b805e00740924053838618d402987e488431bfc2b9856d0f523dbc224940b0651014e9c1805308422534a17879f017a222a435c47710d6145259bc287277d0ea61d4839c94a71c5c1924a2b9ffa3f1c3089006881707fc2054a1989be2c4250bc6ff1d7a2846224856c8a93148437f860506da16743f29093001e4b443c18548941f1a4c3448fc28f5303d43d440359f5a00d47b44a0d92e60e044fdd36f00d10ede6d585391b810e7e1db839e8c8f18fc323485189da137c6d245658aca21424fac97307020af24f9c36d08ed1d96319876493df0aec34b84ac873f3f6c8fc839f23e908ee955823a8b071a542c1858513cf2fa415c497b8986) (ReplayFast.packedGroup 6 0x29946d88dc71872358c2828bb0969737ac6b48c3d1b6a2edc5358d4d1b9a14146534b3d87b615ca54dc2ed05ca27b21bbc2b106ed188e6888ecf104e1f7c311439d8ada4bc41ce857294af0d845f44a53802642c2502c123140a2fa251ac6bf09e23a4a50bc11b024600cc19f8b8e936707044d9440b8cf2102a4e1c5770b8122663358455113126c64e1851b0a1a292a4d6c9ad0a3614445c249ad935a14344d849b3836e26ca4ecc62d071d238e47189d8895f12bc50b81c114ad13ae86a8f7a875b13ac1d68b6494331a749d443ad89d60eb250bc4af140528367c1879694170b94199838f0f2e11947d449e39d3a16d240bc2eb102d277604f83571a3926a64d4814b02823e224d4cfa10286439a4bdd1d7093a42fa4a6cbf51786179c81d492b86b22fa2483cd210bce3d0246ccf4119b104fe09f911491a70e8c91347f58e621fd2458c4750ae522a6091843a8feb433c8bb81451fc91ea63d487f490a3143428d8a368feb47fc1d18fde86e70dcc87747cd873a15b23d4c3af072a3f821cccf9f0732459a3a9c0d11ea11c5e909920b074a3fa22fdcf191e3916be2d885af2365111622285fb1bc50e5e1cb82fb266e3112308c9e31e3a134c6d686451b651826304839b076a3fea304d003074648921d6c2ed13790e9e1d683a724360e6c90c43a7874e0e5491145fb8c4e18b46b445a7a862095a008c5fb00222cf22ccc9dd1afa144451a4583a6660bd417b8bbe8a87239410889148a2b48b442844eb85de0bac50144af837206dc67344738c4e4bb2222c6290c4e357a21dc8f92091109e2a8856a8843050488344178df61b3a1ccc39922d1103e34a86971f622f92205c69d1ef10ea638991fa873f35542718d3886ab13a469743418d561d4a196c7131c250cae1ac83c8845b13842778d3e806b34a45a589e9045a26da000c001006a1bfc03b80bd017603c472843278d220c861c08973057500e69688328806b00e401a4227a72a095201cc00100ee02ec07880bd1ca2000416386e5141a13aa01ac9f5000300e401a874b0001014e7eb81ed03e63f4201cc03506aa000477580390d220adc190803500721a4415b82b900aa000437f83551dd62d9c529805303e2381411386850d1e49d4265432183ea014a187c5431c81089e5ac89a48073000437f80350656000437f8227248600d41aa8eeb00721d6c01a86051bba0dd41964227806a000437f82788073148407a4001806a00e400041a58dc21b7c00791bb1299014e30287cc800300d41aa80530001066e6f7844513d9065e52f8dc119363d346194001800213aa083ca191875000600080350e52451401a8001020e1ca4301811b0a2a2fb2083c52706aa123435d810703b2065c30288c105720604091858303f618dc7054197907e06561599128820f0adc4198b56800300d41aa800100a71bf4139400189d600d408380010e520af430182b9055a065c0ca826c800300d400092ad03360ae446082b9057a0d5424686050b3e12bc3728053064d066e08d905106a9065623b839e800300042754053855a4ec45f0400188ee00d408382bd00a607d413684590001014e01a82b9055a0af411a81950c06014c0cbc955223e1b9c9bf4195806a0ae446082bd06aa1234302859f153612ba083c1070d160d540b4c11b209d041e01a82b7020e07d45f64107806a0adc08d812306aa08d4784860308ee014c4aa836116d500d61aa8107006a05a41a0419382da055c50381b5166e21b20abc195032e055c9eb93f682d305b437086850dba1a3c2b9856d02e211cc2368545044e003c0e68c1b27720c840d281b50c2221b40ca8096806b041c342868f006a0d540b4800f25a21e0c0c9847b262d064e347868502d2003c19081b502da1e0c59b886d0326066c74b4107806a0d54083834101c6102c37f852b0ae615b418785450751102e08380350682038c37f8a0711521bfc2958573083e0ea65e392391c6d03d62b9856d01ea0e76224847a820f00d408383410a4a1bfc74a852508410d0601a82c706aa4aec2754107806a2f5c1638605068100d61aa80350642041c3478685001e05c6994802f120d05a67a3802f0445041e01a82c702e205a41ce83a9020e4ac42054107806a05c40b4839d020e0b1c49543a98822103a1cec419082d05a60b88107006a20c41aa81690a2a3d843d090a325ce12549b686871d52241c213925b1e690c3e20f841d0f2103e642081f50d2a487a02ec0f900b905c60838831058e0d54187817107520abc0fc81f103ea10ec1ce43a982e20ea41878107006a0c8c41882c706aa166437386350ae6169c22f84ea8b4f0ac49c49129073905c61d4830f020e00d41aa81710dce16640fa87a88b332fc42d243a9861e041c01a8831058e0d542cc82af056a07e40f8843b0b4e0ea4304856b0a86498475c93b521b605248034609820e0d541878599056a20ec16384ea8b4f0d54083830f0b3207d43d480348b332fc42d3430f820e0b1c1aa830f056a05a41ba8e5517a90c3e1aa830f0a9342b415d430f820e00d4163816906ea129c4958171942e11da0b4c341020f20c41638355020e0abc2a44107820e0aec3458feb06a9041e3048831058e0d5415881691afe041c0b8427793be2ce20b8c60906aa0b1c01a8323056205a49c486031d4e2f2437387a90ae613aa0b4d1290c05))) (q (ReplayFast.packedGroup 6 0x406c01e8fc1105220b438d86b509d22bf45808f37110e427a35ac2350d7e002233ac9910e6e29d2311c03d1f81177614383288b9f0a8c9788eca8b831ed474345b1942215ca2abcfbd14424ef463841fd809e07f2289c6310e81141634d85b50c461f12242d361001d103e27884e114110ede1dd856885870d9c161438385f64e02161c5f51a8d0a4e2ab866a850713c42708d0e84e30e5c7948383170d09ae1388eb681a706b4069403d82ce00f470b80ed18b238ec03381c301c200045f083bb06ca1a8c98b89e3105a1c6c5af8d2704d62d1c5ea41fd8ec6169a0cbc0fb078903b601e81970386160434a82bb0d7e18d42be86870d1a1a4c7ac81670eb64e0c02783df01da1e8427481010bf6330c29684c91aed065e01e80e100023f146bf863506d60d942d393831d0a0882033c6950afe1604033417795262c6453d80f7155500f601e8c5902ce1a8c2da88270f0a13a45478a77154e03dc57f403d807a1afc0b38009106603840008f310d4630d434687a10b6a209c34d8f710a262acc3a08de5175a18ac5a38a6c807b08d40704009801200f47b88197029e3f040fe85dd0bce0a0c55a8a9d0d360e3c38e86a305f64dd40bb8e1485071a6c5b58b5d13362a6449d8b1683fb1a6c5578a97133224ec58a41778a5a05da0cbc6d50a122b8c7af879306922dac4ac8d5a82ef18ec2ec82a905860b140fe85b1024e173c811414f8d4620a43e288270b823ffc627403d801203840a78001091a0d9c4ba883d16d62f942078687007900261db817700120a0c0cd8b81032d0a0e63e84d7190900260bb83b700120aac34b8283000241245c0819b032e321426d8c9685070edc00482ad179e0c1c09982c9050505de1db829302ee066c004850500022304242465d85f63852149c3b700120a4c28245c194fe18c457543b7876e197400483b701c2000434b82ab209217021dbc00901c2053c149c695055a0aac00088e10d2e2f92004c0090526053c004c975076e0024149cb1109ae2c0a004c3b705760024092930500020a4c32ecae31f823dc448387408a0b0c1c164829d0a0917067e08f7110fe2532282cced179e47421dbc5050b82066c5c08ab7032f2fb40cb8a5f149a27545208a250d3a0bec6664197a606065c34e82d50ef60edc60c874918410ede15482fb12762d641624197832e30cc6e083b70cea0bec0aa87f68b83002415d8505260a048c73a80010cba3dc47e086a30b8221c47af88d11a9a0aa42f385b5104e20943c2877b05b60b0c10781fd03ce22a443f465d9ee23f042e0887105f623422e0c6a30f8a1a6c5f385e7156a2a744cf893b1635141600493050002197415b428393c2441a0a7cbb30d46059c01acae3172100260a780091f8221fc42d8c4b006a40ec282414f85761af42e0803d82464c14402800106ce16a436f86e30d320a0c47c8e4f26f24bbc194400985764f140048133029e17f442d803d10b61a8c5ca414fa60a1bfc00482bb0246148462d85210bfa216c0a7930c801300242e0c8810a09002698281330dfe00043ee82bb278a048c2908b7b06ce22a440292c718b643a42d489cb03fa3b8410680cd01a2154477384551ee2000446f80090d6a2fb45a5871311b215ec2e0851f102a383246fc6a30f8a0c5446f47dd8fba35fc10a47dda60a000410782bb02462dec1b388050b5218747b885050d361a8c3e28d4d0b6a209c3ef887915de077c6ad448b817649aa103c7dd22850116044801f010a0112076c635097a122c10380ec891712f475a848b0ec71d8c0514c6398ea0f4c647448b84ae095431a804f0915250e0448085016e030c4a145eda43a20cc4af85ec98b722c44b94045808a4eba629c527038e382c47c4c358c6630d42d24c4b971e3a0a624c0fb02b209621bec33f06f931166b7878e94cb2994621cb1109b62c9a047c9a115e6023c543498185da260261fcb3b166a178c5704c399abe37041e98de0986b3c2c30147a383b21e8a617c2ab2225309e6b98129181130967338121116e0da41ac8c158d4a00ca609c121054b14a467b8c1303220a9405d923903150a960528dfd1829014602882a4982b01441274c13871225d2608caa709c62ab2606c693053d2ffe2748c7886fb0df449e82ba97f713bc6894bf989de32525fac6a90552383a5f8cd610c5a376a4dfc9bf05ce41f25f7c1f51f8a180c1ee4bed97da29342878a2497db14742888d4e97c317d49154bdd992a0ba452a48c18bea23025ecc62b0c4e29fa184c21106112ace5378aad156642744c54bd5956a2ab45598ab121662a925e4c4872639121635a8b39166a2a7c55b8b1116062cec2bd82a9090a1a7c718475b85921d6a105c20b1dba4a725cbc4ef172d2f1e14b8bbf929615ca5dbc3511c3d2ec606f82b703da279a5cbc4e114711ad635a8c190d6230e235ac6b30d6a36c25cacd051f822e467b887c4971f13bc2708b9094cb13bc2708b0685073b841068283065122b645685110a362bda01ec9e115e62a1c01e89a0916322c493b48d983362992282c19b150e2c744d08511163a2ce44d08b11153e2adc2828af2910334146098167172e2364315888120f12e162708da096db048c7844b6b92ea414254dca9b14060ba46294b69851a2e4a40bc62b102d2d9672e86211de12d660948d9c96af4adc1674b55891a3fe42564a659942) (q (ReplayFast.packedGroup 6 0x4ef45fc41c98dfe49144fb4177829e017c04b8829105a18dc28081771052209c310869d13624ef41fe4177829e017c04b8829105a18dc280899e812f053c02f899d05ba000441488270dfe490c9228097258a05dc0aa8bfe82ef37246458d790a362f3202fc829104a48dc413814f07de1a742c48ba70a0a00041c881770a260724542863f00be37e474c8b4880bf3e1c414882d0e3618fc33584370d46209491b8963034e48cc13280e9104e21e43f48c9f0d3a11ac198851700be4ef446392d6839320a441387ef0a263ab42bc8177000214142c48ba7104a48dc416871b10f21a8c34e85491bf214ec542863f1f0e48cc411866b0a7a03a446381c91bf515260a78553072216245d383ef150a11ae3518c9f105220b438d882710f218fc7c392330cd60cc4074843708d61c12289ca8302ef141441488270fde229428881770af23ab41658b1a82ef14144148827114a1444177814f02ee2924284800108e2307417d871f0a5a20da165c6a30c7e0b2a282c829104e1e144c58505133a03dc4c445059372268c77289ba82ef20a4413878502ee14447ff87410c422d3a220c8910a2e418221dc43b0a16144452a443b9b7a145c525414f8b121414220840b03d2053c36b85890a0a10ec34e86a31052492441385790aad053e2c4840b03d210ec2a48513029d15262c48d5c8a27102c0f48ef91f7914160b3840b03d218b421d86a3123215e44ce93bb09de324a27fc533146d10ee27f844101c2000427f840b0d3614140f681f31aba144c21d88eb125e219c7a689008a2713fc20581e91aba1a8c924857909d234da282c40b0a0a14840f48fc11052209c3f78591069227dc347930c8a0b13fc34d88290fbe141436c867516fd141620581e91f822b8c0a744ff81c2059c27f86a9000218b420581e90d3624642da8579104e1fbc2c8834906a222d40a789e903da07cc28289a50876254c4b2886f16a62442282ca3105d231e227fc0010c5a102c0f48871029e26fc0f681f30c5a1a8c4148919104e15e43f788f30b2210ec1a88c0689ef04e4162446f86924cba0fec1fd1e5501a629c80688883179c578440b801203821cfc62d0c4e0e7a203c36d16b50f7600d86a4878f07d471d43ab83ea3d621c1c1f507b90d76247835c82bb057448442cd8dba1b842a3857308e24884007846f0e790b2e3128746851f17d41e3423d8c3e4daa012c6270049039e0738570846f0c4438342358b0a32da034c4891c0500260b38001046a00f40348ff7001208f441488270fde20042bc8d5d104a48dc416871b10f21a8c5d087411a4e11044b18237059a2a9211ec23500d200240008ff704ad00260008ff7007a357441488270fde002437f823d26d60a3c165942709c23512165cc7b1812309c17d8bf4851f391498b84ff0e7611bc178854516dd08f60008ff7007a357450984e91b1d01a601e82351aba20a441388790fde20b4004823d051e0e0c1d588010a0248cc22083490dc61b9c145820f059601a21d5c03d1aba08f47de89cd0e810c3e2778b848597095401c80a2851f35744148825246e20b438d882710f21fbc3518407143a1d0414785791002258c2208237059a2372147ca1d1052209c5fd8bcd1926138c63c4257a4b22c8a11ec03d1aba1a8c00486ff04ae0a2c1478521061e216437f85211052209c3eb87ef104a1a8c34d8d4d047a1d0427b82bf0ada14b438f82cb191a202c641430f8dfe0eaca078729061d0a3e145803d1aba20a4416871b0d4635fc203828f1e5e48cc282863b0c8a4cac20590ad1ece1aec60682ba88172ffc1748a6084af1bfc01e8d5d1052209c43c87df00121a6c12b852107e62cf412a820f081600f46ae8bba89ef13846d942578dfe00f46ae8829105a1c6c41388790fde1f7c20384f704ae09543738513265615e4400823706a9144e59e854889ef00f46ae88790d36083c205c44115dd101e41488270fde1a6c684823d080e4eec651942718f5101e533942714650e0e4148825246e209c34d87cf0e822f745fc93bd13a60e0c52543fd89d231ea11eca23277a31ca11bc63f07f908d60b38235007a2f0a11ac235007a2baa11ac03d0d7e08d411b86eb047a2abc9dd89cf1dca296a11eca5d2776326211bc235007a08dc5098671186108de11a803d046e08f44e78a5d1dca279211ed3bb155d08de2748d86846b00f46ae414f88161f12004c167046e0024000814f046a35ac5b5823d0d3620a441384070c5e13dca148b9689ef2ba45e88996880f2dac5c7423d8d4600f434d85b5104e08f42038ba90c9e2662203d0291aa22e24289423d973e136c5c9414f801208f45d0803d029e163c1738c10847b00245d0803d14fe053c1738aae80131afc11a823d0dd6002211ec03d1f82188c2c786b5047a284c578423d807a1ad441488270fde3f04203823d0e921642203c5190e6d08f601e86b51052209c27b8fc1029e08f4203874986a21cde5098b00880f101c22a93168d6b2b8c0a784e9203d163e01e8fc114ea163c53b46238c4600f42748c050ce228b45a687408ce313fc17d8a131931163e414882706a214642c78b830226152211bc03d0d7e216c35a803d0e6e000411a8d6b10fe3f04414814f105a1c6c3a482ef1332265c4c8899b1fb208dc3388d288e9313bc53e47378d6a1afc375823500111ad601e86bf10b6) (ReplayFast.packedGroup 6 0x12b425886890dca1b2a0e1c6630d9502be4f780010592130c2ff86fb0d961a2c15d40a981ca000416480a9015e198c4b985ff03fe130c33080012486072c6ae898f15be2a3455c8adb05da4bb2057c0e512e60ad42ff8001059202bc37d854703fe0c1c7948731240246749078dff1fc902be0548973056a17fc00082c90d963ecc34489f70a8e11dc3b68731038502a64b993d9056a17fc00082c9015e02a434492af040707fc39885470387229c0e140af92e617fc0ff866110ae22f44c78adf15a22a3455c8adb0a364bb2054c001053a25cc15a85ff024627dc25485270a8e02a423b876d14e61cc405781c3a2fe452c7d58dff23190396072820319ee070c00082c905ae0dc42d0822a86e3019c15d85a50d1642ea16bccf700020b24305822ba662130a072c20319ee070c00082c9056a0b5c1e3936f01ca08541e8822a85af015c15886c70d92388c3cf422b860e0a7432993b51e5229cc8cf91cf0456477a101c0010592070c10182d726de0f7c1b883d1860e194c308934d0e2d0dc60e1800104060b2416b86c70b2e00049b783df0c120c1c261867506e20d7c23683d10d2a00cc08683f88d2b00b43384675a6de4a9c338c13307f1182632986110c110f7e1838653276a0f7a16bc65326de0dcc1b682bb0b3e032c23b854700da4ed4398900502924362101c1c300020b2415a82d70c6a19c4101866310e9080e02b82028ce30e0c25386c91d290b5e0e1800105920b5c33886fb0d9221ac08d84c28ce319c49c486331ce519c61b684a7073a11da2c8c3f509be18fc58642d780020ad415881c305920b5c37186fb0d921b142d2833f0b022fa426142d780ae4f6415a8001059207f49c4863310ea080e3638597020907f6000829d0ca64dbc1b684a5094e21dc374860b00da29cc9da8f6b28024ed432985470e62050c89241c385ae3d540fe80010592080c2c886630386388c23b91bf0f8516461c086530eda4ed42c846638df6130a2c8c38100020c1c1efcf2921a605247f442d783fa080c0fc81f116f20e0400086a50ca600040fe81c3040607e40f88b7905924ed45b98857060e3ca479684c30a26385437d867515c5080e0fe800105ae080c18383df0212198c3298307276a3ca48699203093a2b421efc00105920aec34a85a90dce10720fec00105920ad44b9867103fa04847118117023a019c1ef85a90dce107445785910d4b0c1c331c7a90c9f139c2c14591853a194c9da8a73060e3ca48ef919f0472420a20ed3ed098507f600082c9056a19c44b993d903fa379c33186c708ee20cc31984bd0dd210742c8829d0d4a193a338c6e30d9216aa331c1fd056a25cc00082c90eda193c1d584c28c9f379c2ec80010c9d07f69ec82b500020b2437d8de70d8e07f433a866307b618d475a825b04ea1e3a331c6fb0cea00043388973053a4f1433186a591164a0c78d867b860e1ea418a8b3e8cc71bec33a8653276a198c53946758c664902331d3c50cc519c62908765073907f600082c9056a1bec6f38973280212f43b686710c6a490c0fe467180020b2437d8675056a1b1c3384675912a4f12338ca7300020a749da86530cc7222c9418f1b060e3ca472191ce8c9f229c32740af82960504057868304723d5a327d3b50c9d080e10184b0838721040fa869503850fe66568971110a06dc1fc464f95be2ae43798a728c932b5c5468ab91546394c56943a98ca6151c6df83a88a87150c4c1462394fe0a3459645e78f1e25122e5c6632312464433391608b9330e433d4069966a2ce42bd80688b2318d479543bfa19a431c00183bf219113fe29884fe84bf076412f406996222bcc58e80691671163e2908bbe8ae311c431983651e4649ca2abc57b0ffd15260db8a388a7b14ac9b9453b82362db2299c9a105d22ada28ac51515f2143458945158a16396a09bc649026e1722289c6ab0d5a2c2a282c6270c5e2a12280ccef15f9004e0018013047242e2271ce27044511d65d181b9137911ae3258eda873f1a7428c8bb686df172c6f9411f86ba31fc1b7811f09610d5e39a837909590cc635886450a663b6a16ec5151bb2276c696425f83c6169a12cc089010a096212bc6270c7e2262129c08913fd0936107877883932d0c72c41938b12164c2c885770c4e2fc204ec37b119a027206dc0e1014b059c000805f04be002405281f301b61bfc29293170e9611d415a92770f86094c126819281b7097c00480a503e607b402f80db1cce14a40908f0281b7097c00481e9073e1a8c4149249104e15e43f781e9073e164406d84ef1b01036e27183511aa5029612f800900be036c028c5251eba00e637f8279056a1f0c05280510071036e12f805f182616247e080db1a4e072412b425f8d7e017c19882690002140412f8269013e14ac0008b63031a021c9eb846b0dba0b7402983570f6e3a6c266446b8c6e14ac486846a84d3027c31b80010dfe490c84b82688a0314ac733812118ad11ae49f9253276e003c22684ce8663000419883fd8dfe1e32198c829104e017c00089510f0a1afc4b08b5f18221ddc07b8d6485bb18dc2958791056a38b20e4c829105a1c6c41388790d464f1a0bbd42d1d16062a02fc05f01c1053e1648bb0812f48242de91b680bf059c0a7805f0d46025c64f8349000205dc0e487571052209c41686370a02188434e90150876))))) (q (q (q (ReplayFast.packedGroup 6 0xc1650081b9224e3392179ce3509910ab60a081431f59035e8d28fd323ca41ec06b91ec84fb189c5ab42718d3e157a12ac69f1fd9080e1b38f5483fb0c1c007400b96c24fcc393800a83b705040a3814b21e642d49f48fb48397139456841c3891a02820c5c6b7082d058e0998135003202ec93b411f9aea440c25a90fe815325c4054813d028e3dfa054c9711d65021604290ff220240bc40690fc810b05040544059810a04749ec86c9008a17dc16380590db60f0405e806f041a04442a78307269a44645908b07175646d2088c525116103d65d58d6c815345748299159101a456a042ce3d097a222c9ec86c7008a17e42fb82c700b2161c3954059860e4d344d440458002016418386910d1a1a3c16480450d6e02a467f808481530c1c9ec897327ee054c0df84b9072d021615d838102a6193c794405980020b2402286b7010a039473580590afa17cc05482af03861a643728111031502a62f9837080b3021400082c901ca011405480c901ea39ac35b81cb00b2047c0fd80ff03b6174a07ac5290d921ba4064923f2262123c02c81fd06f102a6054808501ca130c29280f50266058c09a40f580020e04275838101e907f6211819083871adc50783d481cb021400082c9008a1adc05480e50d961b940e18a0f0955070e00082c9008a1adc0e180e58152021407281fd09be13b458341fd8702000413e40e580020b2436480450be602a404280e51d9a360c247852100b21ba41bc8419280104ee7f0839b1fc5049653c8abf051a2c3a072c001059201142f980a90702021418380e50712347c0998ff101ea1ea41cb84d30b0503d61838f2907bd039600082c90d92011405482af0702021435b859101ca04d404c926d019a02ec37386990b9e194469a40e580020fe2054c08500020b2402286b701521b2c37286fb05761a5c25584c28153021407280a926de27bc26140a981ca02a41568133010a0004275827c81cb0394054808507e604ec00082ad026613aa054c085057502669fd856c810b021409080010592011435b81c300020b240228085024225cc9ec82b505621adc2f986c908ae03d405481fd283e1db404c8477127e049492840998d6e25cc09084570eda507c0009331013224fc20f941f0cf507f605481210be6130c09086b708ae25cc00093310eda07f4236841f127e080c10a867a83fb1adc4b9812108ae07f43b6409984e218e4292825501321f32138c52527d9080e2c281e728e23dca0fed3310c721adc000894308d21a642eb85c120b903d6042812100020b2402286b7056217cc22b86c912e60a740fe893f01ea50143b640f5810a02a6090813a810b25cc9ec82b5000202a406180b7010a02244a182a3062a223a054c973056a0ac400082c9008a1adc05486cb0dc61b9437d8eab01ea08d434c84a5040503d6022800105921adc0e140a980020b2402293d9056a0ac436480a904e203d400089730d6e25d40918e750d3212942f582f3060a11dc20f8fb30cf61b04a0f8f72860b1adc4ba81231cea25cc34c84a50ed90bce62f876c81eb0004164804505620ad49ec86c901521adc4ba81231cea1a6413885eb094603d44ba81231cea1a6425184a512e600042b6857305e63ecc20f94ad0cf6033410b42f38d32128c1ce40f580024ecc07a427192e600047948307135102a600082c9008a0ac405441fd81a22b22054c5f30d6e02a409d4125883e19ea054c45712e6000418384970f51011600080450d220c84183815304e206fa022c0010152049473582b51c32011405480010592049473380c5016e1b242ff8e23098611ec292841c824b02a4060800101860c140138133002e01d40428087024a26a44b8864110ba217c1798862824b0ad40548001059200a400b8075024a030c0138133018a02dc1518943008a1b242ff840710ca11ec0fe876c824b009c0998017024a0fe213ecf29060e09f2275c30707be125e26f8396862b137c18a8a7887bf2d140a4813d1f1109f62a387f4849f0bdc13e413b95a2135c56940e580ee04246e940a981ca000416485ff0152093c9b7813b056a047c2758608823f0abc02c81ed092e2f5c08f893f0d8a1d3a09dc0a901ca093c9b785ff00020b241ef80af0c920aec15681330cc22d8c1ba80cb027519862ff936f0c9213ae24b86608277116423b9001224604ec275466180da1c0c0c84649892e0ac4090845706ea1b14486841900d90f7e2ff80010592198415d82ad02660f7c5b18375019619221efc29d07bd198624b800105920ac49ec812108ae0dd4362890d127e4ecc1ef424f815203942ff824f070207fc05480e5049e182600081e915b22b7c5468ab915b60bdc677424f849e182c2ff81fe849f093c00082c90c123ca418384c30b22194c9da834c8c23507c7708254869b0d34901460b92e603ec03b82bb01763d92304c001053a182415d82ad02660f7a304c001053a4f641efca730bfe2b7c5468ab915a60e4c146929a87a32b7c55c86ed15b502a607283d107be02a22c8c6fb24850f7e2ff936f015e194c2c888d3200d0f46000898f15be2a3455c8adb071b0bb40db82f70dd90b5e713822484571a7434f8afa815f0e341c98b32815303942ff8001059202a40e5866300020b242ff80af039608ac2619243070200041fc93fb026a3dbc2b5422b870200041c486708397) (q (ReplayFast.packedGroup 6 0x2bcc4ef863d06fe1852025c08d1ace083c59c8b3b15e62c0c0ef8519100e10fc4ef8404808718d42148f2a8083191431f8b30804702c435c86dd0046006424a93c10202042c34c82bb0b364082011d3cf01621b8c01180411d520e240d485a2808302c437180230082012c93b80bb025d01062d585a506d606a405b880480474f3c35c80b10dc61b7401183c906d60d941e5844908fa02dc1c488e1100a13040ec85a480470f241ad80b10dc63cd426685a51c0e2552002d14f000a052c7df802321ea04e436d90b68047008c0a390b68047052c7df8541000b453c0ba91a901d6418c01180f3235a01048d3800507de0fdc9ef91aa800b03cc8d68435229e03ac831817301761d543e587c926964df46f890b7008600141c384b3097204da021c0eb20c6018c8a74041a29e03ac831817301e646b406a83ff00821d543e587c926961e9c9be93ad065e010c04990f5093242dc0b78ec080c7035405d8df102be024a011c0f3235a46bc2ad91af23520684831914f00fa018c07991ad086e05cc06a80bf012a008c3e381a2812b037407991ad086e05cc0a58fbf01e2468c13091a1034a1f2c3e4934b259a4df404a91ab066a0fdc9d5843d097e44d49eb90f4812b03cc8d680e7012a075c8c940e787de0ffc07341a582e603cc8d680d5017e068e23183ef07ee242c8d540e7a34e0cf43d640dda362039c8d180f101b9039e03e806301e646b40b982670cce039c8a741a1a29e03ac0bac14b1f7d05ce07991ad073646a20afd0b702de05cc4f59134826f016c87a40f381e603767df814b229d031e34e862705a902d62bc809f120a115409b40b38d660bdc3228e78811718fc36a86d905b60fec2328679109e258a044c6d50c7e0a4c86f4079858e0082035c5790daa1b643d7867d07f5018614580b4807f255407640378d6e1b2a003c68d000e07d490f40078dc2019c1f786350452022ca0f800703de090c2cf824926be410c217833903d606fc9a281bb280e06d40af81d308860104181806a800f022ca0f8067018e392c348868d0d0a1a3c1f7863504520efc1b2835f0e5a501c0ba81a300c201e412e815f006e00fc204949d000e073c0e981a104d501e6a0f81a300c202241f7822900f2026c20d8245001e07340e781b5086603a413180b303a61cfc0df81d1066a10f40d08e088167199c21c85b91635022e3468df500ce18d40fa825b179602d403c87b3006d021e059870480cf027c0458b6305f2040c033893f0a7a4bf49ad80cd019e069411085e680cf080403386dd16c60be4081808701ba06e41af87b71c4e3cec08740dd96c60be4081808b01ba38b2033cb6305f2040c04382d910361b0c03342d984022d8c17c8103010e06e41af80c50f6d08065b182f90206022c4a280dda87e48e2062cf3b2471022e1e3808b00ce17e4000408b811602dc0628e4501ba1edc1b2847e80cf18d40fa82d90402019c2d4811d06ca0d7c0008c2f0065101e2948121116d0fe677f9256862b1abc18a43d589a22bea1dfc5a90dbe1a621ced1e9096a479209dc39d0275004e0098a52873b0ed41d1920484ef002413b401d803a01cc1ce83bf06fa003a1dfc01d005e00c471c81bf072a06ea1cec01d00e61b74018839d261e054c47e8f28873b1b741ce8b3728d61ed40a9800f257e3ca413d8328873b1a3434281d30bae4ed21bec001060d01ce6208073017e03cc96881a486e34e8c2db433f83ea00f2190c2fb07f50c5607b82fb1d910b060b38eee8523187c0b392328473011436641db95d62cac5968b1f21ba2c520e2c623158906e60fb81ef0065066681882c120c5044655c8723131d041600082c880e31b8c1484059820a04449f4819900e2016408882b5059200040dc8ff7020a0ca407d86e304ba4fa437f81db206608e44b041b980e20164164810506521b8c07d8111056a09749f486ff03b640cc0cc823908ea017c07689b503722e7a0ccc14121f5044603880590592041419480fb00761bfc19093d702c6380485682bb009649dc0798997028e158486641058a0e056415d8321215a058a038c1470282430c9f4910680b303ec02c810501e610840a390c3199201c49e6410580b249dc0248147218501c60b0907b23ce478c40691e480b304142ec80590d6e03ec36586e50df61bf4453803b00e20632082c059062a17dc1b840d98702182a02cc10501f60dc41be93e900921b6c28380bd01e6083406c811100b21ae4363854f062a44640a0911121ee43ec0cc910e80b304141b880fb06fa012406c811102421b6c07980bf034a4fa4365838900b1036607d810506fa141c15883710db602f407980bf034a08349f4903301b2012415a86e50d921b14037831507860cfc0a081db191243dc87d9117047207143904389a52e13321becd070641041607d839d0df60414025838124ee4e4405b80bd017602fc079858f034a15ac15a82af06424fec09784b30d7249c41be83890452051c1df4105873a04149e7816306421b6c72b80bf01e6109a082c39d0df604242b9852124be1b1c1ea832100920414754805887ab1bec08485730a4215ac76083d487e71b9c12d825d04ea3b1a1eac77f02160aea1cec53f114d08de5288237037233821bcc14702963dda1b8c07700ea25cc05d8019025e0c860a0814721290c560a5814702823f9c86893e92229) (ReplayFast.packedGroup 6 0x144427889471292021c6cd42c183ee00fc0f78167146e143c4d7840f038e01c451f863720bd00fe270822d058228dc51d850f007e26ba160c22d0a3a144469e803f1b2908b64288a26807f0d744af921d092200fa0fbca3d0a2236620f7c1ef223a145427784e11b26143c4a8822c83df07bc0b38cc3149218fc21d41ef8db215541ad833d0a2a1afc1af8619058232bc01e81ef03ee07243a842c186be36ec28a86d50af20b040f480c886bf0cf42aa85150a12059c033809f0c6e0d742708d191eb611bc6d0433d82ce3c042aa833d155a1e142708da101ee303a1adca491486185c28884dd12ba256c043823a867b4b7c5cc43398222229c2e5433583ea0ada197c2e512cd0c8e53a828d15750c867d7814321d90c0e4d99137134d0c06733840685e71ae41588457051e02842ff42db8d3a1c2216cc5f9078d0afe28c88d684cb148481c9024810f187c0b388290d4618fc148902b105a3c5c9fa8cc304ca147438d80870cd50a4e37d828f1d9a27dc29092af0d9e01141bb85970b890a3e344848d04d70114367426788aa14b43b442639cce048427a82a484c3189c08842558a4a3a520bac36502e9092635b85f3255d05f60ae817c848b143c2448539033e3c9c42387ef0fae0fc46f9424183820dc2088c0511596044454e405184822cec77a8b0f00a2136c592424180a2317211ccf31051d087631987e284233b7430840af872202ba100c529184903b617580ec83cb00a41ee410796ca041a0e8c621057d073630f903c83730c8c5e340118ca600420c5cc530e69060e0248c5a81db18ac12040e78c3e191a028ca9d00a20444565405181ce1d2c0768b3b01ce1bfc0528105165a1e3401e833f00a103b607382c70e95039e4cf86ff117203b407381131dea0b1c03c800116664a7c30386cf1da617642fc81e9284a1a240e6875f165a2c042bb80eb258a2a142828d2915e2152c28e818281db2cec076805f165903b659d80ed02ce20a2076c0ed104e190c5dd40e7839a0b1c0738b00822304440e081b7164a267c0c58b010372321c58741b983162c040e88e8f109213f417b81e48317062c0dc41df89ce024a0e8c1d1161e14e458d41d1822206dc4cf81c1190e2c92088c201161e077c59281d11602044410841df83be14b44e082e51569077e1008b0f03be2c040c5c4e91676139c0c5809283bf0c44a0786fb03bd084639192bb133d080655a81eba6ae4ad43b041e58e9a2ad20efc0e1167507462728b24839b3bd40dcc4d7161d012e173804a81d303a4366418b83162c944e292c3160206e40208f3e83734b0c59986b9255e17640118b2d108e1fbc2e3939115e1062e0888723133e4aec2728b00822314c458d40e9a5864f3c0224093839a000455c80e915b206e40f48adf151a21ec357818b008a024c9e785d926e22b72049c1110316011495d80928317000455c887b037204441c0818b15a2048429492bb037f0c1c3f890a5220d062e24c8093039a06e40f480e915be2b640008ab910f633bc0c58ada83732b7c0df8acf037203a456c8627151a1abc0008ab910f6074456e863f1c2a0b9455141bf837e29cc0748111151a1abc0008ab910f62b64451820f18022b720dfca8d00022ae4175828d1f9e2b720dcc1110a32032456840e980022ae40e68adf151a06fc56d80e914e606e40ebc2eb016503a60e6811101d22a3456f817d15a2000455c81d100ce18d456785190c52282c55141d18222073434e869f15b22b440becf5518b22f8c2cf81d082232a340008ab9131e05f456b81bd039a1abc17b81df15a2079456986b9091a075c0888fb7130214b43cc867705e507964c7817d15ae000455c892d0e45077e0008ab9131e05f456b81bd0a2e1a7c67d81d780022ae417b898f02fa2b5c0de82ed039a2b7c1e88627037e2b620bec17d15a214840e68001131e2ae40db86fb05da15b429689c1151905f6000898f1572045456a8a8d02fa2a8a0e8c2b5008a073e41a86e50161073657081cb800203820dfc5f301d24fac37180b10be61adc07493eb0dc608e2074ca8d0d5e2b7c074800103ea2ae40dc8a7305ee4d9a074c63f15b9021e0748437010d06ee426880a81170bec045407186c61d5c238878d00e2374c84641b995be1e6c55c41a98bca30fa098c2ef026106962f9922a834737cc3f788130fda48dc31386451bda08747938853060219b20d0c66d265a20420cbc9752651008e2fc8022806f17cc01b417588e2065c939417394d229341e98a2482bf25f43258982829b18943a0413f98c6329209cd1e507463f4a09bc57f0b5104c628e8631059d043608683b907464822086c9231fcd03ce1ae8cf2816b18fc2958637016903c69ec926d1d01022e108808b03c903ae27a8123115200c40f6913881cf1fcc76640dd82ce327a035c21100d5010602083f481ab148c42240959fce04fc8bc404b8af6192c025409383962b5a031c05b02620434256404b8c4a08441548320808714dc01e80231ace010c59c8b3b15e62a1c46a8b35009616ac37389311606277c4b683eb156e0b9c12a404b804614dc01e88d5166a010c1b38b0315e614641a48b39167618f42bd8b1d00c6277c24384bb011a023c4b6814d10061f4c24f81130311010e0118537007a39b490f863506920dac1b3857d166a010c02583c70b4d018e6b38b391676))) (q (ReplayFast.packedGroup 6 0x1cbc0d7847b183650546994091860e2f3c8f281390736224c8f3405d81821334013883b27e64aec0518e55018204bc067847902b613349eb8091059205e4854916d22de4154895805d22d5030672a92bb018206c41648091215204f487240c1804e395494b848d095620ec3738727014615343a980c11cbe03841368f2b179e18040a8810c8183009c41d93f30efd028e95d87bd0182028c05d82c902560862060c2c91caa4aec01387bd018202441cc826c81831ef49f987e1017604bc73f40ad8d5e039a048c4af00be337a013c09106d212340568027016e030493b812f0e5207440608027025e0b2410c40ad818607b40ac92bb01220da41ac8367069206643ab8391091a2fa40198ff520922d5441a86e5020e16b435d8e61098a4acc0c084e327ae04b42969297059215d42a687e124ee3e2c47e84310bb202b4052813f030e293c50f8a4514b9061e3208ea1189a3b5c27782911ba104fe2778dce815b357443f81e90b92164c71287ed246e1f541f1813f030e29a46e580ad0a0504fe0b982e9027d061e30a815f8c7e329c4308c3c820f030c0f6809106b22fa45aa8367033212347fa87a30d720b2441a86e50dce05642fe810718920f2a083c24326be0ca2061c09106d20d640618c47018602441ac810717d1030e05b80c304a61ca41514107a57602441b48757091a38740af942f014602ec09581ef25a22dac95d87570816056404883670692008419494030b924f7442d8713049a041a0afcb6b12ea4aec04883670eae123415583492126084420593290d0e1ae40f38b35041e17f442d86530e26041c7c087791871056695d809106b21d5c24683bb0f6242b40ac840b056e25d45b582bb2652084434386b905922cd44188be903ce087c7cc93cb04ee3e020acc091215a4aec3d892c907760d9c3ab81ed07ca056472a88350572073c0af8e6124b613120afc2c902be39a43dd818710b6041c3898a2b2322051486d4187814a076a0afcd6f044105660f6809106ce0d243ab848d01420a7c495872901c2057a048c9a50f2620ec81386e70dca061c159815904b202440fb82c907562ec410585fd0655082e38793e9071102463c981591076061c372809082b3061c8138159041600841e48fc50bf9082e41d87930dca061c0fb8159204e26943ab83ab188a17f41e641f7856a09ca0c3c7930dca12340c381f7041609cc4ba943f025e07ba105ce4703ef061c813883b00420a645f785fd0db60f220c3c7930dce1d643ab883b04ba1ef40c383c483df0b240e8c6b90995057e00f86b902be24dc4bc8969111a260a0ccc685091a1a44346816919fd064e0f1825a81bb0ab406e410b8d76124a075c5f910e903767c9814b21d500962469329004a132a010c2c7004100960858495005e0064012883a80a31254782402599fe165c1ab40218dfa1b4c00085f90d9e1a2c34481990e96009446792c50041009637e80dd0da600042fc860700a2066439486cf0d160ae43a581d1284a17643428bb1248624f46ae853f05e22f041a040218dfa09cc06e802104161b4c00085f90c0e07a402880250326066458494251da61d2c32283910d9e1ca42ec868901d614844fb8b671f820edc2968f2710961c6c336828b064a1c4409482811f29074601882651115066630381e901ba1bf402880250da600042fc82731612181c0f480dd0dfa014401286450da600042fc86cf0d4206643268c910de9066630381e901ba1bf402880250da600042fc86cf0bb21a24139819907aa2c7a0ccc64500024b1458f884b0e360d145d441938c0e07a406e86fd00a2009436980010bf22a5a0bac41908ed037637e86d30bb200840ba80010c0e17e40f480dd1b0a064c7568d8a8327037401081750dfa1b4c6c685d90d9e1a843f781cd1b15037630381e90dfa1b4c00085f90d9e1a2c15c80210e5207443a580dd0bb21a8434489f70a4207bc07592c506920edc7e093c50a5a07dc0c98c2d14b22e9438a8d588327064c3f69237033107de61b8d6114c61c545d7419984161bdc1788325051626dc8e1928f03322ff428e89d0833321840cc840118dd07be37e8273203107460108b2109b603720bac4d701bb1bf413980211615035e09c80d6810f1b74166856c807f00fc0b386bf1dc6036c04380dd178633dc19f8b97189618945b840dd82ea3b8c06e803d0a42021c67b833f03e207e40e884ab107224a447c41d18dae059c15a8d290a6a18fc37f90a082eb3b8c06e8087007e059c3a0861f05060d9c4fb8491067e17b45d940dd810e036c01f816701ba1d0430f8bea81bb036c2788fb91dc603742f0932704c503760b380db010e1bfc11e8bea810f3b8c18784f11f72036c043836713ee1244247803d09c2254c4aa408789c2369a01fc1ef03a205d42878087007e13846a1913106921a8c06e41ef83de00fc043932709e23ee20e8c08703de00fc0e8932719ee28d20e8c087007e33dc0ba850f135505d60ba803f02ce1a8c2da88270fde209404385090d3607dc0e88ead054e1fea0fbc4e11b3105d6043803f19ee13846ca40879a1a143c1aa808703de1afc69086130c6605d2043d32b02ce3b1424d932e807f059c01f8087045a13540fb822d0d4e16d441387ef1d5a15e4416871b0d7e341428489b10596095c31b89ac83ef35e42888a30810f138436c81f70582) (q (ReplayFast.packedGroup 6 0x419c2a38bb5011e0abc35e86990626194c3899229015643648458edb02f605ca047c2031f8a0d9c6c1883d0a8e36fc0f881f911f23a047e6808f20fd03061b389f701822c742988b268183046c091880506ce27dc060875717ca2554933820b078a122c223812b1cc503061b38123100a03044aa8be481830d9c4fb85470406419c7e280c3166a03043558833176a194c3898f4f03363b6a061c36704720d1a060c36713ee0ad41d440ab811e3932051ca6b0c7e29a204dc0030345020e3cb83b081031a7c3a2407f9fee402415780df0ff207b40e4407d864205040a58f94808f187c19940038006011c03e85b502ce000a03ec6a30005011e4138879008e25dc4138003067e1e14489807f00fa230a03fc07f01020b9c17082a911e901f603f808105c5011e41388790106020441588b28007028c4448003036e000c176807f00fa011c0bf8511113d011e1f6879d10fa3edc001c00310a900be34e89d8801f1a7477d4003917e028c001802f001e020c03e8081060e011c04d88c911ce0bdc8e5908112260a348ec82750535026e007802f008e0c1c03f808300fa0bd48a49081030a432c8b9807f0102210c3c584530106026c478881911d9026e03f808110861e1c27e82f50d5e0aa427b404780fe020c46588fb123e23a417393d30f16114c40c891c805f003c03f802f0a5a011c46588fb11d20b9c9e9940d10c1011e017852d001e01fc03e8081008e220c421933d0f121abc07e80ed11e9011e03f808101862322017c00f005e0204023809b22aa02ac0e088fa8157020404d804701560c1c47482fb239902ae007809b0102011c8aa80ab05ea039a055c8db0382232a04dc00f00fe020404d88db1196232442187850f2e19a204dc09b010601f404080ab11f6244c076876b246e0f8c3d5890e8157003c017809b00fe020417382df0f0a1e5c3c483eb01fa119406080ab0189039e03f808105ce0b7c3c480fd00fa03b408840c580fa02044bf80ed1241030604180810ab20c6c492882b124102ae04180810c4a186c339838e8137026c17b943c813723a417a88e6808f0304023407b8c8a0442023c00f008e085c10a80d11e71011e03f8081227e1f44007840d227a156c017c07f00fa020448f8aad11b6210c3c480fd01da25ba007c07b001e00bc6eb807d01060204836804721021cbc3b74047810600bc03e800f008e02ac8444047801e00bc6eb93d701361334007807d010600bc6eb81ab21024f5c81b809b210e12dc02340ab8136031203dc00f005e01f4041808120da03446eb80cf00f500be01780d1019e113c18580ef01cd00be04d800f021a039c3e8807d010206ac83480ab128a50fc01740ab810201f43e893d7205a41bc71f80ab18ce12fc023402fa47200bc0818b630449039e183800f0136039a086d49d1e76203c077c0c10136003c03f807d209603bc826409b801e4a1c04d80cf035a06c46eb82f90686151a04dc00f1d3e4a1c041807d1c92375c91c810f1dda00b434c854d00fa020c040906d01a21144328809b115503be378904481cf01f4040907320de1bc483440c58de2421a04dc7c104124192023c91b05ea240a007c07f0106020404d809f001e011c492891300fe0204421878908ca0fa442785b7018a1fac4ab92bb09ca2502062c09f001d02ae9eb86b90ace133c16b80cf1d61026e48f896b12de20ac404846510862ab2023c07f010601f404084030f7e4e4c04d890f10862482007c07f0106020448b8935126620ac4048465108623fa001c0a300fe020c0408003001e4cc4055824b008e44ec0c290bd028e454a023c00f0df624fc292804681571bec007893f0a4a02ac6cb86fb008d02ae03e8083018a375c0079331048e41dc114855302de2ee484080ab20b5031629280c10319011e92392210ad1003e041807d0102392c0078e3f01823922007ce4b26b6027c023935f0442003c068890a808f392c9eb8083010239dc779860f089a3bda001c6fb010601f404080031c964f6c71f8ef325ee11342b74003a662031400180470f86105420f84230ee5011e06285250322149437d93ed0b6203ba001c0c50a4a1bec00187c30e0615ca001d39104c60314292807d008e063c00193d700fa039c09e903481cf127444b40478a4a4fb402388af237e006413f90ad026602a2062c6fb01ce1e3406240e781ce048408e9331010601f4040810d06ea0dec2088423071641b2086c6fb0b3a16849e7804528661b32073c12101ce024c2738896820f0ebc04940e78a4a1bec7a180c508e20f12062c6fb0a4a047408b87e7031a08cc2b640c391861abc99e40c19e8a0312051c021117d026e041807d0102100c40f882a812348442dd939c802302442b58091002208140138e551ede04ac26340918a42004410289a5004e424c0fe8635257614b492e80e117da359c04d80a315362f3c04880c106664ddc42386af0df2057c61d40c19e4a0e6c78f409b81c21ef41838bcf027602466328cf91a2e2b7c50a8d2b02aa08ba008c05d0c6e26940138011082610241f0856a8023009c02e8e5500220c1c136809b134a106c0708bcf05924e1c7e983b523cd00460fe805d0c6e1484215925d01c214844d28027098e15b476f86dd1c0e017431b8027091a03cc1838bcf00221aec0ec819280bb0b2402e802701c2024413640a38ea6) (ReplayFast.packedGroup 6 0x14c4183809b09b60e5a04dd11922ee115466f8305021e08da045c307155a238c03f8083914e45da03fc007022e26a40aa8059225901e603885270eae4bcc2a3407180e201e406d84f3178501e603c807180e21b8c3c640718a4e0d8c21689f70d2e1a3c1ae895101c6053c03840798eae310a023c05922c9001e03c800700422b02003c047000e2c5200ec6b70df603a2003c00700f200740d28a7b05d605ca003c00700f205f454982f70d5e0074124857d0be606940118de914f602bc57b8ae717660bac138401d952601fc1888b170222214c322884b0e36020c00e81d714f5020e03c800700ce0f1c16c8ae70bb223bc049407f962a011e54980470d3a044453d8aab16320aa404540478222011c31382f70d5e1a7458c863f1c2a0b945554047800e0bdc188850900fe4aec090808f008e01140df407f8a1201fc03c82f70622001c28a86fb15ce020c183813b24dd01fe003807f0a322bdc1f7858906022f5c047c1210402124491f407f87de01e400381111142023c582809f013617642ed85e9162e024c35b92af1626134403f8af6813f001c1a483010181026e316858915560b9417e8e24811f2274088862d07de001c11486af25760304047809b15561a74172833305aa1a043be93930121023e57b80790bb24f3c2728b12811313b40494083813e18dc3ed847107c101e658e80e1163a029458a8aab01062c740b38829104e1e1403c8b9d1b9203dc60f4083963a059c0418b19163a059c4148825246e20b438d8079162629ec044814c81071bfc11e8b1880f30cfc58e405f88b6024a017c34f0125002e34e8472800f0614005802f258617dc03c80071496307c66e8dbd12721d7439187950106366a003c185001600bc9618079114e001c3138185005e01e400592c3000e1a740b88ac10882023c377402f830a00840c28007005e002c0b8805f27221102003c007162900be003802f1629020e29692371f961d0a017c02f030a00840b88f7500bf1a740888ac1152611cc58b402f830a002c961887f15ce061400592c302e200bc233805f132a2c4c49c8a9280bf01e4560400b80be2c74005809309ce2bda005c0830bb2002c0008093000e265453d8b1515822a4c317869d018606dc38586b7255e1102041c00b0002001c0b8829d003a02ac77e899514f6044458a8ac10a0a2a4c04181b7033a39ec1338b12815702ac00385ff0d6e00040498045027e031402289a502be3952057d335162502ae0058001053a007404991d5008a4f3c062401d81562c6a005c00b000e007400f8093015e1adc36886b7000201140e7813f056214ea00ec04700160072023c00118820e044b983f313f5007606e81390df6007402286c502d2073a00ec093279a04d43dc806c8017228402381ed00162fa400e82b505660e0405c86e50d86285a05cc27300c34f6410c400b800e011c03081f303da23e425584ad0dca1b8404686c7001502362f782b880c307cc0f688f9140a1cd2023c047057a0adc09182ab13ce0d7415b868b0d2227d414985650125011e4ba80450d8e1b241479328800f05e40fa86351c2e001c1c18fc507ae0eac419810d0002048c1b98a57094a2ec411185a7020a07f436381e2800f04440bc81f500be05c4046800717c214dc2ec85f90b3235f459a87131b961a7c023861f0aae204c10780610cd9001e0bc81f51c2e023410e82b7000e0694082400782f2023400386350172035406280928173000430180b8811b05e40bd817f012600040c38181011a2bda0c3c5d90bc648ac58b408d8d3e05c4199884702f206140d2808d1a922fdc4298cba811b1a7c22d834b057e291c145808d1d69061602f8b1c82ff017c0bf8023163905fe0c0817f15ed060630f86291a9505fe0bc817b00be05c434f82cf0fa605fc2fc84d71b3905fe31a80f91ec6044c1a48bc9093d05e602f8b1d02f205c42fc815d004605fc7988571173614540c081850d3e2bda0c2cb050666211c0c28db9103a370a0c2c3311625060628a8d7b1b3637246e2823b0d3e1ab4235417f82f2008c0ae818102fe35ec26b8d9a83030b1c37e827882ff05e40ae802302fe2af426b8cce82ff02ac0bc815d02e205fc5bb8a1b1a6218ac506831e82ff02ac0bc8171132a18a40ae8af70102119c18f417b9d9e34c428e8a2882f305c40b9c00102222a4c56080ab1f9e2c6202fc17300be05c40888a7b0c5640aa0b9c17300be11044568071039505ce7ba817302e240aa0b9cbb300bf0cfc02f8b1480e301c40e34171932a0ba4555414d82ce0b9c0a6415f808a1b24179415b994e18fc6524159836e07aa0a8ce2f135104fe347817103f9000e32286ab059e385416d8e2b1db6147c40981a7138619b4137800282770c9c0a941398d961b4c35c8044825b1164049411d84f61772015c02b17bd025e04b8e32822f13fc52140978b5e025a087c531033d04361b0813681fb0e049b785a88007000c97140ef9e260822076c6830709039e31a80070909034e3a987a4818b13b458940c38bbe2c5a060cae706a22bda055d24f14f5020e31581bd2852020a047cc03152501a622480d2802b3f14101801512be23944398969126e150c7084015802a046c060848f091a255427982c30e2601a200ac83d06ce117c0fc81f1002a1b9c4a78b350d563f1410188f91d023f343708d831b7e)))) (q (q (ReplayFast.packedGroup 6 0x12340138725032d029e35c815d014e00940e740a78d7205a2019c82f04be00ca04bc69f0181012e2988116806315b42d88550805b13940604003800617f442d802d014e057c3298f52805b061404180c501aa012c070400382e600d442d802d00120444087806b04521a740c283110302000a016c85b0bfa05cc0c280350aee1a7437f811100f6037406a802d1be60b441a480c10a42360c0c18038805b1fb43f784f9246e204c0988f270cd6221c09f400d8bb2025c06186b7255e031c06181030bb2025c35b802d01a2112c79085d10d1a0032016c02d020614a404b801f0232030c08185d9012e1adc96485cd0ba60a1497c803103c207740ea8f3306763afa081c09701861adc2ec86930b9a3db42e9402d805a030c04b82890dca01c42ec86b7255e35bc00f93cb046a3c82016c02d0892176406180970d6e4abc3dc854c805b00b400085d90186025c35b92af02e100b601692c9000e0f940cd81030332460c27d912e82073e5c27d8fa6805b176406180970d6e4abc23b81750f7204ec0b2802d0206062a0cdcfab033246120b8ccdf01ee0c1209dc5d90186025c35b92af06d22f4a061c0c306ce00042ec82c90275030e01a869d012e11541a4811101ee01c406180dd01aa32740b8813e818700d408880f7004e01c406e80db0106030c00341718bb23fdc50792b8812f025c0d4836710b5031e1b389f2812f044404b80c70bb62a62063c097018e0d9c0cd8c2c818f05c4063409782e2025c063c47706da0e4a04bc171077a0d9c04b85db004201c42458d6f061a007c0638665158e0bdc0cf8e8f109e119c0d1814b0639068e7f282131f91067e2968ddf161614e400340c78d5e189c2ed8021091635bc186865708aa2b1c17b84811fd2031c18b917a818f3cfc91b80c702964bea04bc02100e2122c6b7830d158a195c1068b290bb20bdc04b417182e20d9c0cf885b004204440d18ac500e2098c594838d1331068e010869d0bb6189c563807104c62bb4127899a833f05c41b3819d9532066e08885db152d05c62ec81a9279e011494f413ba592055409d81711fa905560aa92c91fb6024c8fa4155a3f227d40aa8fda81270e8c0494199874a024a0bfc3b3012505c61d0809282b30e540494155876a024a09dc3b9012504e626c809281ef17a4049409f99ee027a034c01500d1021e370808681e70084375401582ba0052078c50b0a5d039e34e827c813b02741ba40e38a4e03ca061c3d30a7206ea035c17f01e201c4000806b01c204fc06d80c902b20312035c0f10186001c28880f7006a038c041813b0022039c09c82f5014601aa09dc0f102fe01c400040f781e2030c4d2836d02fd03c609f851b0181030e07b80830c7e055428a8071000206640b892fb018603c207bc13b0a2e03da061c517018506660008186832712e488a4191860e064408f8396832347648a084fb23b5063e1e183a7012501b60368092831b45849d3914d0b662c2a01cc3c9007100d601a8b2e82b700d40ad4015806a0052051c0350145061e01a84ae830b00d459a4181806a14ca0bfc03517d905f601a8a9a82f700d41d64179806a0b720bbc035176905ce01a844482e300d482b416d806a066a0b3c03519d9057e01a871282af00d45e74155806a355a0a7c03511ed053601a8984827f00d44d0413b806a29aa09cc0351379047601a8c0a822f00d4593410f806a22ea086c035171903de01a8dd881e300d461540e9806a2452073c0351405038e01a89ec81c300d455b40dd806a2bca06dc0351621035601a8a86819300d456640c5806a2a7a061c03513a9030601a8b02808717d40214083806a2ce2032c035187618fc61e403f80ca095457c403d8ffa0754732403983fe024a01ac4ef01c2072c06d8111006a2c7c19f86a314fa18ac01c803d132e21fc17781670f8900f601a80db163e020c80d403980e2406a01ac0db006a0cfc5f380db067e072c0138bf2806b00fc0b381cb0222036c01a8a7f17b220a441387df007226646438bf28073036c34d82ef02623e0c575807115f500d601e81f903960ff401c86a3039621a45d98034815b141c07d825c80d3399c04f4009800200242928f490c6a00840348b51007a0cb4073406983ea002637f8525001203ec0c187c2801301a4503802105e209a406185d90182002498b845502222a7c0568b38818301a406085d50dfe149432c40c380d2281c39d81b3000200846288e450186216c98b82311295030e0348a070a4a05dc06e40c1940e1bfc0b68157036a21b408e8c5127963c1a034c00100d23914292874b0e7606e42a282cc80d30a5c14c8e450a4a1f94128818d262e01a439d40b980620792057c771104102ae3808fb2814b037c60a409f824244c4064923f054a2f5c7fa8d0281371db41e2809281172c2c5848ae5073e2bd2041c203039501fe9618b0a80f304f487340718eae0d8c03881c70042048407880790fb60c1c62a808b155a238c03f80210105022e3ab807102ba00840e3812100f21f6c04f809b0115027e1838caf19be2f148bb409b89b633f2045c0070a6201c401080790fb6001c285869d0eae0d8c0e38121011617dc93d82b501360cdc23092c505121b8c2938483249a0f3c2128455114e158a04dc62704760c142c6408b80e2008403c87db06c61d5c07881c7024205740038c550116) (q (ReplayFast.packedGroup 6 0x457c332918e804f002401085950a72009c75d80f119c9009e29c8ebb138203c46144025957e2c2c0128da3182e0bdc01540258c8a46448b185db16d1005e2848cdf060a08dc18180170d3a176c3228817157d006e008801b079601b200dc0090dca004436586890da614a400785210042000c35b829d008a33c40129276802f0c1411b86450a12337c11b83030d3a15dc3178539002e0bac76d40178a72136c24489f917b61f64556401180121b9400d86cf0d121a2c0088017094e0ae2008c0090dca006c00180070a420084294801102ba0a24293829d004e4f642f8811b1a3e05ac01682190012151c010870f032202fc112402780121b94046801b8006009c0b180270ece00d434b8491091e128c05280090a52004401383c10a4e1ef400d80210a4205743728289000e000c01840358012004401383c10a4e14a43de801b004214840ae86e50512001c001800f00630a74042802d80123f040108125038a1a74016859513e209144fe402d8012008408888a70646466422e80f0804f002400d80210a5214842938003004e128c007829d0136122c02d80ed0222049426d9198804f1484001801b0a4e026c24580630151006e00486c70a5200440ae80030dc212842538161001e1c9400d82ba802300c4008401b87b202a2008c00900221b9400186e70d9e1a2434380fd00360184256401b8012004437386e50d9e1a1c07e80030a42151c293801f006e00842948219026a4f449f280cd0176033c00d88e30fc2196c06b401180121b940188926801f005c25383d7001200843738011002e129c2938003001e04d405c80cd017650fc1108d34801f0024372800f0512148401084a701524b2493b8161254600960378338801f129c001936f001e02a200bc00909521b9c4fb8781095a38840088021002e0f6c0128c45056a0972012c0090dca000c369873900c1007e004815d08ed005e4fb8781095a388400b80030a8e08a49ec809b0f7a002401088a706a5006e0048021223204e41cb40179d861e0471080170f7a026a00bc00909521b9c3c08e210022169c0108ee904ea3b1c04d40118012008463086e700220da4256804900aa013c774825b04ea1e3c04d401198c2148400d80170032038c00f84ad0092004200fcc610a42006c00b801901c611dc0048c61009a1b9400c800300da09ac00480030d8e009a008c05708ee026a007c52727e604ca004c009000600440078e17002a0eac1b980450669003e0078167053a0b24012860c8023007c0168011003e01a40044011801e0c1c3028ddd004a00240018010803f010c01e8035001201c40018025003e377430280e523d5010e0078306807b00240388003008a003c0b38ddd0c0a3a2201ac00900e2000c7338121052a011415c403180060112016c02d027e0384007817d02e600d434e806b071e119c337402d801e0322012c00f02ad007e348815301be01ca008c04523d5003e00780250011003e00380090a42000437f80110106003c27a818300e200540b98003013203cc01a869d006251ac03e806501463d340ad400f8dfe002400193030002005401a801f029a03a4418814f001e0732008c0010a420054038930d0006021a007c5790d3a1fbc2df90f11001002608880830c7e0044007800100ba06140048035007a010a004c111010618fc070802d0012019c06a405d8d560384016800900ba035406080c505ce1a7c32e406785ce0c22008c0830022044431f80e10012043418a811c805b003c28a806707fa0002004c0c5012e003c02e802d022e0024003813f1e9a0382029cf3d0e32397a007c0c1001e04fc064805d16ea1e5c0ab82ed036e0c6a007c0e101920314007805300cf037428c80c080a70aa4172830702ae01741648f1106661bbc3be80590d5e38bc386400f860e055c02e8053001e059c14e83f8801f0b9402e822900ce00d46c486af02220b6c0078e1525da1df4232863f0121014e18381570a2a029c31b80670cfe0b2402989dd0c0a37748f540a782ce04441728fcf01050176088861f0105009e0998218804b000c532401189ae036a001c025004e00d4001801101ee0442008c0c7004a004405392bb0592061c757805c8023029c001802500020042053c02700060094000860502ce0a7408291d480bb009c012805d002202aa025d1651fa61c340a2812b2185009e0128003020a000c01280271caa20fc0bc89c8804f08140908025004e000c0688361056a029c061810102fe012a080c01f18d903460128003134a11dc0bc800101a1029e2cf82b502a9009e0638027014d0346164818722d9031e0018000814f0094164830702ae0286883814122c9012e885814122d9009e0018025020a0adc0138e071f61009e3c9848d0dce129c013804b17ca04dc2c08e0717d1012e0138101094e1b9c02a804b0b46381c402404b8dc2065400180250c05009e0018ea9094e1b9c2d482b513ea0862001c025009621a40508003030a00d44d28349004e01c40bb885b257601ac0bd8a188143070c053404b814e12340508025004e01c40bb8185002a4aec035816d0d5600d434e800700f6012c76d40a7906a1b84246923f107620f40138025014e1aec828872512e9029e01a869d00d60d240388177030a216c74683e702da0b4a012c6b902d21ae40e78025106a1b8441d80a70d72) (ReplayFast.packedGroup 6 0x70427280110046000c00b82e526ae1e5c16d8afa802f000c55340118006004426d8c768023000c1208af4801b0444006802900d6005c05e80a7002200cc0ce803d0252135c001806b008642449e880b1217d010e001807d014e067403593d9008e0bdc87d403d817a013c2ed8b08806743049ec910502824582008c003002e02f40088096802f005c001802d80fa009e2728068802f000c28a800d004e1a7c016862700660a341759099202e005a019c02709ca29f2016c69f01aa29fc00185150c560bac80b80e12131009e0018515001a2be40e080268053000c014400d80060034014c037017a010a00ac28d1dfe226a006c00d0006008c007c07f09ae01f2006c003004604446db800f0c560a340068015260e02cc0278515202e1a7c6b8401580462a42006c0030222003c6db806b001a135c547400d80060a3401182f7015e19dc44d85090a2a024c04c800c801f000c0118111001e0364008c4d701b5003e6db802300d604440088b410d5e003a008c11100d636dc356800f8006011c061831923ba42fc77f8e790f2e016c31f865f066614dc5c5851916f900360018047025243ec26b80b08007000c00685530a8e00f400680470006004400a9119001e26a200ac003001a136c064400f801e00a41e083bd264a026a006c025000600dc001803300fe00a400a80a100e22c2c006802d155a367c6078d3f05ca1a7431686af00f638542878006801b003c0018047001a0eec1e084b127b226a2006c00f0052000c04d8689095612a49ec800d077a0252019c0470052000c019805d007a003c04393d9096212ac1dd80a4810f01c40018df701e90176023800300ba003404383bb006d021e00180c724124f640c9405d808e00a40018d8313ee4f64344809b00ba0f044d4405d9126007a019c02d0006151c0018011008e03d2016d401005300f4372801d005212c41e4818f02461cca014c0030126007401e807100ba1b74043836906b200a401680df02361294019869880bb37dc2a78f8a8067161473a9293016e11f47c5402d806600a408d803d06d21b7404384a500e2007409083590006004400a809300ba00b40034029807a0da40198003002201c400a86e5003a024c00384ab0a8e1a5c15d81fb01fe283c014809f005b01ac016811f0182038a019c03d0dca1b8c06880ad06d200cc05c8f02806700f41ac8369011e01c436e80870dc6016c08d84a5006502b601e86e5003a1b8c25883c900b602b2071c18d22b503860e08c22811b020c97f8aae800b02340024087810e001206fc2b10009009e53b8a8f004e08ac385409780fa025c53b40c180fe03042a440dd9502019c04bc28d0221007604b8004803700ac517401980360062004c01d0011036e00d812481b3006c80640d780360c8a011c0230011035600d81c481a7164400440d1803619fa065c01b11c5032600d8396818f032c00440c59c520022061c01b167d030600d93e0817f4abc00440bda79e002205dc01b267d02c600d858281574cc400440a7a5860022052d0af0011028e058800881430a24004409b8d96002204bc6c90011024e37d8008811b1b1c00440878d8a0022042c6b90011020e00d8ac480ff006c55f407d80362af203bc01b157501d600d898c80e717cc004406d8bee0022035c01b053901a600d8ac280cf006c56340658bf20022031c01b14e1018600d8aa080bb0784077405b856a001202bc01b114d01560048023279e2c7a027c009279e01fa026c02b1465012e0158992809300ac4e3404780360c1a022c01b060e4d348ba814b00b23f8a021c1df01122be201ec003006f0114002403580362a2a015c01b157a00ac01a8af90eba2a3a01aca8f0036002401a869d157a0bdc01584b305da001402281b704c22704377852d0fb62b8a01ac009003600ac2598abd05da2bec0888249006240340598afc8063002431a86fb000a01140fa80ea805700ac288800680572a3c0158afb02222bd400d8009157a06dc17682f71f6e1bb43ca8afd246e17cc79f93cf0c762be47c680888057006c55e869d151e06dc1308cfa804f29dc3178afa8043140457d4019958e33bc56240058042001400c8b21004e000c2728afc804f006401080051616136c590402180124b2c012837d23ca0df4012800101263f4a002c00900423bd418385ad0ca6009c1068005004a4e82010c0090b5a009c0128031004200ac32d875308a20e72015c0310012008401385ad041a0014012801927421954069802a806316b40188009004e009400c80210cb62c1c32b875308a200d2018c0310012009c2d6820d000a009400c802101a64e8201ac77523d100c601385ad041a001400c8e7d160e00142ae91690b7a45c2015c0051cfa12dc69d402780360c1c0668025008e012a00cc019004b006c9a640198036006200fc01f02b2041c7f0401f9fbe024c8ff401b8042002200cc30700123bac00c82b907b2231200cc0091dd64f64050401380121bec0c1400193ea00246208001060e01141c080d912e601d403b8327047e000c35c8019017a02ec0b282bb0d2e089c86b80131c0246544c340138b060bfc59f81150025005e0e08a948023003c9ec926d0955003e00486e50042000c29385210a52001c00886cb0d121a8435b8547001e006c22a801f1ade195c1508fc1002e00940138539231a))) (q (ReplayFast.packedGroup 5 0x94006d117028245ea005c047004a002c0958e571fd2052c8bd400b808e434c0a3917a800b0024000837d004a002c4d48153006e001400685c328d60144097400d83be000c00480370016042c039802506fa04442ec804b15f62bfc05a809d0c7e0d32005c003000200941be8153001200742ff81df011200fc02540078006003400382f702220024005816f005606dc176851b0d3e1bb4377861f040e01cc598400b801a011c00382f70d5e0444004800b001e004400c807b1bda33bc424808d155e13f402c82a902a1006617b806d0d5e17645949371166100460018009000200dc2ff810b013a007a007c2f70d5e17644cc93711339002e001800900ca002c0ef804a8017000c006800705ee011c00480650002054c03986af022200742ec8e2300162bf45588aed0d3e0b9428c86290102017c44d871d08ca275c048400b80120074711800d000e0bdc088800b0dae187431486ed01560704574400b80f60024032800d000e0bdc08885d906820684096805f0016035a003c00d0222002400e85d9000e01d405d8047001e004403280730002019c0a983411c46017c03b4011800601f400c806d03bd001e001807d0d3e01840078f4d000d003e001807d0c4e003c041400d80060034547850d000d0036001811100122a3c0068a97001f01940ef400d806a00341728a88801b000c54785d901ce4a4454c806d005d002e004807300ca0314329804103a60e0476840098012003401380bd001d0026012800b001a0454088801127ae011c09381130012062407d8147002f05247d040099312262c35782a9058a1c7427e884f0f3237b49ab899b0012015a008c00b022602a402380250016016403c400d8006002c089800d01f204441158afb0006189c03e8a8f154e051c0f5832f15ea02f428a400d8006002c089806b012e003405e8009002e004407d87c3000601f480f8049009a02cc00d40178006024c04c8525009500460898022801b000c04b806b00fa002c57c81c1002e004404280210019008e0a48e90801b000c57c80b1001900860b1813d21c5004600b800b0226004407d803b0135005e001804a8023000c03e8af90382025c035800b02923e72007c003001d0036005811301524f445de93fb026a062488c848b083600e2005c02900060444006800b017a002405f80310d0a034c0128011007a135c0108afd15f6162c1b74011800602f400884d700fe022c1728aa88023000c02380b10ca617ec909400b800600b40088aad01960034088800b00062be426b8b068017000c57c869f05ca145405186e3152a0154154800b0c4e2c845058a0f00a5004600185150222) (q (ReplayFast.packedGroup 3 0x455c6c880748007011c0128007000a01ac001915702963f22001c003000204ac06780cd000a002404b81df00da196c06e807b0015001e1bc8017215500060128009008e001c03680011351001e001800f000e011c006807b000a01ac088806701ba2bf454090fb09ca00540a18b210a12004c7e4400f8012003c1be8783050e01b432d400f800e26a400480010db601b40374007800a01ac00381e902220024023802507be03ec0008161021201640368045001e004415d8025008e0aac85685130436465403192ff14dd003e001807b0cce25ec57e40058012001403680410ca6002c0074011a22e04f4869400f808e) (ReplayFast.packedGroup 0 0x2220014035800127ae011c012800301f601649f48e010312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40116 : (runProg 6 (evenMask 217) (s40116,get4 s40116 0) p40116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h80 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40116 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z6876,(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z4988 u120 120),Z7773,(R Z940 u20 20)⟩,⟨Z1939,(R (R Z5465 u91 91) u109 109),Z1939,Z1939⟩,⟨(R Z2716 u84 84),(R Z5926 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4134 u20 20) u84 84) u93 93),Z7003,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),(R Z5552 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6208 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4380 u93 93),Z7243,(R u65 Z415 65)⟩,⟨(R u63 Z1571 63),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2318 u61 61),(R Z5668 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6500,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z677,(R (R Z4712 u117 117) u120 120),(R Z7466 u80 80),Z677⟩,⟨Z1771,Z5266,Z1771,Z1771⟩,⟨(R u121 Z2542 121),(R Z5770 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z6750,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,Z6896,(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R Z5008 u117 117),(R Z7824 u99 99),(R Z1072 u117 117)⟩,⟨Z1968,(R (R Z5486 u91 91) u109 109),Z1968,Z1968⟩,⟨(R u62 Z2777 62),Z6000,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z294,(R (R (R Z4160 u20 20) u84 84) u109 109),Z7059,Z294⟩,⟨(R Z1232 u120 120),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2167,(R Z5579 u93 93),Z2167,Z2167⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z485 90),(R Z4455 u117 117),(R Z7276 u99 99),(R u90 Z485 90)⟩,⟨Z1637,(R (R Z5173 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u126 Z2386 126),(R Z5695 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,(R Z6576 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4919 u20 20) u84 84),(R Z7568 u28 28),(R u7 Z720 7)⟩,⟨(R u44 Z1826 44),(R Z5294 u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2605,(R Z5798 u117 117),Z2605,Z2605⟩,⟨Z3620,(R Z6784 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z6921,(R u1 Z42 1)⟩,⟨Z1100,Z5027,Z1100,Z1100⟩,⟨(R u7 Z1995 7),(R Z5510 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2828,Z6060,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4184 u20 20) u84 84),Z7126,(R u71 Z324 71)⟩,⟨Z1358,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1358,Z1358⟩,⟨Z2228,(R Z5604 u117 117),Z2228,Z2228⟩,⟨(R (R Z3093 u28 28) u64 64),Z6352,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z4579 u120 120),Z7344,(R u44 (R u12 Z553 12) 44)⟩,⟨(R u65 Z1695 65),(R Z5213 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z5719,Z2423,Z2423⟩,⟨Z3428,(R Z6652 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z777 12),(R Z4953 u91 91),Z7622,(R u12 Z777 12)⟩,⟨Z1863,(R (R Z5422 u91 91) u93 93),Z1863,Z1863⟩,⟨Z2635,(R Z5826 u109 109),Z2635,Z2635⟩,⟨Z3672,Z6810,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,Z6959,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5047 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R (R Z5528 u93 93) u117 117),Z2048,Z2048⟩,⟨Z2882,Z6136,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z340 7),(R Z4240 u117 117),(R Z7178 u28 28),(R u7 Z340 7)⟩,⟨(R Z1472 u61 61),(R (R Z5136 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5633,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u126 Z3198 126),Z6432,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,(R Z4632 u109 109),(R Z7442 u80 80),Z625⟩,⟨Z1746,(R Z5243 u117 117),Z1746,Z1746⟩,⟨(R u44 Z2472 44),(R Z5744 u120 120),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3506,Z6720,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4971 u93 93) u109 109),(R Z7715 u99 99),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5439 u91 91) u117 117),Z1898,Z1898⟩,⟨Z2671,(R Z5858 u117 117),Z2671,Z2671⟩,⟨Z3742,(R Z6849 u99 99),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z6884,(R u1 Z13 1)⟩,⟨(R Z966 u84 84),Z4993,(R Z7780 u99 99),(R Z966 u84 84)⟩,⟨Z1951,(R (R Z5470 u91 91) u120 120),Z1951,Z1951⟩,⟨Z2723,Z5950,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4139 u20 20) u84 84),Z7026,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z5561 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6232,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4393 u93 93),(R (R Z7250 u28 28) u99 99),(R u65 Z424 65)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5159 u20 20) u84 84),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2348,Z5673,Z2348,Z2348⟩,⟨Z3320,Z6516,Z3320,Z3320⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z7481 u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨Z1788,Z5271,Z1788,Z1788⟩,⟨Z2560,Z5777,Z2560,Z2560⟩,⟨Z3594,Z6755,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z6901,(R u65 Z29 65)⟩,⟨Z1076,(R Z5013 u109 109),Z7841,Z1076⟩,⟨Z1973,(R (R Z5491 u91 91) u120 120),Z1973,Z1973⟩,⟨(R u62 Z2786 62),Z6012,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z298,(R (R Z4170 u20 20) u84 84),(R (R Z7072 u28 28) u80 80),Z298⟩,⟨(R u57 Z1248 57),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5587,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z3022 57),(R Z6300 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4480,(R Z7295 u80 80),(R u12 Z503 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5178 u20 20) u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2393 126),(R (R Z5702 u117 117) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),Z4925,(R (R Z7590 u28 28) u99 99),(R u71 Z742 71)⟩,⟨Z1830,(R Z5300 u120 120),Z1830,Z1830⟩,⟨(R Z2611 u122 122),(R Z5804 u120 120),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3642,(R Z6788 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,Z6926,(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5032 u109 109) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z5514 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2834 63),Z6080,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4199 u93 93),(R Z7138 u99 99),(R u71 Z328 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2238 u108 108),Z5612,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,(R Z6376 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z4591 u109 109),Z7364,(R u44 (R u12 Z561 12) 44)⟩,⟨Z1712,(R Z5228 u93 93),Z1712,Z1712⟩,⟨(R Z2449 u109 109),(R Z5727 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3447,Z6680,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z4957 u91 91),(R Z7647 u28 28),(R u1 Z817 1)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5426 u91 91) u93 93),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2652,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2652,Z2652⟩,⟨Z3690,Z6830,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,Z6973,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5052 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R (R Z5534 u93 93) u109 109),Z2055,Z2055⟩,⟨Z2897,Z6152,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),(R Z4319 u91 91),(R (R Z7195 u80 80) u99 99),(R u7 Z344 7)⟩,⟨(R u62 Z1510 62),(R (R Z5141 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5639 u117 117),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6452,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4644 u109 109),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z649 u93 93) u109 109)⟩,⟨Z1753,Z5248,Z1753,Z1753⟩,⟨(R Z2501 u108 108),(R Z5750 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3524,Z6729,Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z4975 u93 93) u117 117),(R Z7738 u28 28),Z864⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5445 u91 91),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2678,(R Z5866 u120 120),Z2678,Z2678⟩,⟨Z3762,Z6855,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z6888,(R u1 Z17 1)⟩,⟨Z1032,(R Z4998 u117 117),Z7795,Z1032⟩,⟨Z1956,(R Z5475 u91 91),Z1956,Z1956⟩,⟨Z2735,Z5968,Z2735,Z2735⟩⟩,⟨⟨Z268,(R (R Z4146 u20 20) u84 84),Z7042,Z268⟩,⟨(R Z1205 u20 20),(R (R (R Z5093 u20 20) u84 84) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),(R Z5566 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6245,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4408 u93 93) u117 117),Z7260,(R u65 Z431 65)⟩,⟨Z1606,(R (R Z5163 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z5678,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3325,(R Z6533 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4910 u20 20) u84 84),(R Z7488 u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨Z1818,Z5278,Z1818,Z1818⟩,⟨Z2582,(R Z5786 u120 120),Z2582,Z2582⟩,⟨Z3610,Z6761,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R Z6907 u28 28),(R u65 Z33 65)⟩,⟨Z1081,(R Z5017 u117 117),Z1081,Z1081⟩,⟨Z1977,(R (R Z5496 u91 91) u120 120),Z1977,Z1977⟩,⟨(R u62 Z2792 62),Z6029,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7083,(R u7 Z315 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5591,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z3032 57),(R Z6316 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4528,Z7308,(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2404 63),(R Z5709 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,(R Z6604 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R Z4929 u109 109),(R Z7596 u28 28),(R u71 Z749 71)⟩,⟨Z1834,Z5305,Z1834,Z1834⟩,⟨Z2620,Z5809,Z2620,Z2620⟩,⟨Z3649,Z6794,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R Z6934 u80 80),(R u65 Z67 65)⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R (R Z5518 u93 93) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,Z6100,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4216,Z7143,(R u71 Z332 71)⟩,⟨Z1455,(R (R Z5128 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u44 Z2243 44),Z5618,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6400,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z605,Z4603,(R Z7421 u80 80),Z605⟩,⟨Z1729,(R Z5233 u93 93),Z1729,Z1729⟩,⟨(R (R Z2453 u109 109) u127 127),Z5732,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3469,Z6708,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z828 1),(R Z4961 u91 91),(R Z7688 u28 28),(R u1 Z828 1)⟩,⟨Z1876,(R Z5431 u91 91),Z1876,Z1876⟩,⟨(R Z2662 u99 99),(R Z5840 u120 120),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3708,Z6838,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4112 u120 120),Z6980,(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R (R Z5538 u93 93) u117 117),Z2067,Z2067⟩,⟨(R Z2904 u64 64),(R Z6176 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4343 u91 91),Z7204,(R u71 Z366 71)⟩,⟨Z1553,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5653,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u63 Z3231 63),(R Z6468 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z653,(R Z4664 u120 120),(R (R Z7452 u28 28) u80 80),Z653⟩,⟨Z1757,(R Z5254 u117 117),Z1757,Z1757⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z5757 u117 117),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3546,(R Z6733 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u90 Z899 90),Z4980,(R (R Z7749 u28 28) u99 99),(R u90 Z899 90)⟩,⟨Z1925,(R (R Z5450 u91 91) u117 117),Z1925,Z1925⟩,⟨(R Z2691 u20 20),Z5886,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3778,Z6860,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z6892,(R u65 Z21 65)⟩,⟨Z1046,Z5003,(R Z7801 u99 99),Z1046⟩,⟨Z1962,(R Z5479 u91 91),Z1962,Z1962⟩,⟨(R Z2743 u61 61),Z5984,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z287,(R (R Z4154 u20 20) u84 84),(R Z7053 u80 80),Z287⟩,⟨Z1222,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1222,Z1222⟩,⟨Z2136,(R (R Z5574 u93 93) u120 120),Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u122 122),Z6264,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z473,Z4434,(R Z7265 u99 99),Z473⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z5687,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R Z6560 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4915 u20 20) u84 84),Z7513,(R u7 Z713 7)⟩,⟨Z1822,(R Z5285 u109 109),Z1822,Z1822⟩,⟨Z2590,(R (R Z5792 u109 109) u117 117),Z2590,Z2590⟩,⟨Z3616,(R Z6769 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z6915,(R u1 Z38 1)⟩,⟨Z1088,Z5022,Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5501 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6044 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4180 u20 20) u84 84) u120 120),Z7107,(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5115 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2198 44),Z5598,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3047 121),(R Z6332 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4564,(R Z7333 u28 28),(R u12 Z547 12)⟩,⟨(R u1 Z1677 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2413 63),(R Z5714 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,(R Z6632 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z771 12),(R Z4933 u117 117),Z7604,(R u12 Z771 12)⟩,⟨(R u44 Z1838 44),(R (R Z5418 u91 91) u93 93),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2630,(R Z5818 u109 109),Z2630,Z2630⟩,⟨Z3665,(R Z6799 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R (R Z6939 u80 80) u99 99),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),Z5042,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,(R (R Z5524 u93 93) u109 109),Z2041,Z2041⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6116,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4224 u109 109),Z7171,(R u7 Z336 7)⟩,⟨Z1464,(R (R Z5132 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u44 Z2247 44),Z5623,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 Z3193 62),Z6416,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z618,Z4614,(R Z7436 u80 80),Z618⟩,⟨Z1740,(R Z5239 u109 109),Z1740,Z1740⟩,⟨Z2458,Z5738,Z2458,Z2458⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R Z4967 u93 93),Z7699,(R u65 Z845 65)⟩,⟨Z1893,(R (R Z5435 u91 91) u109 109),Z1893,Z1893⟩,⟨Z2666,(R Z5850 u120 120),Z2666,Z2666⟩,⟨Z3737,(R Z6845 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4123 u20 20) u84 84),Z6990,(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5064 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R (R Z5547 u93 93) u117 117),Z2078,Z2078⟩,⟨(R u57 Z2939 57),Z6192,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4369 u93 93),Z7227,(R u1 Z392 1)⟩,⟨(R u63 Z1563 63),(R (R Z5150 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2306,Z5661,Z2306,Z2306⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6488,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4688,(R Z7459 u80 80),Z663⟩,⟨Z1761,Z5261,Z1761,Z1761⟩,⟨(R u57 Z2512 57),(R (R Z5764 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z6741 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u90 Z910 90),Z4984,(R Z7761 u28 28),(R u90 Z910 90)⟩,⟨Z1929,(R Z5457 u91 91),Z1929,Z1929⟩,⟨Z2706,Z5902,Z2706,Z2706⟩,⟨Z3787,(R Z6867 u99 99),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z6877,(R u1 Z6 1)⟩,⟨(R Z942 u20 20),Z4989,Z7775,(R Z942 u20 20)⟩,⟨Z1948,(R Z5466 u91 91),Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),Z5930,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7008,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R Z5556 u93 93) u120 120),Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u61 61),Z6212,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4387 u93 93),Z7245,(R u65 Z418 65)⟩,⟨Z1574,(R (R Z5155 u20 20) u84 84),Z1574,Z1574⟩,⟨(R Z2319 u61 61),(R Z5669 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,Z6504,Z3317,Z3317⟩⟩,⟨⟨Z678,(R Z4716 u117 117),(R (R Z7468 u80 80) u99 99),Z678⟩,⟨Z1773,Z5268,Z1773,Z1773⟩,⟨(R u121 Z2547 121),Z5772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6752,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z6898,(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5009 u120 120),(R Z7825 u99 99),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1969,(R Z5488 u91 91),Z1969,Z1969⟩,⟨(R u62 Z2780 62),(R Z6001 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z295,(R (R Z4162 u20 20) u84 84),(R Z7061 u99 99),Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2169,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2169,Z2169⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6288,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4458 u120 120),Z7285,(R u90 Z486 90)⟩,⟨Z1650,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1650,Z1650⟩,⟨(R u126 Z2388 126),Z5696,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4922 u91 91),(R Z7578 u28 28),(R u7 Z722 7)⟩,⟨(R u44 Z1827 44),Z5296,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2607 u122 122),(R Z5799 u120 120),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3632,(R Z6785 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z6922 u28 28),(R u1 Z44 1)⟩,⟨Z1103,(R Z5029 u109 109),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z5511 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2829,Z6068,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z325 71),(R Z4195 u91 91),(R Z7128 u28 28),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R (R Z5120 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2234,Z5608,Z2234,Z2234⟩,⟨Z3102,Z6356,Z3102,Z3102⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R Z4580 u120 120),(R Z7356 u28 28),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u65 Z1703 65),(R Z5222 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,(R Z5721 u117 117),Z2432,Z2432⟩,⟨Z3441,Z6656,Z3441,Z3441⟩⟩,⟨⟨Z782,(R Z4954 u91 91),Z7634,Z782⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z5423 u91 91) u93 93) u109 109),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2640,(R (R Z5828 u109 109) u117 117),Z2640,Z2640⟩,⟨Z3675,(R Z6811 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,(R Z6961 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5048 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z5529 u93 93) u120 120),Z2052,Z2052⟩,⟨Z2884,Z6140,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),(R Z4244 u120 120),(R Z7191 u80 80),(R u7 Z341 7)⟩,⟨(R Z1473 u61 61),(R (R Z5138 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u44 Z2254 44),(R Z5634 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3201 126),Z6440,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z626,(R (R Z4633 u109 109) u117 117),(R Z7443 u80 80),Z626⟩,⟨Z1749,(R Z5244 u120 120),Z1749,Z1749⟩,⟨(R Z2478 u64 64),Z5745,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3517,Z6723,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4972 u93 93),(R Z7733 u28 28),(R u65 Z854 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5441 u91 91),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2672,(R Z5860 u120 120),Z2672,Z2672⟩,⟨Z3754,Z6851,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,Z6885,(R u1 Z14 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4994 u109 109),(R Z7781 u99 99),(R (R Z967 u84 84) u91 91)⟩,⟨Z1953,(R Z5471 u91 91),Z1953,Z1953⟩,⟨Z2729,Z5956,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4140 u20 20) u84 84),Z7035,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2957 121),(R Z6236 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4402 u93 93),(R Z7252 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5160 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z5674,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3321,Z6524,Z3321,Z3321⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z7482 u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨Z1789,(R Z5273 u117 117),Z1789,Z1789⟩,⟨Z2576,(R Z5779 u117 117),Z2576,Z2576⟩,⟨Z3595,Z6756,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z6903,(R u65 Z30 65)⟩,⟨Z1077,Z5014,Z7842,Z1077⟩,⟨Z1974,(R Z5492 u91 91),Z1974,Z1974⟩,⟨(R u62 Z2787 62),Z6020,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4171 u20 20) u84 84),(R Z7073 u80 80),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5588,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6304 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z519,(R Z4484 u109 109),(R (R Z7297 u28 28) u80 80),Z519⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2394 126),(R Z5703 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z6596,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4926,(R Z7591 u28 28),(R u71 Z745 71)⟩,⟨Z1831,Z5301,Z1831,Z1831⟩,⟨(R Z2612 u122 122),Z5805,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3644,(R Z6790 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z6929,(R u65 Z64 65)⟩,⟨Z1112,(R (R Z5033 u109 109) u120 120),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z5515 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2836 63),Z6084,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,Z7139,(R u71 Z329 71)⟩,⟨Z1448,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1448,Z1448⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5613 u117 117),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6380,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z4592 u109 109),(R Z7408 u80 80),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1723,(R Z5229 u93 93),Z1723,Z1723⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5728 u109 109) u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3449,Z6684,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4958 u91 91) u109 109),Z7654,(R u1 Z823 1)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5427 u91 91) u93 93) u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2657,(R (R Z5833 u109 109) u117 117),Z2657,Z2657⟩,⟨Z3691,Z6831,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4100,(R Z6975 u99 99),Z141⟩,⟨(R u7 Z1143 7),(R Z5054 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2056,(R Z5535 u93 93),Z2056,Z2056⟩,⟨(R Z2899 u64 64),Z6160,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4328 u91 91),(R Z7200 u80 80),(R u71 Z361 71)⟩,⟨(R u62 Z1515 62),(R (R Z5142 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2259 44),(R Z5643 u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3228 63),(R Z6456 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4659 u117 117),(R (R Z7447 u28 28) u80 80),(R (R Z650 u93 93) u109 109)⟩,⟨Z1754,Z5249,Z1754,Z1754⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5753 u109 109),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3527,Z6730,Z3527,Z3527⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4976 u93 93) u120 120),(R Z7739 u28 28),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5446 u91 91) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2680,(R (R Z5869 u117 117) u120 120),Z2680,Z2680⟩,⟨Z3763,(R Z6856 u99 99),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,Z6889,(R u1 Z18 1)⟩,⟨Z1034,(R Z4999 u120 120),Z7796,Z1034⟩,⟨Z1957,(R Z5476 u91 91),Z1957,Z1957⟩,⟨Z2738,(R Z5972 u80 80),Z2738,Z2738⟩⟩,⟨⟨Z269,(R (R Z4148 u20 20) u84 84),(R Z7043 u28 28),Z269⟩,⟨Z1206,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z1206,Z1206⟩,⟨(R u121 Z2123 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6248,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R (R Z4411 u93 93) u120 120),Z7262,Z440⟩,⟨Z1608,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1608,Z1608⟩,⟨(R u62 Z2360 62),(R Z5680 u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,(R (R Z6544 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z705,(R (R Z4911 u20 20) u84 84),(R Z7491 u28 28),Z705⟩,⟨Z1819,Z5279,Z1819,Z1819⟩,⟨Z2584,(R Z5789 u109 109),Z2584,Z2584⟩,⟨Z3613,Z6762,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z6908,(R u65 Z34 65)⟩,⟨Z1082,(R Z5018 u120 120),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5497 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),Z6032,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7084,(R u7 Z316 7)⟩,⟨(R u90 Z1322 90),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R Z6320 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4539 u117 117),Z7309,(R (R Z543 u76 76) u91 91)⟩,⟨(R u1 Z1668 1),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2407 63),Z5710,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,Z6612,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4930,(R Z7598 u99 99),(R u71 Z751 71)⟩,⟨(R u44 Z1835 44),(R (R Z5307 u117 117) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2623,(R (R Z5811 u117 117) u120 120),Z2623,Z2623⟩,⟨Z3651,Z6795,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R Z6935 u80 80),(R u65 Z68 65)⟩,⟨Z1121,(R Z5038 u117 117),Z1121,Z1121⟩,⟨(R Z2024 u99 99),(R Z5519 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6104,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4218,Z7144,(R u71 Z333 71)⟩,⟨Z1458,(R (R Z5129 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u44 Z2244 44),Z5619,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6404,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z606,(R Z4608 u117 117),(R Z7428 u80 80),Z606⟩,⟨Z1734,Z5235,Z1734,Z1734⟩,⟨Z2454,(R Z5734 u117 117),Z2454,Z2454⟩,⟨Z3472,Z6712,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4963 u91 91) u120 120),(R Z7692 u28 28),(R u1 Z830 1)⟩,⟨Z1879,(R Z5432 u91 91),Z1879,Z1879⟩,⟨(R Z2663 u99 99),Z5841,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3710,(R Z6839 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4116,Z6981,(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R (R Z5539 u93 93) u120 120),Z2071,Z2071⟩,⟨(R u57 Z2935 57),Z6180,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4356 u91 91) u117 117),Z7206,(R u71 Z367 71)⟩,⟨Z1554,(R (R Z5146 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2297,(R Z5655 u109 109),Z2297,Z2297⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6472,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4668,(R Z7455 u80 80),Z654⟩,⟨Z1758,(R Z5255 u120 120),Z1758,Z1758⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z5758 u120 120),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3547,Z6737,Z3547,Z3547⟩⟩,⟨⟨(R u90 Z907 90),Z4981,(R (R Z7751 u28 28) u99 99),(R u90 Z907 90)⟩,⟨Z1926,(R (R Z5451 u91 91) u120 120),Z1926,Z1926⟩,⟨Z2694,Z5890,Z2694,Z2694⟩,⟨Z3780,Z6861,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,Z6893,(R u65 Z22 65)⟩,⟨Z1047,(R Z5004 u109 109),Z7810,Z1047⟩,⟨Z1963,(R (R Z5483 u91 91) u109 109),Z1963,Z1963⟩,⟨(R Z2744 u61 61),Z5988,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z289,(R (R Z4156 u20 20) u84 84),Z7055,Z289⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2147 44),(R Z5575 u93 93),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6268 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4435,Z7270,(R u90 Z476 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z5691,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3335,(R Z6568 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4916 u20 20) u84 84),Z7520,(R u7 Z714 7)⟩,⟨(R u44 Z1823 44),(R (R Z5288 u109 109) u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2596,(R (R Z5793 u109 109) u120 120),Z2596,Z2596⟩,⟨Z3617,(R Z6779 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z6918,(R u1 Z39 1)⟩,⟨Z1089,Z5023,Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6048,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4181 u20 20) u84 84),(R Z7108 u28 28),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5116 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2200,(R Z5600 u109 109),Z2200,Z2200⟩,⟨(R u121 Z3058 121),(R Z6337 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4568,Z7337,(R u12 Z548 12)⟩,⟨(R u1 Z1678 1),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2415 63),Z5715,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R Z6636 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z773,(R Z4934 u120 120),(R Z7612 u99 99),Z773⟩,⟨Z1856,(R (R Z5419 u91 91) u93 93),Z1856,Z1856⟩,⟨Z2631,(R (R Z5819 u109 109) u117 117),Z2631,Z2631⟩,⟨Z3666,Z6805,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z4056,(R Z6940 u80 80),Z88⟩,⟨(R Z1127 u94 94),(R Z5043 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,(R Z5525 u93 93),Z2042,Z2042⟩,⟨(R (R Z2876 u120 120) u127 127),Z6120,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4227,Z7172,(R u7 Z337 7)⟩,⟨(R Z1469 u61 61),(R (R Z5133 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5625 u109 109),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6420,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z620,(R Z4621 u109 109),(R (R Z7437 u80 80) u99 99),Z620⟩,⟨Z1741,Z5240,Z1741,Z1741⟩,⟨(R u44 Z2459 44),(R Z5739 u117 117),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3501,(R Z6716 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4968 u93 93),Z7702,(R u65 Z847 65)⟩,⟨Z1894,(R Z5436 u91 91),Z1894,Z1894⟩,⟨Z2667,(R Z5854 u120 120),Z2667,Z2667⟩,⟨Z3738,(R Z6846 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4124 u20 20) u84 84),(R Z6992 u28 28),Z194⟩,⟨(R u71 Z1165 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),(R (R Z5548 u93 93) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2940 57),(R Z6196 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4371 u93 93),Z7239,(R u1 Z398 1)⟩,⟨(R u63 Z1566 63),(R (R Z5151 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z5663,Z2310,Z2310⟩,⟨(R u126 Z3302 126),Z6492,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z669,(R Z4696 u117 117),(R Z7460 u80 80),Z669⟩,⟨Z1762,Z5262,Z1762,Z1762⟩,⟨(R u57 Z2518 57),(R (R Z5765 u109 109) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z6746,Z3572,Z3572⟩⟩,⟨⟨(R Z913 u84 84),Z4985,(R Z7767 u28 28),(R Z913 u84 84)⟩,⟨Z1931,(R Z5458 u91 91),Z1931,Z1931⟩,⟨(R Z2713 u120 120),Z5906,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3795,(R Z6868 u99 99),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,Z6882,(R u1 Z7 1)⟩,⟨Z943,Z4991,(R Z7777 u99 99),Z943⟩,⟨Z1949,(R Z5467 u91 91),Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),Z5934,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7016 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z5557 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6216,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4390 u93 93) u109 109),Z7246,(R u65 Z421 65)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R (R Z5157 u20 20) u84 84) u109 109),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R Z2320 u61 61),Z5670,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,(R Z6508 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z683,(R Z4724 u120 120),(R (R Z7471 u80 80) u99 99),Z683⟩,⟨Z1779,(R Z5269 u109 109),Z1779,Z1779⟩,⟨(R u121 Z2548 121),Z5774,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6753,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z6899,(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5010,(R Z7826 u99 99),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1971,(R Z5489 u91 91),Z1971,Z1971⟩,⟨(R u62 Z2781 62),(R Z6004 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z296,(R (R Z4166 u20 20) u84 84),(R Z7069 u80 80),Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2171,(R (R Z5582 u93 93) u117 117),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4459 u120 120),Z7291,(R Z488 u76 76)⟩,⟨(R Z1654 u94 94),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2390 126),(R Z5699 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z6581,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4923 u93 93),(R Z7588 u28 28),(R u7 Z723 7)⟩,⟨Z1828,Z5298,Z1828,Z1828⟩,⟨(R Z2608 u122 122),Z5800,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3633,(R (R Z6786 u80 80) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z6923,(R u1 Z45 1)⟩,⟨Z1105,(R Z5030 u109 109),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5512 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2830 63),Z6072,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4196 u91 91),(R Z7132 u28 28),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R Z5121 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5610,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3104,Z6360,Z3104,Z3104⟩⟩,⟨⟨(R u12 Z557 12),Z4584,(R Z7357 u28 28),(R u12 Z557 12)⟩,⟨(R u65 Z1704 65),(R Z5223 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,(R Z5722 u120 120),Z2434,Z2434⟩,⟨Z3443,Z6664,Z3443,Z3443⟩⟩,⟨⟨Z811,(R Z4955 u91 91),Z7641,Z811⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5424 u91 91) u93 93),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2643,(R (R Z5829 u109 109) u120 120),Z2643,Z2643⟩,⟨Z3677,Z6818,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4076,Z6965,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z5049,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,(R Z5530 u93 93),Z2053,Z2053⟩,⟨Z2885,(R Z6144 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R (R Z7192 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R u62 Z1504 62),(R (R Z5139 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5635 u120 120),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u126 Z3202 126),Z6444,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4636 u109 109) u117 117),(R (R Z7444 u28 28) u80 80),(R Z646 u93 93)⟩,⟨Z1750,Z5245,Z1750,Z1750⟩,⟨Z2482,(R (R Z5747 u117 117) u120 120),Z2482,Z2482⟩,⟨Z3519,(R Z6724 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4973 u93 93),(R (R Z7734 u28 28) u99 99),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),(R Z5443 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2674,(R (R Z5863 u117 117) u120 120),Z2674,Z2674⟩,⟨Z3756,Z6853,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z6886 u80 80),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z4995,Z7788,(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,(R (R Z5473 u91 91) u109 109),Z1954,Z1954⟩,⟨Z2731,Z5960,Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4142 u20 20) u84 84),Z7037,Z247⟩,⟨Z1197,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1197,Z1197⟩,⟨(R u121 Z2112 121),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),Z6240,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4405 u93 93) u117 117),(R Z7256 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2354 62),(R Z5676 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,Z6528,Z3322,Z3322⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4908 u20 20) u84 84),(R Z7486 u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨Z1790,Z5275,Z1790,Z1790⟩,⟨Z2579,(R Z5780 u120 120),Z2579,Z2579⟩,⟨Z3596,(R Z6757 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z6905,(R u65 Z31 65)⟩,⟨Z1078,Z5015,Z1078,Z1078⟩,⟨Z1975,(R Z5494 u91 91),Z1975,Z1975⟩,⟨(R u62 Z2789 62),Z6024,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4172 u20 20) u84 84),(R (R Z7075 u80 80) u99 99),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5589,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6308 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z532,(R Z4500 u117 117),(R Z7298 u80 80),Z532⟩,⟨Z1659,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1659,Z1659⟩,⟨Z2401,(R Z5705 u120 120),Z2401,Z2401⟩,⟨Z3376,Z6597,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),Z4927,(R Z7592 u28 28),(R u71 Z746 71)⟩,⟨(R u44 Z1832 44),(R Z5303 u117 117),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2613,(R Z5807 u117 117),Z2613,Z2613⟩,⟨Z3645,(R Z6791 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z6931,(R u65 Z65 65)⟩,⟨Z1114,(R Z5034 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z5516 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2839 63),Z6089,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4208,Z7140,(R u71 Z330 71)⟩,⟨Z1449,(R (R Z5125 u20 20) u84 84),Z1449,Z1449⟩,⟨(R (R Z2240 u99 99) u108 108),Z5615,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3119 u122 122),Z6384,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z599,Z4595,(R Z7412 u80 80),Z599⟩,⟨Z1724,(R Z5230 u93 93),Z1724,Z1724⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5729 u109 109) u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3451,Z6688,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z825 1),(R Z4959 u91 91),Z7657,(R u1 Z825 1)⟩,⟨(R Z1870 u108 108),(R (R (R Z5428 u91 91) u93 93) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2660 u99 99),(R (R Z5835 u109 109) u120 120),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3694,(R Z6832 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4105 u117 117),Z6976,(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,(R Z5536 u93 93),Z2058,Z2058⟩,⟨(R Z2900 u64 64),Z6168,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4339 u91 91) u109 109),(R Z7201 u80 80),(R u71 Z363 71)⟩,⟨(R u62 Z1516 62),(R (R Z5143 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5644 u120 120),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u63 Z3229 63),Z6460,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4660 u117 117),(R (R Z7448 u28 28) u80 80),(R (R Z651 u93 93) u109 109)⟩,⟨Z1755,Z5251,Z1755,Z1755⟩,⟨(R (R Z2503 u80 80) u108 108),Z5754,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3531,Z6731,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z895 90),(R Z4977 u93 93),(R Z7740 u28 28),(R u90 Z895 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5447 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2683,Z5874,Z2683,Z2683⟩,⟨Z3775,Z6857,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z6890,(R u65 Z19 65)⟩,⟨Z1038,Z5000,(R Z7798 u99 99),Z1038⟩,⟨Z1960,(R (R Z5477 u91 91) u117 117),Z1960,Z1960⟩,⟨(R Z2740 u61 61),Z5976,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z270,(R (R Z4150 u20 20) u84 84),Z7044,Z270⟩,⟨(R Z1207 u20 20),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2125 121),(R (R Z5569 u93 93) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6252,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4416 u93 93),Z7263,(R u12 Z453 12)⟩,⟨Z1614,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1614,Z1614⟩,⟨(R u62 Z2362 62),(R (R Z5684 u109 109) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3328,(R Z6548 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4913 u20 20) u84 84) u109 109),Z7503,(R u7 Z707 7)⟩,⟨(R u44 Z1820 44),(R Z5282 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2586,(R Z5790 u109 109),Z2586,Z2586⟩,⟨Z3614,Z6763,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z6909,(R u1 Z36 1)⟩,⟨Z1086,Z5019,Z1086,Z1086⟩,⟨(R u7 Z1984 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z6036,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7086,(R u7 Z317 7)⟩,⟨(R u90 Z1328 90),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2194 44),(R Z5594 u117 117),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3034 57),(R (R Z6324 u80 80) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4543 u120 120),(R Z7322 u28 28),(R (R Z544 u76 76) u91 91)⟩,⟨(R u1 Z1672 1),(R (R Z5185 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,Z5711,Z2408,Z2408⟩,⟨Z3384,Z6620,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u80 80),Z4931,Z7602,(R Z754 u80 80)⟩,⟨(R u44 Z1836 44),(R Z5308 u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2626,(R Z5814 u120 120),Z2626,Z2626⟩,⟨Z3661,Z6797,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4051 u20 20) u84 84),(R (R Z6936 u28 28) u80 80),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R Z5039 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R Z5522 u93 93),Z2030,Z2030⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6108,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,Z4220,(R Z7156 u99 99),Z334⟩,⟨Z1459,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1459,Z1459⟩,⟨(R u44 Z2245 44),(R Z5621 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 Z3191 62),Z6408,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z609,(R Z4610 u120 120),(R Z7431 u80 80),Z609⟩,⟨Z1735,Z5236,Z1735,Z1735⟩,⟨(R u44 Z2455 44),(R Z5735 u120 120),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3488,Z6713,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R Z4964 u91 91),(R Z7695 u28 28),(R u65 Z840 65)⟩,⟨Z1885,(R Z5433 u91 91),Z1885,Z1885⟩,⟨(R Z2664 u99 99),(R Z5843 u117 117),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3733,(R (R Z6841 u28 28) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4121 u20 20) u84 84),Z6983,(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R Z5540 u93 93),Z2074,Z2074⟩,⟨(R u57 Z2936 57),Z6184,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4359 u91 91) u120 120),(R Z7217 u28 28),(R u71 Z370 71)⟩,⟨(R u63 Z1557 63),(R (R Z5148 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2299,Z5656,Z2299,Z2299⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6476,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z656,Z4676,(R Z7456 u80 80),Z656⟩,⟨Z1759,Z5256,Z1759,Z1759⟩,⟨Z2507,Z5759,Z2507,Z2507⟩,⟨Z3548,(R Z6738 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u90 Z908 90),Z4982,(R (R Z7752 u28 28) u99 99),(R u90 Z908 90)⟩,⟨Z1927,(R Z5452 u91 91),Z1927,Z1927⟩,⟨Z2695,(R Z5894 u80 80),Z2695,Z2695⟩,⟨Z3782,(R Z6864 u99 99),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z6894 u99 99),(R u65 Z23 65)⟩,⟨Z1049,Z5005,(R Z7821 u99 99),Z1049⟩,⟨Z1965,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1965,Z1965⟩,⟨Z2772,(R Z5992 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z291,(R (R (R Z4157 u20 20) u84 84) u109 109),Z7056,Z291⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2151 44),(R (R Z5577 u93 93) u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6272,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4439 u109 109),(R Z7273 u99 99),(R u90 Z483 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z5693,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3339,Z6572,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7536,(R u7 Z716 7)⟩,⟨Z1824,(R (R Z5289 u109 109) u120 120),Z1824,Z1824⟩,⟨Z2598,(R Z5794 u109 109),Z2598,Z2598⟩,⟨Z3618,(R Z6782 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z6919,(R u1 Z40 1)⟩,⟨Z1093,(R Z5025 u117 117),Z1093,Z1093⟩,⟨(R u7 Z1992 7),(R (R Z5506 u91 91) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z6052,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4182 u20 20) u84 84),Z7112,(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5117 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2206,Z5601,Z2206,Z2206⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6340 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4572,Z7338,(R u44 (R u12 Z550 12) 44)⟩,⟨(R u65 Z1692 65),(R (R Z5208 u91 91) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2417 63),(R Z5717 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3390,(R Z6644 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z774,Z4935,(R Z7613 u99 99),Z774⟩,⟨Z1857,(R (R Z5420 u91 91) u93 93),Z1857,Z1857⟩,⟨Z2632,(R (R Z5820 u109 109) u120 120),Z2632,Z2632⟩,⟨Z3670,Z6806,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4064 u91 91),Z6950,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5044 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,(R Z5526 u93 93),Z2044,Z2044⟩,⟨(R (R Z2877 u117 117) u127 127),Z6124,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4228,(R Z7173 u80 80),(R u7 Z338 7)⟩,⟨(R Z1470 u61 61),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2250 44),(R (R Z5629 u109 109) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3195 126),(R Z6424 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z621,(R Z4623 u109 109),(R Z7439 u80 80),Z621⟩,⟨Z1743,Z5241,Z1743,Z1743⟩,⟨(R u44 Z2461 44),(R Z5740 u120 120),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3503,Z6717,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4969 u93 93),Z7703,(R u65 Z849 65)⟩,⟨Z1895,(R Z5437 u91 91),Z1895,Z1895⟩,⟨Z2668,Z5855,Z2668,Z2668⟩,⟨Z3739,(R Z6847 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z6996 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),(R Z5549 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2941 57),Z6200,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4376 u93 93),Z7240,(R u1 Z404 1)⟩,⟨(R u63 Z1568 63),(R (R Z5152 u20 20) u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2313,(R Z5664 u109 109),Z2313,Z2313⟩,⟨(R u126 Z3303 126),(R Z6493 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z675,Z4704,(R (R Z7461 u80 80) u99 99),Z675⟩,⟨Z1763,(R Z5264 u117 117),Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R Z5766 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z6748,Z3574,Z3574⟩⟩,⟨⟨Z917,Z4986,(R Z7768 u28 28),Z917⟩,⟨Z1936,(R Z5459 u91 91),Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),Z5910,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3799,Z6872,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3808,Z6883,(R u1 Z11 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4992,(R Z7779 u99 99),(R (R Z964 u84 84) u91 91)⟩,⟨Z1950,(R (R Z5469 u91 91) u117 117),Z1950,Z1950⟩,⟨Z2722,Z5942,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4138 u20 20) u84 84),Z7024,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R (R Z5559 u93 93) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4392 u93 93) u109 109),(R Z7248 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5158 u20 20) u84 84),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R Z2321 u61 61),(R Z5672 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩,⟨⟨Z696,(R (R Z4904 u20 20) u84 84),(R (R Z7472 u80 80) u99 99),Z696⟩,⟨Z1787,Z5270,Z1787,Z1787⟩,⟨(R Z2556 u117 117),(R Z5775 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,(R Z6754 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,Z6900,(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5012,(R Z7832 u99 99),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1972,(R (R Z5490 u91 91) u117 117),Z1972,Z1972⟩,⟨(R u62 Z2783 62),Z6008,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z297,(R (R Z4168 u20 20) u84 84),(R Z7070 u80 80),Z297⟩,⟨Z1235,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1235,Z1235⟩,⟨Z2180,(R (R Z5584 u93 93) u120 120),Z2180,Z2180⟩,⟨(R u57 Z3021 57),(R Z6296 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,Z4472,(R Z7294 u80 80),Z493⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5176 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2391 126),Z5700,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z6584,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4924,(R Z7589 u28 28),(R u7 Z725 7)⟩,⟨(R u44 Z1829 44),(R Z5299 u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2610 u122 122),(R Z5803 u117 117),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3635,(R Z6787 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z6925 u99 99),(R u65 Z62 65)⟩,⟨Z1106,(R Z5031 u109 109),Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2833 63),(R Z6076 u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4197 u93 93),Z7137,(R u71 Z327 71)⟩,⟨(R u90 Z1433 90),(R (R Z5122 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5611,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3106,Z6368,Z3106,Z3106⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z4589 u109 109),(R Z7359 u28 28),(R u44 (R u12 Z559 12) 44)⟩,⟨(R Z1706 u99 99),(R (R Z5227 u93 93) u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5725 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3446,Z6672,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z4956 u91 91),(R Z7643 u28 28),(R u1 Z814 1)⟩,⟨(R Z1867 u99 99),(R (R Z5425 u91 91) u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2646,(R Z5830 u109 109),Z2646,Z2646⟩,⟨Z3689,Z6827,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R Z6972 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5051 u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z5532 u93 93),Z2054,Z2054⟩,⟨Z2888,Z6148,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4315 u91 91) u93 93),(R Z7193 u80 80),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5636,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u126 Z3207 126),Z6448,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4640 u109 109) u120 120),(R (R Z7445 u28 28) u80 80),(R Z647 u109 109)⟩,⟨Z1752,Z5247,Z1752,Z1752⟩,⟨Z2488,(R Z5748 u117 117),Z2488,Z2488⟩,⟨Z3521,Z6725,Z3521,Z3521⟩⟩,⟨⟨Z859,(R Z4974 u93 93),(R Z7736 u28 28),Z859⟩,⟨(R Z1920 u117 117),(R Z5444 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2677,(R Z5864 u117 117),Z2677,Z2677⟩,⟨Z3759,Z6854,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z6887,(R u1 Z16 1)⟩,⟨Z1023,Z4996,Z7794,Z1023⟩,⟨Z1955,(R Z5474 u91 91),Z1955,Z1955⟩,⟨Z2732,Z5964,Z2732,Z2732⟩⟩,⟨⟨Z267,(R (R Z4144 u20 20) u84 84),(R Z7038 u80 80),Z267⟩,⟨(R Z1203 u20 20),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R (R Z5564 u93 93) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z6244,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4407 u93 93) u117 117),(R Z7258 u99 99),(R u65 Z430 65)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z5677 u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3324,Z6532,Z3324,Z3324⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4909 u20 20) u84 84),(R Z7487 u80 80),(R Z703 u94 94)⟩,⟨Z1791,(R Z5277 u109 109),Z1791,Z1791⟩,⟨Z2581,(R (R Z5783 u117 117) u120 120),Z2581,Z2581⟩,⟨Z3609,Z6759,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z6906,(R u65 Z32 65)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨Z1976,(R (R Z5495 u91 91) u117 117),Z1976,Z1976⟩,⟨(R u62 Z2790 62),Z6028,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4173 u20 20) u84 84) u117 117),(R Z7076 u80 80),(R u7 Z314 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2187 u122 122),(R Z5590 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6312 u28 28) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4524 u109 109),(R (R Z7300 u80 80) u99 99),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5181 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5708,Z2402,Z2402⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),Z4928,(R Z7594 u28 28),(R u71 Z748 71)⟩,⟨(R u44 Z1833 44),(R Z5304 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2619,(R Z5808 u120 120),Z2619,Z2619⟩,⟨Z3647,(R Z6792 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z6933 u80 80),(R u65 Z66 65)⟩,⟨Z1115,Z5036,Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2840 63),Z6092,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4212,Z7142,(R u71 Z331 71)⟩,⟨Z1450,(R (R Z5127 u20 20) u84 84),Z1450,Z1450⟩,⟨(R Z2241 u99 99),(R Z5617 u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6392,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z603,Z4600,(R (R Z7413 u28 28) u80 80),Z603⟩,⟨Z1726,(R (R Z5231 u93 93) u117 117),Z1726,Z1726⟩,⟨(R Z2452 u127 127),(R Z5730 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3456,Z6705,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),(R Z4960 u91 91),Z7659,(R u1 Z827 1)⟩,⟨Z1871,(R (R Z5429 u91 91) u93 93),Z1871,Z1871⟩,⟨Z2661,(R Z5839 u117 117),Z2661,Z2661⟩,⟨Z3696,Z6836,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4108 u117 117),Z6979,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,(R Z5537 u93 93),Z2061,Z2061⟩,⟨(R Z2902 u64 64),Z6172,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4340 u91 91) u109 109),Z7203,(R u71 Z364 71)⟩,⟨(R u62 Z1520 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5647 u117 117) u120 120),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3230 63),Z6464,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z652,(R Z4663 u120 120),(R (R Z7450 u28 28) u80 80),Z652⟩,⟨Z1756,Z5252,Z1756,Z1756⟩,⟨(R Z2504 u80 80),Z5755,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3545,Z6732,Z3545,Z3545⟩⟩,⟨⟨Z897,Z4979,(R Z7746 u28 28),Z897⟩,⟨Z1924,(R Z5448 u91 91),Z1924,Z1924⟩,⟨(R Z2689 u20 20),Z5878,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3776,Z6858,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z6891 u28 28),(R u65 Z20 65)⟩,⟨Z1044,Z5002,(R Z7800 u99 99),Z1044⟩,⟨Z1961,(R (R Z5478 u91 91) u120 120),Z1961,Z1961⟩,⟨(R Z2741 u61 61),Z5980,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z271,(R (R Z4151 u20 20) u84 84),(R Z7046 u99 99),Z271⟩,⟨Z1210,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1210,Z1210⟩,⟨(R Z2131 u109 109),(R Z5570 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2963 121),Z6260,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4427,Z7264,(R u90 Z472 90)⟩,⟨Z1620,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1620,Z1620⟩,⟨(R u62 Z2364 62),(R Z5685 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3331,(R Z6552 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4914 u20 20) u84 84),Z7510,(R u7 Z710 7)⟩,⟨Z1821,Z5283,Z1821,Z1821⟩,⟨Z2589,(R Z5791 u109 109),Z2589,Z2589⟩,⟨Z3615,(R Z6764 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,Z6911,(R u1 Z37 1)⟩,⟨Z1087,(R Z5021 u109 109),Z1087,Z1087⟩,⟨(R u7 Z1986 7),(R (R Z5500 u91 91) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),Z6040,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z7097 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2196 44),(R Z5595 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3046 121),(R Z6328 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4548,Z7332,(R Z545 u91 91)⟩,⟨(R u1 Z1674 1),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2411 63),(R Z5713 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,Z6628,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z770 12),Z4932,Z7603,(R u12 Z770 12)⟩,⟨Z1837,(R Z5310 u120 120),Z1837,Z1837⟩,⟨Z2629,(R Z5817 u109 109),Z2629,Z2629⟩,⟨Z3663,Z6798,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4052 u20 20) u84 84),(R Z6937 u80 80),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),Z5040,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2036,(R Z5523 u93 93),Z2036,Z2036⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6112 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4221 u109 109),Z7165,(R u7 Z335 7)⟩,⟨Z1461,(R (R Z5131 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5622 u120 120),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u62 Z3192 62),(R Z6412 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z615,(R Z4611 u120 120),(R Z7435 u80 80),Z615⟩,⟨Z1739,Z5238,Z1739,Z1739⟩,⟨Z2456,Z5736,Z2456,Z2456⟩,⟨Z3498,Z6714,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4966 u93 93),Z7697,(R u65 Z843 65)⟩,⟨Z1888,(R Z5434 u91 91),Z1888,Z1888⟩,⟨(R Z2665 u99 99),(R (R Z5847 u117 117) u120 120),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3735,(R Z6843 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),Z6986,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),(R Z5542 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2937 57),Z6188,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z387,(R Z4364 u91 91),Z7218,Z387⟩,⟨(R u63 Z1560 63),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2304,(R Z5659 u117 117),Z2304,Z2304⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6484,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z4683 u120 120),(R Z7458 u80 80),Z657⟩,⟨Z1760,(R Z5260 u109 109),Z1760,Z1760⟩,⟨(R u57 Z2509 57),(R Z5761 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z6739,Z3550,Z3550⟩⟩,⟨⟨Z909,(R Z4983 u109 109),(R (R Z7753 u28 28) u99 99),Z909⟩,⟨Z1928,(R (R Z5456 u91 91) u109 109),Z1928,Z1928⟩,⟨Z2700,Z5898,Z2700,Z2700⟩,⟨Z3784,(R Z6866 u99 99),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z6895,(R u65 Z24 65)⟩,⟨Z1050,Z5006,(R Z7822 u99 99),Z1050⟩,⟨Z1966,(R (R (R Z5485 u91 91) u109 109) u120 120),Z1966,Z1966⟩,⟨(R u62 Z2774 62),Z5996,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z293,(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7058 u28 28),Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2161,(R (R Z5578 u93 93) u120 120),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6276,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,Z4443,(R Z7275 u99 99),Z484⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5172 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2370,(R Z5694 u117 117),Z2370,Z2370⟩,⟨Z3341,(R Z6573 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4918 u20 20) u84 84) u120 120),Z7538,(R u7 Z719 7)⟩,⟨Z1825,Z5292,Z1825,Z1825⟩,⟨Z2602,Z5796,Z2602,Z2602⟩,⟨Z3619,(R (R Z6783 u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z6920,(R u1 Z41 1)⟩,⟨Z1098,(R Z5026 u120 120),Z1098,Z1098⟩,⟨(R u7 Z1993 7),(R Z5509 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2827 63),Z6056,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4183 u20 20) u84 84),Z7119,(R u71 Z322 71)⟩,⟨Z1352,(R (R Z5118 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2207,Z5602,Z2207,Z2207⟩,⟨Z3071,(R Z6348 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z551 12),(R Z4576 u117 117),Z7340,(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),(R Z5209 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2420 63),Z5718,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3425,(R Z6648 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4952 u91 91) u93 93),Z7621,(R u12 Z776 12)⟩,⟨Z1860,(R (R Z5421 u91 91) u93 93),Z1860,Z1860⟩,⟨Z2633,(R Z5821 u109 109),Z2633,Z2633⟩,⟨Z3671,(R Z6808 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u93 93),Z6957,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5045,Z1129,Z1129⟩,⟨Z2047,(R Z5527 u93 93),Z2047,Z2047⟩,⟨Z2879,Z6128,Z2879,Z2879⟩⟩,⟨⟨(R u7 Z339 7),Z4236,Z7176,(R u7 Z339 7)⟩,⟨(R Z1471 u61 61),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5632,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u126 Z3197 126),Z6428,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z623,(R Z4624 u109 109),(R Z7441 u80 80),Z623⟩,⟨Z1744,Z5242,Z1744,Z1744⟩,⟨Z2463,Z5741,Z2463,Z2463⟩,⟨Z3505,Z6719,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z4970 u93 93),Z7704,(R u65 Z851 65)⟩,⟨Z1897,(R Z5438 u91 91),Z1897,Z1897⟩,⟨Z2669,(R (R Z5857 u117 117) u120 120),Z2669,Z2669⟩,⟨Z3741,Z6848,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z6998 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),(R (R Z5551 u93 93) u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2945 57),Z6204,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4379 u93 93),(R Z7241 u99 99),(R u1 Z405 1)⟩,⟨(R u63 Z1569 63),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2316 u61 61),Z5666,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3306 126),Z6497,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z676,(R (R Z4711 u117 117) u120 120),(R Z7465 u80 80),Z676⟩,⟨Z1764,(R Z5265 u120 120),Z1764,Z1764⟩,⟨(R u121 Z2541 121),Z5769,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z6749 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z938 u20 20),(R Z4987 u117 117),(R Z7769 u99 99),(R Z938 u20 20)⟩,⟨Z1937,(R (R Z5460 u91 91) u117 117),Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),Z5918,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3801,Z6875,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40116 ok40116)
