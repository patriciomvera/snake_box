import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 1044931881982099498) (lf 57349)) (node (lf 2886000675) (lf 7822338307344378200092) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 126458467762266) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777123) (lf 111056580591624) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 1116978478823964700) (lf 1071984268622544976) (lf 1663115)) (node (lf 95119232770189) (lf 8043735273822407524396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1130494776001740822) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 7453277316283856453644) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 123154631311456) (lf 1812127763) (lf 1812127763)) (node (lf 12416639143) (lf 1026932871938015290) (lf 12416639143) (lf 12416639143)) (node (lf 16577716375) (lf 1130511270421233712) (lf 16577716375) (lf 16577716375)) (node (lf 3219847) (lf 828750302432985110) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 1008922871206674456) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 981894677043822664) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 936831191234035720) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408183) (lf 127555698163744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335429) (lf 3506553) (lf 7674737344151785357360) (lf 1335429)) (node (lf 125905692565667) (lf 981870487788011548) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 136354877866086) (lf 120410416455883) (lf 120410416455883)) (node (lf 8781695141208057757862) (lf 828743704692031500) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980976582794) (lf 100059450884107) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 11543593004) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632368042000) (lf 138001058578458) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 1071933684510818316) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 16644137080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064422427) (lf 14630469690) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769369) (lf 1130534361507938372) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 882787996242837526) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 15301640216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342723) (lf 954875278302806092) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944727638820388896) (lf 87966836064264) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 1044926384021225508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 127556637884486) (lf 2483101701)) (node (lf 1035923583015338118) (lf 7822239236948668891180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 138002265882632) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355938164705535475786) (lf 6051225687487578062860) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433745) (lf 900825483422728203) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 112162400469046) (lf 4362477613) (lf 4362477613)) (node (lf 5704933395) (lf 1130525562998865952) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988264583256) (lf 6272613642368306118676) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632912558071889926) (lf 954857684640038936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12886393006) (lf 8412634137495366893632) (lf 12886393006) (lf 12886393006)) (node (lf 122610245001371) (lf 738667307118723080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 9150611993433217990732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 91265370996744) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 1044957170347261988) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 123154362794008) (lf 127556502880324) (lf 319495)) (node (lf 96218878664867) (lf 8412580083304722071596) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898132620) (lf 1130517865075179532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960551) (lf 720652912099065868) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957261) (lf 13691314252) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 1116992771199942710) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 1130512369261789222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056413) (lf 7305793440084505690132) (lf 2056413) (lf 2056413))) (node (node (lf 48930482233353) (lf 1026926274868150296) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197695665) (lf 125357211287616) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241755165) (lf 792714901499052040) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 7305649331493499338784) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 1035913683047759900) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503794375) (lf 125358553464916) (lf 15503794375) (lf 15503794375)) (node (lf 128108474425509) (lf 111063023042568) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211615) (lf 7305793449980110340134) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 909820589123387434) (lf 548869)) (node (lf 15235063971) (lf 8486421093999130017820) (lf 15235063971) (lf 15235063971)) (node (lf 114362699792580) (lf 136354072559706) (lf 114362699792580) (lf 114362699792580)) (node (lf 131407277777095) (lf 1071971067906097160) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 900814488306286603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 9150539918246993887276) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1130511268676403222) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1117004865827602490) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104726) (lf 1130525564072607792) (lf 135254830104726) (lf 135254830104726)) (node (lf 3285391) (lf 6272631657866327261206) (lf 3285391) (lf 3285391))) (node (node (lf 85835946946058649289785356) (lf 14227767320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 9150593976835685220424) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 720660604922314760) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 1044942876427452448) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3375485) (lf 936845485422542896) (lf 1335431)) (node (lf 125905692565637) (lf 8486511165991677591580) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 137998104625160) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835916005) (lf 7674512144379207122956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385041) (lf 100064618692662) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 981884780365168694) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1130525562596212762) (lf 123709085556937) (lf 123709085556937)) (node (lf 974951) (lf 828744804740546580) (lf 974951) (lf 974951))) (node (node (lf 117108525670547) (lf 900805692213133336) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414163272302936090) (lf 125351439925306) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12691900407449987383320) (lf 1130525565549002822) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326221) (lf 127553415872534) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489035404) (lf 16643981336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311491) (lf 8412697194487219961932) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 101166075904008) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 85770966892568) (lf 127557308973136) (lf 4630618117)) (node (lf 3288653861) (lf 918828887084318764) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 16846225416) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 828747003226963980) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 12885426187) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 954863183674900534) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1130500274499485732) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186360) (lf 7674566191972782178324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 100062672109592) (lf 12282159251) (lf 12282159251)) (node (lf 12215238814) (lf 8265096213702441074752) (lf 12215238814) (lf 12215238814)) (node (lf 9224371956933029609626) (lf 101164465094664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 891813891624452122) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 7527091322972686172188) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 1117004865827848268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 101166478606344) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7305703377987562766374) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 7113736203) (lf 1044949476047454278) (lf 1630343)) (node (lf 95668988559498) (lf 7822320301741961707564) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 1130488178797658132) (lf 5436465227) (lf 5436465227)) (node (lf 16040902862) (lf 828753600296828940) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288604689) (lf 116557561544788) (lf 3288604689) (lf 3288604689)) (node (lf 12416606373) (lf 981890277923356730) (lf 12416606373) (lf 12416606373)) (node (lf 117112149942421) (lf 1130525563401519142) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754267504860) (lf 1044942875622146068) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50031738724379) (lf 954873077803057176) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 909808493555515400) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 828753601639006240) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 7527136358968959959068) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 14227947604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 130854232637448) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342687) (lf 891803991590617126) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 909828291610361904) (lf 548875)) (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9150621011627589025888) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 130857453862920) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 981879282806915083) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 119858310889516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 137998776336406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 7305793435686459179020) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 1035944469373550650) (lf 12282290327) (lf 12282290327)) (node (lf 53332287332425) (lf 138002266783818) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 828753600967917590) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 14630469656) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 9150620998433449492552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 909811792090447880) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 936836689329520672) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3473789) (lf 891820490707484740) (lf 1597579)) (node (lf 3691307043) (lf 1026906484061798428) (lf 3691307043) (lf 3691307043)) (node (lf 1679437) (lf 137999446966280) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 8781316788803793485836) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647179) (lf 105557411708939) (lf 647179) (lf 647179)) (node (lf 1433771) (lf 8265042165009354391606) (lf 1433771) (lf 1433771)) (node (lf 1008921229322191048) (lf 1130494776672829472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2040055) (lf 6125012668180596998164) (lf 2040055) (lf 2040055))) (node (node (lf 14295474325) (lf 1008892084880637976) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 868410) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1130525565817438282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7305631313796454940698) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 7379472334386467536924) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 8412724216084984234060) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942032) (lf 936838887815544840) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260743) (lf 101166076330020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 100059182202891) (lf 7674737355146901635140) (lf 11074117765)) (node (lf 162730942447652) (lf 1026915279751823404) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912724033677) (lf 1130491476795719692) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 7674539165976971395084) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433759) (lf 109960491778120) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 8412724203990356328502) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 1130514568150859812) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 8191093040436098662420) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 123151745237016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913386528) (lf 8412697187890150195264) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869909) (lf 936825693675814920) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 7305793443383040573466) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777241) (lf 8412535038512355262492) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027628456416746422278) (lf 981901274113589332) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 101166881308680) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 882806693175001126) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138699) (lf 1138712) (lf 1071984267951456326) (lf 1138699)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130500273425743892) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 1044926382410612748) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 1008926172627337306) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 12885426234) (lf 12349489316) (lf 12349489316)) (node (lf 117112082825364) (lf 1130511270018580522) (lf 117112082825364) (lf 117112082825364)) (node (lf 25636552798) (lf 7674755343157132083220) (lf 25636552798) (lf 25636552798))) (node (node (lf 120407194837147) (lf 109958276907032) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 9150503904843137646664) (lf 5570650179) (lf 5570650179)) (node (lf 14832804045) (lf 127553281097736) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 8781397864592202580000) (lf 3162411) (lf 3162411))) (node (node (lf 1008894837821505680) (lf 8412580074508629049372) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 40136939708425) (lf 1008926170412744794) (lf 40136939708425) (lf 40136939708425)) (node (lf 1044961022799544484) (lf 107758045659144) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3514795) (lf 936839987864404006) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 1071957878195994672) (lf 77978150488493595035746308)) (node (lf 6778298403) (lf 116558702215196) (lf 6778298403) (lf 6778298403)) (node (lf 99740291179273090748661770) (lf 15301689444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 11543085063) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 1026915280154820652) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1130493676758532122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126035161941164210) (lf 7674737324360576057356) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1220629) (lf 1138794) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1008926169741606970) (lf 16711622839) (lf 16711622839)) (node (lf 48933972287513) (lf 16846225592) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 792716003695263766) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 123152416636952) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 8043735291414593568844) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332689952801) (lf 101165807435784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 1071984265401319456) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 127556503666756) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1116978477548781596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 138000520839176) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093896) (lf 6493929530858903093260) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81605370723245044590002182) (lf 475143) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1958063) (lf 8043699250522946633782) (lf 1958063) (lf 1958063)) (node (lf 1008921229322158224) (lf 1130512368859136032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023607) (lf 7453178241490100633620) (lf 2023607) (lf 2023607))) (node (node (lf 30238247673875) (lf 1116978477548142616) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009373) (lf 109964048269376) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 1130534363252768862) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 7305658335394219212826) (lf 3195157) (lf 3195157))) (node (node (lf 10805829787) (lf 8264916049926136627228) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564843680) (lf 101166210138120) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195211) (lf 936838888352776228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 112159246352408) (lf 909834882774548548) (lf 13221798021)) (node (lf 58827831894059) (lf 1116987273641410604) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 7231844329804901122060) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1117002667811340360) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1026920777712959542) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130500274633703462) (lf 46734814781461) (lf 46734814781461)) (node (lf 761917) (lf 1044926382947483668) (lf 761917) (lf 761917))) (node (node (lf 48929945346057) (lf 900825483422728216) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460897) (lf 1008911876761583680) (lf 12953460897) (lf 12953460897)) (node (lf 6510321741) (lf 693635708220506120) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 909811793030365210) (lf 3490077) (lf 3490077))) (node (node (lf 87045020344130017658339344) (lf 954848888547131420) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736546106338197510) (lf 8486511196778003169364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604253569890156580) (lf 96762929217544) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391835) (lf 101166210547750) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614411) (lf 85769020735495) (lf 1071984268219891786) (lf 614411)) (node (lf 90673421238057828838834188) (lf 8486421102795223040044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731143) (lf 1130534358286712852) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 8191120057635816423436) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 14630871130) (lf 14027202705) (lf 14027202705)) (node (lf 12349374612) (lf 13422362682) (lf 12349374612) (lf 12349374612)) (node (lf 14967005335) (lf 1130525563669954602) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 1071984264596013076) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590655615114) (lf 1008918473160097816) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 954873079279550536) (lf 14161584323) (lf 14161584323)) (node (lf 6510338139) (lf 792716001010696200) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 792721501253402656) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453062800) (lf 7822320292945868685340) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852101) (lf 1026940568922259546) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 936857579513495560) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 1044957170481479718) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 101166478983210) (lf 90117)) (node (lf 11208532131) (lf 8043699236229295472668) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 9150621008329054142554) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 127556905418760) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 819749693805658123) (lf 127558247759960) (lf 1155085)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 1130496975025029142) (lf 16040730831) (lf 16040730831)) (node (lf 13651122103079349665842) (lf 792710506137124876) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (node (lf 12416639127) (lf 1035940071326974010) (lf 12416639127) (lf 12416639127)) (node (lf 16577519767) (lf 1130512369932877872) (lf 16577519767) (lf 16577519767)) (node (lf 3227907) (lf 7305631311597431685142) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 1026937269984591896) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161633475) (lf 119860189937736) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 82469277843464) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 7305793446681575456800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597573) (lf 3539321) (lf 891809489148756016) (lf 1597573)) (node (lf 15369281699) (lf 119857237147676) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 16643981418) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 7231790286609372577804) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980775231620) (lf 864791188308672523) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1116987273641803820) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 1130512368456482842) (lf 114912858317001) (lf 114912858317001)) (node (lf 991351) (lf 5903633724897170210836) (lf 991351) (lf 991351))) (node (node (lf 10182981046450943836164) (lf 774704900767711256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 1117012562409111610) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 1130514570432561222) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 891795195497594902) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 15435874328) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 116561923440716) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 127554086502408) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178821) (lf 8781397866791225835556) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 936859785516154954) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8412535047308448284716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 138002668584968) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535475754) (lf 6125012663782550487052) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695889) (lf 918839886428602432) (lf 1695889) (lf 1695889)) (node (lf 3288702993) (lf 8265096208204882935862) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 1130534359092019232) (lf 1745107) (lf 1745107)) (node (lf 206716307144792) (lf 6493974571253223391252) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10256632915856673923078) (lf 1008900880973791256) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12886392990) (lf 112163071557696) (lf 12886392990) (lf 12886392990)) (node (lf 120410684874907) (lf 747674506507681800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 765696604954247194) (lf 3227927) (lf 3227927))) (node (node (lf 1302683) (lf 9150359765465805717532) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 1035940071595622476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 127554489204744) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 1071984265669754916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 123154631229464) (lf 1044946177512521798) (lf 581639)) (node (lf 783720904639398026) (lf 864785693569187884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 7453223273088327909388) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731785) (lf 1117004865827602439) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 136351656640566) (lf 1466515) (lf 1466515)) (node (lf 102762974708232082422267924) (lf 1130514568285077542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105581) (lf 7674728321559367811092) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 105560230330392) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 12885770304) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305051) (lf 101165002031112) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 738678305724858400) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954589) (lf 85769020981276) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893165251) (lf 9150611997831264501844) (lf 13893165251) (lf 13893165251)) (node (lf 125909316706469) (lf 114361557975048) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244383) (lf 7674728331454972461094) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 127554758049834) (lf 548871)) (node (lf 11476983971) (lf 918820093004709916) (lf 11476983971) (lf 11476983971)) (node (lf 127556839325892) (lf 125359358771296) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407277777063) (lf 15569977352) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 900814492802809900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8412697176895033917484) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1130512368188047382) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 936849886958714892) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 981901273039798330) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254024700054) (lf 138004279984176) (lf 135254024700054) (lf 135254024700054)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 1117009263874179096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412128323) (lf 125357748158536) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070927) (lf 765696601867108360) (lf 14967070927) (lf 14967070927)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3391869) (lf 999895880608448560) (lf 1597575)) (node (lf 15369281669) (lf 1008892085552283676) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 137998641561608) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608659657) (lf 666609716570521612) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647185) (lf 100064887128118) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 100062672142390) (lf 1450159) (lf 1450159)) (node (lf 114912724066449) (lf 138004279803930) (lf 114912724066449) (lf 114912724066449)) (node (lf 974903) (lf 7305586274501646270484) (lf 974903) (lf 974903))) (node (node (lf 14295408787) (lf 918820090991050776) (lf 14295408787) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 15301640250) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048137830297449857048) (lf 1130534361642156102) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162383) (lf 6125039693076896153626) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 981896876067078220) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490593) (lf 882795691481792520) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162439) (lf 7305703376888051138596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 85771235328024) (lf 15570763864) (lf 4630683653)) (node (lf 2617548809) (lf 954857684640153644) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871693) (lf 138004682096648) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742821) (lf 7231817308207136849932) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302663) (lf 918844280247222283) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 138001058660388) (lf 1794259) (lf 1794259)) (node (lf 140754200477880) (lf 720657310145576980) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282224791) (lf 105557411708952) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 954868681233039424) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 882782497342062600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 909828290133966874) (lf 3162395) (lf 3162395))) (node (node (lf 1826975) (lf 7822239228152575868956) (lf 1826975) (lf 1826975)) (node (lf 8412670172896167501956) (lf 136353133035596) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 909820588183601160) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 792724799788285990) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 9329000472) (lf 999907975236354118) (lf 4899086345)) (node (lf 1417261) (lf 8043681230626878980140) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130491477332590612) (lf 5436465223) (lf 5436465223)) (node (lf 16040902830) (lf 7231871351402665394188) (lf 16040902830) (lf 16040902830))) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (node (lf 12416606357) (lf 1008911876090232890) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864223) (lf 7674737328758622568468) (lf 7986864223) (lf 7986864223))) (node (node (lf 50031738740763) (lf 981894675969933336) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 8412634141893413404744) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 936830091722391560) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 7305658338692754096160) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 7822284264148849655836) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 1117009263874359380) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 891820483057057800) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408225) (lf 8191246172719034187814) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 936849889374634032) (lf 286739)) (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 15033253984) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 981879286095626284) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 8412724198492798189612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 1130525562327777302) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7453367388276404027404) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 12013756563) (lf 12013756563)) (node (lf 16577388695) (lf 116555346772026) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769429) (lf 138002669437008) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 1117012562409111576) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 13422641224) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051105) (lf 738678302235164680) (lf 53332690051105) (lf 53332690051105)) (node (lf 3350935) (lf 1044949473497317408) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3506557) (lf 909834889216999492) (lf 1335443)) (node (lf 3691372583) (lf 125354795368476) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921925) (lf 137999715434504) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093924) (lf 5682272791614206427148) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385055) (lf 112159514787898) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 109963377180726) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1130496975696117792) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130743) (lf 6272586620770541846548) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 1026906483658555416) (lf 14295408773) (lf 14295408773)) (node (lf 4094124061) (lf 136347495776314) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 1130534361910591562) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 7674566195271317061658) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 8486511192379956658252) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714698912) (lf 90165859352584) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293511) (lf 127555698196516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 9060171800) (lf 891820484265033796) (lf 13221601413)) (node (lf 1400875) (lf 1035922479140782124) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1130493675819008012) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 693631314334793740) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 13422362631) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 8486511180285328752694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 1130525563267301412) (lf 14698569875) (lf 14698569875)) (node (lf 958557) (lf 828753600833699860) (lf 958557) (lf 958557))) (node (node (lf 48929945346069) (lf 125351036928024) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526449) (lf 981890278997311552) (lf 12953526449) (lf 12953526449)) (node (lf 6241869901) (lf 76971719622664) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 7453367395972985421850) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 100066027552796) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 119860995244116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162520133) (lf 882802288551657480) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277145) (lf 891813892429758502) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106507) (lf 136348502523928) (lf 127556905533514) (lf 106507)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 138001058529300) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 7231889365801174908940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 1035947770391609434) (lf 14026940557) (lf 14026940557)) (node (lf 12349489300) (lf 1116998268757737530) (lf 12349489300) (lf 12349489300)) (node (lf 990909030104334484) (lf 1130512369530224682) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 25636487262) (lf 936830092259754004) (lf 25636487262) (lf 25636487262))) (node (node (lf 120407060603027) (lf 13422362648) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644392003) (lf 8043735289215570313288) (lf 6644392003) (lf 6644392003)) (node (lf 14832803997) (lf 720658405899026440) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 7453250305681208459296) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079196) (lf 864776897476165660) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852103) (lf 123159932829786) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062975421309026468) (lf 127556502716424) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375461) (lf 1044949473899970598) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7305793455477668479024) (lf 1106053)) (node (lf 6778363941) (lf 9150539909450900865052) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 1117018059967381604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 125355869110316) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130494776270176282) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 891789697939456012) (lf 991349) (lf 991349))) (node (node (lf 46731190542357) (lf 136348770959466) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 1026940568519524410) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865689) (lf 138004682702958) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 101165136805910) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 15033171992) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 8265096220299510841420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 882793492458504200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473729) (lf 828753601907441700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1071964475802632260) (lf 1089541)) (node (lf 100617059360931) (lf 136349911810076) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 16845832200) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080077512) (lf 7231799293808627335180) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1187979) (lf 475147) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1130514567882424352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 7674539170375017906196) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 94561892663320) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953510063) (lf 9150485886046581620800) (lf 12953510063) (lf 12953510063)) (node (lf 122610379350219) (lf 666609712007053320) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 6494019610548032061466) (lf 3227925) (lf 3227925))) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 8486529206778466173004) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214430625952) (lf 882796790993436680) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244363) (lf 1044949473765752868) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 116557292929048) (lf 936856480538820676) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 7527136367765052981292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 138001058463756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 7305631306099873546252) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 981896878281670732) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 101166210785318) (lf 51133264076869) (lf 51133264076869)) (node (lf 1711431637323710524) (lf 7453250299084138692628) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 18143619751945) (lf 954868679756480536) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248559281) (lf 123158187999296) (lf 17248559281) (lf 17248559281)) (node (lf 6510321693) (lf 720657306387382280) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 1071984264998666266) (lf 3178785) (lf 3178785))) (node (node (lf 87046200935750735069642768) (lf 981870486714007580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490512067) (lf 1008922871877861460) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076771388835266596) (lf 127555160375304) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440987) (lf 999900283486847014) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155211) (lf 10470088732) (lf 999913472794493008) (lf 1155211)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1130488178931875862) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1044928581433901068) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1117012563415990362) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1117002666804314170) (lf 1499191) (lf 1499191)) (node (lf 14161600663) (lf 1130534359763107882) (lf 14161600663) (lf 14161600663)) (node (lf 141303889002688) (lf 828747003898052630) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 981871590588432522) (lf 112157300195352) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 116561655005256) (lf 15235326147) (lf 15235326147)) (node (lf 6510338127) (lf 101165136265224) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 1044931881311010848) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 8412616103305648078876) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 125358956118106) (lf 44535120437257) (lf 44535120437257)) (node (lf 65427854647335) (lf 108857557303304) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506533) (lf 1071984265803972646) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 127555698245674) (lf 155653)) (node (lf 11476967587) (lf 8265060165114212745244) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 14630600794) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643239) (lf 114355115524104) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217805837) (lf 94561892663307) (lf 130857453863000) (lf 42334217805837)) (node (lf 130303739125901) (lf 8486457131592242069548) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1130500273559961622) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 1044931879968833548) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 16577405111) (lf 112157300195386) (lf 16577405111) (lf 16577405111)) (node (lf 135254830104774) (lf 1130514568956166192) (lf 135254830104774) (lf 135254830104774)) (node (lf 3252619) (lf 720658409657204758) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1035944469373550616) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9150566955237920948296) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 999881586956746760) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 7674728328156437577760) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3187075) (lf 8191246178216592326704) (lf 1138823)) (node (lf 11611185285) (lf 9150566931048665137180) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300482) (lf 137998776573974) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9076870068535266164902) (lf 7305577262904345001996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139275) (lf 918834388870463542) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 1130514567479771162) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 6124994653782087483412) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046451145187332) (lf 85765799510040) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1414163272303001642) (lf 1026943867054456890) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12691792317210304249880) (lf 1130517868967493702) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 868376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 9150539935839179931724) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212065) (lf 765702099425329160) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195205) (lf 765702102512386084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 9059893259) (lf 127556906319946) (lf 1409392645)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 16845045768) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355929156955920744490) (lf 6272586616372495335436) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302667) (lf 954868679756480523) (lf 1302667) (lf 1302667)) (node (lf 4362477585) (lf 8412670160794827784246) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 1130494776941264932) (lf 14698586323) (lf 14698586323)) (node (lf 141303956300009) (lf 7231844334202947633172) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256632915856606773254) (lf 11543085080) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12886327454) (lf 9150503900445091135552) (lf 12886327454) (lf 12886327454)) (node (lf 9224371956933029675210) (lf 765688905285599240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 819740897981153308) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 1071947978161569800) (lf 15504023779) (lf 15504023779)) (node (lf 3260753) (lf 828755801064947750) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1237127) (lf 126452897726488) (lf 936857580050448454) (lf 1237127)) (node (lf 95669055742090) (lf 105564659515436) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854109071898083468) (lf 1130534357749841932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 738667310608580620) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473609) (lf 1117004867103031372) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 918839882200645690) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726246480931749908) (lf 1130517866820010022) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 882786896731209748) (lf 2105565) (lf 2105565))) (node (node (lf 50029859676187) (lf 12885426200) (lf 50029859676187) (lf 50029859676187)) (node (lf 141300197630113) (lf 136352327729216) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853205) (lf 882786895388639240) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 1044925284241145888) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454623) (lf 10469457948) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777987) (lf 1035944469642133588) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 12348751880) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277151) (lf 882796792335859750) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 1044957170749915178) (lf 155659)) (node (lf 12013854883) (lf 112160655638556) (lf 12013854883) (lf 12013854883)) (node (lf 127557309112518) (lf 9150612004428334268512) (lf 127557309112518) (lf 127557309112518)) (node (lf 135805324288199) (lf 130849266401288) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136196747268) (lf 954857684640038923) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 8486484153190006341676) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1130514567211335702) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 101164465717260) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 12282388631) (lf 1008922871206674490) (lf 12282388631) (lf 12282388631)) (node (lf 135254830006422) (lf 1130534360165761072) (lf 135254830006422) (lf 135254830006422)) (node (lf 3350935) (lf 738672808166719510) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 1008926169741606936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042021443) (lf 9150611991234194735176) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070879) (lf 882790193923571720) (lf 14967070879) (lf 14967070879)) (node (lf 3473723) (lf 891800693055733792) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3416479) (lf 127555160703024) (lf 1204363)) (node (lf 1026915284114751620) (lf 123155772080156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 137998775795720) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835915977) (lf 8191020978444014092300) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253963) (lf 12214919222) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 12214288438) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1130534358689366042) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 675621313871790100) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 954848888546885656) (lf 10537312389) (lf 10537312389)) (node (lf 1414162721943142426) (lf 126450951569466) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 1130517869235929162) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 6272613645666841002010) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 774704901707366428) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 119860458373196) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 891802890870751240) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 792723700276658212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 94560952975371) (lf 127558248497246) (lf 4630814725)) (node (lf 3288653833) (lf 981879282807029804) (lf 3288653833) (lf 3288653833)) (node (lf 121510062301381) (lf 1130484879725854732) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742797) (lf 7305604284502109274124) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433735) (lf 954873077803057163) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 8412697182392592056374) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 1130511269615927332) (lf 1728707) (lf 1728707)) (node (lf 136905708339384) (lf 1044923084412551188) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 819742003734659206) (lf 109955995090968) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223011888) (lf 116561118134336) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810525) (lf 891789696731021320) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 999900282681540634) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8265123246295321624660) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 93464394285064) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 1044931881713664038) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4899151881) (lf 1105944) (lf 127556637098054) (lf 4899151881)) (node (lf 26941055131685) (lf 900814490588217388) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130494775867523092) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 7453232280287582666764) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 1026926274868150330) (lf 12013838485) (lf 12013838485)) (node (lf 120960574963908) (lf 1130500274902138922) (lf 120960574963908) (lf 120960574963908)) (node (lf 210014640652382) (lf 891794095985967124) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738707987) (lf 1008916274136809496) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 918844282260521032) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 81369766199304) (lf 15101305037) (lf 15101305037)) (node (lf 3424553) (lf 7674593220167616217120) (lf 3424553) (lf 3424553))) (node (node (lf 123708011454609) (lf 8043645193033766928412) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070778040516) (lf 909834881834975240) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440993) (lf 1044943976341749798) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 101166881636400) (lf 548883)) (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 136354475212896) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 5682263784414951669772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479093893) (lf 1008900880973791243) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 1130534358420930582) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 882782498684698636) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1106026) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 14227767354) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 16845832280) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 6494019608349008805910) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 1026943867054456856) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 1117002666804592712) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 747685501624123400) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375425) (lf 127554086961184) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3539325) (lf 936856486981271620) (lf 1597587)) (node (lf 6912598055) (lf 126454307012636) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 137999849668616) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108541542600) (lf 6051207673089068548108) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 647199) (lf 9060565050) (lf 647199) (lf 647199)) (node (lf 1433767) (lf 9150485880549023481910) (lf 1433767) (lf 1433767)) (node (lf 941365585509941392) (lf 1130500274231050272) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 7231817312605183361044) (lf 2023655) (lf 2023655))) (node (node (lf 954848892909928580) (lf 85769020735512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 16643981370) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625000986) (lf 1130525566220091472) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 720660608680460314) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 7822194192156302082076) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 1008918473831350348) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564941984) (lf 127554354970632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342663) (lf 7674737337554715590692) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 9328607256) (lf 8191246189211708604484) (lf 11074183301)) (node (lf 58827026571307) (lf 94565114003500) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 6125039685380314759180) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695919) (lf 13422362635) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 1008906379203444790) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 1130534359360454692) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 7674593213570546450452) (lf 893021) (lf 893021))) (node (node (lf 18143619768329) (lf 7114014744) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526433) (lf 119859653066816) (lf 12953526433) (lf 12953526433)) (node (lf 6241869853) (lf 127552744161288) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 1044942876024799258) (lf 3391773) (lf 3391773))) (node (node (lf 53328528744465) (lf 900805692213379100) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736542807803314182) (lf 9150566961834990714964) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418382426180) (lf 891809487940616200) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342681) (lf 909828290939273254) (lf 3342681) (lf 3342681)))) (node (node (node (lf 221195) (lf 918820095219302428) (lf 1071967769371279434) (lf 221195)) (node (lf 90673421238059478307651620) (lf 8265060173910305767468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 7453250294686092181516) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 119856096428122) (lf 11879587985) (lf 11879587985)) (node (lf 101167016476820) (lf 954873077803057210) (lf 101167016476820) (lf 101167016476820)) (node (lf 120960574849172) (lf 1130514568553513002) (lf 120960574849172) (lf 120960574849172)) (node (lf 17249018081) (lf 1044949472692011028) (lf 17249018081) (lf 17249018081))) (node (node (lf 711654513434574986) (lf 1117002666804314136) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 8265096218100487585864) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 738672804676943880) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 828759099197227040) (lf 3244331) (lf 3244331))) (node (node (lf 8265006124671624773776) (lf 105563585773596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453641) (lf 9150593986731289870426) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062977070777794724) (lf 1071964470836232200) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391845) (lf 999890383050309670) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7674728336952530599984) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8265123215508996046876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 136354743648356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394310) (lf 6272559594774731063308) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7526974222789667537028) (lf 11543863340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1130496975293464602) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958565) (lf 909804096448970764) (lf 958565) (lf 958565))) (node (node (lf 10182728842672787832836) (lf 16644104312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711688377) (lf 1035947767908483130) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 1130512371275055172) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 999900282413105174) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 1117015860944044056) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 8412670172889455689804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 891800691847462920) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 3441023) (lf 936857586492899398) (lf 872488965)) (node (lf 127005875298467) (lf 819749694074175532) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 138001863180296) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030211084331) (lf 7453160222693544607756) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 1138746) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 8412634131997808754742) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 1130517866417356832) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 693635712381304852) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84022336846697872777953286) (lf 864785690750451736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953510047) (lf 8043699256020504772672) (lf 12953510047) (lf 12953510047)) (node (lf 122610245066955) (lf 693631310173929480) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 828755800259641370) (lf 3326229) (lf 3326229))) (node (node (lf 1319071) (lf 8486276978811053899804) (lf 1319071) (lf 1319071)) (node (lf 125907840311429) (lf 1026932872340865100) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 891803990382395400) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 127554355396644) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 119855827861528) (lf 1044949475913236548) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7822284272944942678060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307430383788) (lf 7453205258689818394636) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731789) (lf 1008918476045942860) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 138001058676774) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105595) (lf 1044931880505704468) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233365) (lf 981890277923356696) (lf 48930482233365) (lf 48930482233365)) (node (lf 17248559265) (lf 9150593972437638709312) (lf 17248559265) (lf 17248559265)) (node (lf 6241820749) (lf 738671705165299720) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 6125057710773940551712) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919820304) (lf 1008892084880883740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007083520195) (lf 123159530176596) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134604257418382180388) (lf 107764488110088) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490139) (lf 127555698212902) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1269899) (lf 10469212171) (lf 127557308186704) (lf 1269899)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1130491477466808342) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759362289702) (lf 981896874993221690) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577716423) (lf 101166881873968) (lf 16577716423) (lf 16577716423)) (node (lf 3187075) (lf 6125039690877872898070) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 13690830872) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 9150539933640156676168) (lf 13624729795) (lf 13624729795)) (node (lf 6510338079) (lf 882787994900283400) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 9150612001129799385178) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012121219142) (lf 999907975236206600) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 828759099868315690) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 882798991359115306) (lf 286725)) (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 1117012562409242714) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726957799) (lf 127557308121096) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 864785690750451723) (lf 1071984269562069086) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 138001058545686) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 882806691430170636) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 13690830906) (lf 101717107859607) (lf 101717107859607)) (node (lf 122059885166742) (lf 1130517867491098672) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260675) (lf 1044923084546768918) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 116555346771992) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 123158724870216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 127553415331848) (lf 15101321423) (lf 15101321423)) (node (lf 3359035) (lf 882793493800976416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3219847) (lf 1044943977012838448) (lf 1204359)) (node (lf 15369347237) (lf 8412724189696705167388) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 137999045009434) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 7453151215494289850380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 900819985864540214) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1130517866014703642) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 6493929535256949604372) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 864776894657298456) (lf 10537312403) (lf 10537312403)) (node (lf 1414163272303001626) (lf 15033172026) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12691900403601361141784) (lf 138001997561926) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260685) (lf 936831191771381782) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 136347495776280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 8265123241897275113548) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490641) (lf 792723697592205320) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 1044928583044513828) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 94567060045835) (lf 114361558040656) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 900814488306401324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 138003608223752) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164155175485482) (lf 6493947545257412608012) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 105562445267008) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 8486457137089800208438) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1130496975964553252) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477928) (lf 7305631310497920057364) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10671546515) (lf 1116987273641295896) (lf 10671546515) (lf 10671546515)) (node (lf 105565331505310) (lf 8043735284817523802176) (lf 105565331505310) (lf 105565331505310)) (node (lf 9224371956933029675162) (lf 792710503452475400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 1044931880908357658) (lf 3293463) (lf 3293463))) (node (node (lf 1302679) (lf 7379517370382741323804) (lf 1302679) (lf 1302679)) (node (lf 8412670170696942895236) (lf 13691076684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 792726996127137800) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 828759099599880230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 7113736199) (lf 8191291226307494019142) (lf 1368199)) (node (lf 94569476931722) (lf 9150449846254446313516) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 1130485979774369812) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 1044925282898968588) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 1008922873824018516) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 954868679756480570) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 137999850078246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 8191237155624174780436) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 918844280247222296) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027619828400288) (lf 7822338331533634011208) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832853197) (lf 891794094777597960) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 6494001599448057430048) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 1116978477548388380) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 126458065109076) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132901) (lf 15570763784) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 882806693846089776) (lf 286731)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 127557309112516) (lf 126458870415456) (lf 127557309112516) (lf 127557309112516)) (node (lf 135805324288167) (lf 127558247759880) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 981879282806915079) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 981879283881033772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1130517865746268182) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 127555697999884) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 126453166194790) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1026937269984591930) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 138001998348358) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3449251) (lf 1044925283570057238) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 119853881704472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 126457259802696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708908190) (lf 891797393312530440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 1044943975939096608) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1071984266475061296) (lf 1335435)) (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 137999044263944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899593) (lf 1044916486805815308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385035) (lf 12214255627) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 864791191127326774) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1130493677161185312) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 1044917586854330388) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 981870486713761816) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575931) (lf 15435874362) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905947) (lf 138002265997386) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 7231844337501482516506) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 9150566957436944203852) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345375905) (lf 909817289648668680) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227975) (lf 1044931881579446308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 100064618266648) (lf 130857454469230) (lf 10000375941)) (node (lf 3288637449) (lf 1008900880973905964) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 1130485979237498892) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742765) (lf 7453178237092054122508) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695879) (lf 1008916274136809483) (lf 1695879) (lf 1695879)) (node (lf 105564995961004) (lf 119858981978166) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728659) (lf 1130512369127571492) (lf 1728659) (lf 1728659)) (node (lf 140754200363192) (lf 7674584206371291693076) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 18143619768341) (lf 116553870163992) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223011872) (lf 8265123235300205346880) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510321755) (lf 909804095508938760) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 127555698114586) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 8264961085922410414108) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 8412697198885266473044) (lf 56630151028807) (lf 56630151028807)) (node (lf 1035953273856082082) (lf 127554757672968) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 8781442903887011250214) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760533807327459983364) (lf 196619) (lf 1071965570348023878) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130496974890811412) (lf 7449747535) (lf 7449747535)) (node (lf 16040706222) (lf 747674509863337996) (lf 16040706222) (lf 16040706222))) (node (node (lf 10805715085) (lf 1117009264881107028) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 105560230330426) (lf 12416491669) (lf 12416491669)) (node (lf 120960574963860) (lf 138001058709546) (lf 120960574963860) (lf 120960574963860)) (node (lf 25636552814) (lf 8191246162823429537812) (lf 25636552814) (lf 25636552814))) (node (node (lf 85232590831888008332066826) (lf 1026930672914726936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 112163608428616) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 999880487445102600) (lf 15101304989) (lf 15101304989)) (node (lf 3522857) (lf 1044926383752790048) (lf 3522857) (lf 3522857))) (node (node (lf 864779649745649808) (lf 8265006121918684200988) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964805) (lf 8412724223781565628506) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062977070778040484) (lf 936856480001851400) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490145) (lf 1044946175365038118) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 127555698294832) (lf 548899)) (node (lf 1351717) (lf 954848890023739420) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 126459138850916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 5903624713299868942348) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 9150593961442522431532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 1130491477735243802) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7453376395475658784780) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 868363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1117009263874179130) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 138003608961118) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 1035951066443415576) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412128261) (lf 136352864600136) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690018337) (lf 792721498568917000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 1044957170078826528) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3359103) (lf 107764488273988) (lf 1597603)) (node (lf 6912663591) (lf 10469851164) (lf 6912663591) (lf 6912663591)) (node (lf 51132458688581) (lf 138000118136840) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117020816129425608) (lf 6272568601973985820684) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647215) (lf 9329000506) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 7822338321638029361206) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 138001058627616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781943) (lf 7305604288900155785236) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 7822320312737077985344) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955624935450) (lf 1130534362313244752) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 828753601236353050) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 123158993305676) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 765703198936973320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162443) (lf 891802892078989348) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 105557411430411) (lf 1044943978355015748) (lf 13221666949)) (node (lf 58827831877675) (lf 11543199788) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1130496974353940492) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 6272613637970259607564) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581133446) (lf 13422911560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 123157516910646) (lf 105564995944592) (lf 105564995944592)) (node (lf 51132995625029) (lf 1130496976098770982) (lf 51132995625029) (lf 51132995625029)) (node (lf 892989) (lf 8191102047635353419796) (lf 892989) (lf 892989))) (node (node (lf 48930482233367) (lf 475160) (lf 48930482233367) (lf 48930482233367)) (node (lf 17248559289) (lf 8412724209487914467392) (lf 17248559289) (lf 17248559289)) (node (lf 6510321749) (lf 675621309442588680) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 891797394520850458) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 918820090991296540) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 8412724220483030745172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382426148) (lf 936845484885409800) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359067) (lf 936849888703545382) (lf 3359067) (lf 3359067)))) (node (node (node (lf 352267) (lf 981870490002604060) (lf 1044957172897398858) (lf 352267)) (node (lf 90673421238059478307651596) (lf 8412634126500250615852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 1130525562193559572) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 765688908372852748) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 14630469643) (lf 14027071633) (lf 14027071633)) (node (lf 11946721428) (lf 981894675969933370) (lf 11946721428) (lf 11946721428)) (node (lf 14967005383) (lf 1130517867088445482) (lf 14967005383) (lf 14967005383)) (node (lf 17249018049) (lf 127553281654804) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043492070650799079562) (lf 981896874993221656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 8412670170690432434248) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 747680004065902600) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 7305703374689027883040) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880453079184) (lf 9150449837458353291292) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964745) (lf 8486529214475047567450) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 909835981346619400) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 127554489614374) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 882802289893998640) (lf 1204357)) (node (lf 11611185315) (lf 8412697168098940895260) (lf 11611185315) (lf 11611185315)) (node (lf 113813212455107) (lf 15435907174) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266394278) (lf 6493920523659648335884) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1130500273828397082) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 8781559983183671934988) (lf 958549) (lf 958549))) (node (node (lf 83418980732527781374738436) (lf 16643981323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 119853881704506) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 1130517868833275972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 127555698081814) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 125351439925272) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 8486457149184428113996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517664) (lf 936836688792256520) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522881) (lf 747687704002871332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 108863999901766) (lf 1409359877)) (node (lf 819750800901554310) (lf 7527091331768779194412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 138001997414408) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 675616915825278988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 136348770959418) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 918834386655871030) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 137999447425056) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 6125039689778361270292) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256524826167014998022) (lf 900814488306286616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565331505310) (lf 8265060184905422045248) (lf 105565331505310) (lf 105565331505310)) (node (lf 122610245066907) (lf 720652908340805640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7231889373497756303386) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 774704904928591900) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 125358016593996) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 936839987327189000) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 1071946878650351652) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 119856096296984) (lf 999906875724726340) (lf 188423)) (node (lf 90068884532267570048622602) (lf 8265006130714777223212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707800064226900869260) (lf 1130514566540247052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 13690830855) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 12214681654) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 1130511269750145062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056429) (lf 101165002588180) (lf 2056429) (lf 2056429))) (node (node (lf 48929945329673) (lf 1008911876090232856) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288670369) (lf 1026926275271098432) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820701) (lf 747678904554258440) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 6493992592248802672672) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919787536) (lf 1026906483658801180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893181639) (lf 9150593983432754987092) (lf 13893181639) (lf 13893181639)) (node (lf 128108474425541) (lf 108863999754248) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162463) (lf 1071957877524906022) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1400971) (lf 10470121500) (lf 1044957173300052048) (lf 1400971)) (node (lf 130304007577771) (lf 9150503889449974857772) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 1130493676490096662) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 7305703363693911605260) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362289686) (lf 1008918473160097850) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14966907031) (lf 138001058758704) (lf 14966907031) (lf 14966907031)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1117004865827602456) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 8412697192288196706376) (lf 14161600707) (lf 14161600707)) (node (lf 6376087583) (lf 891795194289242120) (lf 6376087583) (lf 6376087583)) (node (lf 3359031) (lf 101165807894560) (lf 3359031) (lf 3359031))) (node (node (lf 3422855203) (lf 9150485866255372320796) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852041) (lf 1035947768177016922) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012121219110) (lf 127556636950536) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 792726998811541546) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p37487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbec1a043438f7a223c1438d0d0686019c15a8203229208fa632c19323251ef63de80c523091ef6632888f2352467c66180dd055601cc8d58cfb0f7a461406581cb038e070c69c8c95195a06048b78155189545be080805f22ca45bc8c080b9054233ac11f82fb027a1cfc3a086fd0e021d6c3a681db0af205ba8c2c88f23520aac8c247bd911e46a415587bd230b46141a247bd98ca223c8d4919f198600cc8bf8cad030246ac67d86df052a080c67582a100c200dc06e916f00e61b4406981cb038e10bc69c8c951a66459408085310f7946b6413874ca357319444791a9233e330c06e916f055601cc13586d104f609a466a8033006e011c8bf8cad0302021c39086fd0e9646ac1a280d30396071c2178d39192a34cc080853102dd46ae447918523531b7c1498297234f01fc15891a5840a09a28d1c8250f5546862358063036a02e439787050f5e0f423dec16f01721d34384c8270e59002e0b7874d0ea21c04384872d0f7a02e40058416a33f06f415583590689223e4478d1aa33b1d4440587bca3371d6c0ed51818202017c8c05199868a035c1a58467232f07648cac0b922d21d6a8c9c6d1232301f40bc518f8d221a140328067062a45828c6c0bf0599462e0de83550689462608091878172460639787050e8604fa8bfc1c3229d45c6082814ca28b1d14405876898f31cfc4128716911f451463c8317111e45dc67d86e1068a02fc06281c3037a0b34686826d04de335463282ef00a2068c04d514598f20c048a24c79911e45dc67d86e10682457c1a5835506a6330c686916f01d209b41378cd518ca0bbc03d8051013631e40be81a31896070c8a7815b007e03ec0ec9147823a34863ae8893904e1ce2447c88f1126346c18b91470691224e44791470689223e8c086d11126223c8b8917719f61a3c34280bf0396071c0e181bd1a72325465681011a4245fa8c2c3531a3545de03f9176a307110c21550ef810243ba3b5c70b0ed54606368868f0d0a072c0e381c31a7232b4298917f9a6645f6884850ea2f720ec402c82d100945e6181814ca2d71b448b55177856209928b8d16f198645c465681b3192a346c8bac30322e70d541a05171a2de330c0d580ad014e1b4403e817902f606440be819301f6043463c8c65192a011404387250e0a1cec08e8151189545be0d586d1035a06bc6568c9522db01f48b5c10d02f545a6412872a9a4332b4661916922ca01d437086d10a622a3c5268259136e05bc0d281a30e9a1d44027809f0e021c24218872d0f7a105c05c836d01d634842288d36a2d305f40bf818118f231948b3c04f01354596368847708e6458e69591091a65458606580cd0691457e05f915d81820d228adc067056a4566101823ea2af019c15a8203048145561b38344a2a71a8c37790990d794546370868f076613b28a7c6d1229b01f40bd509b8d46426a8a5c68f0d0a0fa42458508a2930c0468d5147856a45161558d0d068733ac1268c4a86830d0c0688340a287034c1a24785875a1c4e2b884ec841f1c4c3c2420d841a083c34c5141845e0bf289fc62d0d8d1b0627087cd0d821c463888820a27b156c0e8859e831705a40c5513b902e1c5638a883722731a8c378470f90361c3c3cc834ca26f0b7c17951358d660c6436551338d661bdc18d86caa26319e4378512f8f3a0d3a896c207007144ae38a8794a2530814028822ca247130c89151278d561bc2892c4c30ae6448e09884ee8eff20e43bf51218f9220b43f5511f8ace1ba23abc7570f9720743e547dd8fba1fc43c747d790721f5a88ec1eb0b75446e387878305fd446634c9117806600d42e75115855e098a889c6f50d8d1fb635e859d0977206c40e87ec896312c406184baa22317b437384eca21f1aac17e510d803e00d41e1510b8ad606f40f850cf86fa433a884c081090a0df421751078dea18ea882c0bf0186163a881c0c301a607c2880c3f31bfd43fe03486b507d100060048005000211ac1f983d1027e43f63d890fb90161d1287cc3e90c1b180c3068698a1ef06fc2c750f58192033c01c50f38db61fdc40e882e840f081c10486988a0f1ad42838069090a0fa2878c081188e43be243842ea1db1ac436350eb891e035a874c56d08c1439e34386930a111b3e37b86cea1cb1abc36650e388d21272864c52d218243223efc8250fbd43860828134a1bf15b423241f9817a032c0fa41f383f202fc0f950dd8cb61ba286dc5a921b3120425c50d781ea0d7c16a50d589321eac869c8250f7d43461568670a19f020424284268a1b14343448506a19b16bc2d686e8a197169c2d186e8a19331042988c46a18f06fc0f781f10df2169437450c58a12141c35a90c2a17b02041bb90bca18711fc034840106ea0fa2860c1bf0b5242fe240858ea17b10f423e8426a17713342678697216e0bc285cc6db069a20ac4168796a16f08ac1118038a16b15d437450b3907220a2858c69b0d7e175c857c8190feb20b43fa50ad84ea1b6c3bd880f106142ae34790a98cb6429e2b686e8a14b1a5c09682f2a147153c29a50a1821604540d1509f894e12bc06b509d8d361a8c313865f21371afc3779099902e425e41c8836a12b04540bb50938d361a9c3605091866e0ce4532508f93ea0cd44e0508d898e132401c508b85b60cbc192424784160abc1235089846e094235ec69b0d79) (ReplayFast.packedGroup 6 0x47b28dad1bd194a3234620810101ca1cca37ec6d1015602c4237847508f611e490192050dfa1c846378d2d218234c2637c6d1085647c4218803d01110b0e1aa834105f6462c15880d5018e018414f86d10586104421791f7006a45fc8de80b90e5e1c143b3824d186e480c10085f904710b0e161824d18810b0e1aa834105f6462c15881bd23de018414f807918de31948da863f058647b61268c2d185e040439942c38da203948dd8c2f21920b0c54751b5990632bc8f691b498df01e4030829f242202e4396872f0e021c143b987432426320c65791b5032231ba909c079053e080431f824d04ba09bc6144c6f990631bc61b81510279484607280df1851481e124824d186547be0e3830322ea0d041a4834b056247bc66691bd240d483e1268c36a41b1d7c38dc8150e35481e9038ccd24130934617520780ca053408292050dfa1d6c9059207049a30aa903d209240d482e1268c30a413056c0ae8c44a40f0934618817f03b14816030829f0e5602e423a8479049a480e3688c41221230fa43cc343053e002c90291c7240601940e3830322ea0d041a4834b018e03541588cd7029a333464d8cb1035a47f437086d1006a04142178c6d0346338c0bf863f10f2288405c85310e5633a437e858f0eb616440ee52038016471c90283430da2320490181ab035e06cc6588c9b231601f48a78c6501aa0ac401a91a918aa335c217826f19c618fc55051c780e201d403b8c9b19ae070c8e3520581ca30d2901c00b190247d402f834323fa0a7c05c872f0e0a1d0c9018cb106aa0d0417d8732a407480c0aa8c34a40747d4900c05f027d47fe0aa81d8a3fb1b4423a847923f7338c8848ce08e67017c39951f581f604048fa51f990721e1a8fbc0e501be46ec8c18c28a3eb45fc64d51f381a60d228f8c6d1010244242158c5d088634928f7c0e901ca30c28dac079236a1cca8f6d17701ca30da8f5c1af0366325a8f4c6910d0a06f48c583150691479e67185f91a451c8e4138722a1671a0c36d90b3102120de37886db216620da8f2cd2509fe34d2864d0c91861478e028809aa3c307ac1b351cda39a307a8efc1ad030202e404491dd8e56209439051db8da2300459781691469460e23e9182a3b311d423c8d228e1b1ed405c870d0e69475e38291d58e5e02e28e9c8150f5d47462fc91c8a30701ec3689182a39f06640f751cd84ae2cba8e5c6dd0d221a1418a8367068147261b783d8a38f453c15891c5806609a28e1c2b104d146ce17d91b3068147066328cb4a2d706b40d78c9f22d632128d9c35519fd46ae368847508f2455668291091a05333603e916a998f2a7c3308aa0912f268c33089a48e174424694400b801646a48bb83430e16225c6774caf81f604048bf8c9c912f0d0c005870b056a1b7403b8caf112e0d9c1a0834505f60c440d581cb0386333244bccaf0686002c38591a9056a06f41a2834905f60c4462d8c8700ce331c0d98101112d0b1e163846f1885225e02f80df04de0a8c03b889722aa035c2338732a2ab1b4406181ed0b1e345c54885791529225e04088970c7e3442663c6911942464c0c882f2995f0d0c005870b19fd1ef6040847d01ad1c2e8d49177056a019c37086d10602462c1a4823f018a034c0d581cb038600dc0fd8203034a10bc38587bd196a327c62c8cc919da342468281810a6209c44db47bd80be1ef46638caf04da09bc6294cc780be46cc66847bd8dc206943688c57198e32746598cf519f209cc0c08531136d1c2e0e380c522ee4554641400b856a019c00582030f7a0ad41a186dd0e1606ac0e581c7038606f41b3834105f646aa8dcd1b901711df63be80b8a35f20543a151ab80f646ac8d78cfea3731d0c40a872ea35f46f4666cc871876017c14f80e5196e32848d7815502021df639890fb02791c2e15a8ccd0016080c03d91ab00ce0d0c36e83450692035c1a58367062231948dc826b237a09048e08cff1a3218443858c868e6702e439787050e860512385c05f08ce1a3c34282c70902143a163c29f237602e439982c70e161df28e0cc8703663282654d1bf195206dc63d51bf836606d464951bd80ea01dc64e51bb81da039462151b98d2246c417951b7993e06cc64251b5993a06cc64151b180f606648b34d1b904a1cfa005c00b056a019c3488d1b047d462602f9188a2d302e48b48716a35f321c68b805f08f602e28cec2b500ce1ef6180823e80171b7c15a807b23560a441a186d1004200cc01b917f236202fc06981ab039606f404f809b085e10c40be800b038e1ef2005c03322fe07ec36f82b523560a4403b82a3235e017c00591b3193e3424682810108f614c431f841b233a05ba3a8c80b0ea146ce127826d188232be15180770da211d431f8a8f04ba1dcc380872d017203a464b85311981002e6648c99195e334c668810101d2002a8d8c2b506920c046658cff049e30ea8d7c6df056a46ac148915506920c041888c86a2ab00cc8bf80370da2034c0e581c7085e321463f8c7b191a324c136863f0a622a3a3dec7bd1905346e18082f0999b1b7405f80ef22a9223e6668c3307e2333a3deccb319da327467c8cf501d20a7c03a8101001711ec298800a86871b7c44787bd00f60d0c62582b51a360a448d5c20b04d1346e6258d1b230b0d4c180834098970d0c66a8ceb0496312a8b7c34b2293)) (q (ReplayFast.packedGroup 6 0x99a648c20323392abe6488aaea467017406d923298e705446395233810e01bc918c71b0e4948b6080813c90cf019c43351618386252615583448cf701dc12d4179929205e433d81b918ca488a655c69b19551e6608381a882f32524666807d05861b4434887990cf606e40bc819105e6458418c89a7245a2a8a40dc33505820d423ccc69b1292333403e82c30da219ec0e681b902f206448b08cab103620743cc9231245a25544b18331069d48b6916919f18e20544642523194aa298c917c32f069d48b61608b62a43f0cbc1a65207854e09a233dc2c30cf60c5c903521990761e264168788a413017407181af03b204f48d7875e98d701f436881790dc2453c08381a901063334635520790d22522635d20718ce056c63e467b9292333416186910d0a19ec18a81c3056a0d1233dc949058631ac4aa8963065e19ec1a682bb049a0c644d3869b2136197c43c467b8da2263c4aa86e10dba1e5c3cf882d0f421e2442183270cf61bc42bb85790b6a2662635cccd18d6056c0aa921e98d7333463e815122ce31aa4a4c949185d31a607a82d4984f1f1c3c987289293309c63482c319420c0464d824b1291326664c920381e20a1c16651e380f603c414391e2a32f467c64f4c27994230bc9018c99232e309c1618319241225544b189a7065e0c0464d824d069a32ac90bd2250f31482608c86e102a2056c63d8c9703760c1c64d824d193e03d40f781a7050e0b5a901c1190d2247ae10b82f6a32f04648b082c2a2d7082c1578268a2c31a4418b82f2a2b30aa411f4cbf8d7e325636d8819105a20aa648cc9118fa05846164c9182b2055c6184aaf992232fc0aa8c4492930bbc64c48b5855a1c52454c66f19291b0634d84bf0a36154436047118e221f32433c2a922b10b0e16192188aff0d4c1a042c3858622d42bf8341245a25522bfc2c3155622d445b834112aa48cc91742c38dc21b44914857f11522abc455921906aa0d4c4338ccd22ce070c1a48179057206a404189492462481c61881af029e0b0c6b04867955e0d4c1aa8c9722c20ad415c8867244145868dd8c7b242e2522655c6a30d7d15fe1a0857f243121a6348920290cf482464f457f863a32ac17786ab24521b441aa916106a647ac03e81c3246605e41a489a710ce21a44c7817d05320ae434d83430afe32d48b58c392356038c8cb522190f233628f5c2ef05b61b8491781a3193e24d419983270f1630bc40e824d0f060bf2655c69105e20bdc08c923506aa459c8b08353244247ac64c8c9f04920b0c64d8cab0572182c1225235863e0c741a047d9905a1f62919cccd0dc21b441aa8353038605e41a481a90572020c918813b240e0b0c61c523198fa48840ad8c2ca45f31a41aa8c9702b630ba916c11922ce0d549109217192d48663489218a4571a143478508a4530d2c1a052278aee1422851d1312145489640e881aa447467c8d45221a43e071c6668303029a0414634521f98f6459c633521d990e486e6668ca08f9320b43e4521985e6459c650512b86a632823c3c34d22561e1a90bc155185d484e03e9212a42b070c1a4521384ce099401980d1229d48460dc8c64a41f46c41b34ccd83823332905c2db064d46c607791b0a40f05540a88c6b18ca3132902c2b90e2b120c337457f85761afc16188170afe1c5239cc739104e1c62901d16705e5473664e863f19490b1e15d91cd00160b1c90151cd858e4734901ccdd049a30ea8e6c2b9239a0d24188866b0c3247dc8fdc68f0d0a143a8fbc48f0cdd473615c82c705761a1434780d3038e072c0de8673239a472a8f8c48301ad32be14d829d19ad31b6247858e8ee3017c67c8caf036e0512163c2bb0ee221e41638c6d23e20c0461a824f05de33128f8c771057621e4864c2b921920d228f6c47708e647ea636c2b92376462c342868f18da019c1808349048a072c8e6c6190a1d31b637081a3190232c464d8c6d029e05fc49151bb838e0c0c1a442c7857621e415c81c3058d46d61278cc4a2f30ae43375167820e45fa878c0bf018a459a5a9c065038e45e23b8c77105722d4c864c0d30cdd2d4e3b882b9058d2a3e65d81af19191dc638280ad03560a7403091770da21dc45478a55049a481c0b5857f186e31246178201229e0974019801f006a03ec0838775045a43c461588150bd231043818c3d06da012c00c47718e0a06ac1a1917716a6331c864917500fa1dc406a82c7858e0d228bad1eb18f606b463e50c98e0a2d4c0d58ccd241206b49054cc7835632cc0d681af193a33346414b538e0a0d0c8bb91752316031c06a920f0ee318fc12681ab0da230b462081b3085e30bc01a914e8e0b0aec1614701904a1dc2163c31706890b0e1a18879049a0b0c23a847924050b0e1a1887923de0b0c1268c2d01d2018414f800b16a630dc03b80b90e5a1cbc38087050ee61d9c163829f198e4324620863f134a055c62250c98da21a3434284112212480c31385f92399331e10080770da21a34342825d0c7e31048848627198d0b1e100807700c20a7c13591a904ba18fc6209203230617e4163916f04712d4e03f82b104ca46a414092068dfb1b4467a910919e50b0e43c8343241647bc14f86d1037a462c1aa80c1018e0354158834103de0bec0be86fd058646a404c8c65085646d48f680e5237630dc61790c90c7e0b145a951eda37a) (q (ReplayFast.packedGroup 6 0x46140e383430386060c91b91bd0356017405c872d104e1ee412d86d10e6a1dcc8848c63002a040420e8c8c98c732dc0e18183246e46f40d5805d01721cbc40a874319a51dce6758d0e8e6b060c91b8cee8dfb1cd405c425b837a096a12fcc930a62323212dc1cb19d6070c0c19237237a06ac02e86fd1152071c6318343054602e4395872f104a20543ad874304b6097c6498cf11981097e0c1923719d61bf40e181c718c60d0c15188a9237a06ac36885310ee6442465d825f19191dce67581c3030648dc8de81ab1972322c12fc1552311096e0e18183246e46f467588a90356017437e8c6306860a8c05c872d104e1dcc368817d02d2096c12f8d2884b705a40be81c3030648dc8de876919d622a40d5805d0dfa071c6318343054602e439788150e861ebc39688270ee61b442988c77221232ec0bf818118ea317c8f1825b21e131de0b381ab197233146454c638ed2060c8c28ceb01a603449288d0e9153034c06886d10cde45946948d391151097e660910902fe06046988c7718c618fc878826b04bd347636891628dfb1bf42988cf899e305540ec916f245933ae0e581c719ab0f348fd4cd3998a321a12dc26b0386060c91b91bd04b6097c0fe8cd50c7e493a662c05d02aa04fa64cc0bf01a20b42644c183246e070c63fc179239a32b220ec63f083931ee17d823e98df16648694c67a30a345a627c71b0f8530961d485f29153442469847698306034c068866f00151d360aa92088e7f0554916470ba3b234ac2388d328dd71cac05c4183838e060a1b9c70b1a610dc6102824b19a50c8e1258cc88643326c1268c9e83071cfc06880c51902060c6418269040a092c63f41838e7e034c06888a90e7e320415081cb1926491c3b481c318f601d461281ab01a201743688c4f191a14c431f8b1f0dd60c8419191e918fa038c05c872d104e1d343b987b904ba106c20e8655002a0dc41b990b3030605ba627c769038631ec03a81ab01a6031402e86d1221210ac2178c8b086200d4011836906ee17e4644804307e20f4c3d587ad0f5e209441388150f461bfc397839b003202e426a80ff01c6036c6338c7d189e066409a476981a203140fd820104d2320a39fc0d1026e1cfc3b491e9017e03441268cb7247e32d243cc13109e5204e41688130d051da639f8cb101a204dc8f4473f8e7e1da443c8c6f05f615fc66e4c6f90f21cfc3b481cb19d247b48fa91c70386326c0aa80e30356034c068805d245a48243a2818110163154398923d0172335c1518cea90f31cfc3b481cd026e034c0688cd9239619bc43c47698396038c0e181ab01a6031402e86d10ed231bc64c875f0ec2205440587030e861cc4662824d046608c464f8d0900ea040405c801908e60da49224cc582aa06ac02e8005027d3266637876902aa038c0d581df19321d1440587310396038c0e181ab00ba09341198c9f1a1201d42cc80b91a0e46ac9028d0c993306ac0aa8c6f038601741268c9f020204fa637c76905f6072c2bf8d1718de092c6654c6f8386328403a815501c606ac06980c500ba467491a8cef03b2460415087610172202c236847308ee1c9c6378d108ed3070c1268769193e32841a98d1c8ed306ac126815501c6017403a8101245a48243a2817d0302202c68e87310ed2092c64c835318b6478c665488f81a60344337473f869645241a5815501c6070c0d580bf01a201744478d1d193601d4916873f0e8a209440587210e62347c05c9203198a01041278cd919ba0b34920826b19e23152901c1c3193601d41a580e3017e034415f8cd923c60b3462a826b007a33c268fd1ed24a534760e180bf01a2093468e82d5193d34760d5824d02aa038c02e8075245a1d1440587310ed249241258c9899e306040434c998356034c0688cc904020a8405c8239235617dc3398d0c911f0d2c0e681c30dc2069492a8c9900ea1b840e681c3034a01740aa81ab193248b4125824d0e8620543a7810102fa223c0b7853119e2072c6844cf181a2480c0e58cd29933070c068824d04963262447c15503560174447880b0e8a050a447c1cd02aa038c09b871d19e2223a64ccc99193d33c639886e1039a070c0d280e30356034c06880c500ba1b440219257221210ac8c184490132347468f826508d633c415080b8a4af01040688cd1049a495a447c6e1038606940d180d100ba01bc126824b111e334492bd2031a09223e06980d1018a1b44884842b0892223c90182ef2395495637081cd038606940be815501c606ac06980c500ba1b4464d8075020248b439f8743104a205438b874f02de495467191090856460c2248ce119ca337c1fa804300dd49562989253839633a28bec6d10d0a1a3c03b807922fa33d269cc0d301a211c423a8d291a72494630c867299d719bc67551ed8da247b2927c0d3018a01743688cd1221210bc667836906ee223c1e8524d8b32127a8b2c47b22c9492e02e81550285492605f80d105a9491e368847308ee32348848c8aa42b0aac90a51a5a35e1d3a384c01901721c2437f4d1582c23452664ccc919da01fc8d2519d840a4672922c42f1a091e9e40a87a6a48704145a947b58f261ed2920c29901e248fe1a982d4a47b01ec13e8264a4770ab433751dda3ba02e2869c0b9093e434c39552398e72047291bc07f22d548d60be818123c6316a8cec07f04f6) (ReplayFast.packedGroup 6 0x1d40c1805d02d602e439788150ece458c8df416784b6123c0b3800b04b6123c0b3825f8686121c24584670d1a1a14313825f02d64684597425f84be1cd614f82a519b1059e0b3872da46e1cd20b3c25b091e0d0c243848b0902119c03a805d0d1a1a14313872d199e31540b3837119ae467c15291d1198e1c320b3c167233e06b46284c558dc21b7c041843508c22c143308b028e5b119c06a8075030605ac0b491f50e5a059c1b8834506a633ba0b3c25b091e0d0c243846718ae059c62a51f584b6123c1a1848708ce33d46718167854a059a396c03d06de10d40448725102a1ebc39651ed80ce0aa406b4d098da231848608c5099870f34368868d0d0a48ec31391ed218232ec6618cb10c7e34228f6cd2d1a6e18fc68b51db8da232d48608d06a3b31b448ec90c119660dc462851d998c20dc467b4d17879a1a343428d1719c9475e1fd8498a38f0204368842f06ee00ac21586df055233ac06b80f121bd467615b92509a7348340ef4d2f87ee34ba668c0c301aa0b42667d1e7165d314e2478c668e5b01741fa83d0827f017467084ff1902040409f815919cd097e69c807500ba02e439788150f5e0dbc12f83d107ee339a12fc36f00ba02e439788150f5e471a0b3c07f00ea017405c825b03060a9c8ce837104ca09a4135802903f6059c396825f1a451cb637086d10dba122c2c780d701f203d42dd425f8e5a209c37f872b104a1c8403a805d199e3174020825e82cf01d402e80b90e5a209c37f872b104a1c8462980410496338c62a836f02cd314e39688270dfe1cac412872100ea01746688c5306de00f40b3c167010d474602e91d0a38f17e41ec4c67856e19ba209c41318cd46863308b309a2f189c684c5f916590dc6153923c84b70dc412d8d0918cf33a4633800a9a13096c209c4130ee3060c1558d170689104e1268d0884bf34a4043841302cf059c00c425b86e2060c12f877104b6038c07382b52376002a12dc3710ee2002c1b8916500ea06d412d825f0ee20d0c151805d01721cbc40a87af0e5620943df8183055233ac8eb91851a2534ce06182d48ee3097c3b891a101ca039c1558d32a3430dc412f87710686020436880d5085e0ddc1b48299221206d403a82ab216646842fc8cde8ee3097c0c1877101c603940738d33237733ac8cf8cbc8ee3096c1b8834305461b4412f910922ca06d403a805d01721cac3978825102a1efc8e387712165337e9108cdc8ee31d9c3d7808103061b442bc8771237642f423e842b085e00ac1b480d719be12b43308c12a38f0dc48b28075036a096c1a182a300ba02e439788150ece1ebc39588250f7e1b4412f9109030633ac8e391d78da244240c18771239b0d141a98d0ea38f46ec69251bf830633ee67d8344a37b0bec1a44ceb81021b4467551bb8546060c02e8ce522c708042fc834905f608e2675c47d01f233ac217477180ba0fd404086d10af20f4424c8369086210b212dc6d104be44240c186850d1e096c15a876986920c44287425b8ee20ac43b883710686097c0c1825b0ed20a7c152834519b233ee1a98cdc8ed31b440408269006e10b4218842f08fa0814132826b0d0a4424346862722ca06d403a805d01721cac41287210f7e34a43b480990af2476c24e8ce50bf234923b8c25f06e245940da807500ba33ec66b82a522c6096c8eb8770a2c70aac8c047718e86060c1a482fb0ee2320c8dd8cee9a6734048c18d0684b702040c180d901ca036c073825b04d200a406b847d1a0e48f46304d29807a022a3b4cc550496314a12fc53104be0ad41558d3884bf0dc42988d330ed233d41519165036a01d402e825f017233c607180e519e232ea12fc3710a6206d40c1805d0e5e20543a18349068a0bec3348ce304be002a3b4c5310ed1097e188919f04be1cfc65d4669849a34441a98d0486e319a41b88d2918ed0dc63348d290e2a19a41b88d29855a0adc644cd09049a33a21b8c3710cdd1d16234805d06de1d1263ac05d0e8b0fd41e943718cd234d4064848d1a520dc467c8745191246fa3a2c18306920fd43348d3106de11a402e874518e9345e1a98d168e8b0bec698846901ce01d402e87af0f622054405872f0e8a02e414d82a11a1233a48cf831119821cfc12f4c7587a61dce2fb866a86e345ac1b846698ee631d415b82ad053203540638531036a01d43689163221210ac8c1843d085e0da468086690bee42cc8d0c05d08ee475c66f4d0181ca036c62c4cdf80ba1ebc1e983f119be0934680518199da093466b5163856e0ab469c477398ea0adc156829901aa031c29886d11a72442421783690ee543c63df849a8ee71dcc869cce5049a341a3b9c773216733841268d029a73341468fc24d19c531d633785310d0a1a3c246848918ea143a678d19f1a09318e03f826900521b7c03f826504d2035c1028c628ed301fc8b5876899d700ac06b4cd384da0b1a644d1bb1a2d0dc6134837119d131de244866e98eb0ae48dd8d1098c703cc14b48a980fe0acc13480370da21224217477380ea039c1fa91a08ed309a46718205049633420c1c183037e06ec915425b99f2315c67b8531230633d20c1c25b01ca038c0c18cb5230a32da12dc1830386034c06886d119d6096c651910924a2322212dc1bd0396060c91b825b111e0d0c15187690e6b4614677425b911e060c3b48ceb1152)))) (q (q (ReplayFast.packedGroup 6 0x482403d818118ad1cb603a805d10aa1dc415180b90e5e20543a1873f08fe1cb239fc05d197a1cfc64747718ee234dc23f8d2a90ab33dc23f8cf28ee3120c2468d248ecf005c1548183079a330a209c0170552060c209870ba33e333a209c01703060aa41a4831105f646148cf8413246e1c2c42a4413802e0aa491b8183233e0d248c28ccf05f60c4420984250e160d0a396cc8b0e7e32e2385c07500ba33bc15180b90e5e20543a18c87245a055465b4425891a343a209c01703060aa41a4831105f6467c667807500ba0fd43858343084a104c243872d054602e439788150f5e1d0c1e8801506de0514646472d8e5a005a385c68f002e060c154834906221a141e6848f0a1d10962bb8cd4802f060c348868505560d141a48353062a005c233842524760aac1a1916508f211d48f28ceb0e1613fc698442588ce124c235842502cd005e1558183068a0d4c8c7813f0da2005c3b3877119ca03e4675923b01ae338c1a1807f11ea18fc66b4771827e005c3b3923b06860aac0c1834506a6463c36887711a1e344c88480f91a22035c03f88f50c7e33ba3b8c767002e0aac0c1834506a6463c09f86d10d1a1a141e6923b0686189c2fc8d1311e603e406b4767802e060c8cf813f0dc21b4436e8493084a16dc3b38cb119d216645f94767a33e1d9c155877110ab19bc1a147738d36426a3b8c7b903060aac1a2834b0ee61dc23dcc18305560d141a9919f196d1dce03a805d054a02e439588250f7e1d6c2cc81df00da493200bc18305560d141a9919f002e06b465b4017802e0d0c1558183068a0d4c66e818305560d141a9834b233e01d402e82a501721cac1258825196e332c3ad8d15246a076200bc18305560d141a984831a26467c2478767091a0aac0c1834506a6005c6874767836a06b466040178556060c1a2835319ba12241558183068a0d4c03a801705421dcc688836f0e8a0aac0c1834506a604fc03a87ad104e1ee420b843519de0dc462d401783060aac1a482fb00ba02e439788150f5e1d9c42a8c75002e08e242ac2ab0ee5212e3d6842b904e1ee21b9c07f054e035a12dc0810855059e368846d08d20dca0b2c7730e8904fe0c1825b027e036407180e501b6039c8ed8d090556467c1a2807b197a0d4c2408cfa827f096c09f8165056a47dc0054165827e1b4412d818302ce163c0b186e10552467c1a4831102ca03e455791ed00f621540d281691095059637086dd0b7504fe09f81650da2096c0b18c550cbe317439a90d32182338427f917523964884673824d2355339e03a805d01721cbc40a8743049a476c642810119893386342868f19c232e4681850b035a47bc6874c5d82ca096c0c1816702c61b843488685233e109415580f9068a0d241a9918f062a035c27f807b1972349c62e81a502c206044254c5582ce05ae8bc8342827f059c09f8c670016059c12d86d10306163c249816a827f124c0b286d104b6060c0b3858f0dc21b7462a834308de109439a90b309fe16ec673813f03660934640413f88de01d402e80b90e5e20543a1824d027d339e03a8163236e321408091b30e651096368858f02d71b8436e919f0b7505960b38165084a05aa0b6c0b90e561cbc41288150e2e1ebc037800907a105ae0b6816502ce096c03a805d0da231541a1847919ce1cd43d788150e5e02e40d6816b23b6345c860824d1961345e34283cd0d1a189c67285f9165d31560b3917882db05940b3816d084b319c005416d87ea11ac0b286d104b6060c0b3858f0b2201d402e917906861cd462a816b017205b42124c55a34231520b2c3cd030605941548cc2999f058c8ba83110691330e342868f06920c44285416582ce01d40c1805d24760d0c23c8ccf22c6339c3d788150e5e02e40d68165233e32ec3d5c2ab237505960b3923b068611e403a8183199e458c02e825b19ce1ebc40a872f017205940b581ad0f56209439081630dc21b442088cc323b2020c01e8089082a345c4f190c10349339e23c83cd00ba339c1b4836f239a479c69783d6a39b1b448dfc081085d458e14c82a3054a0d1466b8ce506a601fc07c8cfba31e035a673c47900ba0f441ec83f70bf2339a667c16724760d0c23c86d104b6060c2c7859100ea01741fa8ccf084a458c2fc8cfb0546467c05c81ad1961458e02e816704b61b440c1858f0b2248ec1a183f518a933ee1e686d123ce17e4040842f19ae00dc9034c5588f231541eb442588f20f34368872b0e5e209440a87bf0f5e12641e883d708620da421291e6999f0fd40b3923b068611e4368825b0306163c2c8805d06de0f4462ac7ab104a097e3df849e82cf096c245848f02ce097c681800b18a30934670425f8306035412d848b239a059e12d848f0902059c12f8d0700162cb61268ce484bf060c06a825b0902059c1a283531a25059e12d848f02ce002c12d848f02ce097a0b6c72f102a1ebc1fa805d18a1059e12d8487165a059c8c28d1082cf05b412d848f0686059c31f8b3082db2cb412d848701aa060c0b4816d18aa0d241a2919f05f60c441a58cbb0e9a323262ac46700ea096c247834302ce0a8c02e816b01721cbc40a87af07ea31461b783d0965b096c0b3848701aa060c6288b2d068a0d4c6884b2d84b6123c342848b0d1a189c1a180d5030618fc59685f919f5314612d848f0686059c151846701aa) (ReplayFast.packedGroup 6 0x1cb603e81c502f11cae0058c3a8e17017c0308c80885f06ec06b4425840608b2209c3e10a150c8e0058c4886430acc3394259801630c212ac00b187102e639880b88307002c617417b81f211fc06b417981f205ae24080d682cf477404540af8016310200bcc370017060c0578017056a0d141a4834b05f60c440b5800b233e45d40b384870e59002e0b5800b002d05ae00b8183056a0d241808869002e060c15a8349062248dc0578ca918a61d1200bc1830da2005c0408321199a05ec01a842f01aa121c1a2834923d20d2c17d8166802f060c368832100fa05ec01991c30642060c6668855002e05e40b583430ee2095463291a9058e096431f826f18bd096642a918084ab02bc00b8179198e18fc547416b8306333415c8345069247a41a582fb23ee059e368807d030605ec07d919302fa333405781670e9a06dc660416798fa06c464940af815e05ac0b3825500171ebc0054255815e05ac0b38183056a0d2418882fb068a0d2c91b80810da2467c12a919302f61ee4396817d01f6122439f82a3068509560c180af02d621dc0b3416b8306038c07384130f561d9a0b3c0af0102060c3688855064205ec01a842f01aa119c24481670e5502be00b817903061b441919237056a0d141a4834b05f60c44057873519e2104c03e919302f61d9c0be80fb233e22d439f863f068502be1918183056a0d241888301068a48dc36e816b0e5e01f48c9916702fa0964005836718ca079c8d484250e8602bc15e82c6815f02bc00b817918e233b462c870b1a0e00fc0a8825507ea48ca3a1cc850536320a12cc6d10e5e01f40c1817b01f6464c0be834905f60d141a5801702f2467c635873f04b2255a397c7450cde1a14347848f091a143a0b5c32303060ad41a48301068a019c02e86d10dba23cc03e919302f6459c07d87b906ce079c06b84670e5e02e403b807902d51cbe0c182b506920c0417d805d0e5e20543a188f518e604f247ac183056a0d24180801724391ee6368807d030605ec07d8033232605f415a834906220bec1a2834b246e019c02e919f0e5a31ac39f80c308ce01dc8cc80b90f7231f2479c323030621de15a83490602005c65043238d221a141918413199a1d9c8b0921506a60c52209c0e501c6005c8cb8c968647060c36886910d0a0c8c14c834506920d2c17d887700fa33348c9817b23d20c540be803301f60d4c13484130e7d21de0c18299068a005c64d829d2256327a191c877002e05e4191866306850c8e1918877802e05e442a83210e560ac415c87710686460431f8d1e8e571b4403e818302f603ec019919302fa333402e8345069247a4134834b05f631ac39f807701721cac3978825102a1d6c3a181d9027a31f2190c32110ab005c0c186910d0a0aac1a2834906a6486c18a47b980ba1cbc40a874318f604f23d7c48918cd1dc66828ced0c7e34323b4c6850d1e142a3b3c18301c603948e08d008643005c190472d8dc21b443964745802e31fa39fcc830e9a32ca396c07d232605ec01381070e5a035a39ac0170306038c06d80e7197a31846328ca68e5b03c407a81a88cd3468c38b416580fa05920b5c01703061b446528cf502cb47140bd413f80ba01e43868744802f060c368813f002e036407180e501ce05ac6808cb51a0e01ec8c18cf1084a0d0c3348d0308fe1cb4676863f00d605945c044258572120c8c58cfa82d7005c07187b882cb10146854017802e05942128343001605ac12691fc884b0594191c46722f105ae8d58d0c82cb005c0b5816500160c8a0b2c2b902ca060c1a4816b0e6a0a6c212871505f601d46728311191e04040d987328e6b05ac0b2920519ee01fc8b58b2c884b09340b5c165002e04fc0c186d11a0e05ac68686691a06109423f872d19da18fc6858405170201b44c7472d8562318a334c00b19b23434368868d0d0a1b7c1e685f90c4e2ffc58e824b0cd2094c31f82571a0a2a348c182928cd333b41588cc882d7059400b8d070cbe120c0b5416582ca119c235846f08d245e468e44258da245520b2c017084a002c0b28323849a337a0b2c165002e10940058c4b216633643348ced05620c8a334c6d12212341409f872c884b05940c182b9069219a46338301084919a600b870b0cd245e2385cd03091a45e2334c48d18a1059600b813f0d1a1a141e68165001619a20b2d179002e0594385800a8e5b18fc602470b891e059406a83cd03061a14347876882cb0f3409f868d0d0a0594334c62706861b4460286611801059e39a8c4a82cb005c2478165036a32220b2c01702ce094c0b28413995e0a8466c4165830603541a2848902ca19a4671416580ea017405c872f102a1ebc0b2416781aa032400b8075230209a4102841302ce0a748da416781aa005c0b3441381aa122402e80b90e5e20543d784130cd617dc126874519c5104e06a81678646336200bc13f03061b4400b80670552104c23381670cde45941a184750e1603e406b866311e91c2e3688d351a5a471c2c7416788ce1b44235846f08d2059c68e858f233a471c6914413802e0aa40c1870b0826005c154923700ce04fc03a81630306017437086d10ece467c1a2834906960bec188872d0cde0d0c3b882a301721cbc40a87430e7e03e467580d700f623d40d2863f10ee32ec0c08c5e8ee3060c67b8cb3190603e40aa810101ae)) (q (ReplayFast.packedGroup 6 0x153c2cf51c18aca131427750f98c9643e28ddc7c90fea175433e84dea36f131427951b5844e0bda8d9c3b909e546ae35c850ea34b0ecc8d0c4c309e1467637c85b0a33715ac8ccc4c309dd0bd616f82f4a32f206436151938aee44e28c7c3b90be5462e3839185a44a32aa8c0d16b09c145f625d86bca2eb0ecc88851718b9200e229bc5790a6d45ae3e688210d7945961588344a2c7206435e5161a44a138433c86bca2b317242e38038a2ab1ffc414514b892616728a3c51309c2137c08c8389035211940e684930b4144ae2628544a22b07a40f180d6a21704c417b4c95992a1af2880c20504c543e603c807721d543c63ed92250d7943ae2e08644a1b71be4374432d85b60cb2869c07b01de035a859c5670a95426e029809ca12b096c8df837721bd424639187ac82d706fc07b816a904f017c41390fd0289423e0c380869d2f15bc0d44d3780860fc41e98d358cd201ba698cd2f20460ff480d4d2f87e20fdc80f4d2d9d3e17e474b4d2b855a120c3364d298b16132c2a24d27838204340ba4d258cb6118a691c53f185d16e606180c10cdd16ce2dc86e50b6532c60438cb103b5347e08981749a3b07040a64d178996158c2c185449a2b041c0dc8d13832205d2688c22d05c20bca687c0e1009210ec0454d0d85a2035425a4d0b81f20b4230bc6130c2e1a62684c5cf0d31341e03d81a69a0b0e041bf86989a0743340f94d0185560d4c6734cfb98820f0a67bc3650dd133ce23f83e899e3130c2764cef86c21ba2676c2ab01ea0d641664ceb993e1c92674c2df05e1339e07c82d499cb100c1f44ce388da1baa670c065038e035a66fc0f105a933662d481f699af17a431d4cd5807a0fec21d8ccf80de332e9188088999307240a64cc7838e0aac1a98303067d331615682cc885f01942174cc381a207ba1adc2a323a90b4e374835b05a533062b886e8997b0aac16a4cbb8556072c0bc4ca78396329a65cc13502120bc265bc4c30f0932d62cd849899670dac1e84cb18e461d72657cc41078d32a6189830d0d31329e15c90ea9943313c24c4c9fa35e480264bc0ff0239324e21d8088991f15c42774c8d8b36076a645cd1b2401322623f84b2990f030405f8344990b0a34374419f81e6067c229809c99030dd41e14c7f806e0f1263ec207045931ee9008d1b0e6d31d6375919a98e71bac8784c7189ba047a635d14703b5319e90091a502dd3196246837507d13146628814c98c70c0c1a04c61813a21540fa4c5d8f3e1b6a62dc1bd03dd316615c834498ab0dd420183c698a71efc24c4c51821e0bca625c5e9078d31260798451013d311e1ba83c6988b03dc0f84c438db61e7c1a74c4186f60de434c4c3f80a20a3422c809e987b06d43754c3b81ee12ca41cc10102891ebe02781990f5d059e0398166906b03748ef483380d243e209fc471027d141e28385089063039c8eb482d88da4932415c57722f9107603c841c904f11cc8e4482580e648ca40ec069229520562b9910a8e5f06bc397417b80d205ea407c1af198920362358c74901701cc694480987fe4402037c05d00dd176634e85d88bb71a742ed408b80e6022a046c0730119097603b825c82df01d40b743d580c60f521e9c06307a5021e0398086883301e420c43d180c60f421ecc06307b10f5e03183d68473018411c414580be05120a0c05f0281050e02f8142827b017c09e441780f2105a20dc07908350226039808889c71a7c27144e78d3e139a272c69f09c9138634f84e08d7f1a6c35f46c38d361b0a26fc69f09bd1fde848908e8bbb1a742ee45d58d3a17522ebc69d0bad1e0e40e87828edb20743b647f1903a1fda3e8c82d10551de641687788eab20b43aa4703902a1c0a3dbc8150fa11cee40a873a8dd7209437547a1904a1eda3cfc7a10f3d1e463d087908edf1e843b747ef8fe21fba3e6c7f10f991d663f887589007203c4044801901e20023fcc80f0ff11a0e41c86828fff20e440147e990721ffa3c9c79310191f9e3c987e88fab1e4c3ea47c78f261f1a3d4c7930f511d963f387648fcb202c3f247d390161f4a3b0c80b0ec11bfe41386fe8f4b209c3d246db906a1b6a417c8330db520ae41586da905320a436d481190621b6a383c82f0db51a0e408868280331c1c00c47038e06006237fc6ff003130e60339158986f1abc89f4c358d621b2a619c07f222930c607b90da884f020421340a380f6028a04fc07b013d08fe033823e88530204214442d810210b2121c067048509060338240848b019c122426980fe09a2131c07f04c5099603f826484cf01fc13345478da2151a2a4c6d10a91152e368854a8a8b1b442a243e980d20fa20a6c0650299027603d809c813701ec04d40a180f60282617c07d212905de03e817682eb01f40ba4c2d80fe481a123c067048d30ae0058c469853002c6224bff8016310a5c0c00b187d2cb60058c3c963b002c61a4a8f801630ca546c00b1859263e0058c2a91eb002c61448f382c2076a45ac1bb10ef01948b8486988a212d23bdc80f0ef5215622a90cc8f730d8c374865704591ebe077807b013a026c0f8874d03dd1eae37c90a68ee301940dd814c8ecf196c148474d8df242a23a5c027006a0fa23a2c58f0996152a3a1c0f709691cfe39582ab06a60d1405f82d48e6b20943a5473180e6037c1398047010d1cbe07e814f0279) (q (ReplayFast.packedGroup 6 0x242479881851cb524260c3817f1c9923869b483fb07fe125c436937323ae4d7c9a580cb017a07c40fb819b06c62424374865711c14dce436936907fe21ec034806526e60544791537390f64da49b8c3ff00d23bb2981c1551d59245603480651e06054476349098dd2192448a891d1212170498186c2a367130c2b891b2a6df1a8c3765369a6964da49b6c51d0a3e21ca9b5c5410b1d4da6034887b1bf54d9e32d809908c921ee9a583f307da24743618819102e1f2484b887b11d6155c89884de90f74d9c1f9849711c20fac43684c32696247436188210fde44f443d857110f20ee431d536787e60fd4705536586de105a8c4c1b323114d8e0658027216a05da9b0c5650dd14d7e06780cb0da230ae2c78c2a9b1334fc6ad8d3b0302356269fd35f1a7e06146c4535f830e05fc69e535d8aae167a9adc04300de0e743d28718a5ab194c96a413b8a9e20da09cc13b02721c22848d09101114d66015801b0bca0f1a18dc6b306364b6a9abc6590dd1475e034806507ea3c8c0aa8f8c9f931bdc8eb4d3786d634da7cec06900ce36f47ce824f1f914d56358934ea6a701a403383f307fe36f29a8c249049637629a4c0cf019601a403293490b1d3d8e7868db302aa3d8a9a7c06900ca130c285502b99ce40aa9a6c7a5073540966739024a697494c06780cb00d201942c786b12693132c28553479b3201948a2cde502ae35ea0a2c239228a05129a2d12726870d349a0c79f10854cfe06680bd05a94c8e9918da2a67b15a4374533b80ce36e47e3824f1f353ea6126824b1f514ce632c822723920bc299bc24b1c0d4cd62e28622a667033c05e84b8a6631c743d883f507a20024037532f8d261a5c10a532d8ad206a2995c36b07de0f42994d0f507d14c9e24683e8a64b184494253239ef609347b7532181a6030c0fb531f81860304339531d88924c6e1bb84268a7f14fc8a65319841a08fa41cc1b310714c5e077819301354c5626683850d314c4e2a090cea62306548f34d298ace1084694530f8b62494c84f530d834a3a5c083914ca6171a64984c489070a10a2983d1150b6d4c160338241005e035a981c8190fea1752980c4c325ff1ae434c52fd898e0f1297dc5c10ba916de2b785b6a5f306f492252f7868619ae15c866a89b319f426c85daa5eb1b9c979c1a50346013c04f52d98b8a4b62978c6b90a094bbe171812b05ed4bb62a785790a654bae32d809905254ba61d283b700714b9e02980a2a5cb36e47e883f11fa54b8e33085fea5c33f147ea863f1fbd4b7e11b8fdca5bb1abc96dc6f70d914b6631585eca513155c34f9288a5af17bc34a82f0a5ab086c2ee4549810201f42b48548a5a7032405d84b8a5a31a5c17952cf8dee30d2966c2d106cd4a2616d9288a59712a42dd52c98f9a137a963c57508c14b1636d879124154b0e3518cbea54b01ec03f865925494b0640c86bea57f1b9c14952bb80f601f42b98131034d3cb603d807d2575104e35a84129d831a9c65fc69b197d395e03f8f2d1cae06040c28ec09caf3cb403d807f1c3a05fc72b52bd818e03141a452bb8ade07ac0d251618aae458295cc707244a1b0a8b0c69b0a2620bc38387cd22c14ade25f84e0a567020403e856525654ad6016801d02694ace262854aa5631b9c0d252af8c021a62956c8110ff21752955c21b24093cb603d807f00fa391479681871d654a9e14980c7254d4aa62e085d6a54f02ec16a52a5844e0a528aad1550c854a8e17f929b0d7d4a261989288a5431a5417b529f9232193c44e529d921a192c48c511ba23620f294dc20f10454a6625c8460a52f15e429a5295810201f4949c4cb0a9548c601e806f2462202a388c71109c139460c3817f1ca14a4606380bb05a1325634d8c949cc30614730528f855e082c120528d80a6027a945c48b10654a263278257105247e419252878422084c34c528584060902672c37519c94a0e2fc83d6a50310a48df856723d149fe03c84730dd549f606f80e91a7d49ee186814ca4f303c413e809ea4ef070c0ba52758d521bba939c0f524e306f406b526f8ada111c374526d81ea06fc06b526b854e0b42934c47f0969499e01a9233211a04d2932d0af0d7d498e26684fd07021a62930c3db0071494e0329252a24715bc891525f8b82176a92ec059195d496e1b7847107ee34d669a83d0a4b338ac0ac8e12a4af14a43ea871ea4ab093470d525380d21432928c03d086a0222927c3f507ad49362988416a48f0ffc1fd8f208eef1e4c3bb4c71809631c2922c07f0562035a920c2b5047d48f626e85248e730ff426e806f0e72047a91dc1132299461e02f9186a46b016401c52338b9648b635b8698a4570b2c32d80910525476624291d8a37306bc8dc8142a443070c158833e85170a2c16bc0f1013d0b3e16b80c1059d426684990990de148762ba80990351486e1558348a41348241b35215a12e1bb2904ccbb0b75481e4ec833715cd48162df85d68fd31fa43f952038b3e47f63f78840a3f71f2c41e51f58dee1ba28f7c56b21b547b62b584eca3d3132c2a351e7820e05d28f2c4ed0d2617b28efc4c50f09477626284eca3b70cbc19451d986fa0fa28ebc31d1869471e3f888068797471c27343c18782008c1e551d181e6027a8e5c05308920ddc1e151c98d2a17ca8e3c7cd105d1d0e23e8742a38b1bd437451c38af2) (ReplayFast.packedGroup 6 0x12d26dbcdb720be168c82d4d5f8c4a350c47f8dad1abe0fdc1f8800b07d6033c06680bd00ce019402d80290dd23b4482f8f211fca34bc2d48eab01ca0a747c384b520b206bc218865b08aa11c41318e951d9e401a6afc3f707ea019c7f8824d2051350e41a88ff0c4a36b40348d431aca357c1ff8e092079357e0348d5d00160fac83283fb1abe414a6a1c62500d23b5441a80671fd240fc1258d429da3033c05e8ed09dab18941fe88ff106a3b542d18dad00160fac06780cd017a01a425a8ed71dea34c47dad0dd05a13bd60348067049a3f82767c03d1d9d3b5e05e83eb019e12d447f88350c4a3b542d18dad089e3b5a777c2bb049a3e7276bc00b0dd13b566d6800b07d6033c05e806920d60ff41ff905520ce3b5c76a4dad819a01a437c8dad1dd63bbc2d390249ddf01a499f902107fe408a775c6f9019a0fd41fb8ee70b4e4cfc8144ee7a05641ea6d6c0671b5a0fd41fb824d1fea169c7f84dad80d2019c1268feb0b4e35926a1c2ef1f6d189647f883507d601a43b486251b563b9c6fd8d651bf237fc1fc8deb05de36b46af86f9267e350a773cdab07d603340338ee71b8238141f68df11b6e0bbc6d98eef0b76435c7754eef80ce370437c933f1dd709246ec4ee79b561da41f5806707e60fbc6df8e071bde0bbc6d88d5f0df24cfc771c2491bad378e89d8caa9abf36dc6af86e90bca3b8a6afc02b0036357a6dbc02b003613ac6d7c56d078536ae0348ddf1bca0fcc6f1462591fe494c03480670b4e16a43128ddf1b7237949a38c3510e61a8c6558517102e216c84b934f0dda17e4432462587d6033c05e86250969211e6ff83ef1be5189647f883524a6189417784310b52169c2d1876907d6033405e806900ca016c01488471bf6360c6d08db31be206bc02686e91d56196c22a8e0105a2098c6a984711bb236dc06e8ee702cd211e17785a70b461da442390cb00d236b40338dbd019a02f432d82d11a8709246ea4847819a02f403383ef1b7636ac374865b05a209246e9476980d201943b44625889e114421e843111fe20d492985a90c4a0bbc770884721961cfc12a484786960aec14b8eeb24fa0334034806500b600a413188471a8636dc77a8dad1aea36cc6c98daf035e3bbc23891949deb019c032804701161c9c3b082491b8236546bb8eef82ae06bc0ef4db780ce0a7414d8db69a87019c6a082491a853bae066802904d6098c7738d4104da3512773c26f04e63692771d34f26aa18c2770c0cd01960d1276bc02b0036113427583c29dab1ba4768c44f09693b3e137816699a7334c00b4ead8aa24ada755c0cf017a110425a4e0985de35be1258fb49ad300ac00d83c70cae0f0a6afc3c70786195c7044d59896a195c31d48ff9abe18946b48d5907ea0fdc47f83eb00ce35bc9998ff09ab335a46af862500ce35646e08d6f11ff4d3c47f4d6fa696241c2fdc5fb0bf235ae35e9215102d35a66af86252696241c1f580cf017a239c28b8d691ad637c41f684b91c0935ae312934b120e239c28b83890d86206440b87c9212e44c42714d698c4a4d2c48388e70a2e357c1f580cf017a0fd46b48ecf019e02f40338c4b1de935a61f883f507d6033c05e84b920b5359e17793749abf20d40348d5f092635946ac8d669abf20d44898d5e9ab318949a58d589abf01a4033903d1fce357c6fc4d679bf640fc6afc2ef0496357a6b2c06900ce3fa49a98fe69abf3edc1ff8fb49abb41a41ff906c906b20d40348d671aba4dc47754d5d80d220d46b38eef07d6244c77683fd1dc201a46b380651d563bb40ac85a91d8e00ac00d919b0b060f0c6b284511d6e06846ae8e24906b20d41fb8ef7106a18946af806d10c1357e1f5883507e20fdc1fa8d5e9acb033c06580bd004e05dc4348e969abf019c8cd8d5f1dae3b9c625824b1da1357e8cd80670b06357c76a933b1dc5357e4c780650056006c2d385a91dca3ab476593590786055422893631c56068475e8d5d8302212241acd631ade35749a586b10dea35b436383f307de357c6b588351ac935766b786251ac635b41f983ef1ad635c46b28d5f106a35664308523120d20d64c783eb00b600ac00d858323364df42d390bd18964d641e18d5b1ad23574218845126c601e42388d3b106a35626afc0671abe033405e829d247e35829bec5a91ada0fcc6b5537b8f62474c87d91d5001a4802489c3eb266518962c8862510f60fac06780bd00d2244c25c8df8a6f3170432585d6922718941f580cf017a12e448953778b8a17ba41ac04710694dce34986870a153826013801b216a04d2489c87b2696033c06680671b7e381428e9373122617e43388e08a6eb18ec31c85c50be53cc62df85d49deb12e49b68ff08c4b3bd41fb86251e6221ec1f580cf017a019c25c8ff105de4db61258fb89deb4d2c9b6887b07d6033c05e80691de94dce28e851111de4d3e35a934e9deb12e48324ecf897241f2312c87b07d6033c05e8ecf09723bd2310c6250d0e1882767c87b07d6033c05e80691d9e12e477553698ae24662767c87b07d64d2c1f893331dc63b3c31d535f819602f40fb4ecf80ce3b542f48ecea677312c767c24b1d9d3cc643d83eb019e02f4798806910f60fac06780bd07ee12e481e51d7a0960fdc8204f318972411a625c02b0036312a470cfa9267521ee034887b11c2377c1ff903e9213))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c432934f0d6a216c28585110a2e1a4c0ed88730c4605f40bf86291a460f1c6c6405b8c4a03f40cb811907d633ac4898da1035e016c23583cf08e2381443292011c024d3c3a08dfd10b61c8c6f8838f009621640fc84431aa5016e6758625122621146d088e1032e016c17d872f1b42065c1f58e0507da21ec6f888611b5e3aac2dd472f835e019c6e080fd1a02376414e86ff81d2461a02dc845035e019c6e080fd07d6033405e805b0e5e1d0463d877d01d603740748e051aa637644348df106d6012c37f8dcd04fa0b4263dc0671b820a747db8dd892270fac0cb89131c0a0fb46f88d491b5e189408c8c7a9a9323841aa935e99d730a447081970c4a0fac06580bd029e36846758df107da38147058d491b7a07da6acc657216935269998d59219933ae312814f1b42238406580bd19d60d540fb4ceb87d636bc3128119029e368463dcc7b233235a263dcc291b3a1ba2470c62511c231ec0a881531bc931ee0cb80651af60fdc78d48e19b5623840cb8c7b1bba379263dc3eb019e02f425c8c7b0862189447083eb10d2352402280651af603f46de8d99035e33ac0fc4c7b8c4a04641f580cf017a00ac00d84b323360f0a434c0cf017a21a2470cdab032e0fc41fb90370e560fac06780bd0056006c7688c7b1ade23842f483c5089a1ba488384b89adf3b4406780cd017a339c25a84b9089a436a6b2c43d096931ee03491d6922b06dc9004197832e01a463d891507d636dc6de933298f724540cb83eb00d235bc63d8d6520460ffc6c790209acb31ec48a8d65032d37f6015801b087a42f48e083c29acb0fac6c7824d1ac9363e7688d8e9bef09cc0434c7b922a065c034891318f5377e8cd885a9227244c6dec5a924a5356618e8d589b1f033c05e84b900d22e048664d7fa0ae0fec8344d6f819a435a63dcc7b07fe0ff48284c7ba0a60fec8324c6ba19a12e248ac1970c4a01a40338c6b1efa3dac63d8f77122a35bc143824b1ec135be06680bd05a12456034803f1cb6036c6b789150e4a021c13580cd017a0d4c16649159ade01a40328f0301fa019c7b58119122a00fc1f5873b0496047c7b084d51f1e312c6808f8307f63e2a6b7c0690196009c0be8175121131ee0cb8c6b00d2019c1268f6a98d7065c034806700ca31ec6b78c6b1afe06bc7678f129aff065c03480671b7a065c312815b01c600fc1f5806900ce01941fd887b03b61d7c39d8d8f1bbe09347898fe11afe3fb26efc06900ca406c8138f171aff312c07e84d5023d31ae6bf887b032e0ffc6b7862502b6038c01f8ddf01fa06bc635487b8b2221ea6efc06900ca3c8a6bfcc7b00d23edc81e4d6f98f6065c312806900ce05f40c38d7f1fce3a646ef91e31add377e03480671b7b3b547f34d7f8c4a05f40cb83fb1afe032c01381749aff05fc0be8069170202f4033801b12123ce47a48f51013a115c22c8fe9049a3d1263dcc7b035e019403481b11e4a065c312815b170204641f589132196168c6bf902b0352212263dc3eb019e02f463d84b89b1f3bbc0348f9d04963eaa63dc1970c4a363c3af8dbd02b601a4033806518f63c4c07e8c9e98f731ec0ad811907d6033c05e824d109212d406680bd00d2487422882d11a6136f60cb862502b6046474b8d7f1091363e2c881970c4a056c07181db1aff01a4312819718f6061c1f58d7f1da23a441fe8e9a9aff01a45c090cb24a531ee0bf817d019602f4013801b013a11442218c7b1a2e05da63dc0691ea20ff47ab419780d218946ef81971bf521ee2cc887a83f3061c0fc46ff80ee080437f41f981ba02220cbc06907d6032c05e802b0036065c26a851109ba37ac1e18c7b1afe07e42b681f09aff01a40328d7f02a6032c013906b10c2363c286858302ed07e66b48069170207e26cec5ab24a531ee1f5819709aa00ac00d806909ba37ac1e18d6900ca35fc0a980fd0aea31ec6ce8119035136760348b810dd20d8c47f80cb017a01a46fe85ab03ed31ee1f5802b00360f0c2ba8d6900ce01a46de80651afe2e048e58451013237dc6fc807908d23fa46ea829d01da461c0d781b31b3a4c5c6c7419780d201946bf81530232032c013906718f6353482c8d8f02ee065c8cc885aa0b301a40328d7f02a604648338c7b1a9a2e0405e801b20b2027404d906b20da196c0fcc06900ca143437483630b5607e2836c06908a6115c6fc83f91bd541ae03480651afe054c6ce817f1091416603480651afe054c08c885b0ae6466263dc06900ca35fc07e906b1b1e06cc63d9058a0d7032c013914ca0cf01a403291c10a1a160c9a588e791ce14744775059808a061408f4daf8056006c2b58daea0ab1a4c27950478ae2130c27950318bce18ea815c0cf017a115425a4d59819e02f46ac502584e6022a803ce1b1fd7093470f4fe999de4cfa7dbc353267d3ed6351916a9deb1a5c345850e9daf37746ef83fd206137761fb83ef1bb93b5612690209a5f09346974ecf849a3c5a755c0cd01961be41a34e95849a4052312c8ff0c4936ae0348dab1b6f36dc1fb83f5208d36de81f83ff207936b641a8e0b07e6381a6afd05707fa41b26a1c3f107ee418241ac3f7106923fe2bb9252906b0fd483e462587d6033441a88ff0c4a36b46a183f507e20fdc6db8d5f1d2a411c86b85ba9d2b0fac1fa83f107ee36dc6d6800b1c13033c06680bd1f6a) (ReplayFast.packedGroup 6 0x132c978527d8d6a0f8428252738d4a1afa92fc65f204929de3258a769533170c330864094f72a64329865114f52a6654c8655177929de327864d14ed48fe25e84e0940348fc92f8a010ab2284292fc55b0ac22e6a91fc55d0aae157c502521580a20272903c1d31885475e23e85b0a39f03cc04e51b9a15e1b0a8cad1bb232d45f61c285cea2d711f4214514781060a5a89dc37d090a10a2898c66124e9408625f9020a20f43cc2eb4ded9bda1432878c47d09713fd606080c31fe943ae0e981cf1329426635a862693f705a44fd508fa37e11f4232496192c227c249ac1d3126941ee8be859ea0db00d48df4807900e1fc497d48d99a2a16d2005c00b11b141ae019803504d203548df506781a2034c7fa505f83860d1282cc1630349415e25580d6a07b1a4c30e502b899a00e2813c64b21d5409635586eea04715d440c88210f921fbc8a350218b861a9440992c0a0371f343fd4ff584d200dc8df4fed8d46144c8788f769fd3461441e4fe78a26145c5c34fe1875e4b627d5c1c1021a05da7cec0f709713e3e98a91be9f171ac42824b8f8cc22e3a7c1c661181d3df63308be69eef12fc9764f6b899e1a627b0c4cf029246aa7abc5791bc531ce0768c729ea3192c5ab46c182361b027a4d16b09cd3d1628984e6897712ec3614f39a2761af2323c5c30cc2191a79ac2050be53c9625485b09e470ebc2f94f2180b211921d8c3b108c93c5e1de8f13845217ca781c1b901ad3bbe02f91b89dd71704773c6a321613b8e15382d492c307444b04ed5880a189c3194ed183a62d92767c1b903e93aae3b48fe89d3315bc9864e918d564262658c0dd1961048602581209ad7039c6b5470d88ee1c32422c0e9108937f607393308f5f1b7c3d748f381c623ca413c1b7104d04fe073813e9b1b192c6c64835892620d20c5c3330315357e02390249a87350c6af4d6988f24a0a649c0e119253476155927299ab011484745378a9e14da656c0e119a920b6075882c905704dc415441d88ea1072412c03d1049329602c8d68922707144894ca3838a0f3a0fcc04503f132762ba93669937043468e480b81b6202a454c0750da201e46529109194601dc64e9237193622a4656868d0d0a37f2730c6d10386464229fc1c50a7d396e37a8c34833f013c0cf4e3f88960a14704809f0042008c13180d50851382606080c304c600dc2144e01891e0acc06b4dfd8bf2189c4884df783d616da6fac203047d37b697888b49bbf13148f64ddd8ef209da6edc21b0ca648126e6c2a90489048626e812082db05b400180111a69370e9b483c49b7b080c1214db780220f426d8c697062936be38b806e9b5b0dac1ea432189120c826d5c48f1b3b072c2c749eba40e0cbc19989ea9b1f4114827863f200936361ca925e9aff35fc60c8651178d35fe326864b177d35f649689290a2e24e242cc8591cc23cd26b7c56b09dd357607c80f50b6520d61fa8d7e901320d470388091c1520d641a8d5c8a7f045429f4d6b87fe166c24f4d6984f617a46a9c2050459352626285469a7f07148f3416781c211bc0b3418b8aaa062a697c5cd0071348e3518d6a99d718249934c33841630ca63dc1150a864532625c1bb01de473a489c48726d5241e0868b5291cf0b7c98a48e18d6a1872434c053013521861fc843b00920384235836b26561eb48e987a50f860e6c28a84988e1b01d403181b50e1a4caa424c1f121b607ba397c6510ba9189632890b0832f2184289934b10e5002e06780bd00ca0fac312819700161cbc1fb83f51e4e12e400581970c4a0fac032872f07ee0fc479083f51e4e21a471f811911c23c140c3815b1d2e2122470c3eb0e5e0fdc03283f51e4e0fc47908ed1151a4332397c06502320fac6c183f307de36046be8ed10e5e494c0328a8d219521ee2ba81a8908b061c6fb470f8ae213ca37fc551097e137a338cdc31bb609246da45a78232466a2d1c70f0d850f3e2a08176868f06bc37f405b86a60d1a005c3eb079e065c02d83f507ee0fc4005905b1b5e019c7f888e1019a23fc2d185bb0b4e435c81445a780ce09347f845a3832e0934775400b879e016c0cb88ff0ce2168c2d383f107ee002c1f58067108a0f3c02d88ff0ce20fac0058ed1219521660c3817f1ca519c61f5819707ee0fc4005905f1da236bc86d8670908b3f947048d2e8ce3065c1fa83f7019a019c7fa824d1dcd0f3e1f580cf017a12e4312805b032e0fd41f883f702320fac6d6905b079e0194034850d019e032c42243cf80ce3fc4625936c80b7065c312811900b60fcc1f783cf1bde19c4397c3eb019e032c03480650056006c286872f078621168e0858e8ce3065c02d83ef07e60f3c6f78dad0c4a054c470811907d636bc33888730dea16ec0338dbf019a466c6258db121ae3b8a338c05b0c4a054c08c85171bbd0f3e312805b02a6065c33883ce8e5f4da49a588e70a22145c483467180d2019428685a910890f3e0a983ef01fa04641f5806900ca14343b488450b4e466c2c1872f1b3606bc90087410e9246bc39187b50ebe0f3c338472f8056006c4348ed10e5e4d8c1e1484590c24d2c28e88728e5f046469f81a1109119c61f783eb019e03340338dbb0e5e21942fc86711be91cbe06780bd0bee0f6425a800906de10c40fc8ded0886352a1e7c06500d214341f783eb0196019c015801b0156)) (q (ReplayFast.packedGroup 6 0x2a3aa3bc12702e6069aa09c173282551d61538264a5ff132c97f42cd81aa0b329dfc0bf277d4636068918c859b030c16642c7a2ee0b1c1378016992701246495473840a099aa38c1c3229951be0d2916703514c0e1bb80389e0b10b42e383770be535b67828ecb260635b2a36c0fd240151ae289894e9e0b51a46c1815b1e0951a60a781511b41519e7f28df1049a407aa32c2b104d1334e8bb8cd2a8c718fc12e5461806645fa1c1c383084d45ee326917aa8bf51549ded4492779267619a899ca8bb0bbc395452f8f12204c2978326a8b70ad4120545989160fa2a2bc24d1fed515616f92fea8a7108c22d54198ad2134c0b994192746152aa0cc5692832151c214817321e951460b88546a89b42dca21944ca89f1adca1f8698a89b049c179542581fa06bc8c34fa986ea510a6d4d4251b523ea47cd544b862a044434c54498d723daa810c2db0d364082a23c5ef0d2a171c2e482f7288b049c01c544385c20b8c01c4fb187563ec2a1fc2e5287d31260298c48a883034c1f4543189965062a12d431284950fe1738038a87b1204259543b856e0902a1cd43912d214845ba54398a36144c4b64fb1826250ca5c4c5772831147e7ec8fb104963792288cb890a22147c5ef543782e6152aa1ac32f0de248641945433a5de0bdc1708038a863093c1248db8a85f04c417c542d8d72133c1738698a02f379c80b942b849a3f72a14c573211a00e409484ee98230be417b82df063d300e11382968de71bcc93a8c030af23042a13c099258d50967e38fa91ba105b6031816ca8470674374483d8ad205c42a547838f0620f2a10c56f2389507e084810b0d3150760de8344a83715d469254198ad21512887c2db046e443aa0bc10f0a15505688a80d7011e3a62a09c4d30a8d3fa67f4936ea82315bc86d402b803600ac03483c90811503e3519264a81b1a8c34e926509b6462aa05c6a32661107e8749095083e43baa04d4090a2e146c49f540994d2148c4a04b7996f2145c28d897096f32de42918986a80f110437454058d6a187aa01c50b19921412a00c25308221912320c5c10c814ffe7fb902d049a382a9fec6f903d615bc96553fb8d6e187a8cac39523294fe65e98553174542be35190aea7ef1be432e86e8a7eb14d441453f3863e0bc29f8d3410ddd44fe35786f5227d4fbe25684a501ad4fb62b984eea7d7170c32153e98d6a1a64697c5cb1a5d4f9e9b38038a7cb0e9c27953e380b20f149f0c037045942be325821b215d4cc62e0864b26613ce63518f38a37346e42eb53df898613cc1c485dca68b0cd49a253dd80b231f213ac27506994f6e26685cb26a94f662669232a7af309c24c501ba0361bfa954c7a10e411c4638886c2900f201c9e650af8d7a42bc95453cf8fea1f2495493cf09c14f5618f82f287270e541c98b6ea113406c6c6476f8ffa1dbc84453d186324f429e9c0b90fca16029a3c3190c5a439241bc335268d1eee2bb8836882f1eec20b5203a4061bc29e8c13105e54f3e08c91eaa6fb4df4327864b15354f362e08642a797155c2a78bd2a793155c2a78bce8bff08dc2ff42758f2e1de413a4f8f89123e3a82bc4a320ad29ee62083c494ef29dc53d53c7a03617729e2c5090a16122c2c753c3856e4c629e0c5771bc5147e28f8b7ca77f034c25953bd899a42da9ddc0d3096d0e1e26683db070d4ee6243825aa76f133434c53b588fa096a9d9c8930f594ec618c91368a6b1f5c29a53af825a08ac17b47db8fb61f2c37f53ad892e2dea9d5cbcd00a6069a9d4c3b70be14e9e2ae8bb6a68b0b049a253a58dc60d9a9d1c48708514e8640f88010bfd23862e288e08eeb0adc11f467b87c210320fec1fd0e061dd433d53278b8a17c2470c3e111c12e669938b98979b068c0d380ef013d2e6e010803707852e665cd85590a9e2e625cdcb9b0aa62f32916c5c524593fb620a8feca52f12fc94b4b89971214429cfcbe90c9e2a1a9ced1090a092e2628a851917113ed67da84e2a73722d48624bf58aae15445fa499d85820d324c5c5570aa22d3a288c99d12ea14444c553998842116a94cc07b010202ec06492989e8b155c7a25083a0fa3e542cc908297ab153c5ea4e959fb23a546f248798ae6130c43c5397837a068a683c07d1a0d4e562e48214a72707dc0d2508fa11e118a08fc11f1a42076a9c8c37708514e169c2864d0c9e29f29c7cc050c9e2a429c6cc230c9e2a92551caa30c9a193c53f4aa3954619545e4538b8c9e29129a1d3430ddd4e262e485c526514e1e3278a949fc3195c7f0453982c614e29c2cbc70caa2a829c1c55b0ab2282a9c0c37708594dfe2618f8aa6fb30643298aa0a6e3013c04d536d829a143a9b5c55b0a9e28829b3c6b70b9a1a629b1c0f101354d7e3498689047a189a9acc057078928a62ac8a28a5731a6c95c53558d6a1a62530c64b14c144be3ac912ea6a74d4c2ac855b140d2cfe9aa8b3f0ac227ba9aac5590ab627a29a9cbb10ac2289a9a5c05900aa13ca9a3c2c1217145ee3308a9922f649d279acf3504c540f681e8504a4cb192c93292faa67f194c3e852c9a5921fea99dc5510aba2ea279ac5c91e691bb633086a90dd94cce1ca91baa663086c85853278aa215742ab8ba6a61b03bc04d4a618c9e2982976c55d10214b662ab89cea58316fc35290b0a2e317d42f783bd22e14ade35b8314a507) (q (ReplayFast.packedGroup 6 0xee4a4e48f1876633c246ec8f111ba153c46d48f18aa615644784eb78f3e48ba72ac65b2169187634586950c390d1606380c50689371e8e994c89b4f195c94c83af293936960c28e549213242475b4d419b4a369c6a0826d1a8d369e13782711b4d22f60c081da913b227448c8257117936966a28da504e6371a8b8c65722e1559e34582f0aacb47646798460a167195c2f650558ae20ee482a918e9d4f00d426890b31d4e1512ab1d5630aaa15444ec556393b6157c58555618ab215844ee4f138cb20efc789555f852a4dae078809c97e34dac515855517e14fc69f8922eaabb0ce42ad87d0aab70e5497d55598c661032aabd1a30f9d19a633494c8aaab110c079847d0969554e0f585b4aaa3164425b47a3a3461e8a86ad0d52991553e228909aa1230384a648435212155362df92acaa97039ca59498597b214844c249978a26146c4cb55498a26146c4cd540584ae0caa356d40521320f8431d45ff8d5a17faaa3c1071945551619790b8a82f505ca01554384364de2aa0c2b5263154fe69f8544aa7b46ec8b14c7f804231faa9dc04f014554e615a8301263154de61c88672a6b0b8417855338cb2089c9bb54b58cb217ba80fc3fb203d529e2b883b909d95126a248038a537123ca534fa18d4e3e8494d8caa9f9b132c1c14fa1846e52d2338c6711f4209341258fae9f433e841278fccaa5f0394a9755318dbe0a44669552f81d203b46cf41dd8b320772a96c05d01ca0a6c05c53618da24d829b7c57926dd047e07e81af023d54ae02891d0aa53466c2b5952780ae13b2a92c2db0649548e2479178a117195c2fa50638ae613ca7f7c18702fe390a797c2b304d11e1e3c3908a9d9716c407b85b49d8f1a7c2af87d09d8b3fbc83185f920f13966762818502fe3962762ce4b030e3cba75bceb71c493ac67588e1a9d7b38ac75e81811d953ad675a81811d893ade76381811d6d3ac675881811d7d52461268e70a28b0bbc1b34f1b808201ba78cd14502c2055478d4d799af205840aa8f189af3548c6bc4f0d887a52426bacd7502c23c32a91c1571bb135d66d981571ae95486122824106120832a8fc0310789547601e8086808f00f40238db4aa3704049005519820205baa8bd28704d1545624385412635544e243931aa97b06bc0aa94bcaa230dec1e2550fa50e099aa86c3492a17030425a55098c0a1a62a83c0f9096949de0be927687a70dbc23883d2aa0b00f40375503817e034c25a549188fa4e42753c1c502e9358675394911ac1540603b80751c8953fe0a78e20a9fb1ea439450bf8dea16ea646c1c9217d0abe0758c8c8417082c157823ea9f71094a7cc2df062e015417954f7855a34cc8684cb587e632d2a7ac3772745475e23d846f0b3916162c291d70a8953ce37a90eca9e31ac436654ef8abe046c27354ed826244daa75c6930a8e152c1c293a2a9d3121c21354e7866e0d3aa72c6970d161422541ca831286144c4a04a9795122a5c28a89469507148428d8a828fc316040b791ad0fc14f4616f93d0a9c7200441f54e1899e142aa6fc317226d537619987d0a3171a6c19985612315536e18b8ce8a23f1b4488f539da1de4e72a6cc0591f49535e2fc9040a2371aac88d912682d705ac23f8504a9ab06e40ba54d381da126aa68c19502ed533e3088ce4a91f00fc07f817f01c605bca47806ea99b11dc99554cb88d64caaa64c47106de0f42a63c0ff035a05ba667c3fd0872333aa62c597036223caa61c10d19451ce601f873886bb0d743744ea782b605547534d498aca3522786c1551e19530638e806ea97f15643e845fb8bf63f62a5ec0e303b2483403754bb87e24172879d0f30e5d41ee2ab851320f552e60a8814f1b4552de34a8687062952d616d82fc9e4b15b47924845808a21126fec46b1bf9520e0a794b4a8ef15a4a3b541b8132506a320c64b0c814f3632593cc9bef1be46fb4f178cb63c5a97dc64b25f5463e32b918e9abf037c6af4cd581ba335247ac56311e9504e2b49412a6f71964a4151dd8aca4772933c03724cd04e602f8138993f054c64f4c6181e631823bec05f0ef9117e02f937a88bb117c373845ca96b06bca3654b387f6010c0374d3582aa37f41fa90fb101e00540028d34a96301d48c4533f8d3a4cfa8fec59d23fa1bc2a57c2cb0592035aa56c5530e0d52ae02b910d026952a602b83c28eaf155425f811b09c21d5c0c554a7855a49b2a52cc230c9a2f2a76fcedf1bca054478d54a3852e0a541648268a94315e4893549f80a6015c0d0530380fa01ec981549d80f60204231549b9a86382aa4cc1490a165164284549782920c52a24d43f289152561828698a927171c1d585eca923056c0a78d78a91f46b438c544d8ad25132a46c1eb1d2d522e25f84e4a913072c1a254878d6e188a7d8c3bf1f6152168b281bd03860692a41c5c9044217baa40c1b92299513694a94190071059e0248166a76f1ae49db4ff79f7a382c1258ff69eef08aca2647db8fb63ddaa3fc2df246551f6185869891eb160c8f442c784aa0b1c47a547b84a6058c19454798756131c27953938caa193c5824f6b8d6a3daa80ac1bd190e07da746d003202a09bc7465303817603149c94fffa29a06927d2c08126053a0e36894789ccb39947ff8e8304e23eb2732ce6504da09cc73b4e659cca09bc7d25479a87e4bfa669c25519a6) (ReplayFast.packedGroup 6 0x389402f95c108ce122424186fd1c4e38a43da836f2b860f4211cc11302f7562470d41418226386cad682ab0226386cad68e212b6a001c71284790226386c2fc81111c2606cc03a95c101f60bec3998115800e38940888e1301f6009c016806b01b256c406b8e29090211f471688271c4d044e01982b52b1608fa003c0070226386c02dce211a760bec03581152b12016c70f411585563faa089cdc3006a044c1f49599006a044c1f483eb0222384c24995b1028238b469d9259022a02d40d98e151c5e100c71194b30e3e1f1c24d843126263bc208ac035022234ec92c95b11c2603ec900811521f611bc38e8e312966388c82d8e2e828356c40888e13036e11b469d8115806a044c1f483eb0222384cae080fb022a48048c390fb0006530208ac11124b1044e00382fb0222384cae080fb08ce122c242847f1c5a389c71481b700f256c4710918722e634ec0aa8e16800f044470995c101f6001c233848b090a11fc7168e271c5206dc03c95b10e65001e69d80071c3e00d408a83e9049a569a003c0071c5200d408a83e9004e00b4035811301f205ec8f8959c800f00d408a83e90bee0444ae095b11c5634ec152814124b20ffc70f874721f61df43b5871d1c3601bc0038238854b04440a090fb24b21c746639254822b044408a90fb0e3a34ec1528e1b0efa387cacb8e2924b2331ead594b31c46533c717477d806601ac08982a9198d0a9669d811521f61c7412682a51c3e02ac08942a5822238bc202840324b20a947144115822a02d40898e1f1a761df492a41418222384c07d925902811df615a9508822b044470980fb027a496469d41138556044470995c101f600d4013802d00d6313406b80d901ea34ec70b8155035e04f43be90fb00ea000c38e8e1500de044c08a83eb106638baa84c1111c2600cc62681b7036638b470a84f70226186c1204cc7ab7e38c430c82408c1f0adc70d82ad2b59044666381110556387a088d5891c3600cc0878111189a38bc71083070486183ca845007a00e34ea663d5c51c3634ec1268e21198e387aae4c027005a01ac06c95b101ae120c71455c784d23872ae2d58f2b89186e30a861b0d315716019823eab83570414c8033047e562cae055c387ea34eaae0ce1b0542387414c803304d1560e1819582ab0b476469d859508da56c471784031c4652ccac287170e3e1f7c3e38581106214b421890ceab0b06dc0da8e132b0a3852637c1b118dd4d7e172935f26cd56fe237847908ea38a47128e27010205ea650cca100dd56f62c1914ca8fb0b9c088947cab77126421890cf2b7314b42c055b7857256d6035805aa3e30ab48f855adab12387aad4c0e302c201baa31c2a328c5117e22f83d0ab4f386c6e1c6111c5d01ae69d806b2b5a38a4650c3ff1c550a96a598e2280d756b4714806b08da072c716406b9a7601ac03a81c31c2901ae71781bd1c2e56b471495b12b5238940358e1b01a60a94718860919ca388c6e182a11c3a072cad383211c5a52cc77885991941370e06995a91c4a0a94718860919ca388cad68e292b6201ac70d80610356475438d95a729650a96ad68e292b6256a4712806b1c3601840d595a7054a475438d824b296601bc70c8e2300760dd420185e91b863152ad8c0e71a7556a6ad895a8ab670fb465955b1ab5a38a40de8e1708d603acad7cd351a7556b669d806b1c3638846808fea8f0f0cbc3c355ab81ca34ea035c06b2b4e34ea1ecc4791c6101ae068806b2b160912035d5a91c5e182c71886111c4a11e469d806b1a7602fc068823f040638641278e1f05aa34ec710824f06a6387a035ce251c6217dc0d582fb02861d243da83d707b201ac00880150efa0a8cac655a7ab4e0554ad4c1c71c25569e0de8e16ab4b0bec11f55a39c5203e41278e1eab1b563470e442f81ea10baad0c4692b3f0db420c414588d61f0c8e9932a801f00340078144ab3b38c4060846f08f211ec23a8e291c4a38b471383e12212160c86c559b81f238a4235846d1c4a13fc7164c6f88da31baaccce292b2f1014717559582fa05d291acc412469564e1a98e20ab2331a41af8e20ab1f0c1c710477788f20f5a12ec2a304ba1ddc333558d8416562e1808e20a4430bec70e92211c2956261268d3aab0f15048845585920e3882ac1d58322e6385aac1c1ad19363852ac0c28718914abe30392aeaaff18aca1cc65926e9416e2018cea811f023c0d44df1a87237c41fa905aa8730fb41f88e048a2314444c0d4391fce148c28e8980aafb24b44988513127147fe17891371eff015409a46f38dde1a8c3794f0b8a3614845eb4f01849e3ef2751c4f709fa08326cccf7f1b3205647804e3982b2057c0b08ea29c6b038c8ff4a97952e09c41368e38952f38d41378f0a95072a0c54b557b829655e635c8508a8a315a4a2855778aea116a778d5771de210e47145577887610cc713557580b20f22918c0db246155ce0d990fb240155c607383ff093e313c037556fa30e117cab6c01507a13ece7d98fdd0496379aa48c5ad18753b7674294911aa93b6676e8d71049a3b628fdd1fb0dfd14ee1fa83ed1be51116222853b2a2555ae2af8561173d55a626193549d7b1dec13b4e578cae55a244ec4bf0236138243fc07b00fa068443f889d1cad0216040807b00fe01f40428e751c8a10540b488b690b3216475e55698ae2)))) (q (q (ReplayFast.packedGroup 6 0x3d9e19c833314b13c560348fa887971a7c1e54f0981062a5c78482731e293d7e01080330269330e0608cc29ebb00cc01b8b9b22e20f1a78cc12d024e34ba778c057195d02ae29287cf0f6e468c3af83d1016a02ac0ed4edf88ee165c1e895570a491eb63d6871907a202ac037412589ba0492755c47d084d3aa61fe94c5241a56a2690c15d055e34846384ea381fe1ce273dc4732499399e02a8051034d38c6085902a9c5f161c2d98e2d88fe1432715c2df28fe4f9a714d53f2525389e8ac822707b1389611394329c47041c0bb4e21809e473a70fc1071c3b06e40bb4e1b81de3866027809c8c17089c373860b1c2f472417b4e15806e099a6e8c513192936566e8901307f6403a6c9cd931b2a365c1258f669b2b093c1248d949b273d7c6c9824d1eb9384e019801f0459383e1998c949b8745642f84d999ff63f0c1258e109af735ec7b28fc10b323eea6bdcd691af6092c7b785991ff135ee6d185991c1d35a699b8ff29ac7510c17b4d5da54217c2387c3950e5d0eee1dd870e9a77171431593a899c753e4a6d4cc7844a329609682f69943073c1a7879f0ac21b6a648c3e12669265e19b832f13b5261623e844304b509b64cb8984816f02dc7428e6704da39ea633c4a921bd31365d6865117f52fd60e2914c97ab3b7c5ea8ea902be35ea5eac15902a6358a558cdf107f637ea467c1b903e1219e2e38d0506ea1b7c2f9477d8cb612d21a1d523068505b6033816c8cdb03e486c46199e323662305c3ab077e13aca19445f85c6049c8da43d98cb217ca19fc10118cd0c9612b82db06620c92187c22502660bda152cbf517aa2f7a11fc6e50dc6116c23180f3013508e632d9426846b0ae4938417b820e534209ec0e908bd02de05b900104e23eba05bc27304de3e9a035c44323a2008c8b5403b81d6338a007c45d0cb644242b38464800f003c69d80071c360a74150824b1c3e387470c8e2106a600ea003c00f016e001a007c17b027a003c712866d0186030403595bf1c6238bc30490d082f704f4803866d1a7605ec70c95a3001e3894236846f1c5a38c430c833e801f11ac23c84771c5238c40078e2c82f7080c33680c1048238bc992860b07b2389209ec13d1c36001eac580071c2619b406c80c11a7609148ad8e19049e387c71780f901ea18447148e171a6a389209ec0071c2619b406c8d3b00ba09341258e1f1c5e386471080f901ea0d4c7148e1702aa06bc09e86eb0e2e05ec0029186827b001c709866d01ea385c0d78d3b02aa01dc03a9221027905ee33680d9194234ea0b6c203246904f633680f91c52001c70980d91a7601dc0068e1d027a329487d8e230e3a52ca003c66d1a7605ec07a8e17000e05847154007800e0c0c710403b84f60b3a003c17b000e386c15286b50471001e336817b01ea385c0038e2509fe38b40d880f91c5211b4715859b1a760ffc6ae803b01b201740b6823f07c22ac44678234847f2b4c488823584661baa0b6c66d02f603d470b80f91c52001c7128e2b09fe38b401d80d91a7601742fb95851c4e08d408840078076468c336817b01ea385c07c8e2901b234ec00383f508d635a4a6483d71c62389c2fb83211c3a0a840b681b1047d08e601d91a30cda05ec07c8e29018234ec62682a50bee4c6427d8e252b36493a01dce2b0cda34ec0bd803b1c360a9435a871701ea385c07c8e2901b202f405d8007189a0ffc0b0823929663864711886704060c3c91a403b8f9e1c5c336817b01ea385c07c8e2901b234ec1258e2f1c32388471583ff02c2166cad494b30a4a00ec71184d5194a17a470e8c5505423894235958302d905ee70f817b000e01acac7814c8e8f11f43a3466d8cda1df40bd482785d248d23bec66d1a76093c70c8c911c4119b63368e1e8ed712d408984b90cb6436a3a3c4071ac919b6ac98cbc8c1f536c6e64485841a090222fc29f23a9004623581af02ae0fcc22f80112add117e0ab83f3035e117a19fcc4d1d46516a152d58b1b9908fe6648e2c84730104ad48e17049e03d470f41418c1219b208ac37520b5044e25a856d097104460d8927e80b703e48f8400f9a76003c02d8e1f00d238942388e2700ce386c71080cd017a119c626824b1c320b441448eab219610fc25b400f822201ac00782ad02f10446003802f003a00c40408e271c5e11c47128609080a4ca202dc06724a9003e70f8d3b049a386c035800f2b160d22007c2b724a9001e035802d004e00d40038e2502823854007846708f211dc238846b1c6238b47138e290a82109c489860f27dd003e0078e2d0226016c0a08e15000e38940888e13004e08e470f872d1c520454ad78e16822b044c11c95911c3d044e0898e1b055656b202dc027005a01ac06c95b101ae1204714400f8066003c70d82b52b4a003c70d82b50222384c0db95c101f6016c39980772b19016e01981150bee0902007c05b2b12387c0038e25047e38c42fc82ab0222384c0db95c101f604540078732847f562470f81111c2606dcae080fb00d60ab4ae482a50e6608fc17d8e1706b20cfa152c03300ee571a11fd5891c3e0ab4ae481111c2606dcae080fb230e1ccca7f82fb2b6d05060a082391c3d05060a08e310222384c03a80071c4a5704013802d00d60ab4ae4823f01ae03d407c8d3b1c2e38a40aa846b231108fe0a08e310222384c0d98075000e) (q (ReplayFast.packedGroup 6 0x23c49a785a92ab146de34b8d6e9edf15948db4d779b2635e40b081571aea09246bb4d979b2e3bfc0ac8f789b47019c7b28da304963dbaae0d323030e3b72adfc46b07a156de296816ea9771a5c279506980ce41a29e7c6330ce14f0e04c865b052d4e86053806e98f331e48284ff98ca23fe2879c6510b7e43ca8d5c1b103b517ee03480670bf640fa6d8c06900ce01946d891aaa5a304c496890628017002c9e09252a3cb16fc9d051c78ad616c28bac64b279d41fe2aa94dca0d30924808c24f1b8137fe1988333138514ee29d8e07297641a230ec6950d161a4434b862327861872688c0591a2120d615894c08a7720d429d8dfe938b28f419c89c49f2f18bc1d986c70dc61b948f24f898ae613d27bdc6870d1245d27aac43510153b2697d91c70c81397e72f818503023b2272fc00702fe397a774cf891eaa05fc7744f478c7e4042781c07d1e05393e7cb859b20fd14f603980791c9d0e0e29e8487070504462cc81109d0b3dec74281811e8d56d635c850b26e61a3c34b93b6ab670b045524c2788d210d424c8c27011556c603b807300f239d2ad7c56b09e9512684684f2a76f4edca245407887e501a1cfc4dd00960e7aad6c6d10d32134626984d1007156ae32d8c66ab4f11bc24f55a58b7606fc2d855a388ae426aad0caf90a46255aa8dcf8318253806a8d8a0d0ab62eda244c4890851314e03f8e00987b01d461e411188d203ac0888c52ab3b070c68f559b817e034c25c554faa9e439a7c9d59b1f261654841559b8b2e420aaccc339149531ce2378c72a92b50fca4a5597838e05328e6d1cd0341564e0d081a90ad251c29c4d13706814d961d09388a1fb43f482851cda65a45b28a7c0770536475254ec0f90971212e9b2884b299129fe0e28487229e00d48e6486988c221a422d47538ea62f0432a8a9c8ea7194c3288a7e8a6b14d43a955918d5215e437847dd84a60ca229bc7dd0a6d44be897818aab1f144c756551f803a547a9bbc62b26ed56365f4864d1745562e2e283d8ab1315e479c557b8b1255eaac2c51b0a4627e26abc1571aad560e1a79217a42e32aaabbc241251e0aa4147556f8292045aaa9cb070ca22caaaa7d45926e554b6a96875eaa7f433c1c1850a98ab01642f48c54aa7b01d4298847327a554b68d790508e6711d43995529898647b2a8ec60319c9481e2ad920695ff2bfc2ad89d6aa3715642b08a2caa130b54147550583a6539aa80c1d7245d49d60e9922e9e0f425c93a4ecd9d9a52e478351c9899647227a8cc150a2a2fb25accf5116b153fe0eb81cf13b947268e48544a9fb17cc20185eea9f32b6c3258adea9ab2d843258b629333268432589a4926b24d45ac8a2b039e2662a69c99b12ca074c49b4ed1982a3b4451d51c9899647248f454d18d16142aa67cacb1f422f9aa63cd2723d1236647a858311b1530634586910d2e545aa59cd3f291f53542d948bd835a22f293fc65124fd496607b9258913b154444e52218d5248822cec1d70b393ea60d68fa89d53010c754401181d60042925c1af24953a9e2118ea69c6b06bc71a547f80ee54b266cc1bf19b116162b18584a8d311bca6953a980664ea29b2c47126c9517e21995a0a4c31be4930545388d656caa28c65b223d44a61409128998b03e466253e58ae24f92163d1a9058d512e06d9504a84f05fca634f258dea3c92895c5652255386e0cc8e1a9c3f064470f541980e65402a06c4c32a5145b60e0916ca7eb03ccaa752678062499a9dec2df27794fae325940c9dab3b5431d48e78d72239a64fc0fd193d4f9e173944aa753007ca0c539b82a651a29c4c56728a54bfe36892fea59715b496548078c96201a9b3c5c727114a5e2a89296a6bb0b949b3534181de426a896c4011911414e02a912c917b037445e50518366546a6fcc56d0b761b8c22d4df184de54726b2c47d1ac937be0e192449bd7150487742b3856644026d8c6891b612ac65588df107ee0fcc1f78dee95632ac46f583fd07f237e26f5d05107fe37aa558cab120a54cde09781291a5d47ae2b6865709520ebc22d4245856a09124b1d1eb0bb924d649a81d103ae27ca49ac93512c53fe62ac83950a2654f225dc521097644f22ced22f242e3fe2299c59d0a66124c2089576a66b081479751fd8af247f2999c1370a1d4b7631692dca0cb074c832532583ae14549ae52f1847a0852409c2d91025482637c856f24114b8e2aa816927e944762b7911ca07b1ad41f0903ca543073c917527f8aba4cca938c3e10d6a130c282518182364602930c56f2aa517fe2df85fea4b3120c11a5189a31247b2832d1272682539a558cab120c93b2e76584b50b61495661086611845493e2b3865708460ea4231524d8c96194c53152218b864b8a90dc58d28a147c634e869f16ed3c262e682689c6f089c6084a979e122a5c71b51cf898a160c47a8d1706ee47266938506a31316c49cd85b4a2e717149aa50df8a160414a014485862a0ad424242d185560b4405f921aa0b73da478881551b7140ae18c8ce8a02716fc387500f85be517a803c2db1025126e235849aa00301241cd94fd01113ade95c86c31e72208c2c98eb69ff314843614ff38cc24faa1c9c593245d0e461c98b7b07222e8a7f5c2ef062934d62358d349f8306bc0ed4fbb82ba0aba7d7c15d18e13ea60ad948e9f4f55e4978814924c1) (ReplayFast.packedGroup 6 0xdf4286491d97162dec361881913fa368c763489d96f62474297896f11391e2e8c2878a92df4fac5bc491d95f20e442b4852f23e22e2c55986a30d86206479c87890aee482c0b18b750a8d14be297887390e62be2297c52f172d174e2c192608a5f0e4457c852f14da2bea297cb8b16f61b0c3518331065e1b6436b86d111fe3ce42bb8b3914de2dbc72a865b0df224745c34391972e174c1c8852f16f6146c4b9489d96ee146c4b7452fa3e22acc3538af905b61b0c40c8789241627ec5bd852f1705174e1c885d3113a0ccc4fc851b1af9227657a851b1299174e1c885d310e70ccc4fe45d38722174c35386bd10321f2457a89d515ee22744a645d3954e0ccc4e34391972e0e441a08a6d0ba514be2978f388ba72acc35386bd10e62be45bd82db0d4e47c47488b830a5f1af440c87c90dfe154429785d3258521ce40c87d90f922ddc5bf8551097e3ab437f92b910e604641c485391b252dce0f58f2d241249821c8cb9706820e44536d3c124c21442012c0251bc50e465c58ab315f22e0c5bd91f11956206435383310f921b6436b91bb097e3ab41c49007023217041c888190fb229b429cc5750a7127ee4fd8b7e95f740d45b9851b15f52dce4ac832f129921ce912881923e221cc3e88b6916e652b45b3503595ea0cbc59b4d939b262e2a819c69d25593ef602c8ec8952f2a5c0ac8d408fff1fcc3ff93cc9aeb130c94d40cd89e6033426484c7044a087c01c46018c024c025b5c0c301a607ba439c8731aea2daa745c1a900a60a2a743ce8b1f7a10d42198e869f7b40cc21d8e889d173a2c82184392069217642e81a68bf7382c7de8f290bf63e529cbd1d10b754dce8e8947103494bf610f8ec89ef315cc09887b91f1235bc02c92fc967735e47bc4afb95f60cbc59d5349a88221da66fc29119be0a52964c13126912f5606280d101a6070c0de8bd525921154958534f83864e5a9a4c69727a94cde7af82f68edf086c6ed82c10edd002e005944898a7002c6294f0380163c0a983c00b2b694be600595ac89a3002c26852e980164eda829c00b20a54b8e0059494a5af002c99b5259801649626f7c00b1bdd482600592089c4b002c712460b8016182a6e1c00b1b85358e0058d629c4f002c7134f5d80163d72718c00b1c614b2600593069a5f002c697529b80164fa278cc00b1e313e9e0058fa69c57002c71547bd80161ef291ac00b2469209e0058826a4db002ca6c405b8016016a11ac00b0469499e005944ea2b3002c8ac5253801652ba0b5c00b02d54916005929aa3eb002ca2651e18016511a7d2c00b1f4946f600593bc9d07002c7414f7780163dda807c00b201d46de0059428a32f002ca214fb180163ec28b8c00b27dd458e0059432a22b002ca1f50d38016505282bc00b20ad42ee0059170a16f002c974509f80164be21b9c00b06e542360059266a0f7002c93650698016491268ec00b1a39408e00590d29ff3002c88a4ca78016329a65dc00b19751cb6005872c82f3002c0bc4fb7801642da771c00b2175035e00580d69dc3002c84f4039801600e2764c00b211936c619b81cf06a1328619b8ca09b47192c5c94d938ca629ba5b4c5510aba2da26bac6510c962db25eac00b01a6540c9834b75897a2e4c2e09006923b02642b3881920461fd48dd84bd0cfa0e242a285d7193a108410b8a9d052d240e32d91f48e5f15741ca8ff90cee19e4964872e91ff49fc8b148ad8a3622b229cc0992836069c208853891f7196c04c829491df105476448eba75a2dd2456d27f232d229e07984b490e719445c5486d8c7217ba432c56529d52176a4081a890b70e9c3894853801604b4a22476981ea3b8a067c23d27f5002e770800b063a3b84967800a81970dac1cd40bd844e196496b40698cae1eaa032c6512959009e372836680371be48f0400b8036002a012c57724c1006e03480251206032c05e8065004e006c3b48873019e23ec2b2856911de07c409a85151ad9033e01280cf019614b42c792528ed323fc012890310da148479c40cda9760bda034c0cd0ed201a2427c13122161a5c83147b98262442c34b84ee8ed323c49a7863280d3033401280cf017a01a4205840d075a12da0cbc6ab2405055e19992e2819b055c0e6802512062474066885b0f7215dc2bc8769109e217426581968f731a8c83d40cd923a009448185211e721ee43b480cd114d1ee60128903123a055c0e680cd0d4641ec45687698aee3b8418b8db0819b033406591bc8bf70104a5e45a586ae1ba20cbc06900ca143c35a88531f4221920abc02500ca494c2bb93490d6a055c30c887310b621940cb85fa82af0094929857702ae21cc42d81971e71055e012890302ae148428a88ee82af3edc6ba4067a36e0bda015c2ef190a5232014c6a5197d00964368067004a247428d88ea804b00940338bd51dc21be42b585bb19e20194203919905de368c0b081571b0d00969298ee117aa1da405e81eb0b521694863802500d2103420485e51dc21da40328027003600a409a802b0cb61ee417b869729a1019e9298ee117aa1da406680bd00d2019c0328fb71aea07ac2d490c7081a10242f2863326e647dc84c4d7580ce01946b682ef1b2635e48348d74aab30bbc6b6530f85de19c25eac86d1dc20194013801b17aa18640f58135004b15ac77086f9019a032c0348025261e))) (q (ReplayFast.packedGroup 6 0x256252ec95b0a462cda4a5c94b14ba0cc4573494b866a0cbc525492592960cdc19789249297249c199894a93df27bc1998aea95df4aec7d84a63abfa298c1988aeeabfb0cd41978a54abef57dc572833313d157e6afc8aef066627caafdcb15065e2d32afcc337065e278aafbc337065e275aaf1c3a118cd534635a86952bc6465a568c69705d62b429e6cd1722765342714ce290852034c8f393ccabeb3104af9c057079129ee1878a7aabe31ad41f095ef8986500aaf6c699188213a4a5455eb9ade47b2af4c4c323365034095929a89af1a6c2e0926509ae1a0a831d0631595579e54a8c1315ae0c9459355e595ae155c5654b7796c22f845bb8a32a2174aec427c84f2baa442a794c1511e51578e1f28626abc31b4494a84cb2535577e5ed855b142d57462a7855b143d4f9634b8ad1a7ca0eea562cac50aae2b425d5c5630ada2eaa1ddc2e1206a0eec8cb4b0b9616153c5864bd7a7922f5aae6d5cd1442154c50555cd8aaa15845d55383a70657442b08bb49adf0ed41d190351d9235ba27ad1dd0a9a237427695cd09e9576e1f086b50986437c8d055cd898e40d2ab5c1eb0ade523408381a49e931b647a44539871214e2528ca0d067229f24ddc9bb13be0ce452849bb86620ccc4dd4aedaad6277c19b8aeca47f48fc34c557baaf6279419889c0aaf70ccc19c8a56aad70cbc19989f0a5e706442d948e1817e4bca3bacc910eea2382aa4cc9b2bb553662bb927ca92b1544a4a506397d22a1c1928b14923b04c4427906304565732047c573026224743dc8d6f2b5e1be40f5948d0d1e5364374808f187d53462c1936c85af245c87c890a850f0a1c16b4d3b845634ea1eec61d07ba465a9f4d57b0ac255229e0c4cb0b0649f299dcad70a262b2a504c54f140927864f0956b141149369268a170aba282a926c55f0ac22e82785d4d11e150ade4708c91056e1c524e8cabd0ac227427f7c33312dd3cae7958a190ab62f72795c5570abe28b2785cba30ac22862758c31f017936967588fef1b4a3caa6c9d33b173a154c5e74a15a49a2852569cd9327822ec2529d13b1e1a102a50ad3e914252786ab58a14937b27844de833314a5278619c833113c12b1e5698513158d260e7858982abbb132c8f485451a4e576e89d850cabb356740e191e705e5575e17995d5876a0e8c8cb55d38d6a0f8426190df23314db690d84cb28264db2a0bc697282d4b6617882f9025a465a561c85305ed2aee429919705e5273e4e7855b0ac22aea4e5d2d91586156c4e5524d8abe15745034a61a49a29845af4f7f85e23dfc1794a118a3628427bfce131efd4cde17093368bb719f42ed49cf939215644e755d1a70628aa55bd5d1156e15844e555d18abe15744e44c918d6a32425a0cb410ac227c2514c5611451573e2c18a6ca883510414855cd84463b22ae5c573026251e43dc84ef09923edaae4ce292381571e32d8cc0ab8b57145068553144557162b085551759570e560856113a556d61d582e1206956b62c48a6ca42b03cc90a4ab98ac2155455c557b943e154c50355498aaa2ea2578caf1065e0cd452b4af194ca0cc4578511f8cae447aa93ca4506622ab2a6cd11d18925232a68c55f0aba283296cc55f25b146de1d591b6a1670ea485954bf852a0a440788e18a89f4a3ca2754bda83e04d2a5dc05100aa06a2a57c4cf28854eb61d593aca9333b2427651f5a5fe17248fa4bd99a2e44ec8214bb3934a193c4a24b9f973e2ecc2ae8bd8a74f4e9c5ee855917454e9e2ab93a6931355245ee8521131152562ae8bac8b0b345c2c284289807196460154298b8e50a2a40c0c12135513e12082a90521513660f864f153d512606080d5096d4eb62e283bf2759389681a8e24a88f130cabd544583964f12a21c6b9293131660e18c58a8834854149543f8d72130c9de54339f6e171c80754298b9240d2a0ac5c72a9d4fee88b941e941315745044b9f8aae15645cf4995a22e50b24c1c9950a26260a931d26328b14fbe32894bea7d700dc011822ca7d315845ce53d58986143a9e6cd49090e38a29e0c55d17ad430e2618cf12332430c6f652f383c215a40b892f2a437132c90d4e29898a159471452fd861e4bf29dec6990dc213ba9dbc73f058d4eb67649266a6ab0ac478452c980ae0bda846c02321194b1634985cb09de40d60999034963315442ab8b18a55b214c0d452838d2618542875209aa4e13ba5b4c51716d11fb6351854f0af21fb28f8d40d078a54a28c4c331165d461618b94eca30347fc7af8149260d410e2c19282a06b04ac01c4ff78582487a7f3c55f0aa2287a79cc23d290d364e2ac855717392e0e2688e2a96ff0cf406b4b77866e3b1a5bace3126a92dbe266929a96cf041c09a4afb9c163fdc7808c39205923ae4758b6695ef146c8c0411f829e047a57ac225007129b6261856b14d92a9e1c4952894db46248cd49fb8da2158c86d49f986724cfa4eac14f09cd271e198933e923b04c49648d6e8a0f132c8f494311936143428383e523b121ce04c857503490e461c88b968a5f425c8fc91270aee14bc905413b8af204ea297c1631a910e46559852f15f221cc1c889fd1956378c40c85770f12482c0b18169123925be0b48555258924766a48b82913b1bec85a487390e614be8928391972e2dec1c8889d0a5e24747f3856311ea160c68b91c91a4e) (q (ReplayFast.packedGroup 6 0x342e1558d0aa0c3418470583fb20f958a602c83c4ac470eac7e7483586ce386c41a828ea10b1a747f74b93a10a2e3e5c78b929f9f465c7e7497d8c76405a24bc49712f9559e27583a7253240d27f1d039072123466c788d09daf15c42314dbf9fb2056478849a79dae269a4bad46f12e936ee6dd8dbf07fa3f8a6ddc3ff07f236ea9a8cfd307ea3f5a96dc8090721404629d83909f970c7437b83669f5b08dc6d24f9f863a559c96d4db39f3e4d446d9824d1f593e7e7e590111f3d407e02b94bca033015c1e34c45a19a31127f8d01f20513d1e7a38dc09fcb0154103869920a6171c1164f479fca0fec7f842719f3639a41388fc49b933d1c1268dc89e8f3ff47a390188797588c1e58ae0ac4726fc95c53e1a7c20f1aaefc3c30962572e1ba8808a8cf18fc84252cd806a008c09a492987b2196449490daa47f1be4966492d8daa139c9cf492b82320bac91f4929a946014c22b95a326d633ec06095ca871f2164a338929125a0e3c49555ad818256b28aecde52b36457425c55ad81a207c2969c2ab2a060d22701c4b125a642ca6a8c47f15390d661ac82d09a9b00fc01e80069a97352c6a883ed1a99077e07181de9b9f015c02c82f89a87380c6e7863f1c21211e6a18846a6c712042da43b9862e15ac37c863b07720d54966d15f1bca12d42dd5087862e4af2840d2551b31343607c8d0ca0ef19749b1845ca01b421c806863f20ed41261fa90809a8326a4552806d1a8140e68248de707f640e28f9c44f198140fe06a80c322064b3281bcde720920fd482045cb8d2a172c2e68fcfa06a0bca4d3c9a7206d379606a91f297d70bc4179805521c12eae30a831496db093c7e749a79bca0fc481f496f9d0e2db21e5ca3917d6157c4d3811b0d3e2b9c9c689bf16660f2c4b7838f180e2eac5e486d10cae436a99ccdbd202d2b9e99c822715ce0be2168c2d106cd2da65ec8b68a92b2f4c2aa8a18a5e71b442b49356a4cf52549fc51cfa2b2445498045598ab2154c2b08a1c9fcf2f648ef919b2a52345c47a8583239e3c349794b3d967a15842a989b6967b26cc2aa8a7295fb2bf42b0855313b52bf657e855513ad27a6b118b3d0aaa27a2697cb010ac2277a509cfe7179e15545094b898aaa154c5024adda46634bc9334ab9a78623ec15395168ddb1b5454c86ed08222e22102d3c325d6327411c820524da504c835495b92b6148428d8b48939b198456e49c9957227242a989cc9457577c2ab855f14552ed6ad6855d0aae2ed2953c07f00f64a9ab13c7f50f92175433e84e48a733ab437f81190a713c5e03f807b05293096113865b05ee3c5c34a8c249e2f089c95282f71ac61a5478b4e179d5a1bfc08c83891c2d204e34d86bd102620628bac7730c7a5492409c5c1102645d2b12ccb7239e54a23d9c5c124ca1ecc9bc47758c561dd2aeec5630b065772aa4c8f51a2e160caa456238ac2154c4f656218aca23c29e4c69505c60b842f983a9077a00e25ebcbd7279215445f741fda1f2190481382a303f937a63268a4891bb4acc46e4a2797de15545134de1818209a26e4cde11bd218fc6e4561f81ce01bab0ec227254a4ce417883a5076e465ab0dc21f2469586610f8d628c17182c952822712c246d4a3c83bf232d42ce8598fb7217535bead78d6f043e019a845c65726ea422ab0bd2a5044e117c8da869505c2257e85b83d892b7256c289895eac2b24c428e8928ac27089c1d98960954f2a9c93253e5a7ca0bcab08c1d114bd583e2e29568ac1b15ac478560b839e27d2b04c6b52c0f0f94a01560584464fcab01d2a5044e4ce459b82f106ea5662b00d3c30ed223eaaffc63920954b4696892bb07562cda8a0c65f2282189aafed2d9043e2aea910c237244150be1d591969f4b32747d282389a2350bc0988d1125a1572ea608290ab5b2e842ac8bdaa7f74fec09a4b29965223fc58255a78c9e2992accc68b282d55ce197833514912b9652d833115c94786345941707b6465a82ad2a50cb217bc34a9054a31f330c81147b3842e0e2457547658eca1eca875cef71c16056c7ca5055a75e47824bcc1cf12f128268c78e57141138969c98a5496af4a7c9c2918f141350a482a4a039412280a4fac9f503ae28b24b0d2ef16b20f6434a830e8beb4a9432c949326f617d41df8e24926724cc875896116ad05ae06a816a999f036c6674f5d8d1e3d721ddc697077550562e29414a8df1aec1c852838d0e4a0a397c5130e5d03b607695a69be3036c6f84ea3805e3a8a65ac0eb1969077607581dc9a6b038c69a50bba16642ea577caef123b4aec48e5447a88e56b2648c62b1921447637c911ca8034aecae540cf8b9a033a3dcc5730f713dee3178f7a9d4f159c7534cd981ee33629d4c035275147fe370946ea167171c859453d80ea14f28dec297185a0a52299c54f0a6537462ab8dd09f630b7c8ff4f77820255ca639c29f18e505ae064816a999f012466747e1836a1f827aec6932379049602581249d4700847ae4e2782be3a8a01dc1b1007532d62358cb483bb06c40ee473982be1ce2305d2a50c152d669528e26966f3ddc96c4aeb91f65004a0d49f1926a192c49990eb12c22d62499c9f11266075c5134ae780ae32e24ecc9d9066656624ecc9d9066226d24dfc9bf06720cc44f149ab866626aa4dfca55066626fa52ed409066a256652e851b0a2e) (ReplayFast.packedGroup 6 0x49c09693728fdb0bbca95948c8a2f002c18e8317224a24dc88e85110fda145a4a6d5e128e1002e1a9800a928f18ec191493fa212500c01a939c90db19ac6cc43b9a0e6519c80542a985524c62091c5f1264e4d22051c6b50d32180ca01400b81460c8c1aa800a814301649f0400b8146002c05082ef05d2421c18e8317024608ac11191b300d20ef42888dbd27fd05de0bb8ecc8247028c00580a105de0c7418b835722b60ee43d590a90722384c5a9812282ef056c0aa8eae824715b48cd85bb0b6a113c22a85890b0605dc0918d6d128d0ee618e800b01420bbc9b48511062e456c9ff80a381420c5c3f6822b044e028c163915f0135002e1aa800a871f20246408b3282a32ccc1c840a381421fb4111822b05d2421c1c7400b8142054411382e900160c5c8ad822b01460b1c8438223077a0ee449b886d0b66498c4044937862e540c1a48de52a15211e423949a8773421c05082e902a208ac111822701460b1c1c7c3bd0771054618b80a10016456c177919b063a0f043f6894d1666028490a8317063a0bbc005919b22b61fb44a682e92bba054464d919b07820e3c49f8d7d0a32148c5f6438f9dee3e54705815b071d0546a8181511c5e24dc25a80f3129e133c8c88116929f05dc4a741519db205446c3494f9b4a3a141268d88929b25d4a378ed916fa046c4ff4947926e570476c4123824635f449fcee912530ff46c441238a4614640a88d891435002e05082e9210e0c7418b800b02461444614893f2b5a440c61d8df5128e08ac11183bd125221b24a3c51102ad24fe18e81230a22002c05082ef062e055c11584b111de24a6aef906091df43ac4b9475784460ef62e281dc82af12c428b412386aa0c7400580a1077a089c174822b01460b1cb0783171b7a130c3ab85e310da421c1d58fb701f61a642f584b109aa0bbc1a5835726c2202428184fd02ae3b6476e93230246061c0af9615127121b63358b8f205e38441268ffa8eaf028424bc2ef2341055e76c8edd2646048c0c38151092e055a1dec00b01420bbc18e8317077a1d5c11291a107120f141ba84b1238220245c7946f171a2e145ca88ef16e11d5e9f191a0877b130c05082ef05d21ad43ab425d84020972005c0a105d2421c18e87ed0456088c2f0800b0a2230a41de400b81421fb411585e90bc2088c17782e9210e0c7400586e12ad218e23f6c31d0c751d5e27893bd00b2544228bc3c121090ef631c81dd9ed62dbc01c41239db23b749918187008a048c39b873b1a361d7ca418d8503ba36021dcc31d0c7105461dc815102b63bf41268efe87730ee4761824d1d7d0ee66b08155049a3a920abc93112721fb449740b78c6e12c480840a1877a251c050806914124cdca3295308143251c05083bd062e0c740ab82f723364cdc34886950d1624a46ae92e704ce02dc57d886d127d055e1de894701420bac8439243282a17c42f794ab0dbe130caf48fbc8143251c1de831d062e18e435a85c50772055c17b94170c220d541de82f705c61a4499b8947063a0c5c5a994e50aee16241a480c1056224a40509385247e15346d985171bc62e5a28bc5171a81055e1de8317128e0ee499b831d0c72171435a82eb295617ccabf95490c921b7c3738699297a099c91f84bd009e07340f688b5151246742bb84f715621d5c0ab8a97127f502453841579afa25a44b5894d0d3e055a3abce6514d629a4523893f0eae26c21dcc3b92a51251e1de831d0c760c8c37c894721521eac18b894f23364cdc1c88c7f08b21154599494f877a0c7431d8323128e0c5c568894e98ff0e4413380b710da2bea568c2eb0f561be4843831d062e4bbc536940d2a5235d42c383a7089e0fa496d4947863a18ec1de8317128e466c17b83c105c60e4456881ed0ee231fa568d19b07822d4ca9c94e51c5e2b442c4950c928f0c7418b8947129f4cdc4a74c7f95122cce8308ad195a20ff41fc8e0695a337cc1ff905c951330c471684b4929f18ec599494785d60c7431d8323077a421c18b92ef281a54a46ba8c7e90db50245448519128d145ea0485170a464b0c198894e877b421c18e902915a2282428893371852195c84583a9077a465c01c82f7020a50547b5886ca6931a4c34a86870b8e505417b934921bd491e069887695a340a4843831d062e491c17b82e115a2144431d8afaa7ab00d41e35247863a0c5c923813325de130c1759087063a18ec191929b1f7936ae34594d107ca36ac9ea5029863a40a417b94450a2254e2b1bc6111b6554e634586910d2e54e46d95445a0520bdc17191c10d161a5c5a9944529c9548627686e70be54216830839098ff18e463f9084a0530c7418b9029248f144499b92411b6540a618b902922be3862814c13325de130c1759087063a0b1c94d86391f7b19c4793c2b52a412f560e58bd49b073c9c9238d829f7315d490e836321b913bea5c83c12a3e31fc09887b91f7a13ba779c24f1c0938d61a584971c0a3c9c7dc8ef3008203f408e873b0ebe38d41278f9106be40a2b1ac5f11aba17242e38852ac6711fc25c54b98ae615d41e04d87a972361a629c21518a6189ab18cf011c150ee618e83b8a10b090c3384c079aba04cc6e14b33a48219c224bc497133528e660d8a39166642146035351a6a236e25e4ce87179158be6c7896eac5b19ac29d962b971e413a83ed1e3241d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c59988d08a2f12c428b86391012028431c866b2c55145e05b8ce329be028428b82df09624c04b0785cb0c76202446b4517826a00b425240b781424b3c05b42a990ee143a05eccb9004651641f492470a1102de05b80bd04f7028431c81578a22412a05bc0bd01421ad405b82f905e61a5c17182e102ad02de05b827b0b8a0aa402a82ed0446089c94881dc85531ad405b80a105e21a5c15480bd0a22147a13dc0bd0e21048e1788fb305c230e205ec4b10142048c31c80bd05f20bcc95e82e30fda0e4413d8425207109ee05080bd02464af417c863905e60b8c3f6887b072102f60918639016e0284099812b04f602f494891590a2e0bb4ada8c068a2f18e405e929109860bc47db83ab222109ee0918639014212c413d868b05c24af41c890350c7e0dd481c427b816e04cc9b5812b024618e405084b105e2145c8ec860b04f6087c994837507c64344599962e8c1733449f583e88a2f048c31c84b125b5048e05080b72a6e048c17c82f305c6145c30e88ef0c164a443f648ef85e612c41c890391b9e547c78a451785e60be431d860b045617a49488f6f0a2d048e05084b1026604ac09182ed1aea583ca8f863b1fc5048e050812291d718ec7d9412385e20b8409183e5257a40d2091c12b0d6a57ba05bc0a102460be405b85ed8c724ce205bc0a102460bcc17082e30d161a5c17c80b702af1444a01815707ca08ac95e8038824702dc05081230bd921ee25890368bdb18e47af8243202d048e35a80b701421444a5581570b8a4af4a0f94bd1dc60154a0181230c223a5228bd19705c6565c6d540b79bca02da256c639202d02de05084ad05f20bcc17080b7044e089428b863b1f9e4ce41f2861c816f028417982e305f24af42f686390fda4fac1f480b68fdb3edca4986e728f117b605082f305c60be425885ed0c3a0f942128fb71fc517b617982e305f2130c31d85e904563edc2798f6f0dca456c6d5877106cd12b695e84ad05da0b84345812b0962028481a85ed0c7218fc1ba8c071fc518fe09595ee8bdb1a2c2619606895b04ac09980a105e212b4113863b0a2e35d499c451780fe02ec062944103e24e92256c0a105e204ac09984c3257a35d47f286390d0e12b41f4837522224faa256c639096202dc7db83ab2c5902de9f180b6894b0b7c8c044259b9e3c521decdbb1e8d0ba645a8c50815f25ac2bc896c8147028c05783fd07fe4072057cdd707f2374a051cff11bb1028618b800b8016028405182e903d602ba1c7c1eb04b20d0c12a90c90e090d0e0d681af0306333454640af84b21b8436886850dba1a3c2dd85b5127e12b42528589068602bc834917906a6005c12a863f0e0a06b416142e98142002c18e81aba24a144461440a38142002c18b915f1bca028c25a911c81471b441a9825506aa09646f290c90e0a06ac0d88c2a8143028c00580a10f561be45ea86f903d615d42dd85b508aa160cab5914d2561028605080a300160d5c6ac40a18146002c2ba831d062e18ec050835f06c233bc72a839119a22a74599845910f604c409695cb078d0286174831d0146002c31d91250a2240b4705838f1f720284780438f8c76382c1778f0085d30c74051800b0c760c5c43c85111c1640b417482ef071e0e44599884708aa11fc7ce887a871f0bbc7dc8575216a0d8ca5d842528ad0ba631d96308147002c28b835f06c223ac18e908700161fb428b80a305d212c41af8317224a443428883bd045617a41c788ee877b0bdc34594171e2a014ca4f932d239a45340e294e485d312c40938131025a0baca54851116de18e41c7866b1725028e18e800b0a2e1fb41748d0d223a028a174c22728724152051c317063a421c005851706be1fb405184b1123a14440be82e90dce06a40d1828b193652ec6b68e3512e50ba61de869505d217ca1dec2f7275e088c14383bd239a18e4a0a85ec8147049c09682ef05d62d646e191590c724dd4a3a80a3077a1b9c1458215034a184464d853f0a191fb628b835f00161fb4a5c83c119de04c47454937803e56f23f6c00b0a2e1fb41af836111d715bc2dd85b501f2120425a47ed801621e418e83170e2314440abc63b02ad145e00583170a2e1c443f6912328222e6c92085e50bd619c23f6c7110a2e002c843831d062e1fb4174822b044617a42f181dd1b7a449428893fe8fdb1c4428b800b210e0c7418b8aef221a14443f682f70d16505c1ba8f1500a6564c3b894e528b20c74005851715de0c5c84387110a221fb417b910d0d16505c78a80532b261dc4a72857706c607842588c031736099c732817d07ce163c2b486e90bca23ac5598e9114e123ae71a8ef71e52382a3f6caef1736443409682eb22b22dd41218db28e23145c00583170e2223ac0f5856f0df2068c9ab934f126e1fb488e493785ee1a2c9e6923a91d71c440058517123a421c18e8511096223ac174822b04460ef431c8b3306aa23ba475c5170016247418e85110e220c5c6ae82f70c721a2cb1b94168e23002c28b891d210e0c7418b8127025a0bbc1758dc322b22d642f986390dce0ef494d95e1097a1c4488e800b03d60bac093812d063a18e4af089368e2318e428884b10e2207840f38771033258dc31c86b515621434629820b1cca29ba388cb990962144431c811922ee490c10a8611156225cc59d8f631de623ac3888b96926f) (ReplayFast.packedGroup 6 0x4532388c6ed0aae546a376cf7d17d11b3e5cf8bb50dda2e62365c6d1267919be5b2832f166917c62f88c1c8cdb55cc572463f804600dc04092f904b5182e19b89c28be319445e545edaabe0a422e5c5832391161e44f8257117d12b619c833513ed129676495ea884b1bd436542e983760ba21f1c55b174d0f2e34a86972b6a54821dcc69d220d0e465db851317450d9e0b08f8086b306dc7a6431b87460f6c20542f98332118a154cf51135109ee5f08ead17f507b61ca8bec83571b941b281a482af379c7c081551e3d048e5528c23166a3054571928917d902de3458405282d0286682850a801f02840078b73016e003c09181ab29be1cfc16381991f95048e05b94db0d72003c05094ed05be338c0ab8227195e048c05d80c90ed64b3c31d8b3311ad048e05b8ce305be1ae400780a129da536c0ab8227195e07949ec8d050c6a0c6c0914157801e02dca6f8127014253b4a6d815728664a4406380c90cde07b418d8fcb0bce066c1ae41ed8176032425c808125221ae416f851104f617842f4863928aa07b4558861109f60c520f6c07b00fe3a344454157816e003c05094ed2266055a091c66b0a2218ec4238b92816f003c0508b730142048c34882f103da089c05b41ed8142003c091869105e606ac36782f1257a02dc0f2915b0c6a1b4434686850d1e0f9484c888f18da0aa2091c00f014202dcb0180a1259e02dc0078123003a00c405d80c925761dac31d8391078e2cca091c391016e18ec09141e5a5b2087c1128aba8247003c050915d1666373cafe8375206d02de05092cf257a003c05080b7166e3b8c00780a125a21444aff80352c1102de05b80a1259e055a05bc00f01423442007c0a1001e396c05b869105e2048c05080b70d220bc4179800f0df241f49db4123844e251a05bc00f0df2028405b94db29be338c09186b905be42a411381e51f622fac267850b0c1612120f2ca7b2a51048e00780a1016e1ae416f8ce329be536c091831504060794a2d85c52ad252f20f2c0b729b61ae405082df001e048ca7d83148247536c35c82df19c62fac26195292602081c2f1822c8227161c92940b7801e028472d80b70246089c8ad863b202e02840078e5b016e048c113863b0df242a414491ef0782044a091c0b7001e1be40508e5b257a0d641b381ed03ca0ba409182f30d2e1a2c34a850b22b6379411a82f90456534425642f99bca456c9f583e903da396c6f282350d59048e050800f06b21be41b381e505d207b495e80b705da01548ad82f900d2088c3ab83b929562a2402a8de502450ee6b11952885f3396c4be41239cb618e4a94962d0e9604d2089c39125a640e205bc00f0df2028417c82f1016e42a441a80b701420be400786f902264d5c57384eb12c1044e00780a11cb618ec09140b781420bc417086950d161a5c17c800f0df2396c95e835906ce5504aec8267116a46c40f688f50a161094a9488eb00d217c486786390c12379425a80b7017a044a05bc00f2a52028405e80b686b3028400786f906b1044e5bc8bc8816f11749c280a1001e396c92683cb12dd003e050872b01424b3c00794db0772089c10f80b70cb61ae416f8ce329be02841f18caf022638c42528beb0909044e03d81132531129635c860b09490f8e00794db0772089c31d821f016e196c16f94df014215c49809567293a172c8be8ed723c6516c80b43b9801e338ca6f94db016e028435c82df07720e9c5f5941529790ee6261812b040e3f9472b822c8227020405d80c9022611721d3c2df1efd09ee03f83b9123105466ff8f6713cd02f66e492e0801f09ec1d380a1001e054405e85ed05f102f631c80a1267202f20a8d2bd04f602841f2815105f20bcc17184251f6e18ec1c8915d1665054613d83a7016e02840a8805505da1d5c0abc63b02ad05468ae863e801f09ec05b80a11aa24af400782f905e6478c171842508ba0df47db8150801f02dc1d3827b1aa24af400791d9017a478c02a845d06ea311c1f4822719a102f605082f10d2e1a2c05e400f84f60e9c05b80a10d6a0f9c54e863f23c6015417683e3044e32bc00743e385da1ad41f1463f81420bc4212908b02a318ec0a8461d8bd218da1f1cf7f05da3b8c7f28699020a505213dc3a7257a0f8c13d4617a0e2412470843e3874e028430b82f305e201547af83e28c2f1ad4a0b451794722b821f1c6b51c62437a1d3c0b70142145c95e86170c72476431f83a705e6109482343a78c2e47642b88133025642cc1d383e9265233cc061821f10d21b8c81f43a78ae20e9c9f583e30c3a3494048876a8c7f15c495e82f905e22824099842522ba187622d845d0dc6196c83b920e8c2f0f942e583bb2ad1147e1768d048a2f02dc05092bd27ca028405b8517257a18e409590b3014202dc28b851f1b7a185c095863909862024acd814d0c3a431433690168c3b18e42b8901723c62a74668847d1a49185e31c946f17224b7c55a451f8142566417845178ae2130c35a8517040e147c31d861d05e655a409985cb045a196c94c451fa3660bb4b07451785e2282431d861c816f028496780b70d720b7c67194df29b612c405085171a0a147c30b9459297a2fac8734617814212c405b94db29be338c28b851f0d72182e16f94bd17d62eaa28fc2df0d72341426193010256081c8299367265201fc040951f0c76)) (q (ReplayFast.packedGroup 6 0x4af41a0800f076e24b41d2919705ee049c577838f131215fc2c2c5690df223622bfc9890ade07ac930911d0b1231247ff438f925a4af41a0800f076e0e948cb82f702322cdc351838915de1af440c87c907963d141ee838f068224b4577800f075e4af41d283b7232e0bdc35186bd10320f2c3e4838902323d141ee86f909c612f42c2892d15de0d0495e800f076e0e948cb82f70d461af440c8789024e04641d783eb06960e240be857f03d64984a088cc90bca17ea2bfc6a317263d24831438f8afe0e3a496c9c90b8a24ec35b89bf05be24b469d9376925b24eca6d86bb137e1fdc4e7892d2116272a4e7c959281232ac411879f137b3fdcad0492d927626fc4e489cf0712536c3fb86b70d8620643e489bd023230ec49686d113864ae24e7d4db139d272649d94db0fee26fc35d89d10a36272435c85ef0d264b0c2a68f2b1386160c4eb49d1937e24eca6d86bb139e195c2f786930d1a1a1c36188190f9227449cf8e17271e159c4eb86e90b061bea4ebd4c70a11274636187f713be4b0a4e7c7f713973c2c9c292b893933c2c9c292c28a372ecc28d939e937f24eca6d8a0913922d5c3fb8cab2586208c3cf91dd137d272665588230f3e24eca6d87f714120eac5ab92c3137e38a48e049bf93d2267459e49bd9276536c35d8c10935b0b3c669493ba57a1aec1178a090682003c7f085ef0d1a1a5403482f7023224ec4d5933b13964ae49c58ade92771a8c35f881f10020f2c1ee893b1f42158249dc9bd289a45822b0d22116610f7635186bf10321e24af343cb8dda1dca117c3cb06821a8c0078cab102e1dfc1ee8561135624ec500877305b61ad41f08de3170a0bf432f8577026e08bc28786930c4d24ee65588190fea26b44ec89bf149249fc28d893a937f0ce496a839513ad26b636b8cab10321fd400784c315a226f46ed8f31135a24ec1c491ed23ba293c5268579097515861ee8cab10321fd43518a77197e15844df89c9156e273c37c95ce937f1a8c65f854d1956205c3bf88190f121fd490587731f420b6c6f182fd02c6197c2bb822f23d22cf410d92d521620e242de8cf10d5a27822b0cafd15fe158426585830df2573c6ed927d13c10f7665588170d4626ec1ee8a77197d1586524856113590f769f48d2f142a14bc4e843cb86820f2c1ee89bf270a28049618ab71f422782500c9ab1f4226f24dfc6a30d7e207c400881906820f2c1ee869b1a4a28043e889ab137e48844de43dd801e1ad42e2937707ba34ee69d86df297a0bda500ca012bba558a692ce25272637a21e5c00f09860ecc97791a515a254841e586871a4935067d08a3e95ff558457f4d2582664fcc8ac800f076617cc36f8699048a3b248bb932e9a2302fc9dd4d0d99ce150c11c4d09a74e00a265cc291251e36ca640ca950aae2a1a014c029257131fe06280bb018e0324982867098db31045f24c398582168a616c6591ebe30e461694be98733d7c6018c3918a7378470c4029805209b261dc6570b8a407c2f94c3985220a3c32c804f27f530ae03f807b0176031ca8445ef8cae30ac2f74b9198822e42617d44919cd306e6178fab0a112ff619b9206978356cc5b2441597822ff420a8c1a84eb0cd413a4c2b9e4618e23ffc7ff26f1301e1d090d897cb081c6844bdf85c258125ead2bb026203341da83a31793586401c4a85950a42bc5f2428780a20a1a5dbc52128d52ebe6ed8a829757295c59592ab165d2e9e3528b930662549c5508a8720422a425c9d38517323b0499d8c9493734ae44dc8cbe92a3146c4a8497f97722e9428a897e972357ccaba82f6942355f42908a10971b2c9c4f284bb12ad2e1635382db254527165938b0716561cbc58a49ab938a0cc44d545f5844e584c31c85f48aa72e145128553141d2e162b08555175d2df6315953296f34acc8ee88d123812b66593833314590f7669d862b07b90ee610d83b8957f2b645648ad50e5e2afa594cb2916252b9e18f8ae696eb090c6de953496df0b241af8ee10b752c967988b250fe52cee3288ba295030e54879430f861e0bc410f8fce82ab3d9478781551b6929ce53988ff15012c963bf910e944f57445134afb89523aaa572cbdf072a2ee2570c1331ae9141e35a856926da0f84283474b90ba1d2c9d54ad1a5de57c2538ca7113ee0ccc5794ac79846192c60e4869a62a118a11fc6e3047e52744344ab58886102254ec2bb228d0c9e1938b26952f130caeb84f083db07b45e54a899cb23ad40034a7b9c3638842dd4a71866e0cbc4f34a6b807238c4082850887bf103c1ef84b694d3302c3288bb694cf013c09a4a47a5fe45f468b49b38ca626ca43dc12b026600e4620887a927f075c49f4a398cee0ee24efc817212e27542af8a37226228d24eac6ed22a5270ea4a855f0aa2288a4d8c9b10abe155454049b98d4a1a9c563474b80a61d2a4a9c953161e2c6c36089de936b2c1c2ae8b14936326d42a889b692eb155c592496f964e155c58a494fa7962fcc2a88bdc927f073c4dc460ba3ae15ec69144ad895a182c53349198d3a5532305c4ad0c1523be5ca8b71082a2e12475c55d177d235e3e489d491a30e8c81a48bf9892433474b417782ee361c6b8488b9f0e3e441fd8da090f704cca4c4869a62a00e241ac3bf285d1fb687884628a93152426885468e971d2c42e475797ea4bd23a5c09f017e) (q (ReplayFast.packedGroup 6 0x2ec455e8cab102e425c5ce85130eca2c047d08e91177652842bb86b507c24db45d44765843a2b4c65588190d361d92283c08f001e141c8858cab102e087442790970dae29a4aa98adb0a5e2362283c08f1956205c84b821d10ce2cac605898315b623647d08e91182e15dc28348d995b652845fd4867843a35fc427408f843a023c5df4765940e2c046bf94dc811f087435d86cf0eca023c427ca3323162caa3b2c0250d9e0874519918b2bba1d923b4c6c113411d9635189528d9f08746bf4655947232fa117d4db045e003c5688765045e19549d38cab10321b3c10e89c713891b3e95e8a870d762a0c35188ff14ea28fc3678e910aee15e42838a728cab08bc3b292bd0ed20874569865514ee4b0c1988b008cab087432a92c306622caa3b4c21d13062a4c52186cf1d2215dc2bc8507151509b61ca85dc845f09b435d800f257a213c1174757871233c2136ccab10321fd43b2821d0d761d5c4c18baf04d91d5e3b28cab10321fd43ab876917ce376c54348359bb629047d08a4a8ed332ac40c927f0fea1da45cf8a79138e2c0a3b4cddb1a8229223abc765043a1d5a3b2c025257a1b3a3abca7715a64ae44e2833115351b3e35d822e8d03052424245fb81c2309a2f7d3630b7516169c18a0b29ba2c1228dc6551759138e02784e28a1703548a143bf89860eaca2183bf0756473a248d5c9238247741bb8e2885cb0b94978430995962b7c5608ad71fda2b3a11dcf13236d087601492a505d62bbc82a82d107b208ec0078407223a262401482eb0476003cb0e8b7d0cb230a410e856919de32e210ec2eb15de00a495282d107b20e2411d800f16fa0ebcb0b811920aa101c88e86a30d7e20643e4845f216e19ac0fd840307d6196413585d11e0a2e6427386ed1f7e41d48378e0d1a46010410e836f08ee1d941e8423b80524a9417582d107b2415457786bb06820b7c67493af0a3608ec31586b719f60f0c347886706e108ee35d802905d60d04184851b05be4a9416883d908be415457786590c7242dc20184070cd64bfc782823b0922262211dd28f0476337a248c21504c252242d984911ff10dc635c83030a150c26014834105be33a417593af254a0b441ec86bb20aa2bbc28d83090c561adc1e1886706024272184c6bb00520bac1a0851b254a0b4436188190f920b7c17b811907b20e245778c2906121bec9ab854d09ce5634afd8d0886130bac01492a505a20d0416f92ff0d760bac01492a505a2117c1ec90550c7242dc33581fb08060fac1a0851b05be0bdc08c838915de196413585d11e0a0c2425e8fb50dda3efc83a906f1c1a010410e876529910c2661482df19d21a6418482151b6609843b4837105aa02fc74c451b85be4ebc95282d108be15d404c93c30bde23ecb0091ff034a0a9c67382d51c5608e405f8c7a89c7314c2f642eb80520bac1ec85c90d2a0bdc2e286870d1a25842718c2d00d2262401482eb12c219641ec86930d0e171434a82f70b921a3427194a3009e2d64a6d8105244e3fa474889cd15bd138e27182f6876f070c8f342eb80520bac0079613266e19641db83af0bda528ca40826885d71aec0148c1105d61a3434385c50b9217d4271cc2d190e519465e876685d71aec0148c11254a52d4175862b09c6282441a84e9068248b439f8c871c320b1a271cc1115ce4cdca5586b7187651941c7c73f0ecd0bae01494b50d76304402b92a50c7217d42018ae7266e04d40829306805324b457780290b8a138c16f94db19d21adc9d782f7071e4c9c2f9862b0c921b7c32b82eb14ba260496184af16d24fe2175c6c31032208c3e4879f0a360bac495438f925a2bbc27194db0b0a32ac411879f071e0ebc4ac89bd28110e3e271802905be0bdca6d86b70b8a0e3c4d695ec8b0b0e2449684e305be0bdc08c802929b62bbc2c28fb5097a26b491645858d86208c3cf8b4d0aff2a1c7fb8b148a371b0c411879f12964ae45a689b51fee2a1a271c02907bb0d04007838f8c560ade15b867a80531aec1c7892d15de00a416f94db275e0f749c285fb095f4bfc2e391f487bb15d432b85ef293a0b42175c55d168626d4171cff714f900a61c7892d15de1aec95e834105a217bc2f980290dc61b9c171868b13124f341ee42e38682003c17b8127131207ac2c2911d24c212bc3ab42d18d2a171c2e48ac280530e3c9c2892d0682003c95e96350d462bbc2f986e30dce00a417182d1016e447435e8c95103e200417588e1029a53942bb8e912a4d0baea938561174e0b661988a9e85a31a5c3618819102e1e2440290970d9e1b6416c834103d60b4417583cb034615740b184e3136a50145e344e3947e482c52443dd85c607ac16882eb28e2068a014c38f0be624b43518aef05e24ebc17b81190d7a20643e483cb0a36138c1ee80288ac3158459743dd8aae0f72014c6a30d7a20643c493850796205c3bf87c909c200a4340952705fa08dc5978a9f064a307a28dc1191d5a049c37386df0682499c49586890afe07ac28d9261051616247ff457f96422e9c600451b9e4e36ca271c6e70dc623621c7c92d071e0b7c17b8127275e536c57786bb059e15fc27185ef25fe146c2fdcaf124ce4b0a271c38f29b626b41c4892d071e0b7c17b811929b633a436188190f922bbc4ea84e3097a4ebc09382cf0afe1a641848db28aff177c63f9158871f) (ReplayFast.packedGroup 6 0x1c0a305c099244639522b0c585013215d4007921d034a01f464d85610dba182c0f283a107b6506c489850c8b0b026437c90a903d647fa2b0d1671ca90b66026800f27fa013400782d913120eb443c42d9801e32dc2e8937d195620643c487f5001e0b6435190632bce155c6e8952707c21ad42b09543138e2cc22b0ca5715421d9425e881285b317449be8cab103e200440c87890fea1a8c2c295e71ba2549c2b082d9175515867d08560906b41b48a647038b1e442428643598e060d6477d4703836606d478e46a78842117202dc88f00b631dc11c460b8cb615d467782ef2785161641a8a848a5f035c82b939889832edc4a88b0c882f490c48381a28773194c1dc42c382d24a5a026c04d068108661d681fc809b16140078cb7009907f637c90ab23d901362c2852f0586196c1358417195620643fa93790d464994026880521f2192c41087ef08621a742608f2b0fa2537456c88b9162a219c2898219071a14b430581fd102513064fd89c329ba213a20bc2c3001e32ac40f85c11002274c9108a3513ca32ac40c86a30d3a401c6f184bd29b107f62608703082e07f2161c5850a5e28dc161887504d6003c65b8a2b18262fa465588210fde144c3058b3106661a9a43ac5d1058621d41998aaa8587003c32d86a30df242a485589fb05861e14602816912aa1b04589487595aa53e42ad92c28a5f32ac40c852f001e21d42e8937d0d3a22ac83f8a56915b04ac57048ab8b0a32ac40c85d126fa2a448ef87892af63b1c83146d7996e003a297c6a3266221d4655881913f217449be83391d8e1a74aae800f102e161436b88ab17e22f6c2978ad49157153400784a9114b378c2bb919c8daf1b5c8ef8b1290eb2704a058a368daf32ac40c86a30dae155499f92c30c96295236bca4d26622c7a353ccab102e1dfc40c87890d461dcca9282db1f42097417e468f8d1e153c2aa8a2c8d1f2fcc2ad8a228c4b563c94b817f2385161632682170d4e1b5c2e886250d1e1a743518cab216220642e085848d4f174432682170d1e21d4353865490eb17446bf46a78c9a085c77593828c4b193410b86510d4618942e08a3723162cc2347c341001e1a9c326869b0d1e087c1128d7f115612945bc88a511b621d47f788b291571a9c32682171afe1a8c858867d0b822e84505893b12f51a3e32688ab0ad6085c53b8cab10321fd42ee838923da1a3c9fb48ab8d4e2944326821714ee3c2c32a46a7868222ac35386510c9a085c31286bf0b8220643fa85dd07120e5445686552a52285c1998b12915b49346ef95cc9157003c328864d042e570c32a89ab043e089432886a31956189440c85c10fea22ac2ee84a5072a2b22367d2051e0e1fca326c21d0d9e2efc3268925043a1b3c0338341115a4fa47f39352924b1b3c10e8a150c9a019c456464d80ce0d0416f89250d9e087436b86490daa193453b8a3119560bdc40c8823133e04643aa879f039e36c454e818e924b1b3c033821d16822d7c32688ad95da4b0a367c8ad0d9e019cafb48ad8d9e019c4bb88ad09860cdc19789252bf21a8c65592651042272c3f789dd29fe14848e18491132d25de4bb897900ce272436782df05ee04cc26186b90fee24944f795f90a421b0c40c87f525f60e2467886e70dc217b494384e389c646f24bcc9770d9e019c4ad86c3103249fc4f549778d9e019c45695290712503cafc48ad8d9e019c49288ad13d523761ca84e48d9f019c46e89770d9e4b0c59f8cab102e425cac191390b2625e450249778d9e27144e488dd00ce4b0c4e7855513a23f9c4bb81cf2b0527467f389e8939f1a8c5538a0a939b1a6c62e49c58d9e3c2c96148dd939a272416f8651139e271446e85590d4632ac36884c5103220149c191c124ca04ac099843715ba2a6451449cf939227344e28fe72b89273678589c493970e248f649c980ce0d024e2c651258526fe3288390937b0464b1345498ad215224dac559140526b6010961893030b7cacc4961806a52ba172c5cd05c925662a78b8892af089c82a485b844e2582263c4c710b5254e7bd8f9686931b448cf848b1b3a1b7437081cb0b760aaca4483530d2213fc3428349062a0c8c2028e5b0c2218e24a5c333225d24ee2af8af6925b06d4a9e492b865e3ada47fc0eb18dd236693890c28e5f17349624643a8023de2283c10729650c262bb8f92811f20143214067801e536c047821d00ce442c01285070e5e003c885821d29b60f8435a85c1195620643fa86a3138a262418487651596556c56047659d222e142bb933286131a6c25e84cb200e0c22397ccab10321fd440f8801138a533caad8ac124422f12283c08f00ce0094007910b022508be5da8abf1afe1a8c4c4822f16523e845e143cb8dda4dba033c21d011e35fca6d80670eca124446c422f879626248ca411398262f1c3978be880cf536c117806711fe1be4a238a6d257a044a033c6f9001e536c11788ff0ad6019c53d828f043a1aec568850691ff08743b2cd7f195620643fa869b1e161d9447f918b1662556c58a48ff946e556c50c48e1806a049c6b148d99956205c84b88190d3638049618ad910ce53744e994a11445219e59085791719213e3518b21162a279436089568ecb2834a6e8b068a0f4a3c9e7408fa9b632ac40f8801043a023c2838abd001e1d945688bbb24422ef23b2c00f043a)))) (q (q (ReplayFast.packedGroup 6 0x5494905825302c64bac67b887283c3320408181e1063b0c7496e800e83c34e9c081854d12061c4497b4103a74e040c640865b1e560e4c0818c810da61bbc0f046d3820632043698a3f0ddf1b4432d889d1e551b4e64086d91e561a0e65595831032208c0e687890f3e21cc1a682bb02c61f7497546638cb622722eacbe30aae30321c9c2a50da22272193c4d1286e00e2081cc81129e3cac9d38229148221d479593a70daa219c4b781030aae1aac5f485c10baa1fcc3fe90970f3e0e4c378410390ea3cac9d3896f05b614b40be86d50da61b643558c130b82040c3f985d48207425c8fc86830dde1bc419381030cc61f8243acf2b274e153494a95e5013251dc36886b320560b7c18c821f246a0794211941a8bab175c2ea821710e929065f085571815016e52082ad00b529069e1933525d528fe58c8b0a94730c643954a358f3e2672516cfb705d527d690b8ff68d8b1abc363445f9b3253dc33843a993ea534a1c7c38f07520884a3243a9871e196454783a90e7e0a5a1d4d237163a09f41248254871f089c1c742a786860962114ca2d243a21cc083822925e651c2114ca3508be1b74516921d10e6041c03e8099054e08a41d4924f28364c54833923a854f28b490e8873020e12e49e18a3f27860a9c516887308be1b7425c8d0d2a2d117e516921d10e6041c03e8a3921761b1422f472d8aea08e43968544947f49248a64a39946a28b490e8873020e01f404c82290752493ca0d9067229928d6516921d10e6041c03e84b9013223ec97582292492493c8a64a2d8972089cb0044b992ae12e422f85f38c5e003a25cc08101760324796823928360ebc25c445f813219641138c2508be300c47d82d10be604b415383af0752003c01c8ce705aa2f7c9638e831fe903362b98131019924960e8892493fb153c8fe49d7a3f652824b9d1a729b525660718c7491ab1504a7448d386da10e473d92a901111e4e6fd8f8d02b63bb2352c6a523ca49ca2d0c1d10ab616821adc07706b51bf607f85310fc108fe01c8c41047d199e59683ef18510b1651682c512b22e5c65588230f3e25645cb899d143229ba162ca3912b22e5c65588230f3e205c84b88190fea23544698b8b28de18ec57c921f2b0644e415d82bf058a06c43b9847b0dfa1e4c4b9866726f2085c67483010ce125ce2fb8b8e92b325cc4fe800f1672275c4ac8b8692e744944b9495992b22e2c34e8da317f925ce4eb8b8716f6155c00789d7170e25cc59c81d712b22e2c34e8af9146a368c6214a39946a2be24ebc6f513ae44d455949d785f6275a51ac32f145928c62b786d11a2e160ca0385b092b325644b94a2d801e2ce24acc9d7001e2ce4518895914de0b3c1608a2d170e075c80a8f748f071aac17e8783224d249628a892494630c644eb4a2d8632396a50cc22704391b3e330864b0d9d0fd61fa8a1892ef25dc5b04a2b85822a42514d513217a16c2114c229044200e250ccd4d00dd285e741814c942b0414506cc4120a527d64fa81d12c162d6a14ac6e3059e49241b982949417016402991bc8e9715cc8e093ed1f1213243a5446180f602042304a0996fa003a502c2171821280e34f92ec94030b4432b8f2293f30cbc40849ef87c21ad486f49eb89f2140410349e189fa13dc103428daa560a34865449b88d210cc41843ed87da126a48acd1b234611dcab6891492cb010c037954b01c63db24a2c965128a24f24efcd6d1c72277c9cd815d1ae5277e71c8d571ab52516160894493bb2a1c1608b4c92cb0b044b249d99aee36ca4ebc00f0681275622a85ba84eb0b0413a49d3a37a0a440788cbc93970b3c67380f91395274606a8d32939f3e1c7c683f11b41272e06a877c851f082c6e6828e9393007c9ea49c7a62a109a4e2d3211f3926fe05f8d1e936b195c85343d9a36a089c34a83d8884b1acc21249ab85ce4462013c815004d267e7e984771fb5246e040807f017a246a2c3c5871235262e040807f1b1e246a2e3d13700aa088c2e3900e92f718cc1914293a2ca252414949798bd233a24bbc2c1153525661138ce892ab121c2c749519cbe3ccc72f8e511d7524ee88a803925d2398430545c78d261a342e386818d72445434080388b9319642e482210be524968e191211d59213e35c884e8c170b9c30546c98d661bd436449078b864552299c3890a65236e02c80389173569c5b148b38cd6495481748ab8d3a4fba447cc150aae2fb23edcc9d04720e2420887da8d9b1acc21292b305be032406286b3186a130c2c786cd0dba1b9434c937f2a3a33c243ac8fb27860e241538ce71939219e5ad855716991fb63f684b0909f0b9ca4b4813a62a10b23d1c3a128351d9684488dc8e071a742ae8a8089e3323c1e284f08ab34a1c2f643e38ab226d44ac83e283c3262c0f040cb8f46032a33fc6d11705182e267956e8ac301fc03d829287631ae416f82f117d6455c18a401d803a00c41e3949c86cb044c1a043638aea025479042e98aea02541d8422f880e412a0f0cb470a9e2d22089c04d004a013489281e100ce085c11789bf0d4642c42e08112845f17440f08067042e1b0c40c87f526f22afc3518d7f237219fc2de88170efe003c117877307c21ad48a042d9aab218620f0c04d05b21614007856103c2182c1b1836505d24f0c975821f044a01fc55d803507423e94a0d84a30846) (q (ReplayFast.packedGroup 6 0x16c7eb80f101de3f1c7b482b31faa01e40888fdf053e23fa088cfd506de03bc7b480f11f8e36e4031805b1fae3f6c356865f022204fc7e841118086126c21987c30f82044412787a708560a6c1ce87ff28bd04fe7ea80ef1ed206c40788fc71b72016c7eb842f1f8a0a6c15e813e885f014c0788da90502354c2f49016856703bc7b481b101e23f1c031805b1fae11b435680d901860acc24c80ed08623f747ef84891f8a453c39891d3085d122698484890642181c31f473181860dac365d3911fa110be356805b1fae03c47e380ed1fbe36e440682bd8bee4c7a159c0ef1ed2018c02d8fd708da1ab43e187bf23a60acc6db803a856703c47e380c3053e0a6c7ef8fc5056610a401b8f2e856703c47e3829b1f8a0a7c1598fde83c33f6c0f0842f1faa0df415e8e6901e23f1c14f829b1fbe3f1424482b381220acc6d442bd857a1c94394871b0f8e05047e380f50d9636e215ecfdb03c236e42178fd5057a3f1c07a8730857b0df414f8fdf091210c415e880a8e6310bc7ea80b300b63f5c23686ad01b21b2c38b871f0fbe1f1cadd471183023cda365cf69007a1ab4377442f80b63f5c23686ad085e1f0c3e0871b0f4e10ac3658fc701e203d47348f691b7200f4377d5a91fb11b2e14f829b057636e480b8fdf0d5a016c7eb81151fa2010c219836d28be0e7412787fe885f1ab402d8fd701b2126421a84331cd23f440788fc7053e1cb20f0cfdb00be39a407880ef1f8e05046dc8f6900b63f5c35680d9011e01743e187bf0e3600ec001806e82831ab402d8fd701da3f7c0a08fdc80bf016c7eb8fdb08da1ab406c8073085e3c4402f81b703c110be02d8fd71fb611b406c80c3018202ec3658f69085e36e47e3805d0da63f541be8711187a1bbc79b472d9fbe04547ee46ef821a36e401e8fc70d5a016c7eb80d9017650ac6d4872d28961c6438f87230f8e040c07686ee8e5b043466e8c9b0d7213ec7ec905302be3b4a388c6ad00b63f5c06c87bf093203b4a1586ef88763f7c08a8fd08da736e401e8fc700b63f5c35680c10bf609ac13783931b511b2e7ed81b100e6016c7eb846d0d5a036435e81e18dd64f4c3df852d093210c421a81e08d7b01746dc46ad80b61a267eb85d59fb2170e1ff8db887f73b4c152c3cf1fa907868678fd481f30fec6dc405b81b203e40798e691b7200f402d8fdf054a078403784d31d29050606180c10281078602d8fdf1b7207842698fd88aaf354c7e244d387fa0fdc7e88fdd022a3f4a1b1c4ff1fa5078638c87231b7203dc7b480f31cd203e47e380c106c63b4c0c3884519aa37c40f08f9a872744047e243639fb21c64391871723460a9402d8fdf1b7203cc734803d01ee3da407c8fc701b202fc26983931fa612e421882c514a6101c7e894cd1fb60f3c043873106c50f3e0be81811e6e041c1e744b9a462357c135826f064e3e6a1c9c05b1fbe03e41be839301f212e2269c0f91faa19a47e982c50973101480b439399d6405a1b1cdf11f3609ac193c2b31f890a966dc80f71ed2023e0b08fd880b73f6402d8fd101f23f1c14f8db900ba03cc734803d00e603dc7b480d907fa56a438b808f1fb611ec0d886ea811f036407c80f31cd203dc7b4805b1fa236e401e83fd2b5236a438c87231f8e03040478f37030237c404381e19f8a09ac880408f8e321c8c38b805b1fa203e47e3829f1b7201740798e69007a01cc07b8f6901b2023c37581af1e22043408184391faa05ce2a0916c820749dc044408f817e030405d847908ea3f4c7ea93130a8245c4882405b81f23f1c14f8db900ba03cc734803d00e603dc7b480d919ba016c7e984791fb20fdcad487170dd606c40d681af1fb63cdc7888da9021a02ec66486b9061a27ac91a405b8802030c1ba90ff01f23f1c14f8db901e639a403980f71ed233747ec816100b613fc788808f08ea3f5421e90bd0b0612c2047c37501760d1c6d480fb13c2236a02dcdb901ee3da47ec816101f23f1c14f805d01e639a403980d9017e3f6c2cb847b036231d49e9817d030214b460d8f368053023c4b7805b0206095c01482c10f0d00a6af2894f12de00a4433810300b60b0479593a704d61b4401482cf04ae05cc37d8d59111e502c5204173863245dc7fe408f90ce00a69d38029011e15344a792951e560c5c16f91371e324bfa047c173022600a45208fe1001d00a6014805b02e61b54520821b258226248578c1e805325bc2a68f2b129e1b443888da702e6016c135808f181e3e84af28fe90aee504ca198028811f1c4402d81730daa155c5f38cab0206206412b85c3011d05ce7e4888e82072fa42ab8c1280b7253c2a692951e560a9408186d1274e320404c865b09721b2c02d86930d2a1a1c55c820728ca4bac16481ab19ee1cb40b994bb15ba45f202dd3a71a521534795810319024e9c32d82a50da20c5c94a805b09720784193842309961ae490d8e831572494c1b192eb246e1ab476a8711209d0c9e2a69295054a32049d381031e560c9c344869709a6536c9d38c811e56506c368961a864f506c11c92950da2151441e92530d724bfc97593c3250e530402c80c1180e0c9a152c39302063cac9d38c8109720784152811317ad0e4e0f081030726044c447439382063cac9d38c81097207842a686d90baa2b1435189830d7a20643c4839312ea2c3a1c9c6d10cb6) (ReplayFast.packedGroup 6 0x4141ff817d1cd200f402e8fc700e6337407884031fa642447ea8081222a03d426184f9099625e47ed92d92aea06d42188c731f1e3f7a07ac08119ba0af2078c0f102624062078c5e91b5103be734800500be3f446dc803d00823da466e8fdd01de0fac2018fd91b7e057c0dd8ed303e207bc45a805721c2164437c90432c1a130c35c8815075a28a4a6d8c7d1faa09ac2fd40ef800a36e40208f691b7e06ec076c00f03dd03064c482a880bf03e4045805e811f06ec6df408b8082467c7b4405f9b7239a47e3808b0f4e36e47e38e69011610ec024805f00fe02047e28fd504de0db42fd839b0a2a3f62045c43b0e4a1f0c4058d5f28d209ac1378f9b064e3f7a02fcdb900823da466e91d31b5202cc769805528a63f4c6df88b50d72058427d82070a3e29aa02dc46f08da3f7c9228fda8083023c6dc403b88764002002c03b1cd236e40788fc7000a3f6c02f8f6900b63f5c356808b1f8a01041408da88117017403b829b11fd010602080c1011500ee0028fdb00be3da402d8fd70b3211b435680d901da12643e087230076022401e8db8807703bc769805f1ed200ec05f817d03020e72076c05b1fae10ec0768fd081df016c7eb80051fb6017c7b4859908da1ab406c8045030e04447e880ed27ae0222076c03b00b63f5c0618431086a4c6c7ea405f8082030c05f80c1204603d47348fc700be09ac1378fc501170844131405f80be1c9405f80c10186408c7348db9007a00ec02d8fd701b2343c7aa808b1fa23f54218931a80bf017c76980bf0182030c8118e691b721ab438d944b0167057c7ec405f80820bb407a8da8807714b401d805f1e6e02cc7348181030a3da476980f501da01546d440ed808214b401d805f1e6e02cc73481851da600146a4817d0d2a1a2c66e94bc8167001402086970a5a017c2a385670dce3cdc01d817d01de3da40bf8ed32a760bb417084e280bf010401d817d137d00ee02d8fd7000a3f6c09f810f1ed203d40768e69000a3f6c0a080b300be1b4c7e9803b1fa9050606c805b1fae1ab40028fdb08da16043f287c5093d043e02d8fd7000a3f6c236804101b202fc0e685990362043c2c087e70ec6416c0ed411188764f5c64940ed808202fc076810f821e49ea076c05b1fae00147ed80ef1ed216640788fc71b721ab406c80c31e22416c7e0875f0eb61d8c38d89150f8e25940a08fd301da3f4467286091fbd040e0c383ce800b016c7eb81031fa204446dc954b0e2e468c68d94531fa613fc7ec80051e210446020811102063f4402d8fd71b7205847e980c3017e030482d90231cd210ec1c9416189fe36fa0a0cdb90d5a512c0f08e688207016c7eb810308d63f4c237872c82073f640208db9020605846df815f1ed20c3445a8ed2820701046dc81031e220c348af410380b63f5c0a08f69000a1d243e38d6a800b05047b481af0d5a016c7eb80d92496203c17d800506820d2c081414180821ab406180bf0182408c734944b0e2e346c0a08f1120a23cdcace81e720bd05060208111861a043c66441038b36058469c95a88083016c7eb8103022239a40a08fd100823374237846b08d23f7c7e98fd509ee13f4224930a808304447348fd91b7203bc7b4816100b63f5c2cd957102823f440888e6901de3da46dc810300b63f5c05d8cdd007e01047698f9b03f23f7c1398fd31a6a3c4428084f9142909ce0a08fd1022239a40788115202d07e6002800900063f646dc81111cd203bc7b4816100b63f5c2cd80f11f8e040c356829f01da0d1c3e18f1123a613fc1e88fd282833f646dc81111cd203bc7b4816100b63f5c2cd80f11f8e1ab415989650e3e1f1c0a041119b723f64081805b1fae09cc7e881111b7e21841b14111854a02ec0618103018207e47b4907b1f8e36e43568111246109ce15280bb0186040c06081f91ed241ec7e38db90d5a0fb4918826b04e609bc7cd8fc500b2354c2f4942a87f711a47ea43ed8176030c08180c103f23da483d8db91fb233746df815f1da6041428084f918820af68298da8854b040c02d8fd7086210d421d8fd529ea3f420fccdb9007a3f6408186ad00b63f5c2cd95a902c21c6438e871f0e461d843e388bd1e6e0fb47e881f9086210d415e41f98d5a016c7eb80d9017e07e404484991da611a415243ed9b723f6401e86ad2b521c7c3e387190e46016c7eb859b020602fc21d8c93093607e41fd43cf879e3b4a1cece231e6d0e4e02d8fd701b20fb43e191d328a50c4e79b82bdaa2a3f52159cdb91fa61ab406c804300de1c5c02d8fd72346514a0f0c0f1202d040e02d8fd71fb6040c09fc5951fb10446135827304de0e4c7cd41039fb607847e981111cd2040c7b480f500761b4c7ea403b9b7203d47e3803b00b63f5c23686ad01b204fc24c87c11b521c8c405826b04de0c9a09fc05b1fae030c218843b0d95040e6dc81b100b63f5c23686ad01b2030c08187c30fc61264218843508763f547e895b92635040e01e86ad0e361bba01dcfdf02063f1c07a8f6900c61ab402d8fd7007620b43e186650d5a474c3bb403b9b7200f47b4807300b63f5c356803b0e2e1bba081c07300c6016c7eb846d0d5a036406180bf19ba0aec14f80ed0f821efc39186eb187a36a40db8f371b721b4c788803d1faa04340818431087605347e883131f9a081c936411183c23f4c0318fdb0d5a))) (q (ReplayFast.packedGroup 6 0x36e4aa58ea90e3e05f43e381e11061044600281291fae0444788804120a243ec38e954b1b71044600281bb022107f600281fd1ed206fc7eb81119b7204440f841fd8712017c0fe8f1109fe10220fecdb91fae3f642cd80eb00be0fac020954b0e3a1c7c3b087c71f8205f40f084a083eb43f4a2941e1800a10c421d8e191cd10446020817d03320442094cf370322233a088ccad1cd1032e31d8fdc80bf3f64008851101961aec7ec805f1fa201040028c350dee43647eb83f91b72552c38b871d2346346c3e994530a523f4c2cd84ff1ed23c440df905103ea064479b40cb8d7630d437186e50dee36e47ed8fd900be3f44020800519ba010c1fe80cb1ed204442ca8fd70fda566c027819918c104460208fd900be3f441fe896c8197165c92b95a880bf032c7e98041000a3f646dc83f7025210c408890fb03c23f5c23581fd01ce3da402f91d30f6a1f0c38f8499289616547348fdb033206fc00781f480bf10c40658fd300ae0044020800529920f447ea8009239601bc734871900be1c8c79b808920a205f4108d0e11e2107f623583f7196a1f0c8e9871b07a20024ad441e18082114421e8e6901da3f52094c0cb1fa60fdc0088041000a52a41bb8fd501da532473487b11c36426c0ca87611ed205f479b94c5035a3f6c157943d1fad044638e804107ee37f4a258fd708a239a2087cb8f0cd63f7a065c057002233746238375078610c40658f37021e03c40198109020a3c4408885c51ed504461ba804123b20fa4a2c8c651faa03542338fdb20a214c43a0842b083609a497040f1a56a015c0788c46821f004402b83750786311c2ba8da70022015c6238375166d03d697089708197004406540f186ea465c7db82f08197015c623807d020e0dd459b80570269017e0c8800f1d9d0046020805f1fae3f6407885c312da017c7eb8db91fb2004478885c3008200142cd85951ed23f6c0df81e11e6e414487d871d289639a40cc81f0811f1c743e9852480233f6402f8fd70b863f6402f8fd701e200447e984ff1fb61654088401181e23f6402f8fd709aa010400283f30986004408281290b3616547b48fdb037e023c45a85011b7239a40f880cb007a03b40be8fd1021e3f548cf80f48023004402f8fd71e2236e4097c0411bfa34d487d8f6920a2387c79b40119fb2017c7eb846b079a010400292b3025e3c44286858d0b16035c14c80111ed236e407394b11e6e07860c88d3e825f4acc7ec805f1fae0014094859b0b2a3da47ed81bf116a162c0fb833b01ad04a67ec805f1fae0fcc0788111808225b2078cfdd07d63f6402f8fd709aa010465b80f11fa60444097812910f20e8c6dc8dfd21f61f4c292859b0b2a3da47ed8e1b037e06447348f3701da41447ea8f11010210b44328a168223017c7ee80f11fa60fac7ec8fd709aa01040028db91bfa1f4c292859b0b2a3da47ed81bf03e1032ea2980490876032a078ccb707d63f5c26a8041000a100c6dc8fd123ba21e4021954b219e386438c8fd51d0e1e9407840afaa9610cc1b6934d0e31017e020800500be04440f081fd191250f47ed912b25ca02ba0fec11103c23f541f58fd106da13540208cf1033e39a4024843907361ea40fcc71f03cf512c6dc41e180be05ae002816a8223017c002811102d711f425b4111822236e41f5805f000a44b47e98fd909aa3f540b58fdb090212da0b5c36f00823b7c0768f6902c3386c7344141aaae149a088c05f096103c61b6839a811703b46dc405f80be33748f9808a81db0fdc059c6692895017e26a800500be3da47ec808b075a10f46dc8fd5016658cc7e940b3808200141fb836f1dbe43647ed408b89861c4a02fccb70ae2010402f843d1fb23f5461884e90a8a3f6c70f8f370a6226344b5851d13264b3c4e2405f8dc63e7423e82f92205010600280411ed2017c7eb8db91fb236fc0af81bb1da622d435c808b016607dc8998511098605ac7ce40b3800a01047b48db91b7e06ec7ec815f1da6041445a8d131e6e022c35c80b31cd200f406d805f1fae33742d485af1fb623d4076817d03d643340788ce905da467c1a28fc72866496492e8fdf1fa20a7c469870d1faa3f4ca03837d1d5503c62d685af0b5254a4261844f02d63b2a045c0411ed236e46df8fd902be3b4c08281bb1a26022c7e380411ed236e46df81bb00be3f5c07884a7000a41a47e2829b0b523f6c2c88fd902be3b4c45a80b31cd2036c02e8cdd1e6e23d44968fd511ce2bea078c0411ed236e47ec815f1da600146df81bb03e2064479b819b02fa07dc45a86b9016639a401e80db00be3f5c66e833b061a0d743de92931faa43047ed88d911a63f4422795f50bd633a2059c0411ed202cc02f8fd700823da40028db901e207c47ec8dbf02be3b4c70d84a9011d03c602081bd1ed102ce0cc8110811f003c625405f80be01047b480f11da646c402781991c3636e40478005028206ec62590e103fa07c2047c05f00823da40028cdd011e02cc769408f9c36066422b8459011e21220a0cdbf1b7104fe21a90d482233b4c078c0b31b71017e0208f69233e017a077ccdd06f20deca2a405f80be3f4473480411ed236e401e80ef02fa3f646df83ff02be3b4c45a810f01e2405a087ccdd11ce0dd47ea90911fa503c60208f6901de017c7e88db91fb2057c76981911e6e36fc45a86b900ae) (q (ReplayFast.packedGroup 6 0x3c6c097c3f71fb104a6624845119ba5604140828d1f8e3f144cf947e807b004473481991ed2065479b81ad02fa00042c880411fae03ac0ed87630f8e00f47e9846b26a2127a01ecdb9002239a40cc8f69032a3cdc0d680010b2201040be8fd701d6076c3b187c70ebe1c6c2b7800519ba00f478d8f9b187e471405a8287202e100c66b40b5886211241fd8498807b017c7eb4011800205f42c880111fa236e405a8f69007a3f5c02f80ef81b60104a25829b0e3a3f6c3b091aa807b03bc79b80b51ed236e40088fd100023f6403e817d0082001401e80891fa60fdca2587190e3a1c8c3b094c51fb612046f78cbb02233f146f88fc681131004934403d807a036c66e8431089e022486587271fb61d84a6240ef816a020c000856f20b102d66dc803d00223f440be80010082064479b80b51e2222d447a81111fae03bc3448181086210d42168fd48223036c02e8591008216a485e8fdb1fb23f54076892d0a623f4c14c885f08fe3fe205ac041036602d42d48fdb20a21d048d695190a5a14c485e8fd4816b04040d9804119163f5c6dc80410e2e512c02fc3ff1fb1004600880db1b7100467ec817d00223c4402f8db900933cdc02480010b2201041fe8181195a333ca2584311fae3f5438e847d0ec222f47b485a9116a1ae47e688f5219e141202fc17d03223da402f8fd307de02d4218843b08723f5c7ea8db91d523f6c2a093b4816b012402081f680bf06447b480111e2201240be80010b22010402f843101121c9c3b081db036204ba02fc1911ed201f4024817d00021644020800500be022439087270f421d840ed80b503623f6c24593131bde329c7ea92e12b3d017e21c81111fa900460008b73009205f4020805f0f621c9c00880891fa610c421c8fd5219e14b40888f3703660cfa088c17d262606447ed8f691d5236e202fc17d0002164402090fb0ec241447e08f3703223da2008c36b07de01242c88041299653341ea83d129923f5c7ed85f7016a11e47ea85a91fbe3da4658826b198a3f1c13783211f890006020805f07d600040888fd1025200440be816b0862110c734804903ef36e40c0d44b01b6332a0b5c00102d604a2008c1290002001400884431c3100466dc8e69000204a423e81111fa2017c1f58005030210147e9836b03ee12dc02a821700be0fac020944b0e321c8c06d81111fa20124008802919b610c4918808926b609ac19c85d10ca6354c7e2826f04a21db438341f781b601040028f9b096e10c4918821b26b5060602f8e69000204a423e81f7054a041c79b801f0066017c1f5804128961c6439180db02223f440248001025211f400284b7055210c42208fc724620224137826b03023f141168f692b5a3cd2154c1071e6e017c1f5804128961c6439180db02223f440248001025211f400284b7086248c4044826b030232640f88f6883ef00440fb42a587d639a4020944b0e321c8c0028f9b096e10c49188d5f04d609c47e38c9906e507de1528134825304a47ec412f89fe3f6a094cfdd1b723f54000805f07d601042028fd302523f5402f8001080a3f4c23881111fa200140978db90086017403c83eb00f607dc0be8199032a3da479b80e32b523aa40d687171fb61bac24081c901af0a6406b41f7809e0044870812f9faa04447e8800100be0fac02080051e2207dc2028fd91fa636e4021812f0166532473487b10f6a386487d871f08624144ad4884b1e6e3da429681b902f507de7ec81f7054b01547d941f79e223f5402f83eb002201046dc812f02c21c5c68d905116ce3cda0b0cdb90082512c80b8fb323c639a2097c1111fa2010c02f83eb008205f46678e69033206547b48f3718f256a2094c0b31cd1044602f8001080e3f72000c01119ba3f5c7ec81111fa2015c0fb8fdb0002166c7b481bf0252041487088b50322066c35c82df19d227ac620926d21ea1d12094cf111fae3f64000859b1ed207dc7ed805f07d601041528fd31b7204bc6fe852d21f6414479b85411faa212c059843102c100060fb8fdb02223f447eb805f0082337409482a91e22000423584691fa63f54201808100b6405a154c105116a218c35c82df19d213e4506400182520a947e980010366345479b42a582223f44131805e80033f647eb805f07d6010400081fd0e2e587c6dc41fda346346c1e88015240104a67eb8f6903ee3f6c0888fd100ae3f6402f83eb1b7207f415281291cd10a960758041000a01ec9b88e19086211247ea846909321f0c3e0871b085656a478d80091f3610641408ca725c107f66dc8fd71ed207dc7ed81111fa23f6402f83eb008205f414d8e69032a3cdc0d682af03fa54b4788429b81d6010401e944b0e321c7439187610112494445e8431062507f60be8db903ee3f6c7ec8fd70082065479b81ad055e1d8427f8dfd1fa507de0888fd11fb23f5c02f829b02fa36e40fb82a51ed107de002801103fa3c44082829b1fb23f5c2ca857702223f4402b804119ba06440cd88b503763cdc8f4886319d203bca1981f7131a0f241ae8531088e3f52152c041298a1d846fe827283fb3f5c7ec81111fa207f402f429b9fae3f640888fd100ae017c00890e11e2207f66dc83eb008207f4139cfd304c7100c7ee41fd81ce06dc00089151b5d04a6008804116ce1c4449841119fb23f5c02081fd1fb6165423681111ed2) (ReplayFast.packedGroup 6 0x3bc6768f6881c3038407ccdb900821a24412403b802a00047698045008200ec0848db92472512a070c26b010600146d4926b04e100ee7ec8fd700023b4c02280411faa10d46dc83ff030100567eb8fd101f23f5c7e8804100023b4c7ec8c930e4a1cec07084dd18e2005401d410d8102000476980450082512c0c08431219e235429680fb1e6d042e0028449213602041bb81e5251903be0008ed3030e1664077410987d600142ea8d651fad03ee0008ed3030a03fc38b87190e6a1c8c0b780011da6061400281b51fb6121c84f8d1d0221037e0008ed302fe3f6406f8db880c700143de806305563f1a031c0011da603fc0d6874f02de14b400287bd05723f7c03191091fa5018e0d6807500c611e409e40df80023b4c0d68fbb1fae032c07194c51c4e3f6c7e884ff217a3f4c29683f71f51032e0d680011da603fc7888db901c6327c713874f1fa205bc05ec52d2179029e23e8591010200047698005008a02f47b481b91e060a6406580a7036e3c441588d1d021a3f147e3826f01be565404340df9fb21c948e994cd1e1a3f42065cfd900e611f404080cb01be34747e340cb88ee018c8ea93d323a614b4a6690bd1fa102f6039847700c600047698041000a06c406e818718ea076c14c875f0f7a46bc0e0946d1e21016e0008ed30b2206147ec804980023b4c07f847700821f8429690bd1fa253349d98c70807b10c421a83c300a639a2008d54b189e126a004cdb92a961c6444981208003000400880091fa200f4788810500923f5c0f095291b72016c5338e68809301240048fd11fb236e41fe8043017a3da2024c0491fa611fc0048fd11fb200042c880410e3a1f4c07d81091b720ff42948fdd002200f4788800100923f4c27d8e5b19ba20cc17682eb019504260248fd300120044000837f23da4b3207dc0491fa6022e2028fdc807b01247e980110082337404580350212042c0838f37007a03ec7eb810318f20582081c47f080a20ca07dcdb90116041c79b80091fa2010463c954a807b042c084803500923f4c0048fd11fb233741f583f90079022e0048fd11fb2022c1fe8db88117022c79b80fb1b723da40048fd11fb20044000859100820014021871d0ec222f4734807b009e4dc470c8135098e0eec18740fb81163cdc020905121f61c746dc80bd80123f4400880010082001466e954b28963f5c73485af26e242a470c408b9a2a022c7ed81b71fb200247e880010b2201047b48db900861c5c38e8d1b0ec2050c8b781de8117004469f4043808656a2024c00100920024a94404980220124734804f042204dc05e80050022012473493710cb60f340048fd10002010466e850d0b0616240bd90cb1e6e07d47eb4049879a004400085910082022c7eb80491e2214342c185890b52388c7b480fb1e6d012605e800101163f5c25480091fb23f441f78041009236e47ea80db08e234dc2fb810e817b02f47ea80050022386473480091fa23f641f78041016636e205ec00500223864734808b1fae0f3400085910082012478880bd133e16a47b480fb2a8e3cda07dd52d117901260458fd71fb200247e883ef002200040208db928961c5c8d194cd1fb616a40e494c31ed2040c02440bd800a004470c8e691fb200247e883ef008232cc3da81f881173f640048fd107de0044000859108d6078407081450931002600880010b22010400280570012568c27585631cd202f47e980fb01163f5485e84451fae16cc4cf80e11c3e43841ac8f1103fa097a07dc0bd01db3f4c7ec83f71b7102f600080090ada13ac1ba82632951022e6dc8011000a0024ad18e691fb2010407640099fb2004402080091fa602f47eb93f51cd203ec0458fd481f702f47868fd6817b00247e98fd90022010400283f3017a1f0c38d80fb1faa04a40f38e688253112470c40bd80123f4c05e81291fb20fcc235849300ae00440008591008236e4073816b093239a4218944b29520f2438e840d0fa617a432685288253004496640fb9fb20fcc6e340bd9fa63f641f9846b002200042c88005017a0ddc2638fd5213639a4070813e817b13a426a8fd31fb20fcc23584930002164402085250f9e1edc8d187c329923f540788583017903c66f685b2817b121ca74931d086239a40708498801336e407d8011000200247eb84011cb603c427480bd294e032a05ec40108fe001425a4009801239a407d83750022000402d8431086a3f548678fdd0806172a02dc0411fb20ffca25871f0f8e1c743b087190e46036c00880010b221264236846f08d23f6c7ef8fd51946020425c8f371f8e22f402d8f6880133f640088041000a4dc470c93f5089210c47eb8fd508d236e407383ff02d61f0c3e0871b08563c6c0378f9b0012478c1408419202e045405e40fb808203ec08281071e223cdc0d981291cd248043a487c71b7205ae00893f51fae001470c8fd90002164407383ff016904a60828f11020e3cdc1ba804102520fac6dc8c79289504a60828f11020e3cdc0d9810b021203ec7ec804119ba480487d871d1b72512c1ff803d9fae3f7423f8832802300f47e880111cd206647b481951e6e06b4000817d0b2201046dc804301c6076c3af871b00de02261fe8fd8807b004473481991ed2065479b81ad02fa0004002803d08a202246dc8fd30b22010407181db0ebe1d8438d81291f36))))) (q (q (q (ReplayFast.packedGroup 6 0x76c3af80b50026010c7eb859901d6012473480631fa200140228431213605f402d8577039a00247ea80011da60dd401e84d50ae644ac0d1916d1e22047c01f8db8808b1af400980431fae166407580091faa11cc0d8807900023b4c020805318ea05f40bf8f3700863f5c07580091faa004c23981b100f2000476980411a4e0114788405380860124734807b000a0a640538f11015202d40558fdf053e014c7e340b580863f4c9a880091faa0dbc8e980432b7e3f5a055c48d19c102a602180131fae166407580091faa1f0c87140538532010c0248e6900c63f44029800519ba0a8c7e2927904fa116422b82d2814f0004769801300863f5c2cc80eb00123f54239849d0f8646bca4140638086004c7eb859900123f54020806280b7004c0218fd70b3200247ea804100b63f44031c0111b71016e13983eb0086012473480131fae166407581b100123f54020800506de018c7e88fd92b7e1ec48e987610f86016c157406380123f541b7801300863f5c2cc80eb08e610cc24c87c323a656fa02ec4550efa4742022c0fd230d010e02e80091faa01147e8801308e606c403c80431fb1017605480451b7201746dc8fd10026000476980411fb2165c26e83fd12da56bc4b4405d80023b4c0228fd10096004c02083eb00de1c743e98fd90b2e48f2022c01303620004769804100c601747889483235e1d7c02282990152029a022c01300ba3c440008ed301fa00247ea8473036201e40208045230d01760318db901563cdc03e81c11fb2038c02e80091faa004c23981b100f20104002859701de035c4ac40ab9b72038c0008ed300ba018c0048fd5002611cc0d88079008214c4a1387510e6a02e43ad8299014f07641a582bf19ce3f1a043c03f010756a490688f280c70004769817d030e4fd4734401380123f540008ed31fb63f64009847108ea3f4c7ef80631b7200fcad487171a3613fca418f1080c73f642698db880b705f405a909a808736e402e83fd01c645a402140139fb23f6c0048fd500023b4c00281cb00b612048348fc500263f4402584dd06da36e402e83fd01c6010c38b87190e361e843d2839b087239a403d8ca71fbe0d6c20e81ad035e14b479b916d1e21004e6dc8fdb0396001402d848120d23f147ec80091faa01e40008ed30082038c00983f709a63f4c7ef84ff05465094788401381c60004769803f1fb6072c002805b090241a47e28fd92b521c6439180131cd2061c0438df104d6342c7e340138e32224c38b870100023b4c01f81cb000a12048348fc500123f54020807b18924fd4653826b02fa3f7ca3180130239016e7ec80011da601047eb859b1b7200fcab8404980023b4c0c38014808b038c6dc400980123f6c0418f37008a39a47ec8411000a36e402d80ab01ca3f5c7e3847d0886029c1438fd307ee018c0be95510091018e0008ed300824fd43268fd109ba0504a66400980020114734806308923f4476980831e6e03fc2218fd700023b4c7ec80410011018e03180232745018e05e8fd10706121c0008ed301063cdc07f80451cd23f64020800519ba02740be8c710e6e1cd40318f69033a096c9d494eb0a5a05bc0d98f1119521dc2031c0011da63f640418f3701fe0104638873b035a34847eb80630392032a05ec045021639a2041c0bd1fb615040e2808302fa4642041c0831fae3f640228e69017a3f6c2438541263a3f440008ed30082037478880fd18e21cdc8d194cb2b0e3f4a06ec0bd02e63f6a05ec41101063f5c055cdb901ce016a041c0451cd2001423e8443010605f40554083800a0114734844308fa020c055c09d004610a2041c0451cd2020c7ed844308fa3f640c98f690852165c0008ed300820da41bb837d1fa23f4c26e83ef0155020e2a08984808b3f640008ed30106011405e8f6901ba061c08780151fb6037c79b8541217a3f4426e80f91e22047c2c8891281f3530c74b891281bf02f47b4810f1fb600047698187002a3f6407f81ad01960724031873b1f5e037c7e8875d217a46b4adb40bd9fb202040008ed3008236e406d81091fa60fdca2580f91e6e061471380fb002a02f47e840f99b7201047ec81091fa60fdca25871d0fa61c643d287172346104407c8fdb00023b4c2a0810d217a3f4426e836b265636b4293839f08f21a92086c41101f23f6c2a08db91fb204247e983f7090e036c7eb801502fa530c87b81111e21042620880f91fb636e47ec81092b0e3cda084c37d01b6000476981851c4e04340848fd0822301042c881111fb61504651803521dd0446235891504bd043e20880f99b72036c02d40a78116555202dcfd91faa00047698db9007e010402d8fd70b2a11b4ab8405b9fb236e4002847d00b612dc0008ed3007e01040028cdd0862110c21f843d088239a47e883fd030205f40c381851ed23cdc1ae8ece80b73f640008ed31b72010402d84a9087a411c7e883fd011f13744b4405b9b72001404787471aca405c7d98401050e3f4c73480a700b63cda047c5911fb20004769803f00823f441fe84dd011e01ba077c0011da600fc020847d08fe3f5492d8fd281c31134259856b078100ee64b8f36802b00ec80b803b1f8e36e400a80e100b201042f48689104a09ac137855680771a2407c826b1b7200540008ed3007603fc79b8fd7008a01040c08431086a3f541bb88d51fb6) (ReplayFast.packedGroup 6 0x76c35c84c31a0a4d6427641f59a0a083430d85ce83df07dc78b903503de0b7c0fa930103ee1734aa741f785be07d40f786b9014107d60ed80ef128d06de261930115ba4b5c0db41ef82922d4c67441df83be138a0f3cb530e55076e16f91b505be076c9808659044e3c5ca1441db8dc223c4346838f0da21b7432c82df098650fc27683ab03b61cac1b8830306020f9cabc83491b3a072c2b091a914f6434c11d826104424e520edc4c303de1caa077c4c303b6079c1d583b301de1b7461a80ab03df0dc4181881c81df079c32c81db05be130c98091730bc63c5c07741e783ce0b7c8cc86b914720c6481586cd0239079e0ed82df0d72130c37386e50dc215c42b984eb260231040f0935d186e282c27841e18b9e2f940efc0210ab1076e67886e5226907661d191a08383222c1ff8142836b05242678413036e182c7308995036e070400f8033005a00d40da893a838306dc01a801f005a00cc2f1893a836f06dc0a486b929c2100c0e094f3099e104c17381d9007a25ec4d541c1836e052435c84cf08260b9c0e081d985de07620e0c1490d72133c2848577038240aca6d8de31da107663958484838306dc0a486b929c2100c267841329b600f40f98259135506de0db89610d720524a7082ef037506de01a81b7025640620ddc4cf05ce213c395861a836f007c267814905ce00d401680330d7240d488694e114d62584916838f0692334a0dac5df007906be2df83b8835b2b1ca528229271906766cc8dcd007d061e1058dcd052106161d080350aea108c55a885c83031c3c33e810c813b026c3b3809c82ff17a492e417b951224a442c4173842e3b9a092c4dd024a14ac3ea873c82df33f485c416b844e0bc20b0c32f188505165568b2f1f5a27920a1c88b1b3e0ff47c241418282248c49e81d31285050649f9611135d033695d80cc815f02bc0c98b6a827f18bc4ab413d8ca21fd42ae8395137a258a097c4c50f0a1242094c21f052d01fe327807e82434aec0988d6f0e95047e2e385c5201d0476261820710f502be0dc80ae822b195c9e440498d560122088c11b1249043e6de828e821b157446e410b805a2382084c57317a903fe2e68f3881fb1544a4540fb805e26b207ccac70a2d03d61b08b6e81df0ecc1df40a1899a0282076c2df23c103ae1c8897e816f0b7c05b40e599e21442071c4f5274d037e28a870f072a406a06ec91d15de4b442f482ef01b7466437290ec81af192c3d9405f8f921f6402f40cb933a0cd46ee8796817b196c9e18a67052d02e6335925511663f0c1248ffa816b2744a83400196ea0002059c6292a6502be0c9918e800b18bc00240ab8c521b12054c5ff0fd23cc2053c6612442538c812408f972a2dc4477917a81130224ac28d7c8117003c6084089927227fc28c8a1a810339c41258d5480ff095c13a406f8c9e4b0a031c3e10d6a5384af8405d81e60172000c23700010186166918d06e5017e25f853880b7341428240538be63e7a024c33505824d0a020d387182500460208c91007a1cac2e3804100020bec03e807f00e201ec0408e8f1bce40148228f4f01b60a8400880531e3e413c0d981010e6500460208c910092000403f90050542379c03d8e8f01b601f47a78081208a018400280530022262c6c784ff10d6412c82685211259014e06480c70082324433940498102032403f890f202e43446c74041807a0fac10180410bee0f843ba82fb009201f4040904520823d3c1e987b121f620e41888f1e809301042e2803d04061dd4022c72b201d010601e8dbd250a031c39585c6807b0adc01e800500a500f601e866b007d00f601e82cf19a243443078d98807f40bc708824f1f8500f6002865926f652d42e2944f0077087400ad25510d9004e1848e4f21050046a6b904e801330142bc8c12800b43b4a7886f706320d02000c005007600041318fd080033f6400283eb00023b4c6dc803f007600247ea804109ba02bc0458fd6800b36e40028fd1011200147e880011da601047ec91a1011d001600880451fae36e40208fd907fe00147ed859512d900160228fd71b723f641ff8015002200ec1ba80131ed200247ea8001008200140df84f712ce07c49f6803c802b36e40228fd701ce00247ea803b1fba04547ef847500023b4c01f80131ed2010400284311fb20ffc037871f0f8e51a424c8fc70b2a3f6c0df848b06e603d2008c049008a3f740098f69001200047698d172336004473490e9002a17940be81851392387479b4011800201242c880451fae00247ea803b1fba04547ef847500263da47698cdd08b200440be9423032616ac79b86fd1fb500462c88db900be0042029c21d24a901260228fd700763f741ba80091faa00048cd8e5b007a31541e0821d1795011601d800508fe12d466e8005007611fc0098f69089e31aa01dcfd31b7204bc0008ed3007e01140be80091faa3f4c1b780131ed2010405987ad1cd2224c0c9803a808b011402480131ed206ec0008c508093004c7b48005008a06ec0f7800129bd00460098f6900123f540008ed3008200fc073801100de3f4438f87c7093210c421a93411cd101167888fd300123f540008ed3008236e401f80ed29921ec43da90fb0e3e4e84a36404387ee01bc0fe87168027010400280130362010c7eb804901d6166473480631fa20114218909b02fa)) (q (ReplayFast.packedGroup 6 0x194c2e8864d042e17741c4800f05be0152066c0c30dae0312061c0c50ca61aec0618cab10321fd42b981311822085c9ef40c38d46030c066933113e5033665588230f3e1a8c0618ff72662278a062c0290ca609ac2e883650d720334a6d800f29be338c10b94fb023208b410480c525820cc426086c32372206433e87c909c22c441f0909c819b031419a895b215e09ac53140c58052194c96140c384360ce432986551dce00a42a686770d7e20643fa87570bb902ee3fb8cbe81430cec5bf408f807e0d02031ca0f168a074c5dc405b8026003a013c02711160fe40a140278382366a00acd170b063c3489d80f0802700fc95e8015043e2de40479125004e0ed41d183b30712016c65b83eb007e130c81a80392baa57ac54b91990dce1b9400985f700c60f849388c372ad2326c0a38577220a431c18f85bd0b1e426c23380a1022628cc6c4890912a20f5c07387b50e3e0fd425d8c0a8143085c60e85d90fe6425c8938ae28027005410f8027074640d41d9805b098657545f286b116f20ed401c95eb011e4494319840d09fa140c08b9191037205dc009899a802b009c1da83a3007e4af48b1803f257a009c1d19035224a32dc00a8e19007e457a00ac03f15a24bbc89280270766016c65b84c3025e0b8432683892702028420180150d621b1c37181de802b043c00a40a1821e1934a0186870d62085461082530c6619ac92a80f91d8a201c20a408fa24a009c1d18cb7007e130c203840127ea2604047864d05e24bbc56882f72806043c34386b1063e421c81a821504c21c54840408f804e10044c0912527ea101c1d183b300b632dc1f5803f0986087c5bc90bd011e466c8cc82f301b60c7c84380a100c6323493840a1863e2f94350810f01424afc1af82c91a5634448c88179017603e492a8d43201a3e6477c8f5b20f214c47d440bb82261afc40b877f028a2b6c8878c1681435124134408f843e009c01f92bd11a1009e01f8cf12342576c37386e5011e0bb405d8561004e028418f885b061e18cc18d402799e21b9c05d85612342023c17686e505de4514187802707b603dc20440bb807e576ca948cb7017600fc8d08cf10dca023c05095db2a5232dc42d8c2f0c66103a050c2ef1869023e67886e523ba54a401f84c30142030c0628c3525de49240a6808e818b00fc67886e72342030c78b831f026603b417840c3814232dc01f95db2a5202ee7e482cb0bea18cc1ef840a814333c43738879196e468401f95db098654a48ee8291052e091c0cf8e19081202fc43b8da9011e0a5c3268fc9184238641e680c31b3a1aa4873925529fa30742df85fd100220fc379408f863e1ac49e2405b807e0d047e4868509861a4434693bd22a227bc4bd403f89861ae416f803f011e016c34693bd01761ae48ab80a11fd502ee20980a18292079a02dc03f05be076c04780550d72130c1038c6d0826052491a92b300b20e8c87a92710aee052c98080ef0b1e466c2b582ef00b6101c11785a910e20d9c6f3405b8cf64abc302834521b60a246f1891a80ab1ae4261952919e246848ee86e100aa081c05d8be507b6016c0508c8d081102ee261841324e248cc0a4814b21ea163a047c08f007e076c07782df0d72130c05d80b918d902ee066808f007e076c07782df0d72130c00780b9260231b42de9529017607cc10b863703c23e0205dc4c30d720b7c0ed803f011e03bc05c8c6d092d02e631b8322811f00fc11281b70176023c42782ef007d023e04780c52b8e02ec0db865b0ae2213c2d280b88177023c062865b0ae2130c16f92330d7200fc1038d7521ea02ec230876b254d03160db84c305be023c91986b9007e076c07783c503b213cc09580c505de0a244be41e19da224cc4f88ee683b3130c16f808f246600fc35c86e703b204ac062d053018a1584007894883b3023c16f84c32466076c1e291a0836f130c16f808f246600fc0ed81b70ae258a426186b903b600fc04782df24664c040db85710aca07642b581f50c0a0bcc1839283220a50f429d82c483b3081c02a82ef1f9e003c1a241b785be023c261800f036e13cc1a288ac836f023c01f84c303b64d2c00782df24660f1432d90dd01724a9c45640b981de466c37d408f811e03bc0ed868d0d721cac180863b0c45023e37084c307ca13b4261803f0dc24d2c36f81db078a023c23085611a021caa047c4c3007e1b849a581db078a1a3416f830f043e4edc1778099127500fe892803f011e536c65b82df0986193405c84ed24120e2467481e103b230ac0db41e18d721b7c27185ed04c25224181850883b303bc65b81db05be1ae498085bd0cd6495431981d917b207cc7688f9883b317c4409855320f229c48198414817300fc0478cb70d72130c37386e103bd023e65b81db05be1ae4261919903b24684a1f93ed0dce1b841da81b51e2e35d40f0403f85be0bdc0ed80ef05be1ae426181ef0dbe196c98081f7011e083405c86310b9e008c62095290962196cabb943b0a760a2c5c7803e8173003c0f782df0dbe30ac456408f83ee07bc32d86df03b603bc16f84c3011e48cc8f884b1017218842dc8fb30ce20ab416a91f721ae019c6bd8c148173076c077863a811f076c16f81ef0dbe4c04077865b03ee18c43738131001e19ac32680b9076e308492a89cb29d6185c04741f785be07bc36f865b0dce) (q (ReplayFast.packedGroup 6 0x1d4039884d039e539c3cb8755031a06242aa855f023222448e0888c80c3000c19b807500e601dc160806b00c209dc36a818d0eb21e7440d406b8006073c43740618ef61e6c40d4003800621f2021c319074d001e48b80cd000e003603a80771176476c464400780f201dc3c6880321f2191c488891f0166242a001c91f019a000c1a083190682001c03a807900e63a240308f4a800f001c03a800d0aee010c03588871162228c198920b2432449a035c043001a15dc003807500ee01ac06d94350d5622ba035c07500ee039c44240438086003448986b3115201c403a80732762049c18c82df2056392498a8fb72251010e006891300ea01dc1a083191e79003603b806b001a010c0398e79032a4ec41a0406b800e01d403b806b112a221c44291db0f121e5ca80884c80d722ec482807500ee0cc419487890f2e1e344018791010601ac48b40838b260d3c464406b80f201dc32786450cea1b6a030c195276100360218007242600342a186b12a1d010e003804304ca099c06a80372501010e03b8075000e0b3c79d889b05822322003c04300c2001c29e807300f201dc73a8c871bdd010e0218061000e01cc03c80771cea035429e80d302c9001e285806b008601840419419010e001c97592490125001e03b80732832315c0034093a29a00d40838c69243a109a043c0d11069020e8b2804320cd01ae02180610d6201ac06981c5037e072429e88732a7d01ae021806112aa1ac403c807318be14f48a6923b0a7e00cc34c858f00e601e403b8e7501aa123c2458f09122234b41208e6c8087010c03080830ad201c443981a70a7a5804211806a8107196c0b88292808715a4030807500e601dc02194851c89010e030807900e601dc0b8804322ca39d2035c2ef03c901860358061120a15a4464807500ee22ec8ed878f0fde449404191e880c301840358905119222ec03a807723b61e3c3f791252862020e4768577264a21ba035c90500ea01e403b88c9117623dc29b91da80c30264021825b085a034c01a914c808744ec48985431f15001e8b690cf0d623bd428789c701a631ea001c17d015a01d403c80770b221bd400180071caa5084021828500c23d040ca81931db63dcc041900907d6021c6e54061800e1bd472a856f00d6160c37a80070ade3214049942100e201840f187af0326152401b8d6280c315bc37a85b480871bd40038e550ade0184a0c95b12276010cad8806b8dea4ee49da85b080c3018403c8073000e50841418e6304fe3a0412492371cd901860039421050609fc03a807300c2391c72092370492390a030c6f5000e395489d800d0087150c2a08f8a801b419c835914c800f22a4a3094651152333403c8077190633d44158a7f19f1000e37a807900e601dc00188a92426315c67a9211230629fc2db40038dea05f406694210006010c030806b000e112c22a8459012a02c498b8df8800f05f4039800d000d01aea39826705c20bda006d5b124de0032030d4210006192432180ef0cba190c030856f0dea02ac05291d900d6020c0d48743156101ae0d3806b156102960be80a5010602c2052c66b00f201cc0038e931d3a3a7c26e86ec810715bc37a8193217e17bc453406181060f02021c0cd000615bc37a913f008602949d580b700c231240c985ba80c315bc03c807300ee06a40f48e751a9e4a3c0308e6d049a3a0205bc6f52a2a0ddc8b585b0814b033489f8043024224441f58003276250842b7859102fa01cc03b80b7034e001c64d80a5019639dc6198321227639bc75085f91d35032e324807300ee032c7398e3b1866054c735823710a1032e066807300ee137444688c50582032a052c07900e63a4c74e8e3d02a60492006c0a5001a01cc03b8d451cee1ce473940b782fa0294006807500ee02dc0c980b11c7e3acc7a18f3f0e72362a05bc56f217e4744a958ca50d1602dc88940b1814a003403a807901e1010e89f8003284215bc37a817d014a003403a807909524b2c79280430162064c22580f19eb2364475c87391ea502c60d3845d2b0e06146f540438cd601e4039844708b23a7474f80071a9e057c44b4003a8421bd402180b1000603c49658447032214f2058c043026204b4a10807900e601dc04183c1078e111c22c8e151ce9020e2f294f2808704c4a1086490162020c021819501de03e416780f681f303e4087806d10ae0b04426410f80f201cc03b8d4b1a9e351423e8e09096903e603c807300ee44ec73a8d4f1866093473640f780f201cc73e8e811a8e0fc489d8e7e81df01cc03b88c111122334465833505823af450140438ade01d40398077008606947228d3d03d230cc0308e43049a391a021c0830ade04b437a8042810702c4a1086f50ade16440be807900e603c407781910b76110474e80831d260ff46a740f18ade06644ea40ef80ea01cc7298e4b1a7a0ff416240b1a84215bc37a800309524b2c79295a5081206443d7848b0a7a28c41ed91be80071bd489a856f07d604b4093859102fa010c00181910b6a020c2a08bf48087386c9cb4003814a000c05880ad00ea01cc0d2853d1ca634f445a8e33227605640218e4c8107000c056807900e63a7472e80831a9d039e44186ab2869036e4589345114103367e4891e818b00b401a830f1c25030e06280c30226461406680c3022632ac40c87f5018a) (ReplayFast.packedGroup 6 0x226028807305be0bdc010805d064651f4701800f1c6e0c2c11185eb104e22fc681887e80e7005c0288027a082009c6f3405d802e0c6436490371c0604149d840518c7217a4815402da7ba0bda010c021063200b431c802d0042005c028404f9882013a028c319001e1adc180863b0a1617148bc8626809f40d4778404b8282030c49940339882003ca998c111de24d6481a865b1e2d00b60168021002e003c40483450602143465d8670805b1ae4010831905be00b430e80330bc6012c019800f068a3d72025c3230d3100ce16f802d00420c6405c925d00b200cc2618c7c80670b7c05c803f24b900b602c802106320b7c0168033128e32ba019c02d0042005c01f8059063208b431d80fe80630164007802f2a3e08b432d92a6805b00842f180170bd20c04a43402185be003c01092b7068a0bc411e86b70e560b7c0b6802d023e2722016c2df275a0312010c2df00420bc2013c3f72095008616f91570d720c5200bc021002e0dd435c82df001e009c0168345246a4b2401c402d801e142c1ba8027285a007c01682df07d217144e4803f00ba4bba013c00f0e56142c0544021802e0dd400780210b9a142c1f4402180661ae416f802109f6079c34c4021804e0084892800f19865072010c033005e00841ba8b9b078e3edc815919f006202f407d403186ea00bc0198021078e3edc5cd8657001e304499b91b1033655948bb82e4804f00c401083750d720b7c0078619155e277c34c95ed05de13a499b83c7004e08a41674027806218644ef82ef00420dd435c82df155e1a6427483c7043a0c64af68033001e009c05e8bc0806300bc01083750d720b7c007804b07d208f418a80a900624b8a025c00f0a15009e35c82df001e095401386990a1600c6019802f00420dd435c82df07d208f46ba8315078e0c644d48f5d0439009e6bc8d96802f009c1c08023006200dc16f800f002e006639592e8802f000c1b48035006200dc16f830506020c0c682870b165a2a3458e917f0e7e321c28594650306095400b95310366040410082ef0e0a263c11a804b04b200640a78f76804f013c0138bff165a0fe46144027812a013c5998ceb06060c0418c82df001e0bec02880d1017e034c0de81cb106616cc1de84c3099e144401382ef1b66003c16a4027868a009c05182cf01f62bd46084051812a013c59983030d720b7c028928b0a11014604a804f1666003c1a28319099e014431d8fb71821009e001829d1b06009c4ef952f049a3bbc702846f1c19014604a804f16660c64177800f0c7618e4ac5821d12922f04051404f801e029465e80a508fe003c1a2809519e602a416f804f00a201cc0e180890136017401985cd25fe51c204dc00f0efa0a4a044c47f014a01cc6f7800f068a014404a8cf306320b9401c8107182101ce04a80a5009e003c1a28cf300e60224177885305ca4594a4285750ade4efa044c60b2b26069c2d6901480e7014404a80a5009e003c1a28c5b00e60bbc305803901f6026a039c0a508fe003c1a28095009e02b43fb8c5b00a20c0467980a90d720b7c04488ad297a180c3384051812a0294027847f001e0d14181830106320b7c00f805100e6316c04e89d9015502b63be8296815726a43388a2d0c7502760078095014a0b7c23f804f060601440398c5b05de089404dc7f701130c0c18c800f234205ec4ef80891352248c61c892680e704b46528e67034215d4a484051803e00841a281c328e205d42b484cb255a3364abc404f85be013c0e18073003e0144652817480e7013c0e1931108fe003c1a280af060233cc054831905be49a482384530886304410b894d0066133ca16805d020648b42de80992322345c28881e100e6368202ec1dd0b8a08b2027c47f001e0d141808cf301520b7c055805d0136013c177885303ba4d5404e409b85be0c64007847f01520c04055805d068a182c01c80511821017623f800f19e602a418c8021019e49a402e84531ace026c42a90148157003c1a28cf324b2184c30480ab24d20774229930f013703ec0d1809a8157014433840a98e7e4edc1818255151a02a40c181b322f21c12054d21118b20a9c38240a5801e321a04ac095014a33cc395800f068a06ec16f823d0c2a186c01c9569214a3ec2052c6b919e61cac007834503760b7c95b84fb014a414c17840a5801e4e2204ad0390e560254052863507d2032408f902a814b40e439582df0c1a184427d92b6812b40e439586b905be003c31c863b0b8a18440b593e7059e0d146ca8b37145a2f02049cdbd030d021e26683db1f15021632586610151020e122915b24823a8c993407980f207440e78b4e80f325740e9898c80ef28ac5aa407597ee44fc5f74073a8ae40b2038d4b512be18e2035d613280201ac9598e57113e220447e88e50b0e0212035d1a5098604acb10813322b20ecc8f68cb701da4544a9093011f6e0f6c1c384091a2211f443b858f0a19018619a81ae80bf017c3ed87eb2295016e02d808e801b20443fc955a800f193c7f940038006001c1a58cab10321e2400640078006001c35f86a30005001e4648819100a0b5c45d80031032001c3bc807300ee2864a6d821711360cc413c864f122d001e0018a190f1222ec03080071105018603a807706620cac16d88ae800f01d403b832c8007000c06688c8800701840038003066e)))) (q (q (ReplayFast.packedGroup 6 0x1fd402180d7180902c660480531956208c3cf8b5515223fdc59040a7865e1a0a045c21700862eb416f8021221604f45e940539812014c0898cab10321fd4a6d821726f23012029cbfb164230246558819100a1e240298a91180a095c192800f000e2b3c6008075862e0042029ca19181101361ca85db0219010e0268fc9009a022402180b100a630dc37295d280a7029c5118043009a0224058913f00a601d45aa802901162a4203ac075159902c60298bfb1802010c0538a91159e1dbc5aa4043814e0134029831905be1acc167807719fe010c366902b226a1b9408e9198814f013404480a7227e18b418e80b514462b3c5aa80b117e5029e05380b5809a0c6405a803f076102d6051804c80eb17dc18e862d00ea2d44058d50520ca1e542bb909724be40f2053cc01159e029c602404d809a302203cc00f004218e47584053809a014c604403d842e00f2029c0050111013603c8053009a4e3c961404d8a9a02c402680b5043a08ac111865701120ebca4e868f094a270a05ac0b1142602b665b8088809b1b5405880790d4601346558021103202b49988cb7016902c6ae280b100a64b0a058c0790a362a4203cc079016e32ac411879f164202c451192a1132102de03c8053258600fc4e140b580a628847638bd080f301e450c8053009a2b3458d9149001e1dcc3c59525016a4b0c9f48219142502d631e8bf880f3286413586a300a601e40268acd1636287c5138bef22920b6c7d0800f00262f3c2898e0f21263a448a98819102e15ec3c4877f2a4a0bf431e825c80f302d41a58cab10461e7c02980b900f248bc05b8b268173276c50e859d125d02de0e99582816b008402980b1258600a465b83e2816301545aa40ad967a32dc4d84053932e02d41998ae900a63f245914053816a0ccc0298b1b132e2ba4058804d29b602b458f40b5932e014c4f68a1f1f9228940268cab29b6206410b87f526f22882029c997016a286411380b7066627b40298a24816f2ba40298b22816b02c44db8333149902c6198833913b502b665588190fea085c9bc8b1b14322932037c33100dd02ae32585c102e6536a02ad4db044e4a74a6d8227043e537c67180ab007202b41bd82df0042015409a40ada9b6087c67180ab007202b418b94df05be1cac84640ada9b6087c1138fc9062e338c16f86331a324ba2055d4db044e087c18b94df19c6192416f81051afe25cc915872b0f5626649749117296e0cf430281f102ad02a64d98a06814b01ac01040a3a68e008204ec5850132196c2548239083e42544e8820480bf145402f409b874a2d6204ac5690cb6026421183a108c5017e2bc805e81171a7432988368113003c039c0210681017625f85790a661bfa02cc253120d00ce0198a56803b15b400e84a908c1015e0208513273d01462aa87d0809f1e645fa403b988221a2019c64f166100c634d87d08007000c3844027800604e2008c62b002100861628017809e009c18c8021002e2ac44238051006200ec8188027004200cc02780171562432c181850c8077022c1779375001e1b8c37389cb0076374a018c021002e211c558804f004e0c64007803105de4dd437186e7139634c401dc63b043a4d5c5e04031804e0c640078c110042005c4238027063218ec013803100a2008400b88471562013c0198319001e0f642f382cf00ae433469883f7128a00ec0ad8ee48063008400b8847009e00cc01383190ada01cc01840518042005c423804f0066009c18c805100b2022c02e856d00e718ec2f385e1293a403a02ec02700420c640198017009e014402c808b00af211c558800f0c7602d41ec85e7219a015c4a28bc10a461e4a02cc8471562003c177803126ea18ec05a8659043a2f0402bcd311ba901460108017108e2ac4013831907e20fbc02882ef0062003c9ba863b016a196410e8bc11bb101461f783f10042005c4238ab1009e00cc013831905be003c04580510ada18ec31c83d90456088c2f385e1136a1adc16790cd293a4be46ec894505b245b4a3e81a3047d01460138021002e211c558804f00660c6416f80510ade341c31d86392a060f6411582230bce178435b922d179a433497c90a1229901460138021002e211c558804f06320b7c007863b0c7202d4a8183d90456088c2f385e10d6e3764622894505b20c1c31392e9018e1c52027c021002e199c5c040338042009c18c80330dc203946144033804e0c64007802100660bbc02781f300a20ea401d4051a3421442027c021002e009c0198ab1063212c4423800f0c76179c44e403b8042005c4e740338042005c55880270632008400b8847096200c6845863a804f008400b89a680430084007803b004e0c0c2e286b705be1cac916913705be3104274901f068a2cda013c03b0d6e008400b82df001e009c01880330e560bd402b81051de213a41a28adc806700cc0134031806200ce18c863a8063016435b82df0e5631040bf8601018a4d7c0188038804f00ec028801701fe1adc01082df128e009c18394870c4216e440484830e2a0384063804f0e5e017492e803280bb1a4c16f802c80a30c64872403b807618d4010801700a20c1c0134051807618d4010800f038e0c0c4a4901680770084028805d00e60c1c04482ef00750226028802100ba01cc1838017001e38dc16780950112202204ac5e30ce1) (q (ReplayFast.packedGroup 6 0xe8401d801d008e006496694df0d3600a401c4019874200d42ba8099012a506c0338385004600dc16f8018808f00dc65b82df0cb60bdc9668099237900ee32585c126f2085c17b8aeb259900261b28089196e00bc6558819100a1fd4004864b0b824bec9bc8389042e2bac99b94650cb6536c4e940318d4626943608be880131aec0178365195620643fa8089003a011c65b88230f3e196c34d8009006227ecafc80390daa28dc7638050807357e4411879f244a174438394d5133228dc9508b308063022400484a90ada00bc65b86bb06ca32ac40c87f5003a011c03b803b012e00e432d803108b644248778f6080630224018802e801300bc0448cb70d760d9465588190fea0074023803b012e00c435d802f01120d9465588190fea0074023803b005e02440448cb70cb61aec00494510ace1bec19d833d0a5d00260148cab10421fbc004403b805e022465b86bb06ca32ac40c87f5003a011c03b88210fde196c8de805318ce00a40248567001300ec49a8be91826002405a403b802e00a435d802f19562064a6f805500764b0c50883330981012632d8c67211e1194a2880490956028437d4053805e0894018808880a3261c58992a11695011e1f582df0cb610c413585d102fa15d404c81e5198e0c5c0288591095243a4ad58389013a1b44a28947708422f2401c82ef025223ecb008295249248dc10981a501b231ec50b935d0c66011c2ee81551331011e6b48081008e023439487c7093211bc22f4051862e02649db8662803b022465b802f195620643fa865b0ba201f403d8f170ac2007410b93b726f221ac45b89010b3a231ca6f92b5035642d201dc1190f923ab45f44031836a04d45e4402f805e00c40898cab10321fd401d9379154100ee10b94da805f030c01881131956205c84b85d10112536c6718e13045a0cf419d802f1dc2464c18b86f91bee471c7d84031995620643fa8031007627d4aa18b30807700c406183650076005c36884cb0b06174404482df28aa4f04523820921ce318c674403b80762bc42e880ad018900ee01880c30b220142018caf10ba21a6c04480310b2232ac40c882311561e7c01d80b9196e00a4063403b806216440448af10ba229840498053258500c65328031152a01445788a571956208c3cf834d011232dc54385d10ee60a7cac180e91bc611ec0d88577102e20643fa81cd0d4600ec25485b7258602f4371801705d200749b29413007207ec55092fb09ae0e341cc82dd1132000a049caf10186297c6558a5b11562062028c03106ca014465588230f3e206416f8093169a04f45a14093812604f42bf409385c62c1a028c5d100974aec049403b8ba24df2018c04b15e202240188cb70c9a085c01d80a9195620643fa869b0bba0e248ee8051002d02a62e88a76807702240188cb70ba200ec32880a880771a6c5788cab244a20643fa8031011232dc32682170bba02fc01d4031995620643fa8031019226bcaa189f2819300c44e08cab146a208a063d37d0fa1012e57885d10186297c0259582818b298405e8b4c80632bc465588190ba24df401887f50abe03144a09543130d03165788cab103217449be80310abe2d34411879f039e27741a840bf871252b46ef8016817b1544961403b87121744336803b14ee02f405f9217017102fe5a688c323da4b0c04984c513d102f633680c314ea296c524892b2b06165c6f1403b8cda174453b8b43007602e42d184db139902e601d834c816f194413640b58a26167a015c02b0e55019e177885c80570d541a982a704aa1c1418b90c8803702d493081cb0ade003c0f58fc90036105c2c28f2d0056019c4d4911d1dc20ad44ec402b816a02dc00d86f90ade00aa05bc01b03d609641a182550e0a0ae4a9187151bed02d60078f2d0ade2dcc930858901e902cea6c911b026e104a000c2fb00023082058c16304a606ac97540a38f2e1e543ec90972145024e09888790f724fb43a584ef2baa4bf2043c03f17c1020e0eb89a880ef087c99b406d956210241624053996e00a2024c4a30d4d010e2b3801680770b0453e401780a63f245aa801717f601b402980b31522021c021805301ba01dc01d806d0b8a18a435780490cbe020c30f4087800a014a03bc03b159d01b601d8acf180208dc0368a9100921984602406d80a601dc4c880430076196409f8093058a03740368bd30a32370203bc01717f500ee0298017008640ac9d8812714722fec47c9432802f005c58f804300a602e435985d105be01dc8158a3927a20d2c010831900762e449d8811917a62eb410b831900420b7c35985d10aba0e546c687650ff612f43f780a3084a2f943358087207615dc44b93251f0501de8b78077002e2aa203bc04300a60d2c9e88319016a0b3c03b8e5b005205bc19a8a90802f014c1a58043065e005c91493d1063202d416780771cb600a40b7401780860d2c0298017058a02dc05c86b305be0c645e98a39007602c421280288163014c05893b1023240ac10b832f0d3a27e438387f90f9601345d640b18ba2313201dc5750cb60264058803b2606079205cd16f159d005e8b783eb002e2b3a05bc131021213249f640b58ca62a42058c0990cb63c94254841e811704645024053981202c450c8bfb016a30146048053068232ac40c87f501164de205acc090d4602c46558819100a) (ReplayFast.packedGroup 6 0x2f65ee8b4d17fa00c205dc579032d02e608880b48007073c05a40018006000205bc0031839020e0018082814b000c052406b800601aa05ac0031351018e0018062815f000c0d640ad80063082055c0032b6502a60018ae4814f000c2a9409f800629c204ec0030959025e00181ec812b000c5514093800619ba048c0030245023e0018150811b000c768408b80061d4a044c00324a9021e001938c8103000c563407d8006248203dc00315e501c60018b5c80df000c5b2406d80062e92033c003168901960018bca80bb000c5dc40578006238a029c003141d01460018a2e809f000c51d404b80062a92024c0031829011e0018b08808b000c52c404180062cd201dc003162d00e60018ae2806f000c4fb40338006279a018c003143500be0018bec804b000ca52401180060e241ca8c1d044e2df42e482d100e1002661180038012000ca0080110012000cb10808880231a8c00480250062022465b83e300750026008800907ba000a008c009004a00a40088031289a26e48c48a9e802300240128003143232ac40f881710021dfc0088aa1005e443c522401180222cc47d08ade802332ac40f88010052193c00889b8805f488451e4011a442549a004c025195620843f788190fb21f24014802f00061a6c50c800905be0c5ca6f8119006600dc3e8803900820044257801680831aec54183310981004604480111956205c84b88190f923ab41e58bdc807300bca6f8033024e000c18b8009043a00942ba8da722b2011201bc127001228640448649270a4a7c0208057273e01741d78b3722b2005c2118386806700bc0448003062e0044a6f8119043a088c0048a19004a32ac40c87c900521a6cabd87d1270a4a7c02b939f1d5a138400b84bd0da23a9c340402f804a000c10e802f0c92195c2f58037043a088c07192c2805f00bc00180250066153450c9385258600de0018a1915e100ce2a68a19011232ac40c869b196e15d42b3801700661fdc3e8403380ae5624020402f800628640448cab10461e7c40c80250d3600bc01b8cb700521fdc3e88041117200cc93a8ff7138100de01780031432009435d86fb270a1ba436887f707c64b0a017cc87005e000c50c8009013e009435d86fb059e0b1c374402f8006500401286bb113a262461440258d4600bc0188037007200949c295c5017500e6001821d0006002401b808906821b4426586b9040e158c2c1929509963e9a01bc6a3000600bc01880370112002401c803ba70a55ec65f40398df2195c1d78c67261a4b2a01bc21d0446022437c80371e162de4ae24037996e447c4e140319432000a017c003143200ba012c0890006009401b402f80060224018802f006f47ac1d784a9221201b2017c003280208740048089270a499c961802f15e100c601285d317b20d02012c0890952000c32b83af18ce158c2c188f50b664674057400380060094519803b007200dc01892c3015a29da01dc03709860094001854d0aaa005c01d93532332005600a9528807702b401b40398062009400189ba806f000c0128031137600dc01c92c3004a000c2af8a328073000c5f04037a6fa00c60018c19004a00c4044803700062cac6bf80031466462c5df4037996e12a401b80390da24f042c186b911ea132c4d5948e80731a8c00b800314661da45f04037868212a42b688a48063009401b803b1956206400186bb1466011c26a8031002e00e437d8b7728a235fa01cc0031466156c65588190d36015401c4047806e009400180870077000c65588190f121a6c5198adb0ab62cac199917529b900e6a6e8b2a806f000c605402580760094015801b0112000c35d8cab10321f2460c890d165600e4a6d94df19c60c5c8c28973006e087c08c812704f6134433f94550cd618cc8be8d8e8073000c6058cab102e425c56d91271f423d5c2bb8c17002e0f8435a936c804b00e40128003008e32ac40c8789000630641928a9a808f306454d8adb00de4614014403b800600ec4bb8cab10461e7c001804716c100ee001803b16c2029c01c4047a43e00e201dcd7f0006022401d93a9021200e45b08003065e4b0c4758be0807735fc655922500061a6c0258d930e0e000c01c832f16c100e60018b2a806f000c89289828063144c36188210fde20643ec87c90c4900be37c8b7303d615bc2e9911d24c20bbc96581a323a2013a004c22b0439000e0048113005e00fc00140098006023c017400386ca00240188003006e00e45834003806232ac91280090ba21a6c6bf803700722f1c0018707065e2d0a001ccab10321fd497d838d07324de435188170012135c0ff82dd168632ac411879f102e425c89c922f243e1dcc23d80e903620a7c46f8002807332ac40c87c90fea1aec0c0808b016d00de0048031195620643fa80ab29b6085c05b8bc6806300245d18031001200dc16f802f198e2cec65588190fea57ec01594db042e087c9bc85d70b7a23a4974403785be00c40178cc700122cec6558819100a1fd4912869b00ca22ac3e8801717ba006c9d48be925f64de421b8217204e190461582530dda0b9433f40318012193465588190fea085c9bc8be8803b4f0400b400986ca00240448cb7005e00740238019195620643fa880505be0e8401d865b006e12a49b28017006228da01bc02f06ca32ac40c87f5100a0b7c0448cb70012))) (q (ReplayFast.packedGroup 6 0x1e7e480008007396c000c013000e00040278333008100060018007001e1b64017807d004a0104198804b00360124005806500120794b0e8035016e004400094db29be085c08c80c1278e139a000c04100720b6c00084cd01650026001807d005e001c36c80410662012c00d80490016019418b80b5018200e416d86ab001215e405d89fd13ae1e0c88d81d5092a0e5c1c582310466009a004c003000e003c02083310096006c024831700721aac16d80c100fa00bc36c800b00ca00ac0128009006a008c04d8011016e2c948dd80ad0f0220ec9ed82ff224e04dc2bb94e48013000c003800f00820cc4025801b009202d418b80390186032435582db018201f401786d9001600ac0069357016e00240198097010a326c05686b507c2143c2bb91272236480c46b883a801b0d5c001400b801e15d432d80b500be003400581e4801b03343d1400b80561692003c00b009200a4003802f0d3e000c0128041001a013c36d87d110521e443f587d70586010c00a8163241600e4a6f8ce316cd005602480c3002e15dc05a80c122790036020800b0052001c017869f0006009436d8791001a00ac04c8e55002a00e4a9280b12415005603e800f29b60c5c00c81e4801b002c0208003009600240488257062e25cc06090028017001c2b680030df2002c017800f09520054050800d2596007488e81cd008215442d8804f031615dc0b48534802b003c0348fe101124bda006c4bf0039001e0328009005e001c05b80250d3e15740064007805e1a7c01280650aba20444018003003e00b40258015001e001c856862b007900b6012802f0d3e01942ae86db041e000c5048227015a536c01c910f0081007e15d8009004a00bc34f80650aba204440186db0f22000c007801f0096001c020832500ea00e200ac0150011001e02580070011007e0018009004a19645048227015a022402c8290800f02b4003801584ae0102001c025003e0054017806f009e1a7c0018040803f00bc037807d068200940108041003e0194039804b005a085c10d8a01016d00b603f8008803f010404980b500de1a7c03e855d140620bcaa281610ff21f3415d80ab03ae0124018801f044e02dc1ca804d09b2057426f401f8d3e157441787cd14061fe400f8c1100220464026802c80630aec34f855d105e1f3450187f9042e007c608801102320604016c02d016e0654601402d89ca03f425e8679018a1eec00b400380060582012c025010202bc324807d005a00dc05f80430186021c1138c250dd2045437d8031019601e400b84a90a0d00de037804f0082011408c8c25010d00b6057800f1fc202b4043838f0e9a089c02a80772c3a01243358089048600b405a4033819e4e8c00b4031818645ca016d4db009e00e40e882371ee23e8c6e2835f16d9004e018800f006e00b426189ef0066004c056806b224a005404780b7035e012a01bd1990dc2130c9f691a1234a004c019802d006e1ad4af893dd25dd00de05b869d002a0e2465b8095015a3cc43fc808f102100ce7e48031868200b6016803112a60082018c0a5005b1ae401f84c3005a04cc019803729b602dc01f912509861ae4016813300660274261803f0d7200b40108133006e00cc65b808b00620f841b88ce8806302b434e9125002a1c1c3f8803119e20e247984037a8ba31f2019ca3918fa40aa016c6b9007e130c16f919923421b840164031815a020c056809f006600dc3818030806f00ec01980370ad615b4036806700a6029c022c0b5039e252a01bc03300761b8437286e7006e330402e806700a615e493a8169014500de056803b0066011401b80512b22210c3cf808d245d011601d803302d201145a68bdd0af2028c93a4045817201c4053808d129500c6328869d008a15ac0188b4d194202d2022c54d00de194434e808d02c100ee019809f0d3a031c02180c5007601b432880bc8077010c056803b0e06019a01dc0c50086031c056854d0076015c02e805300c606bc35493f124ea19943cb87950f3a1d543e490970fde1bc42be80a7031e02d407594ef02ce168201dc703015900ce04f80ad0066031c021803b0e06011a019c0ad006601142b8856d007602e459340458a9a01ec0308045013e011c381805b0075020e2df854d019215d42b78573010602a459380d1007502a6041865101a601c4054832f1231034e35486510d3a04ecac8832f10762d343fa9012810701b402e80670af2564442087ef0105034606f80b481074c9405a4073845202dc34e865b00de010404980730092227404180bf245e02042a78c5c80e7010404980990cb601f406891f901a601cc0f1829280e7087c04c85750cb601ca069d60111f651ec43940d18f2a02642ba865b00de01f4020921f245e0aec0e6808302520124039d2ad2bc601ca050c63300160224335904f1df20c5c177819c8017169c7e4802f1f92002c05a811b009d002e9308119291a447407986f90ade07ac2f781a3038a006c79680a1001612a449b91d08017002c5b940178a8e005a067c54b002d033621180168197160c00b40c98ad2005a063c565002d03162b180168187132c00b40bf8da2005a026c6510099007e00f810a80d7254c03540a7823602d200ac0c3017e031405384c5002a466a062c0c3017e589400b8555009d030e017855f009d02fe027855b0091) (q (ReplayFast.packedGroup 2 0x24010800529e218b481582170006002c4d189a10d9e2692001c00100120084a78862d0006303c0008009004240ac10b80050006304c3678c0a801700040058009004253c431680132056085c002851517ce2f843678be88017000400480210d660b7ca78862d2056455c18a81c7000e252474a40098682) (ReplayFast.packedGroup 0 0xe0d0400083190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37487 : (runProg 6 (evenMask 217) (s37487,get4 s37487 0) p37487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h95 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R Z7641 u52 52),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z5002,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,(R (R Z5829 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2640,(R (R Z6870 u68 68) u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,(R Z7848 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6184,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6986,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4660 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1372 95),(R Z5536 u93 93),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u107 Z2234 107),Z6504,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3320,(R Z7192 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z654,(R Z4861 u76 76),Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z5683 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),(R Z6759 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3574,(R (R Z7451 u28 28) u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3863,Z7713,(R u65 Z22 65)⟩,⟨Z897,(R Z5032 u117 117),Z897,Z897⟩,⟨Z1899,(R (R Z5866 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2662,(R Z6891 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z297,(R Z4315 u93 93),Z297,Z297⟩,⟨(R u7 Z1141 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u56 56),(R Z6256 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3018,(R Z7033 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4724 u56 56) u120 120),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1455,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1455,Z1455⟩,⟨Z2261,Z6628,Z2261,Z2261⟩,⟨Z3372,(R Z7268 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1739,(R Z5713 u117 117),Z1739,Z1739⟩,⟨(R Z2480 u64 64),(R (R Z6789 u68 68) u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3620,(R Z7499 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R (R Z7752 u28 28) u52 52),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z5212,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1953,(R Z6008 u68 68),Z1953,Z1953⟩,⟨(R Z2740 u61 61),Z6918,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4423,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),(R (R Z5461 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2093 57),Z6340,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7070,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4774 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R u95 (R Z1601 u93 93) 95) u127 127),Z5602,(R (R u95 (R Z1601 u93 93) 95) u127 127),(R (R u95 (R Z1601 u93 93) 95) u127 127)⟩,⟨Z2336,(R Z6717 u68 68),Z2336,Z2336⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4934 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,Z5741,Z1759,Z1759⟩,⟨(R u57 Z2512 57),(R (R Z6814 u68 68) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z7564 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u76 76),(R (R Z7813 u52 52) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z5241,Z1050,Z1050⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,⟨(R u63 Z2836 63),(R Z6942 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4542 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5504 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨(R u126 Z3198 126),Z7145,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z564,(R Z4832 u76 76),Z564,Z564⟩,⟨Z1650,(R (R Z5640 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u62 Z2368 62),(R Z6737 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,Z7404,Z3472,Z3472⟩⟩,⟨⟨Z787,(R Z4974 u93 93),Z787,Z787⟩,⟨(R u107 Z1799 107),(R (R Z5776 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2590,(R (R Z6842 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3752,Z7605,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7674 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5007,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5835 u56 56) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2645,(R Z6877 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z269,Z4207,Z269,Z269⟩,⟨Z1115,Z5275,Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6204,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4682 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5540 u93 93),Z1376,Z1376⟩,⟨(R (R u107 Z2238 107) u108 108),Z6524,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3324,Z7203,Z3324,Z3324⟩⟩,⟨⟨Z673,(R (R (R Z4865 u56 56) u76 76) u120 120),Z673,Z673⟩,⟨Z1712,Z5691,Z1712,Z1712⟩,⟨(R u107 Z2434 107),(R Z6764 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3591,(R Z7466 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R Z7723 u108 108),(R u65 Z26 65)⟩,⟨Z909,Z5037,Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z5956 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2694,Z6896,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z305 7),(R Z4354 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5423 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z6284,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7043 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z473,(R Z4739 u76 76),Z473,Z473⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5573 u93 93) u117 117),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2267 u43 43),Z6644,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3380,(R (R Z7288 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1744,Z5726,Z1744,Z1744⟩,⟨Z2489,(R (R Z6796 u28 28) u68 68),Z2489,Z2489⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u76 76),(R (R Z7761 u28 28) u52 52),(R u1 Z42 1)⟩,⟨(R u20 Z971 20),(R Z5224 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,(R (R Z6024 u52 52) u68 68),Z1957,Z1957⟩,⟨Z2772,(R Z6922 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4459 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5469 u117 117),Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6360,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u122 122),Z7077,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4809 u76 76) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u95 (R Z1605 u93 93) 95) u127 127),Z5610,(R (R u95 (R Z1605 u93 93) 95) u127 127),(R (R u95 (R Z1605 u93 93) 95) u127 127)⟩,⟨Z2345,(R (R Z6721 u28 28) u68 68),Z2345,Z2345⟩,⟨Z3430,(R Z7355 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4955,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R Z5748 u117 117),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7581,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4035 u76 76) u117 117),(R Z7825 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5248,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z6108,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4576 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1316 90),(R Z5513 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7150 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z609,(R Z4839 u76 76),Z609,Z609⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨(R u126 Z2384 126),(R Z6742 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,(R Z7413 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z799,Z4980,Z799,Z799⟩,⟨Z1814,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1814,Z1814⟩,⟨Z2602,(R (R Z6847 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3757,(R Z7614 u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7691 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨Z2649,(R (R Z6883 u52 52) u68 68),Z2649,Z2649⟩⟩,⟨⟨Z289,Z4223,Z289,Z289⟩,⟨(R Z1124 u94 94),(R (R Z5289 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2024,(R Z6220 u108 108),Z2024,Z2024⟩,⟨(R u121 Z2960 121),Z7009,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4699 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1384 95),(R Z5546 u93 93),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2253,(R Z6548 u28 28),Z2253,Z2253⟩,⟨Z3337,(R Z7217 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z679,(R (R (R Z4880 u56 56) u76 76) u120 120),Z679,Z679⟩,⟨Z1724,Z5700,Z1724,Z1724⟩,⟨Z2454,(R Z6773 u68 68),Z2454,Z2454⟩,⟨Z3596,(R Z7479 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7741 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z919 20),(R Z5043 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1924,(R Z5972 u68 68),Z1924,Z1924⟩,⟨(R Z2713 u120 120),Z6900,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4371 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5447,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2077 u120 120),Z6300,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7055,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4744 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1509 62),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,Z6664,Z2310,Z2310⟩,⟨Z3386,Z7300,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4925,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,Z5732,Z1751,Z1751⟩,⟨(R Z2501 u108 108),(R Z6801 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3647,(R (R Z7527 u28 28) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3991 u76 76),Z7798,(R u65 Z67 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5229 u93 93),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1963,Z6044,Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z6927,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5488,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6380,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7092,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,(R (R Z4819 u76 76) u93 93),Z548,Z548⟩,⟨(R (R Z1632 u28 28) u64 64),Z5626,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),(R Z6726 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩,⟨⟨Z771,Z4960,Z771,Z771⟩,⟨(R Z1787 u43 43),(R Z5764 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,(R (R Z6829 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3727,(R Z7589 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7832 u52 52),Z194⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6128,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6969 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4624,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5518 u56 56) u93 93) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6464,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7158,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4845 u76 76) u117 117),Z629,Z629⟩,⟨(R u1 Z1677 1),Z5661,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2391 126),(R (R Z6746 u52 52) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7422,Z3517,Z3517⟩⟩,⟨⟨(R Z806 u76 76),Z4985,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1822,(R Z5819 u117 117),Z1822,Z1822⟩,⟨(R Z2610 u122 122),(R (R Z6859 u68 68) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3763,(R Z7623 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7696 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z868 20),(R (R Z5018 u56 56) u120 120),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1894,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨Z2658,Z6887,Z2658,Z2658⟩⟩,⟨⟨Z293,(R (R Z4241 u56 56) u120 120),Z293,Z293⟩,⟨Z1129,(R Z5299 u117 117),Z1129,Z1129⟩,⟨Z2052,Z6240,Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u122 122),Z7017,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z440,(R (R (R Z4712 u56 56) u117 117) u120 120),Z440,Z440⟩,⟨(R u90 Z1424 90),(R Z5559 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2257,(R (R Z6564 u28 28) u52 52),Z2257,Z2257⟩,⟨Z3352,(R Z7244 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z689,(R (R Z4885 u76 76) u117 117),Z689,Z689⟩,⟨Z1732,Z5709,Z1732,Z1732⟩,⟨Z2463,(R (R Z6783 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3616,(R Z7488 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R (R Z7746 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z943,(R Z5052 u117 117),Z943,Z943⟩,⟨Z1931,(R Z5988 u68 68),Z1931,Z1931⟩,⟨(R (R Z2717 u84 84) u120 120),Z6906,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4409 u56 56) u93 93) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5456,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2081 u120 120),Z6324,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7062,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z496,(R Z4749 u76 76),Z496,Z496⟩,⟨(R u62 Z1520 62),(R (R Z5595 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),Z6708,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,Z7325,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z733 71),Z4930,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨(R Z2505 u108 108),(R (R Z6808 u28 28) u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3663,(R Z7557 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4006 u76 76),(R Z7804 u108 108),(R u65 Z71 65)⟩,⟨Z1038,(R Z5233 u93 93),Z1038,Z1038⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R u126 Z2816 126),Z6938,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,Z4506,Z334,Z334⟩,⟨Z1235,(R Z5495 u117 117),Z1235,Z1235⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,⟨(R u62 Z3193 62),(R Z7105 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z555,(R Z4826 u76 76),Z555,Z555⟩,⟨(R u95 Z1640 95),(R Z5634 u117 117),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u62 Z2362 62),(R Z6732 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,(R Z7384 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z779,(R Z4969 u93 93),Z779,Z779⟩,⟨(R Z1791 u43 43),Z5769,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2584 u52 52),(R (R Z6835 u68 68) u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3735,(R (R Z7593 u28 28) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4105 u117 117),(R Z7842 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1101,Z5263,Z1101,Z1101⟩,⟨(R u7 Z1996 7),Z6168,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6979,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4640 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5529 u56 56) u93 93) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u107 Z2228 107),Z6484,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R Z7172 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4852 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5668 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2404 63),(R Z6753 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,(R Z7440 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z810 u76 76),Z4992,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1829,(R Z5824 u117 117),Z1829,Z1829⟩,⟨Z2632,(R Z6864 u68 68),Z2632,Z2632⟩,⟨Z3780,(R Z7630 u52 52),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R (R Z7648 u28 28) u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z5830,Z1847,Z1847⟩,⟨Z2642,(R (R Z6872 u52 52) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z247,Z4195,(R (R Z7849 u52 52) u108 108),Z247⟩,⟨Z1109,Z5270,Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z6188,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6988 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4662 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u95 Z1373 95),(R Z5537 u93 93),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u107 Z2235 107),Z6508,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3321,Z7195,Z3321,Z3321⟩⟩,⟨⟨Z656,(R Z4862 u76 76),Z656,Z656⟩,⟨(R u65 Z1703 65),(R (R Z5684 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),(R (R Z6760 u68 68) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3575,Z7461,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7714 u108 108),(R u65 Z23 65)⟩,⟨(R u90 Z899 90),(R (R Z5033 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1902,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1902,Z1902⟩,⟨Z2663,Z6893,Z2663,Z2663⟩⟩,⟨⟨Z298,Z4319,Z298,Z298⟩,⟨(R u7 Z1145 7),(R Z5308 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,Z6268,Z2057,Z2057⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7038,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4734 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1464,(R Z5564 u93 93),Z1464,Z1464⟩,⟨Z2262,Z6632,Z2262,Z2262⟩,⟨Z3373,(R Z7274 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,(R (R Z5714 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2482,(R (R Z6791 u52 52) u68 68),Z2482,Z2482⟩,⟨Z3632,Z7500,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7754 u28 28),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z5216,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,(R Z6012 u68 68),Z1954,Z1954⟩,⟨(R Z2741 u61 61),Z6919,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4428,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1194 20),Z5466,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6348,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7071,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4777 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R u95 (R Z1602 u93 93) 95) u127 127),(R (R Z5605 u56 56) u120 120),(R (R u95 (R Z1602 u93 93) 95) u127 127),(R (R u95 (R Z1602 u93 93) 95) u127 127)⟩,⟨Z2339,(R Z6718 u68 68),Z2339,Z2339⟩,⟨Z3425,(R Z7339 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4935,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1760,(R Z5743 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2518 57),(R (R Z6816 u52 52) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7566 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u76 76),(R Z7821 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5243 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨(R u63 Z2839 63),Z6953,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4545,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5506 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2160,Z6428,Z2160,Z2160⟩,⟨(R u126 Z3201 126),Z7147,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,(R (R Z4834 u76 76) u117 117),Z599,Z599⟩,⟨Z1651,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1651,Z1651⟩,⟨(R u126 Z2377 126),(R (R Z6738 u28 28) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,(R Z7407 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z788,(R (R Z4975 u93 93) u117 117),Z788,Z788⟩,⟨(R u107 Z1802 107),Z5777,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2596,(R (R Z6843 u28 28) u68 68),Z2596,Z2596⟩,⟨Z3753,Z7607,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R (R Z7683 u52 52) u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z5008 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5840 u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2646,(R (R (R Z6879 u52 52) u68 68) u108 108),Z2646,Z2646⟩⟩,⟨⟨Z270,Z4208,Z270,Z270⟩,⟨Z1118,Z5286,Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6208,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6996 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4683 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5543 u93 93),Z1377,Z1377⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6528 u52 52),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨Z675,(R Z4866 u76 76),Z675,Z675⟩,⟨Z1717,(R (R Z5695 u56 56) u120 120),Z1717,Z1717⟩,⟨(R u107 Z2438 107),(R Z6767 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3593,Z7469,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R Z7727 u108 108),(R u65 Z27 65)⟩,⟨(R u90 Z910 90),(R Z5038 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1921 u117 117),(R Z5960 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2695,(R Z6897 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z306 7),(R Z4356 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5427 u93 93) u117 117),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2069,(R Z6288 u52 52),Z2069,Z2069⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7046,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4740 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1472 u61 61),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2268,Z6652,Z2268,Z2268⟩,⟨Z3382,Z7294,Z3382,Z3382⟩⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨Z1746,(R Z5728 u117 117),Z1746,Z1746⟩,⟨Z2490,(R Z6798 u68 68),Z2490,Z2490⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u76 76),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R Z5225 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1960,(R Z6028 u68 68),Z1960,Z1960⟩,⟨(R u62 Z2777 62),Z6924,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4471,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R (R Z5470 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6364 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7078 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4813 u76 76) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1606,(R Z5613 u117 117),Z1606,Z1606⟩,⟨Z2346,(R Z6723 u68 68),Z2346,Z2346⟩,⟨Z3441,(R Z7356 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4956,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1764,(R (R Z5750 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u121 Z2547 121),(R Z6823 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R Z7584 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4036 u76 76) u117 117),(R Z7827 u108 108),(R u20 Z160 20)⟩,⟨Z1076,Z5250,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6112,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6963,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4578 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1317 90),(R Z5514 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,Z6448,Z2180,Z2180⟩,⟨(R u63 Z3228 63),Z7153,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z615,(R Z4841 u76 76),Z615,Z615⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),(R Z6743 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩,⟨⟨Z800,Z4981,Z800,Z800⟩,⟨Z1818,(R Z5784 u117 117),Z1818,Z1818⟩,⟨Z2605,(R Z6856 u68 68),Z2605,Z2605⟩,⟨Z3759,Z7615,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1876,Z1876⟩,⟨Z2651,Z6884,Z2651,Z2651⟩⟩,⟨⟨Z290,Z4224,Z290,Z290⟩,⟨(R Z1126 u94 94),Z5292,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,Z6224,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7010,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1386 95),(R (R Z5547 u93 93) u117 117),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2254,(R Z6552 u28 28),Z2254,Z2254⟩,⟨Z3339,Z7220,Z3339,Z3339⟩⟩,⟨⟨Z680,(R Z4881 u76 76),Z680,Z680⟩,⟨Z1726,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1726,Z1726⟩,⟨Z2458,(R Z6779 u68 68),Z2458,Z2458⟩,⟨Z3613,(R Z7481 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z7742 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),(R (R Z5044 u56 56) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1925,(R Z5976 u68 68),Z1925,Z1925⟩,⟨(R (R Z2714 u84 84) u120 120),Z6901,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4380 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z5451 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,Z6304,Z2078,Z2078⟩,⟨(R u121 Z3048 121),Z7056,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4745 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1510 62),(R (R Z5582 u93 93) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2316 u61 61),Z6672,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,Z7302,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5733,Z1752,Z1752⟩,⟨(R Z2502 u108 108),(R (R Z6802 u68 68) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3649,(R (R Z7529 u28 28) u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u76 76) u93 93),(R Z7799 u108 108),(R u65 Z68 65)⟩,⟨Z1023,(R Z5230 u93 93),Z1023,Z1023⟩,⟨Z1965,Z6048,Z1965,Z1965⟩,⟨(R u62 Z2790 62),(R Z6928 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4501 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u120 120),Z5489,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2128 121),Z6392,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3189 62),(R Z7097 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z550,(R (R Z4820 u76 76) u93 93),Z550,Z550⟩,⟨(R u95 Z1637 95),(R Z5628 u117 117),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u62 Z2356 62),(R (R Z6727 u68 68) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,Z7371,Z3451,Z3451⟩⟩,⟨⟨Z774,(R (R Z4963 u56 56) u120 120),Z774,Z774⟩,⟨Z1788,(R (R Z5765 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2566,(R Z6831 u68 68),Z2566,Z2566⟩,⟨Z3729,(R Z7590 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u76 76),(R (R Z7838 u52 52) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5260,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6132 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6974,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4632,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5519 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z6468,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7163 u108 108),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R (R (R Z4846 u56 56) u76 76) u120 120),Z632,Z632⟩,⟨(R u1 Z1678 1),Z5664,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2393 126),(R Z6749 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z7428,Z3519,Z3519⟩⟩,⟨⟨(R Z807 u76 76),(R Z4987 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1823,(R (R Z5820 u56 56) u120 120),Z1823,Z1823⟩,⟨(R Z2611 u122 122),(R (R Z6861 u52 52) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3775,(R Z7625 u52 52),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7705,(R u65 Z19 65)⟩,⟨(R u20 Z877 20),Z5019,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,(R Z5858 u117 117),Z1895,Z1895⟩,⟨Z2659,Z6888,Z2659,Z2659⟩⟩,⟨⟨Z294,(R (R Z4243 u56 56) u120 120),Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6244,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7018 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z453,(R Z4716 u117 117),Z453,Z453⟩,⟨Z1427,(R Z5560 u93 93),Z1427,Z1427⟩,⟨Z2258,(R Z6568 u28 28),Z2258,Z2258⟩,⟨Z3353,(R (R Z7253 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z691,(R (R (R Z4886 u56 56) u76 76) u120 120),Z691,Z691⟩,⟨Z1734,Z5710,Z1734,Z1734⟩,⟨Z2472,(R Z6785 u68 68),Z2472,Z2472⟩,⟨Z3617,(R Z7491 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7747 u28 28),Z35⟩,⟨Z954,(R (R Z5054 u56 56) u120 120),Z954,Z954⟩,⟨Z1937,(R (R Z5992 u28 28) u68 68),Z1937,Z1937⟩,⟨(R (R Z2718 u84 84) u120 120),Z6909,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5457,Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z6328,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3071,Z7063,Z3071,Z3071⟩⟩,⟨⟨Z499,(R (R Z4770 u76 76) u93 93),Z499,Z499⟩,⟨(R u95 Z1584 95),Z5596,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2323,(R Z6713 u68 68),Z2323,Z2323⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R Z2506 u108 108),(R Z6810 u68 68),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3665,(R Z7559 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R Z4010 u76 76),(R Z7808 u108 108),Z88⟩,⟨Z1044,Z5236,Z1044,Z1044⟩,⟨Z1971,(R Z6064 u28 28),Z1971,Z1971⟩,⟨(R u126 Z2818 126),Z6939,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4524,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z5496 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,(R Z6409 u28 28),Z2147,Z2147⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7112,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,(R Z4828 u76 76),Z557,Z557⟩,⟨(R u95 Z1641 95),(R (R Z5635 u56 56) u120 120),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u62 Z2364 62),(R Z6733 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R Z7397 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z780,(R Z4971 u93 93),Z780,Z780⟩,⟨(R u107 Z1793 107),(R Z5770 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2585,(R (R Z6837 u52 52) u68 68),Z2585,Z2585⟩,⟨Z3737,(R Z7594 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4110 u56 56) u120 120),(R Z7843 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6172,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6980 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4642,Z387,Z387⟩,⟨Z1341,(R Z5530 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z6492,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7178 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4855 u76 76) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5669 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2409 63),(R (R Z6754 u28 28) u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3531,(R Z7442 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z811,Z4996,Z811,Z811⟩,⟨Z1831,(R (R Z5825 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2633,(R (R Z6865 u68 68) u108 108),Z2633,Z2633⟩,⟨Z3782,(R Z7632 u52 52),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R (R Z7650 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5005,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1850,Z1850⟩,⟨Z2643,(R (R Z6874 u68 68) u108 108),Z2643,Z2643⟩⟩,⟨⟨Z267,(R Z4199 u93 93),(R (R Z7851 u52 52) u108 108),Z267⟩,⟨Z1112,Z5272,Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6192,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),(R Z6990 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4663 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1374 95),(R (R Z5538 u93 93) u117 117),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6512,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3322,(R Z7198 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z657,(R Z4863 u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),Z5685,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,(R Z6761 u68 68),Z2429,Z2429⟩,⟨Z3579,Z7463,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,Z7715,(R u65 Z24 65)⟩,⟨(R u90 Z907 90),Z5034,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1918 u117 117),Z5886,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2664,Z6894,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z302 7),Z4328,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6272,Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z7040,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4737 u76 76) u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5566 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2264 u43 43),Z6636,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,Z5715,Z1741,Z1741⟩,⟨Z2484,(R Z6794 u68 68),Z2484,Z2484⟩,⟨Z3633,(R Z7508 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3895 u76 76),(R (R Z7757 u28 28) u52 52),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5219 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1955,(R (R Z6016 u68 68) u108 108),Z1955,Z1955⟩,⟨(R Z2744 u61 61),Z6920,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4431,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1199 20),Z5467,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2115 121),Z6352,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3102,Z7074,Z3102,Z3102⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u95 (R Z1603 u93 93) 95) u127 127),Z5606,(R (R u95 (R Z1603 u93 93) 95) u127 127),(R (R u95 (R Z1603 u93 93) 95) u127 127)⟩,⟨Z2342,(R Z6719 u68 68),Z2342,Z2342⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4952 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R (R Z5744 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u121 Z2535 121),(R Z6817 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3692,(R Z7568 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u76 76),(R Z7823 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5244 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1976,Z6100,Z1976,Z1976⟩,⟨(R u63 Z2843 63),(R Z6955 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4548,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5510 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2161,Z6432,Z2161,Z2161⟩,⟨(R u126 Z3202 126),(R Z7148 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z603,(R (R (R Z4835 u56 56) u76 76) u120 120),Z603,Z603⟩,⟨Z1652,(R (R Z5650 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u126 Z2380 126),(R Z6740 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3495,(R Z7409 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z794,(R (R (R Z4976 u56 56) u93 93) u120 120),Z794,Z794⟩,⟨(R u107 Z1805 107),(R Z5779 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2598,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2598,Z2598⟩,⟨Z3754,(R Z7608 u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R Z7685 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z5009 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5841,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2647,(R (R Z6880 u68 68) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z272,Z4215,Z272,Z272⟩,⟨Z1121,Z5287,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6212,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4684 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1379 95),(R Z5544 u93 93),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6532,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3328,(R Z7211 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z676,(R Z4876 u76 76),Z676,Z676⟩,⟨Z1720,Z5696,Z1720,Z1720⟩,⟨(R u107 Z2440 107),(R Z6771 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3594,(R Z7470 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R (R Z7728 u52 52) u108 108),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z5039 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),(R Z5964 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2700,Z6898,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4358 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6292,Z2071,Z2071⟩,⟨(R u57 Z3033 57),(R Z7049 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4741 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2295,Z6656,Z2295,Z2295⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R Z4923 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R (R Z5729 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2495,(R Z6799 u68 68),Z2495,Z2495⟩,⟨Z3644,(R Z7518 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3983 u76 76),(R (R Z7766 u28 28) u52 52),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),(R Z5227 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1961,Z6032,Z1961,Z1961⟩,⟨(R u62 Z2780 62),Z6925,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4475,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5482,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6372,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7080 u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4814 u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5614 u56 56) u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2348,(R Z6724 u68 68),Z2348,Z2348⟩,⟨Z3443,(R Z7359 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z758,Z4958,Z758,Z758⟩,⟨Z1765,Z5761,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R (R Z6825 u68 68) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7586 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z7828 u52 52) u108 108),(R u20 Z161 20)⟩,⟨Z1077,(R Z5254 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6120,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6965,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4579 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),(R Z5515 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6452,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7154 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,(R Z4842 u76 76),Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z5659 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),(R (R Z6744 u68 68) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3510,Z7418,Z3510,Z3510⟩⟩,⟨⟨Z804,Z4983,Z804,Z804⟩,⟨Z1819,(R (R Z5786 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2607 u122 122),(R Z6857 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3760,(R Z7616 u52 52),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R (R Z7693 u28 28) u108 108),(R u1 Z16 1)⟩,⟨Z859,Z5016,Z859,Z859⟩,⟨Z1879,(R (R Z5850 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2655,Z6885,Z2655,Z2655⟩⟩,⟨⟨Z291,Z4227,Z291,Z291⟩,⟨(R Z1127 u94 94),(R (R Z5295 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2032,Z6232,Z2032,Z2032⟩,⟨(R u121 Z2962 121),(R Z7012 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1391,Z1391⟩,⟨Z2255,(R (R Z6556 u28 28) u108 108),Z2255,Z2255⟩,⟨Z3341,Z7227,Z3341,Z3341⟩⟩,⟨⟨Z683,(R Z4883 u76 76),Z683,Z683⟩,⟨Z1729,(R Z5703 u117 117),Z1729,Z1729⟩,⟨Z2459,(R Z6780 u68 68),Z2459,Z2459⟩,⟨Z3614,(R (R Z7484 u52 52) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7743 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z924 20),(R (R Z5048 u56 56) u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1928,(R Z5980 u68 68),Z1928,Z1928⟩,⟨(R (R Z2715 u84 84) u120 120),Z6903,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4406 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5452,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2079 u120 120),Z6308,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7060,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4747 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1515 62),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2318 u61 61),Z6680,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,(R Z7303 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z5734 u117 117),Z1753,Z1753⟩,⟨(R Z2503 u108 108),(R (R Z6804 u52 52) u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3651,Z7547,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3996 u76 76) u93 93),Z7800,(R u65 Z69 65)⟩,⟨Z1027,(R (R Z5231 u93 93) u117 117),Z1027,Z1027⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨(R u62 Z2792 62),Z6933,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4503 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5490 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2136,Z6400,Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z7102,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z551,(R (R (R Z4822 u76 76) u93 93) u117 117),Z551,Z551⟩,⟨(R u95 Z1638 95),(R (R Z5629 u56 56) u120 120),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u62 Z2358 62),(R (R Z6729 u52 52) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,(R Z7375 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z776,(R Z4967 u93 93),Z776,Z776⟩,⟨(R Z1789 u43 43),Z5766,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2581 u52 52),(R Z6832 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3732,(R Z7591 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,(R Z7839 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1098,Z5261,Z1098,Z1098⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z6976,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4636 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5522 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6472,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3302 126),(R Z7165 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4847 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),Z5665,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),(R Z6750 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z7434 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z808,(R (R Z4988 u56 56) u120 120),Z808,Z808⟩,⟨Z1825,Z5821,Z1825,Z1825⟩,⟨(R Z2612 u122 122),(R Z6862 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3776,(R Z7627 u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7707,(R u65 Z20 65)⟩,⟨(R Z889 u26 26),Z5029,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1897,(R (R Z5860 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2660,Z6889,Z2660,Z2660⟩⟩,⟨⟨Z295,(R (R Z4244 u56 56) u120 120),Z295,Z295⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z6248,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7023 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4722 u56 56) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1433 90),(R Z5561 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2259,Z6604,Z2259,Z2259⟩,⟨Z3355,(R Z7254 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z693,(R Z4887 u76 76),Z693,Z693⟩,⟨Z1735,Z5711,Z1735,Z1735⟩,⟨(R Z2475 u64 64),(R Z6786 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7749 u28 28),(R u1 Z36 1)⟩,⟨Z958,(R Z5208 u93 93),Z958,Z958⟩,⟨Z1951,(R Z6000 u68 68),Z1951,Z1951⟩,⟨Z2723,Z6911,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1183 20),Z5458,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2083,Z6332,Z2083,Z2083⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7064 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z514,(R Z4771 u76 76),Z514,Z514⟩,⟨(R u95 Z1585 95),Z5600,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2332,(R Z6715 u68 68),Z2332,Z2332⟩,⟨Z3420,(R Z7333 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4932,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1757,(R Z5739 u117 117),Z1757,Z1757⟩,⟨Z2507,(R Z6811 u68 68),Z2507,Z2507⟩,⟨Z3666,(R (R Z7562 u52 52) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4018 u76 76),(R Z7810 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5237,Z1046,Z1046⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,⟨(R (R Z2821 u117 117) u120 120),Z6940,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4528,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R (R Z5500 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,(R Z6412 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3195 126),(R Z7126 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z559,(R Z4830 u76 76),Z559,Z559⟩,⟨(R u95 Z1642 95),Z5636,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u62 Z2365 62),(R Z6734 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,Z7398,Z3470,Z3470⟩⟩,⟨⟨Z782,(R Z4972 u93 93),Z782,Z782⟩,⟨Z1794,(R (R Z5771 u56 56) u120 120),Z1794,Z1794⟩,⟨(R Z2586 u52 52),(R (R Z6840 u28 28) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3739,(R (R Z7595 u28 28) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4111 u56 56) u120 120),(R (R Z7844 u52 52) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5265 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6176,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6984,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5534 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u107 Z2232 107),(R Z6493 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R (R Z4856 u56 56) u76 76) u120 120),Z652,Z652⟩,⟨(R u65 Z1698 65),Z5670,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2411 63),(R Z6756 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4999 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨(R Z2634 u52 52),(R Z6866 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,(R Z7633 u28 28),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R Z7663 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R Z5833 u117 117),Z1856,Z1856⟩,⟨Z2644,(R (R Z6876 u52 52) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z268,Z4203,(R Z7852 u52 52),Z268⟩,⟨Z1114,(R (R Z5274 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z6196 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6993 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1375,Z1375⟩,⟨(R (R u107 Z2237 107) u108 108),Z6516,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3323,(R Z7200 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z663,(R (R Z4864 u76 76) u117 117),Z663,Z663⟩,⟨Z1706,(R (R Z5690 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u107 Z2432 107),(R (R Z6762 u52 52) u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3589,(R Z7464 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7716 u52 52),(R u65 Z25 65)⟩,⟨(R u90 Z908 90),Z5036,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1919,Z5890,Z1919,Z1919⟩,⟨Z2665,Z6895,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5419 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z6276,Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z7042,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4738 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2266 u43 43),(R Z6640 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3376,(R Z7283 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4899 u76 76) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,Z5725,Z1743,Z1743⟩,⟨Z2488,(R Z6795 u68 68),Z2488,Z2488⟩,⟨Z3635,(R Z7510 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3907,(R (R Z7759 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z969,(R Z5223 u93 93),Z969,Z969⟩,⟨Z1956,(R Z6020 u68 68),Z1956,Z1956⟩,⟨(R Z2745 u61 61),Z6921,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4456 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),Z5468,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),Z6356,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7075,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4782 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R u95 Z1604 95) u127 127),Z5609,(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,⟨Z2344,(R Z6720 u68 68),Z2344,Z2344⟩,⟨Z3428,(R Z7351 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4954,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1762,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z6818 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z7578 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4033 u76 76) u117 117),Z7824,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5245,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,Z6104,Z1977,Z1977⟩,⟨(R Z2848 u56 56),(R Z6957 u52 52),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4562,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5511 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2162,(R Z6436 u108 108),Z2162,Z2162⟩,⟨(R u126 Z3207 126),Z7149,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,(R Z4838 u76 76),Z606,Z606⟩,⟨(R Z1658 u94 94),Z5653,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6741 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z4977 u93 93),Z798,Z798⟩,⟨(R u107 Z1808 107),(R (R Z5780 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2599,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2599,Z2599⟩,⟨Z3756,Z7613,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7689 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5844 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2648,(R (R Z6881 u52 52) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z287,Z4221,Z287,Z287⟩,⟨(R Z1123 u94 94),(R Z5288 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),Z6216,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4696 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z5545 u93 93),Z1381,Z1381⟩,⟨(R u107 Z2241 107),(R Z6544 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3333,(R Z7213 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z678,(R (R Z4879 u76 76) u117 117),Z678,Z678⟩,⟨Z1723,(R (R Z5699 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2451 u127 127),(R Z6772 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3595,(R Z7472 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7732 u52 52),(R u65 Z29 65)⟩,⟨Z917,Z5040,Z917,Z917⟩,⟨(R Z1923 u117 117),(R Z5968 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2706,(R Z6899 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4359 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R Z5439 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6296,Z2074,Z2074⟩,⟨(R u121 Z3046 121),(R Z7051 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,(R Z4743 u76 76),Z484,Z484⟩,⟨(R u62 Z1504 62),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2308,(R Z6660 u108 108),Z2308,Z2308⟩,⟨Z3385,Z7299,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5730,Z1750,Z1750⟩,⟨Z2500,(R Z6800 u68 68),Z2500,Z2500⟩,⟨Z3645,(R Z7520 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u76 76),(R (R Z7768 u28 28) u52 52),(R u65 Z66 65)⟩,⟨(R u20 Z982 20),(R Z5228 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨(R u62 Z2781 62),Z6926,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4487,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5485 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6376,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7090,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z547,(R (R Z4816 u76 76) u93 93),Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5625,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2351 62),(R Z6725 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R (R Z7360 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨Z770,Z4959,Z770,Z770⟩,⟨Z1771,Z5762,Z1771,Z1771⟩,⟨(R Z2556 u117 117),(R (R Z6827 u52 52) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,Z7587,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7829 u108 108),Z163⟩,⟨Z1079,(R (R Z5255 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6124,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6967 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4582,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),(R (R Z5517 u93 93) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6456 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7155,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R Z4843 u76 76),Z621,Z621⟩,⟨(R u1 Z1672 1),(R (R Z5660 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),(R Z6745 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3515,(R Z7421 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R Z805 u76 76),Z4984,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1820,Z5817,Z1820,Z1820⟩,⟨(R Z2608 u122 122),(R Z6858 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3762,(R Z7621 u52 52),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R (R Z7695 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z864,(R Z5017 u117 117),Z864,Z864⟩,⟨Z1893,(R (R Z5854 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2656,Z6886,Z2656,Z2656⟩⟩,⟨⟨Z292,(R Z4240 u117 117),Z292,Z292⟩,⟨(R Z1128 u94 94),Z5296,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z6236,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R (R (R Z4711 u56 56) u117 117) u120 120),Z436,Z436⟩,⟨(R u90 Z1421 90),(R Z5549 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2256,(R Z6560 u28 28),Z2256,Z2256⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩,⟨⟨Z687,(R Z4884 u76 76),Z687,Z687⟩,⟨Z1730,(R (R Z5705 u56 56) u120 120),Z1730,Z1730⟩,⟨Z2461,(R Z6782 u68 68),Z2461,Z2461⟩,⟨Z3615,(R Z7486 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R (R Z7744 u28 28) u108 108),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1929,(R Z5984 u68 68),Z1929,Z1929⟩,⟨(R Z2716 u84 84),Z6905,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4408 u93 93) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5454,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),(R Z6312 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3059 121),Z7061,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R (R (R Z4748 u56 56) u76 76) u120 120),Z493,Z493⟩,⟨(R u62 Z1516 62),Z5588,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2319 u61 61),Z6688,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,(R Z7322 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R (R Z5735 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2504,(R Z6806 u68 68),Z2504,Z2504⟩,⟨Z3661,(R Z7548 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3999 u76 76),(R Z7801 u52 52),(R u65 Z70 65)⟩,⟨Z1032,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1032,Z1032⟩,⟨Z1968,Z6056,Z1968,Z1968⟩,⟨(R u126 Z2815 126),Z6934,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4504 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5491 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2141,Z6404,Z2141,Z2141⟩,⟨(R u62 Z3192 62),Z7104,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z553,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z553,Z553⟩,⟨(R u95 Z1639 95),Z5632,(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u62 Z2360 62),(R Z6731 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z7379 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z777,(R Z4968 u93 93),Z777,Z777⟩,⟨(R Z1790 u43 43),Z5768,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2582 u52 52),(R Z6834 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3733,(R Z7592 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R Z7840 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1100,Z5262,Z1100,Z1100⟩,⟨(R u7 Z1995 7),Z6160,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6978 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4639 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5524 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u107 Z2226 107),Z6476,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3303 126),(R (R Z7168 u52 52) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z647,(R Z4851 u76 76),Z647,Z647⟩,⟨(R u65 Z1692 65),Z5666,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R Z6751 u68 68),Z2401,Z2401⟩,⟨Z3525,Z7437,Z3525,Z3525⟩⟩,⟨⟨(R Z809 u76 76),Z4989,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1827,Z5823,Z1827,Z1827⟩,⟨Z2613,(R Z6863 u68 68),Z2613,Z2613⟩,⟨Z3778,(R (R Z7628 u52 52) u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7708 u108 108),(R u65 Z21 65)⟩,⟨(R u90 Z895 90),Z5030,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1898,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨Z2661,Z6890,Z2661,Z2661⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6252,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7026,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z462,(R (R Z4723 u56 56) u120 120),Z462,Z462⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5562 u93 93) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2260,Z6612,Z2260,Z2260⟩,⟨Z3359,(R (R Z7255 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z696,(R (R Z4890 u76 76) u117 117),Z696,Z696⟩,⟨Z1736,Z5712,Z1736,Z1736⟩,⟨(R Z2477 u64 64),(R Z6788 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3619,(R Z7497 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R (R Z7750 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5211,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1952,(R Z6004 u68 68),Z1952,Z1952⟩,⟨Z2735,(R Z6913 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4416 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R Z5460 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2089 57),(R Z6336 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7069,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4772 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u95 (R Z1600 u93 93) 95),Z5601,(R u95 (R Z1600 u93 93) 95),(R u95 (R Z1600 u93 93) 95)⟩,⟨Z2334,(R Z6716 u68 68),Z2334,Z2334⟩,⟨Z3422,Z7335,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R Z4933 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R (R Z5740 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u57 Z2509 57),(R Z6813 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R Z7563 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4020 u76 76),(R Z7812 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z5240,Z1047,Z1047⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,⟨Z2825,Z6941,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4541 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,Z6420,Z2157,Z2157⟩,⟨(R u126 Z3197 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z561,(R Z4831 u76 76),Z561,Z561⟩,⟨Z1649,(R Z5639 u117 117),Z1649,Z1649⟩,⟨(R u62 Z2367 62),(R Z6735 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,Z7400,Z3471,Z3471⟩⟩,⟨⟨Z783,(R Z4973 u93 93),Z783,Z783⟩,⟨(R u107 Z1796 107),Z5772,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2589,(R (R Z6841 u28 28) u68 68),Z2589,Z2589⟩,⟨Z3750,(R Z7596 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4112 u56 56) u120 120),(R Z7846 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,Z5266,Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z6180,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6985,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4654,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5535 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2233 107),(R Z6496 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4857 u76 76),Z653,Z653⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2417 63),(R Z6757 u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3572,(R (R Z7449 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z819 1),Z5000,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1836,(R Z5828 u117 117),Z1836,Z1836⟩,⟨(R Z2635 u52 52),(R (R Z6867 u52 52) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,(R Z7639 u108 108),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37487 ok37487)
