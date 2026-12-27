import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s29881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987273641295883) (lf 57349) (lf 57349)) (node (lf 3691372583) (lf 900805694495195164) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 1117009263874359380) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 1044931881713664038) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 1008916277022687304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 8412670155297269645356) (lf 3288719405) (lf 3288719405)) (node (lf 16510599318) (lf 101166210138120) (lf 16510599318) (lf 16510599318)) (node (lf 3277079) (lf 130854232637528) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 774704900767711256) (lf 1220629) (lf 1220629)) (node (lf 450591) (lf 1035927976967716918) (lf 450591) (lf 450591)) (node (lf 141302345490593) (lf 6272613637970259607564) (lf 141302345490593) (lf 141302345490593)) (lf 3391821)) (node (node (lf 121506572181645) (lf 112157300195352) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503777987) (lf 954868681233039424) (lf 15503777987) (lf 15503777987)) (node (lf 128108541542600) (lf 936830092259754004) (lf 128108541542600) (lf 128108541542600)) (lf 3441021))) (node (node (node (lf 1597573) (lf 100064618741814) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 8486511165991677591580) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1117019159479058534) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477880) (lf 1044943976341749798) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 253963) (lf 1026932874555457612) (lf 253963) (lf 253963)) (node (lf 105564995944592) (lf 94565517049900) (lf 105564995944592) (lf 105564995944592)) (node (lf 103972048137830297449857048) (lf 114361557975048) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277089) (lf 8191291226307494019142) (lf 3277089) (lf 3277089))) (node (node (lf 30238650343447) (lf 900814488306286616) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 1008916274136809530) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 7453277316283856453644) (lf 15504023779) (lf 15504023779)) (lf 3162463)) (node (node (lf 778271) (lf 126451354222616) (lf 778271) (lf 778271)) (node (lf 128107132035271) (lf 1116998268758081600) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194637) (lf 8781442895090918227990) (lf 7584194637) (lf 7584194637)) (lf 3892510727))) (node (node (node (lf 4630618117) (lf 7114014731) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 8486322023603420708908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 76971719622664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303889002688) (lf 101166881636400) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1433759) (lf 1035951068658057312) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 122052099637256) (lf 1810637) (lf 1810637)) (lf 3391789)) (node (node (lf 48930482233365) (lf 100063074762776) (lf 48930482233365) (lf 48930482233365)) (node (lf 97926681079912863791333380) (lf 1026943867054456890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040516) (lf 1071984264059142156) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359079)) (node (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 51132727140427) (lf 109958679838792) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449927759) (lf 6494019610548032061466) (lf 7449927759) (lf 7449927759)) (lf 9329000472))) (node (node (node (lf 1677795333) (lf 1035933474257109003) (lf 1677795333) (lf 1677795333)) (node (lf 401455) (lf 7822284272944942678060) (lf 401455) (lf 401455)) (node (lf 102762974726248130400632900) (lf 101165136265224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293453) (lf 1071984266475061296) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 3959775259) (lf 918834387058524214) (lf 3959775259) (lf 3959775259)) (node (lf 1827023) (lf 8191020978444014092300) (lf 1827023) (lf 1827023)) (lf 3195205)) (node (node (lf 51129237069837) (lf 1026926274868150296) (lf 51129237069837) (lf 51129237069837)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)) (node (node (lf 1466531) (lf 1035913683047759900) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 9150611993433217990732) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 7305658338692754096160) (lf 811091) (lf 811091)) (lf 1116978477548142603)))) (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 8412634117704157593628) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 909828290939273254) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093893) (lf 1035937872303685643) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 9150539918246993887276) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769429) (lf 91265370996744) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 891820484265033796) (lf 3162395) (lf 3162395))) (node (node (lf 10182981044251920580612) (lf 900805692213133336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362477601) (lf 1116992771199942710) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714698912) (lf 720652912099065868) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178833)) (node (node (lf 990878240020267148) (lf 116555346771992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 8486511185782886891584) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 5903651740395191353366) (lf 61030076604459) (lf 61030076604459)) (lf 3359103))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1026906484061798428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 127555160940592) (lf 16040845519) (lf 16040845519)) (node (lf 892989) (lf 127554489614374) (lf 892989) (lf 892989))) (node (node (lf 81605370723245044590002182) (lf 1117004865827602443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 918834384642457654) (lf 12282388643) (lf 12282388643)) (node (lf 14899970202) (lf 909834881834975240) (lf 14899970202) (lf 14899970202)) (node (lf 3260711) (lf 936859779073704010) (lf 3260711) (lf 3260711))) (node (node (lf 10256632915856673923078) (lf 1026915279751708696) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624713411) (lf 1117002666804314170) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 127555697999884) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 10671579287) (lf 136347495825432) (lf 10671579287) (lf 10671579287)) (node (lf 127557309112518) (lf 918844282260521032) (lf 127557309112518) (lf 127557309112518)) (node (lf 7315497005) (lf 7674737329858134196246) (lf 7315497005) (lf 7315497005)) (lf 105557411430411))) (node (node (node (lf 13221601413) (lf 136348502523962) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 864785690750566444) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 747678904554258440) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 123152416636939) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 9150449851752004452406) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 10330573015638421438472) (lf 112155286781976) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125907571876035) (lf 1117015860944044090) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219142) (lf 6493929535256949604372) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359083)) (node (node (lf 123708011454609) (lf 7527091322972686172188) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388872717) (lf 8486457149184428113996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 765696604954247194) (lf 16040902830) (lf 16040902830)) (lf 136348770959384))) (node (node (node (lf 79791760533807327459983364) (lf 105560632983563) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 864785693569187884) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 82469277843464) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 107764488273988) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 126451354222603) (lf 14027202705) (lf 14027202705)) (node (lf 4094124061) (lf 8486457137089800208438) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018385) (lf 5903633720499123699724) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 51129237020685) (lf 1116998268757737496) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412670172896167501956) (lf 900825486107148352) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394310) (lf 747678907909849108) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481)) (node (node (lf 15235080355) (lf 7379562406379015110684) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323589) (lf 1117004865827897420) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 792721501253402656) (lf 2023603) (lf 2023603)) (lf 94567328596012)))) (node (node (node (node (lf 548875) (lf 954863185621057590) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1117015860944126048) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 127555698212902) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7526974222789667537028) (lf 109960491827272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 1008900882047959084) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865689) (lf 882802288551657480) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 909834882774548548) (lf 3293467) (lf 3293467))) (node (node (lf 14295408787) (lf 1026906483658555416) (lf 14295408787) (lf 14295408787)) (node (lf 141300197695649) (lf 954868679756480570) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 747674509863337996) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 2214846487) (lf 1035951066443415576) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355929156955920744490) (lf 7674566193072293806102) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473791))) (node (node (node (lf 1597587) (lf 112159514787898) (lf 1597587) (lf 1597587)) (node (lf 95668988559498) (lf 1116978477548781596) (lf 95668988559498) (lf 95668988559498)) (node (lf 62127843434569) (lf 720652908340805640) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105565) (lf 101166478983210) (lf 2105565) (lf 2105565))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 1433745) (lf 1433745)) (node (lf 1466517) (lf 1035927976698921014) (lf 1466517) (lf 1466517)) (node (lf 6510321749) (lf 1071964470836232200) (lf 6510321749) (lf 6510321749)) (node (lf 3424553) (lf 127558247759960) (lf 3424553) (lf 3424553))) (node (node (lf 819742003734659206) (lf 100059450884120) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 112157300195386) (lf 15235375299) (lf 15235375299)) (node (lf 1603345246266892386) (lf 7674737324360576057356) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3490145)) (node (node (lf 35736342732825) (lf 7379472334386467536924) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291179273090748661770) (lf 954873079682203720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 127553415872534) (lf 130307430383788) (lf 130307430383788)) (lf 112159514787864))) (node (node (node (lf 1105927) (lf 900825487919087680) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 1008900880973905964) (lf 11879686285) (lf 11879686285)) (node (lf 941365585509941392) (lf 891794094777597960) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 8191246178216592326704) (lf 3211529) (lf 3211529))) (node (node (lf 5435957261) (lf 1117015860944044043) (lf 5435957261) (lf 5435957261)) (node (lf 1107986125593821334) (lf 8412616117599299239990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 10404224882845061103626) (lf 126450682773528) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111747322053) (lf 1117018059967332410) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643239) (lf 6125012668180596998164) (lf 128108608643239) (lf 128108608643239)) (lf 3506539)) (node (node (lf 8265006124671624773776) (lf 819740901202378780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 100344827885064449117683724) (lf 8412724216084984234060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407076245678) (lf 891813891624452122) (lf 131407076245678) (lf 131407076245678)) (lf 864776894657298443))) (node (node (node (lf 352267) (lf 918844284206678088) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 7822338316140471222316) (lf 11879702699) (lf 11879702699)) (node (lf 120960574849172) (lf 765696601867108360) (lf 120960574849172) (lf 120960574849172)) (node (lf 3178773) (lf 127556637884486) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 9060614250) (lf 1812127763) (lf 1812127763)) (node (lf 4362559543) (lf 8412724203990356328502) (lf 4362559543) (lf 4362559543)) (node (lf 53332287299617) (lf 6125012663782550487052) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 85837127663781805736280076) (lf 1026930672914726936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 8412634137495366893632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1044931880505704468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785)) (node (node (lf 15369347235) (lf 8412580074508629049372) (lf 15369347235) (lf 15369347235)) (node (lf 121509793800333) (lf 1008922872280514644) (lf 121509793800333) (lf 121509793800333)) (node (lf 958565) (lf 127555698163744) (lf 958565) (lf 958565)) (lf 900814488306286603)))) (node (node (node (node (lf 1106053) (lf 1008906381418037302) (lf 1106053) (lf 1106053)) (node (lf 19864616998) (lf 954848890023739420) (lf 19864616998) (lf 19864616998)) (node (lf 14027448519) (lf 1117018059967381604) (lf 14027448519) (lf 14027448519)) (node (lf 141303956299961) (lf 882796792335859750) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 139275) (lf 954875280517398604) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426767385) (lf 127555160375304) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522845) (lf 999906875724726340) (lf 3522845) (lf 3522845))) (node (node (lf 14295408773) (lf 1116978477548142616) (lf 14295408773) (lf 14295408773)) (node (lf 140750441873568) (lf 105560230330426) (lf 140750441873568) (lf 140750441873568)) (node (lf 7181492323) (lf 765688908372852748) (lf 7181492323) (lf 7181492323)) (lf 3178841)) (node (node (lf 253979) (lf 1035953265466703896) (lf 253979) (lf 253979)) (node (lf 48933166948361) (lf 1035933474525855808) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 747680007421476886) (lf 7315742821) (lf 7315742821)) (lf 85770966892568))) (node (node (node (lf 872488965) (lf 125351036928007) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 7379517379178834346028) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 882782497342062600) (lf 62127843418129) (lf 62127843418129)) (node (lf 210014640652382) (lf 882798991359115306) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695883) (lf 1117009264881107028) (lf 1695883) (lf 1695883)) (node (lf 3691307031) (lf 7379562420672666271798) (lf 3691307031) (lf 3691307031)) (node (lf 6241820701) (lf 111056580591624) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 18143619768329) (lf 954863182198259736) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505183301) (lf 1026937269984591930) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 8781559983183671934988) (lf 130307766132933) (lf 130307766132933)) (lf 3424613)) (node (node (lf 53330676293657) (lf 8412490002516081475612) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980291) (lf 9150611991234194735176) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7305631313796454940698) (lf 7584211047) (lf 7584211047)) (lf 123154631229464))) (node (node (node (lf 581639) (lf 1008911876090232843) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 94565516656684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933443) (lf 1071938082556772360) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 936845485422542896) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 125353386180708) (lf 3288604689) (lf 3288604689)) (node (lf 16711688377) (lf 7822338321638029361206) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 7305577262904345001996) (lf 1843423) (lf 1843423)) (lf 3473729)) (node (node (lf 1286173) (lf 900825483422728216) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 7517061178) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288199) (lf 693635712381304852) (lf 135805324288199) (lf 135805324288199)) (lf 3309935)) (node (node (lf 2886000675) (lf 900805692213379100) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301387) (lf 9150593979034708475980) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792661942320) (lf 7453367395972985421850) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85771235967004))) (node (node (node (lf 1400971) (lf 954873077803057163) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 918828889097732140) (lf 16040452267) (lf 16040452267)) (node (lf 16577716375) (lf 882793492458504200) (lf 16577716375) (lf 16577716375)) (node (lf 3326229) (lf 1071967774337515594) (lf 3326229) (lf 3326229))) (node (node (lf 10403111059) (lf 136348770959466) (lf 10403111059) (lf 10403111059)) (node (lf 532511) (lf 9150593966940080570422) (lf 532511) (lf 532511)) (node (lf 123710025212113) (lf 7231817308207136849932) (lf 123710025212113) (lf 123710025212113)) (lf 3244363)) (node (node (lf 88521223397517) (lf 1117002666804314136) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007083520195) (lf 9150503900445091135552) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835915977) (lf 7674737328758622568468) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 15369347205) (lf 9150449837458353291292) (lf 15369347205) (lf 15369347205)) (node (lf 8707800064226900869260) (lf 9150611997831264501844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 936836689329520672) (lf 8121147495) (lf 8121147495)) (lf 94567328989228))))) (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 9150485866255372320796) (lf 6912598055) (lf 6912598055)) (node (lf 5436465227) (lf 1117009263874408532) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 8781442903887011250214) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 1026930675263766600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477615) (lf 8486457131592242069548) (lf 4362477615) (lf 4362477615)) (node (lf 16510402710) (lf 882796790993436680) (lf 16510402710) (lf 16510402710)) (node (lf 3293463) (lf 127558248497246) (lf 3293463) (lf 3293463))) (node (node (lf 46731190542357) (lf 819740897712504856) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732417493144888000542) (lf 1035927977370370102) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123709890896033) (lf 7231844329804901122060) (lf 123709890896033) (lf 123709890896033)) (lf 3440973)) (node (node (lf 720662262378037388) (lf 1117004865827602456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843527) (lf 954868681635692608) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 1044949472692011028) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473789))) (node (node (node (lf 1204359) (lf 100064887177270) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1008892085552283676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 136347495825514) (lf 16040714443) (lf 16040714443)) (node (lf 136905708339384) (lf 936839987864404006) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 647179) (lf 1035940071326973963) (lf 647179) (lf 647179)) (node (lf 1499315) (lf 1116987273641803820) (lf 1499315) (lf 1499315)) (node (lf 14967087259) (lf 12348751880) (lf 14967087259) (lf 14967087259)) (node (lf 3326241) (lf 1044949476047454278) (lf 3326241) (lf 3326241))) (node (node (lf 84022336846697872777953286) (lf 918828887084204056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 1026930672914726970) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 882806691430170636) (lf 15369789635) (lf 15369789635)) (lf 3211615)) (node (node (lf 10805829787) (lf 1117019159478976536) (lf 10805829787) (lf 10805829787)) (node (lf 128107132035269) (lf 1116998268758130752) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194605) (lf 101165136805910) (lf 7584194605) (lf 7584194605)) (lf 9060171800))) (node (node (node (lf 4630683653) (lf 9329000506) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 819749697295401004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 101553901283135817486237712) (lf 675621309442588680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 127555698294832) (lf 3195139) (lf 3195139))) (node (node (lf 1695903) (lf 1035951066443415563) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 8486367065097252634678) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 15569977352) (lf 1810589) (lf 1810589)) (lf 3457325)) (node (node (lf 48929945329673) (lf 1116992771199516696) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681115941660810297348) (lf 1035951066443415610) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 5682272796012252938260) (lf 1892455) (lf 1892455)) (lf 3408231)) (node (node (lf 106113677893777) (lf 819740897981153308) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921869) (lf 1117002666804641864) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 828755800259641370) (lf 7449927727) (lf 7449927727)) (lf 9060614168))) (node (node (node (lf 1677860873) (lf 105560230330379) (lf 1677860873) (lf 1677860873)) (node (lf 7449485359) (lf 8265006130714777223212) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 882787994900283400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326221) (lf 891820490707484740) (lf 3326221) (lf 3326221))) (node (node (lf 14026940557) (lf 126450951569419) (lf 14026940557) (lf 14026940557)) (node (lf 11584825526706189451290) (lf 9150503894947532996662) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826975) (lf 1044916486805815308) (lf 1826975) (lf 1826975)) (lf 3227973)) (node (node (lf 18143888187405) (lf 1035933474257109016) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 8412616123096857378880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 720657310145576980) (lf 135805726941383) (lf 135805726941383)) (lf 3506545)) (node (node (lf 1859747) (lf 85769020981276) (lf 1859747) (lf 1859747)) (node (lf 112713566560397) (lf 1035940071595622476) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 7674593220167616217120) (lf 811059) (lf 811059)) (lf 819749699509993516)))) (node (node (node (node (lf 155655) (lf 900819990092513334) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 8486421093999130017820) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 1035951066711900256) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 936849888703545382) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 109960223342664) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 8412724198492798189612) (lf 7583703085) (lf 7583703085)) (node (lf 53332287332377) (lf 882798990016725000) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 8191246189211708604484) (lf 3195163) (lf 3195163))) (node (node (lf 10182981046451145187332) (lf 918820090991050776) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1441187618913386528) (lf 1116992771199991862) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564941984) (lf 828753600296828940) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211601)) (node (node (lf 990879889489035404) (lf 116555749425176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 1008911876761583680) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535475786) (lf 6493974572352735019030) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3383707))) (node (node (node (lf 1335435) (lf 105557411708939) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 1026906484464451612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 130854232694894) (lf 1712209) (lf 1712209)) (node (lf 761917) (lf 1071984265803972646) (lf 761917) (lf 761917))) (node (node (lf 1187979) (lf 1008922871206674439) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 954863182198292534) (lf 12282388627) (lf 12282388627)) (node (lf 122060556288154) (lf 936856480001851400) (lf 122060556288154) (lf 122060556288154)) (node (lf 3309863) (lf 127556905533514) (lf 3309863) (lf 3309863))) (node (node (lf 10256632915856606773254) (lf 1035922479140667416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 954875276826345530) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 7305793435686459179020) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375457)) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 127557309112516) (lf 918844282663174216) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906676941) (lf 891795195497594902) (lf 15906676941) (lf 15906676941)) (lf 109960223064088))) (node (node (node (lf 1220741) (lf 136347495383051) (lf 1220741) (lf 1220741)) (node (lf 11611234445) (lf 900814488306401324) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 792714901499052040) (lf 123709085556937) (lf 123709085556937)) (node (lf 3482023) (lf 882802289893998640) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 123154362925152) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675685277846) (lf 7527172402059630149686) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 1269787) (lf 116553870163992) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1035953265466703930) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 828744804740546580) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391851)) (node (node (lf 864779649745649808) (lf 7822239228152575868956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 51132458639373) (lf 954875278302806092) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407076245678) (lf 8191120065332397817882) (lf 131407076245678) (lf 131407076245678)) (lf 819740903416971292))) (node (node (node (lf 1138699) (lf 1116998269764829248) (lf 1138699) (lf 1138699)) (node (lf 385063) (lf 864785693971841068) (lf 385063) (lf 385063)) (node (lf 14765695172) (lf 127553415331848) (lf 14765695172) (lf 14765695172)) (node (lf 3260687) (lf 127556503666756) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 126453166243942) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 954863183674900534) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018337) (lf 7231799293808627335180) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 85835946946058649289785356) (lf 918844280247222296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1044926382947483668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249)) (node (node (lf 12013887651) (lf 7527136358968959959068) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 8412724220483030745172) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 1044931881311010848) (lf 1859763) (lf 1859763)) (lf 864785690750451723)))) (node (node (node (node (lf 286739) (lf 954863182198259723) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 8265096193911231774748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1117015860944175200) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 1071957877524906022) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046280383705464964) (lf 1117002667811340360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 9150593961442522431532) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769417) (lf 891809487940616200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 936856480538820676) (lf 3391773) (lf 3391773))) (node (node (lf 10537312389) (lf 1035913683047514136) (lf 10537312389) (lf 10537312389)) (node (lf 141300197630113) (lf 1008911876090232890) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 270367) (lf 123152416636952) (lf 270367) (lf 270367)) (node (lf 48933166964745) (lf 1026926275271098432) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164155175485482) (lf 720658409657204758) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9059893259))) (node (node (node (lf 1597603) (lf 116557292929082) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1116978477548830748) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 765688905285599240) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941725) (lf 127555698245674) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 1026937272333533268) (lf 1695889) (lf 1695889)) (node (lf 1515669) (lf 100062672142390) (lf 1515669) (lf 1515669)) (node (lf 6510321741) (lf 936857579513495560) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 130857453863000) (lf 3457321) (lf 3457321))) (node (node (lf 18143619768341) (lf 864791188308672536) (lf 18143619768341) (lf 18143619768341)) (node (lf 1017924579749298371) (lf 112157702848570) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1603345246266892356) (lf 891789697939456012) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3514795)) (node (node (lf 53328528777241) (lf 7527046286976412385308) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175328513094859710474) (lf 9150539933640156676168) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999)) (lf 116557292929048))) (node (node (node (lf 73735) (lf 918839882200645643) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 1026915279751823404) (lf 15906250925) (lf 15906250925)) (node (lf 1008921229322190992) (lf 936830091722391560) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 1044943977012838448) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 1035953265466703883) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 900819988146356278) (lf 12953526455) (lf 12953526455)) (node (lf 6510338127) (lf 6493920523659648335884) (lf 6510338127) (lf 6510338127)) (lf 3350935)) (node (node (lf 10671595675) (lf 7114014744) (lf 10671595675) (lf 10671595675)) (node (lf 125907840344261) (lf 126450951569466) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 6272586620770541846548) (lf 135805726957799) (lf 135805726957799)) (lf 3539307)) (node (node (lf 1008911880453079184) (lf 819740901605031964) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114947084) (lf 8486511192379956658252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856716849) (lf 909828290133966874) (lf 62129856716849) (lf 62129856716849)) (lf 900805696441352220))) (node (node (node (lf 614411) (lf 918844280247222283) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8265060173910305767468) (lf 11879702695) (lf 11879702695)) (node (lf 120960574849172) (lf 909811792090447880) (lf 120960574849172) (lf 120960574849172)) (node (lf 3195157) (lf 1071965575314260038) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 7517061131) (lf 10134659219) (lf 10134659219)) (node (lf 532539) (lf 8486511180285328752694) (lf 532539) (lf 532539)) (node (lf 12986944728738600517712) (lf 6272586616372495335436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 85837127663780156267462668) (lf 1035937872303685656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736546106405347334) (lf 8486421113790339317824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870067985174806694) (lf 101165002588180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 1876131) (lf 8486367050803601473564) (lf 1876131) (lf 1876131)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 1071957877122252832) (lf 958549) (lf 958549)) (lf 900814492802809900)))) (node (node (node (node (lf 1138821) (lf 1026920779927552054) (lf 1138821) (lf 1138821)) (node (lf 19864535048) (lf 954848890426392604) (lf 19864535048) (lf 19864535048)) (node (lf 14966989007) (lf 1117018059967430756) (lf 14966989007) (lf 14966989007)) (node (lf 141303956185273) (lf 7674737338654227218470) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253969) (lf 1008918476045942860) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 1035922479409578028) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691792317210304249880) (lf 1071953475719790600) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178785) (lf 127556502880324) (lf 3178785) (lf 3178785))) (node (node (lf 954848892909928580) (lf 819749693805658136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441808032) (lf 105560632983610) (lf 140750441808032) (lf 140750441808032)) (node (lf 6913024067) (lf 828759097855049740) (lf 6913024067) (lf 6913024067)) (lf 3227993)) (node (node (lf 6375596059) (lf 125351439925272) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 1035933474928508992) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 7305703369191469744150) (lf 7315742797) (lf 7315742797)) (lf 94560952975371))) (node (node (node (lf 1409359877) (lf 125353654517818) (lf 1409359877) (lf 1409359877)) (node (lf 11068316686594672508940) (lf 7822239236948668891180) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192777) (lf 891789696731021320) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018081) (lf 909820589123387434) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 1117009263874179083) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 7527136373262611120182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241755165) (lf 114355115524104) (lf 6241755165) (lf 6241755165)) (lf 3260715)) (node (node (lf 48930482233367) (lf 1008906378532012056) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042054213) (lf 116555346772026) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 936825694213242892) (lf 15906709733) (lf 15906709733)) (lf 3457381)) (node (node (lf 87045020344130017658339344) (lf 8486276978811053899804) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927853687049044106) (lf 1035937872572366920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211023) (lf 720660608680460314) (lf 7584211023) (lf 7584211023)) (lf 125353654517784))) (node (node (node (lf 1237127) (lf 1026926274868150279) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1116987273641410604) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 720658405899026440) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 999895880608448560) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 125351842578443) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 8265060179407863906358) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 7453151215494289850380) (lf 15101321423) (lf 15101321423)) (lf 3506497)) (node (node (lf 18143888236565) (lf 918839882200645656) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 136347495776314) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288167) (lf 6272613642368306118676) (lf 135805324288167) (lf 135805324288167)) (lf 3408241)) (node (node (lf 6644129827) (lf 954848888547131420) (lf 6644129827) (lf 6644129827)) (node (lf 130306155323595) (lf 8486529206778466173004) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792527724592) (lf 909811793030365210) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 85770967580700))) (node (node (node (lf 1663115) (lf 954873081494143048) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 918828889500385324) (lf 16040452263) (lf 16040452263)) (node (lf 16577519767) (lf 936836688792256520) (lf 16577519767) (lf 16577519767)) (node (lf 3162391) (lf 114361558040656) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 136348502524016) (lf 12013723795) (lf 12013723795)) (node (lf 483383) (lf 1026920777712959542) (lf 483383) (lf 483383)) (node (lf 123710025212065) (lf 7305604284502109274124) (lf 123710025212065) (lf 123710025212065)) (lf 3293515)) (node (node (lf 86322065875085) (lf 954875276826345496) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893181639) (lf 8265096213702441074752) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 891794095985967124) (lf 136904835899593) (lf 136904835899593)) (lf 3375485)) (node (node (lf 1876101) (lf 7527172387765978988572) (lf 1876101) (lf 1876101)) (node (lf 8707854109071898132620) (lf 1035944469642133588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 127554086961184) (lf 8121147447) (lf 8121147447)) (lf 94567060602924))))) (node (node (node (node (node (lf 155653) (lf 100059450884107) (lf 155653) (lf 155653)) (node (lf 6912663591) (lf 7822338307344378200092) (lf 6912663591) (lf 6912663591)) (node (lf 5436465223) (lf 1026943867457142880) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 882806693175001126) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 1026930675532202056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 954857686116761644) (lf 7583703087) (lf 7583703087)) (node (lf 135254830006422) (lf 891803990382395400) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326231) (lf 130857454469230) (lf 3326231) (lf 3326231))) (node (node (lf 10182728842672787832836) (lf 85765799510040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 9150620988537844842550) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 7305631306099873546252) (lf 141302345375905) (lf 141302345375905)) (lf 3457357)) (node (node (lf 990879889489084564) (lf 1008922871206674456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486430125394151096454) (lf 9150539929242110165056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 127553281654804) (lf 136355080093896) (lf 136355080093896)) (lf 3506557))) (node (node (node (lf 1335431) (lf 1116992772206690358) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1008892085954936860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 101166210785318) (lf 14966972615) (lf 14966972615)) (node (lf 140754200363192) (lf 1044949473899970598) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 385055) (lf 112159515033676) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 1116987273641852972) (lf 1466531) (lf 1466531)) (node (lf 14966939803) (lf 15570763784) (lf 14966939803) (lf 14966939803)) (node (lf 3211559) (lf 999907975236354118) (lf 3211559) (lf 3211559))) (node (node (lf 10256524826167014998022) (lf 954857684640038936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 109958276907066) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 909828289194442764) (lf 15369789603) (lf 15369789603)) (lf 3244383)) (node (node (lf 10805829783) (lf 7517061144) (lf 10805829783) (lf 10805829783)) (node (lf 114362699792580) (lf 7822338331533634011208) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315693645) (lf 127555698081814) (lf 7315693645) (lf 7315693645)) (lf 3892510731))) (node (node (node (lf 10000375941) (lf 7516667915) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865974057410572) (lf 819749697698054188) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901350691461298487312) (lf 693635708220506120) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3252619) (lf 1071957878195994672) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 123152416636935) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 864791191127326774) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 130849266401288) (lf 15101305045) (lf 15101305045)) (lf 3506477)) (node (node (lf 48930482233353) (lf 105557411708952) (lf 48930482233353) (lf 48930482233353)) (node (lf 112713432342723) (lf 123152416636986) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 5903633724897170210836) (lf 61029808136231) (lf 61029808136231)) (lf 3424615)) (node (node (lf 123705863938193) (lf 7084369465202851627036) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 8265096220299510841420) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 7231889373497756303386) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136348502523928))) (node (node (node (lf 4899086345) (lf 105562445267008) (lf 4899086345) (lf 4899086345)) (node (lf 3154468903) (lf 8412580083304722071596) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 891795194289242120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162383) (lf 909834889216999492) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 126453166194790) (lf 11879587985) (lf 11879587985)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (lf 3260741)) (node (node (lf 33537319477261) (lf 105560230330392) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412670170696942895236) (lf 8486403099391829803072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 1044923084412551188) (lf 131407143297191) (lf 131407143297191)) (lf 3539313)) (node (node (lf 11476983971) (lf 85769423634460) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 112157703094348) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 1044926383752790048) (lf 679987) (lf 679987)) (lf 94561892663303)))) (node (node (node (node (lf 155659) (lf 918834388602028086) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 918820093004709916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1035951067114553440) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 101166210547750) (lf 2023607) (lf 2023607))) (node (node (lf 112711552966797) (lf 109960491778120) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 8486511174787770613804) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865737) (lf 93464394285064) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 1044943978355015748) (lf 3244315) (lf 3244315))) (node (node (lf 10537312403) (lf 954848888546885656) (lf 10537312403) (lf 10537312403)) (node (lf 106115288670369) (lf 900825483422728250) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564843680) (lf 7231871351402665394188) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244369)) (node (node (lf 1302559) (lf 1117009263874179096) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1008911877164236864) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475754) (lf 828750302432985110) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3408255))) (node (node (node (lf 1597579) (lf 109960491499578) (lf 1597579) (lf 1597579)) (node (lf 95669055742090) (lf 9150611967044938924060) (lf 95669055742090) (lf 95669055742090)) (node (lf 62127843434573) (lf 666609712007053320) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711431637323710524) (lf 828759099868315690) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1187975) (lf 1187975)) (node (lf 1515699) (lf 1008906378532044854) (lf 1515699) (lf 1515699)) (node (lf 14765605018) (lf 107758045659144) (lf 14765605018) (lf 14765605018)) (node (lf 3326247) (lf 999913472794493008) (lf 3326247) (lf 3326247))) (node (node (lf 12282159251) (lf 94565516541976) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 1008918473160097850) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 14966579351) (lf 774704901707366428) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 8191246163922941165590) (lf 15906676909) (lf 15906676909)) (lf 109960491499544))) (node (node (node (lf 13221666949) (lf 136348770959418) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 918828887084318764) (lf 15906218155) (lf 15906218155)) (node (lf 1008921229322191048) (lf 101165002031112) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 123152819290123) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 5903624713299868942348) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 85231410240267290920763402) (lf 123151745237016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 125351439925306) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 7674521155976508391444) (lf 131407277777123) (lf 131407277777123)) (lf 3441003)) (node (node (lf 1008894837821505680) (lf 8264961085922410414108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 100344827939109294114947140) (lf 954875278705459276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040706222) (lf 828759098794573850) (lf 16040706222) (lf 16040706222)) (lf 85765799510027))) (node (node (node (lf 106507) (lf 1116998268757737483) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 14765695124) (lf 1071939182068416520) (lf 14765695124) (lf 14765695124)) (node (lf 3293455) (lf 936857586492899398) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 954863184077553718) (lf 4362575901) (lf 4362575901)) (node (lf 53332689952801) (lf 7453160222693544607756) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 85837127537679366701088780) (lf 954873077803057176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630151028807) (lf 7822338327135587500096) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 7231916391796985692180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633)) (node (node (lf 15235113123) (lf 7822284264148849655836) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301325) (lf 8486511196778003169364) (lf 121510062301325) (lf 121510062301325)) (node (lf 16510632114) (lf 891813892027105312) (lf 16510632114) (lf 16510632114)) (lf 864785695783780396)))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 8412670146501176623132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1035953265735155812) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 7305793449980110340134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980976582794) (lf 1117002668079775816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 1026915280154820652) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 936845484885409800) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473693) (lf 1044949475913236548) (lf 3473693) (lf 3473693))) (node (node (lf 117108525670533) (lf 85769020735512) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115221553312) (lf 1026926274868150330) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 7231889365801174908940) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 6375612447) (lf 123152819290136) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 1026926275673751616) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 828753600967917590) (lf 1941613) (lf 1941613)) (lf 9060171787))) (node (node (node (lf 7158066364012550996100) (lf 116557561364538) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 819749694074175532) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 792710503452475400) (lf 62127843418185) (lf 62127843418185)) (node (lf 17181802716) (lf 1071957877793341482) (lf 17181802716) (lf 17181802716))) (node (node (lf 1302667) (lf 1035944469373550603) (lf 1302667) (lf 1302667)) (node (lf 12349489300) (lf 100063074795574) (lf 12349489300) (lf 12349489300)) (node (lf 6510321693) (lf 108857557303304) (lf 6510321693) (lf 6510321693)) (lf 3522857)) (node (node (lf 13745439023113) (lf 900819985864507416) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1117004865827602490) (lf 1613893) (lf 1613893)) (node (lf 15638241507) (lf 7674755338759085572108) (lf 15638241507) (lf 15638241507)) (lf 3375461)) (node (node (lf 53330676293661) (lf 7822194192156302082076) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175328513094792527882) (lf 1008916274808094792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929895) (lf 6272613645666841002010) (lf 62129856929895) (lf 62129856929895)) (lf 116557561364504))) (node (node (node (lf 188423) (lf 954868679756480523) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1035922479140782124) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 81369766199304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 8781541988576371720240) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 125351439925259) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 900819988549009462) (lf 16711622839) (lf 16711622839)) (node (lf 6510338079) (lf 828743704692031500) (lf 6510338079) (lf 6510338079)) (lf 3408193)) (node (node (lf 10537361555) (lf 7516667928) (lf 10537361555) (lf 10537361555)) (node (lf 125908377215173) (lf 126451354222650) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777095) (lf 7231817312605183361044) (lf 131407277777095) (lf 131407277777095)) (lf 3244399)) (node (node (lf 1008911880453062800) (lf 9150404801462079504412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100344827939107644646129676) (lf 1008918473831350348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657386792662171728) (lf 127555698114586) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1026906486276390940))) (node (node (node (lf 1155211) (lf 918844284475113544) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8412634126500250615852) (lf 16040468655) (lf 16040468655)) (node (lf 16577716423) (lf 792721498568917000) (lf 16577716423) (lf 16577716423)) (node (lf 3227925) (lf 936859785516154954) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 9329049706) (lf 10403094675) (lf 10403094675)) (node (lf 4362526767) (lf 1008906379203444790) (lf 4362526767) (lf 4362526767)) (node (lf 12986944728738600517664) (lf 6493947545257412608012) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162443)) (node (node (lf 85837127663781805736230924) (lf 109958276907032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736546106338197510) (lf 918839884214009920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835916005) (lf 7674728321559367811092) (lf 136904835916005) (lf 136904835916005)) (lf 3539321)) (node (node (lf 1417349) (lf 864776897476165660) (lf 1417349) (lf 1417349)) (node (lf 8707854109071898132676) (lf 1026937270387376212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 882793493800976416) (lf 2023543) (lf 2023543)) (lf 1035922479140667403)))) (node (node (node (node (lf 1204357) (lf 1035927976698888203) (lf 1204357) (lf 1204357)) (node (lf 162730942447624) (lf 9150539909450900865052) (lf 162730942447624) (lf 162730942447624)) (node (lf 16040730831) (lf 126451354255462) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477928) (lf 891803991590617126) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 385041) (lf 1026932871938015239) (lf 385041) (lf 385041)) (node (lf 97318457409680) (lf 1035922479812231212) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900403601361141784) (lf 107764488110088) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211553) (lf 1071964470836396100) (lf 3211553) (lf 3211553))) (node (node (lf 1237015) (lf 94561892663320) (lf 1237015) (lf 1237015)) (node (lf 1153027619828400288) (lf 1116998268757737530) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913024035) (lf 7231916387398939181068) (lf 6913024035) (lf 6913024035)) (lf 3277145)) (node (node (lf 253975) (lf 125351842578456) (lf 253975) (lf 253975)) (node (lf 114912455614661) (lf 9150620994035402981440) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 792716003695263766) (lf 7315742765) (lf 7315742765)) (lf 100064618266648))) (node (node (node (lf 4630585349) (lf 126452897726522) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865974057410602) (lf 8264961094718503436332) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53331750363153) (lf 909804095508938760) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 936842186887659562) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 1026943867054456839) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 127557308121096) (lf 1843421) (lf 1843421)) (lf 3309867)) (node (node (lf 48929945346057) (lf 1026920777309929496) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 116555749425210) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 127552744783884) (lf 15638241477) (lf 15638241477)) (lf 3506533)) (node (node (lf 87046200935750735069642768) (lf 774704904928591900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 1035937872975020104) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 828753601236353050) (lf 7584210991) (lf 7584210991)) (lf 126452897726488))) (node (node (node (lf 1368199) (lf 1026926274868150283) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 7379562415175108132908) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076869) (lf 747680004065902600) (lf 51133264076869) (lf 51133264076869)) (node (lf 3244301) (lf 127555160703024) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 125353654616164) (lf 5436219409) (lf 5436219409)) (node (lf 4094124075) (lf 8412634131997808754742) (lf 4094124075) (lf 4094124075)) (node (lf 15101321423) (lf 7674512144379207122956) (lf 15101321423) (lf 15101321423)) (lf 3522881)) (node (node (lf 18143888236557) (lf 954868679756480536) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 136347495825466) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 7231844334202947633172) (lf 128108608413863) (lf 128108608413863)) (lf 3441009)) (node (node (lf 1368227) (lf 1008892084880883740) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 1026932872340865100) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 127553684307994) (lf 974947) (lf 974947)) (lf 85769423388683))) (node (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 9150503889449974857772) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16510599366) (lf 87966836064264) (lf 16510599366) (lf 16510599366)) (node (lf 3211543) (lf 127557308973136) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 136347495825419) (lf 12013756563) (lf 12013756563)) (node (lf 483359) (lf 1026920778115612726) (lf 483359) (lf 483359)) (node (lf 141302345490641) (lf 7453178237092054122508) (lf 141302345490641) (lf 141302345490641)) (lf 3342667)) (node (node (lf 88521223348365) (lf 1008918473160097816) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503794375) (lf 8412670166292385923136) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 8191246162823429537812) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869)) (node (node (lf 125355869618308) (lf 7822320292945868685340) (lf 125355869618308) (lf 125355869618308)) (node (lf 8707854107422429315212) (lf 1035944470044786772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 828755801064947750) (lf 974951) (lf 974951)) (lf 94565516541963))))) (node (node (node (node (node (lf 286725) (lf 100064886734902) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8265060165114212745244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1026943867859796064) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446959) (lf 954857686519414828) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 936839987327189000) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490073) (lf 7674737355146901635140) (lf 3490073) (lf 3490073))) (node (node (lf 83418980732527781374738436) (lf 864776894657298456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575921) (lf 100063075188790) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564942032) (lf 7453205258689818394636) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490125)) (node (node (lf 990879889489084556) (lf 1026937269984591896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 1071984264596013076) (lf 136355080077512) (lf 136355080077512)) (lf 3539325))) (node (node (node (lf 1597575) (lf 1116992771199516683) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 9150593952646429409308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 1071947978631921702) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 999890383050309670) (lf 893021) (lf 893021))) (node (node (lf 647199) (lf 112159246647372) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 900819985864540214) (lf 1466515) (lf 1466515)) (node (lf 14899970250) (lf 891820483057057800) (lf 14899970250) (lf 14899970250)) (node (lf 3227943) (lf 127556637098054) (lf 3227943) (lf 3227943))) (node (node (lf 10256632912558071889926) (lf 1008900880973791256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 109958679560250) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 936849886958714892) (lf 15504007363) (lf 15504007363)) (lf 3277151)) (node (node (lf 14966595743) (lf 136347495776280) (lf 14966595743) (lf 14966595743)) (node (lf 127556839325892) (lf 8265060189303468556360) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315693613) (lf 882787996242837526) (lf 7315693613) (lf 7315693613)) (lf 9328607256))) (node (node (node (lf 1155205) (lf 9329049658) (lf 1155205) (lf 1155205)) (node (lf 11879686315) (lf 9150404810258172526636) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298454544) (lf 720657306387382280) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 123154362876000) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 828762948696850582) (lf 864791191529979958) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305037) (lf 130857453862920) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 10330573015638421454868) (lf 109955995090968) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 117111478853827) (lf 123152819290170) (lf 117111478853827) (lf 117111478853827)) (node (lf 65427854647335) (lf 6124994653782087483412) (lf 65427854647335) (lf 65427854647335)) (lf 3457383)) (node (node (lf 123708011454621) (lf 7379517370382741323804) (lf 123708011454621) (lf 123708011454621)) (node (lf 51132727140421) (lf 8412670172889455689804) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040902862) (lf 7674611231267590848538) (lf 16040902862) (lf 16040902862)) (lf 136347495104523))) (node (node (node (lf 4899151881) (lf 105562176880704) (lf 4899151881) (lf 4899151881)) (node (lf 385067) (lf 8486367059599694495788) (lf 385067) (lf 385067)) (node (lf 102762974726248130400518164) (lf 936831191234035720) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211535) (lf 936856486981271620) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 126452897808486) (lf 14027071633) (lf 14027071633)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051153) (lf 5682272791614206427148) (lf 53332690051153) (lf 53332690051153)) (lf 3342661)) (node (node (lf 51129505521677) (lf 105560632983576) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670172895966150788) (lf 900825485704495168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 828753600833699860) (lf 135805189808295) (lf 135805189808295)) (lf 3252619)) (node (node (lf 12013854883) (lf 1116978477548388380) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301381) (lf 1117004865827848268) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 7305703374689027883040) (lf 2023651) (lf 2023651)) (lf 94561892663307)))) (node (node (node (node (lf 286731) (lf 918834388870463542) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 918820093407363100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 123152819372128) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 109960223391816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583834161) (lf 1008900881645305900) (lf 7583834161) (lf 7583834161)) (node (lf 48933972287513) (lf 101166881308680) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 7674755369545411149892) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 1008892084880637976) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197695665) (lf 918839882200645690) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430625952) (lf 7453232280287582666764) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3342673)) (node (node (lf 2214846491) (lf 1026943867054456856) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 9150593972437638709312) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164705535279146) (lf 7305631311597431685142) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3441023))) (node (node (node (lf 1335443) (lf 112155286781963) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 85769424027676) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750412361) (lf 693631310173929480) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105581) (lf 891813892698193962) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 1008922871206674443) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 1026920777309962294) (lf 12416606357) (lf 12416606357)) (node (lf 1810525) (lf 127556502716424) (lf 1810525) (lf 1810525)) (node (lf 3408169) (lf 127557308186704) (lf 3408169) (lf 3408169))) (node (node (lf 12282224791) (lf 1116987273641295896) (lf 12282224791) (lf 12282224791)) (node (lf 15235342531) (lf 1026932871938015290) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 882782498684698636) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440993)) (node (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 12175202411205714526218) (lf 8265096218100487585864) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 936831191771381782) (lf 15906480301) (lf 15906480301)) (lf 112159246352408))) (node (node (node (lf 1613957) (lf 900825483422728203) (lf 1613957) (lf 1613957)) (node (lf 130303739125901) (lf 954857684640153644) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 882786895388639240) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 891809489148756016) (lf 3178761) (lf 3178761))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685179542) (lf 8265042165009354391606) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (lf 3277119)) (node (node (lf 10404098780955983101962) (lf 125351036928024) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377182403) (lf 125351842578490) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 675621313871790100) (lf 128108608643271) (lf 128108608643271)) (lf 3457387)) (node (node (lf 1008911880453079196) (lf 8412535038512355262492) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 100344237589254090412032012) (lf 9150539935839179931724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407076245678) (lf 7305703371390492999706) (lf 131407076245678) (lf 131407076245678)) (lf 85771235573788))) (node (node (node (lf 221195) (lf 1116998270033264704) (lf 221195) (lf 221195)) (node (lf 909359) (lf 9150485875051465343020) (lf 909359) (lf 909359)) (node (lf 14295793812) (lf 720660604922314760) (lf 14295793812) (lf 14295793812)) (node (lf 3326223) (lf 108863999901766) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 1117019159478976523) (lf 1812111379) (lf 1812111379)) (node (lf 4094009373) (lf 9150539923744552026166) (lf 4094009373) (lf 4094009373)) (node (lf 53332555735073) (lf 675616915825278988) (lf 53332555735073) (lf 53332555735073)) (lf 3260743)) (node (node (lf 85837127663781805736280084) (lf 1008916274136809496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027628456416746422278) (lf 8265060184905422045248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076843046387410583718) (lf 792714904183635988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251)) (node (node (lf 1417379) (lf 8265006121918684200988) (lf 1417379) (lf 1417379)) (node (lf 130306155323533) (lf 1008922871877861460) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 101165807894560) (lf 991349) (lf 991349)) (lf 900814492534374444)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 8486457122796149047324) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 125351842627684) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144792) (lf 7674728331454972461094) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046286980775231620) (lf 954875280248963148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 1026915280557473836) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 96762929217544) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490077) (lf 8781587035567761784900) (lf 3490077) (lf 3490077))) (node (node (lf 14295474325) (lf 85769423388696) (lf 14295474325) (lf 14295474325)) (node (lf 140750441873584) (lf 1035933474257109050) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778806307) (lf 7453250294686092181516) (lf 6778806307) (lf 6778806307)) (lf 3490133)) (node (node (lf 2080595991) (lf 1117015860944044056) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194667) (lf 7305658333195195957270) (lf 7584194667) (lf 7584194667)) (lf 9060614155))) (node (node (node (lf 1089541) (lf 123154631229498) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 101164465094664) (lf 62128917192781) (lf 62128917192781)) (node (lf 909407) (lf 7674728333653995716650) (lf 909407) (lf 909407))) (node (node (lf 1433739) (lf 116557293158484) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1116992771199549494) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 127556636950536) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 48929945346069) (lf 918834384642424856) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412161093) (lf 1008922871206674490) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 909804096448970764) (lf 15369789637) (lf 15369789637)) (lf 3391845)) (node (node (lf 35736342700049) (lf 8264916049926136627228) (lf 35736342700049) (lf 35736342700049)) (node (lf 13893214411) (lf 9150593976835685220424) (lf 13893214411) (lf 13893214411)) (node (lf 7584211051) (lf 7231844337501482516506) (lf 7584211051) (lf 7584211051)) (lf 123154362794008))) (node (node (node (lf 319495) (lf 1008911878707740736) (lf 319495) (lf 319495)) (node (lf 15906218125) (lf 94565114003500) (lf 15906218125) (lf 15906218125)) (node (lf 1008921229187940496) (lf 127553281097736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326217) (lf 909823887658270768) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 125353654567012) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 9150485880549023481910) (lf 136902151184567) (lf 136902151184567)) (node (lf 1576312652513787934) (lf 7231790286609372577804) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3440961)) (node (node (lf 711654513434574986) (lf 136347495383064) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571875973) (lf 1117019159478976570) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 7453178241490100633620) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)) (node (node (lf 1335331) (lf 864776894657544220) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 1008918474234003532) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662171696) (lf 7305793443383040573466) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1035913683047514123))) (node (node (node (lf 1269899) (lf 954873081225707592) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8486421102795223040044) (lf 11745452199) (lf 11745452199)) (node (lf 14966907031) (lf 101165807435784) (lf 14966907031) (lf 14966907031)) (node (lf 3277077) (lf 127556906319946) (lf 3277077) (lf 3277077))) (node (node (lf 12013707411) (lf 136347495776267) (lf 12013707411) (lf 12013707411)) (node (lf 532535) (lf 1008906379606097974) (lf 532535) (lf 532535)) (node (lf 12986944727638820388896) (lf 828747003226963980) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195211)) (node (node (lf 88521223397525) (lf 109958679560216) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490512067) (lf 918839884616663104) (lf 13490512067) (lf 13490512067)) (node (lf 128108608659657) (lf 8191237155624174780436) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)) (node (node (lf 1876141) (lf 864776897878818844) (lf 1876141) (lf 1876141)) (node (lf 8117504253868195217548) (lf 1026937270790029396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991351) (lf 891800693055733792) (lf 991351) (lf 991351)) (lf 94565113888779)))) (node (node (node (node (lf 1335429) (lf 100064887128118) (lf 1335429) (lf 1335429)) (node (lf 19864616968) (lf 8412724189696705167388) (lf 19864616968) (lf 19864616968)) (node (lf 13893198023) (lf 1117019159479009382) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315186360) (lf 8191246172719034187814) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 647185) (lf 1026932874287022156) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 9150620983040286703660) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900407449987383320) (lf 108863999754248) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244321) (lf 936857580050448454) (lf 3244321) (lf 3244321))) (node (node (lf 30238247673875) (lf 864785690750451736) (lf 30238247673875) (lf 30238247673875)) (node (lf 1597507) (lf 954873077803057210) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 7305703363693911605260) (lf 7181459491) (lf 7181459491)) (lf 3342681)) (node (node (lf 6375596055) (lf 1117018059967332376) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147973) (lf 105560633327680) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194661) (lf 1044931880639922198) (lf 7584194661) (lf 7584194661)) (lf 100059182202891))) (node (node (node (lf 1409392645) (lf 126450682773515) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 8412535047308448284716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843385361) (lf 936825693675814920) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248821441) (lf 127554758049834) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695879) (lf 1026943869403299936) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810645) (lf 1071971067906097160) (lf 1810645) (lf 1810645)) (lf 3375405)) (node (node (lf 18143619751945) (lf 100062672109592) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926090784102505085681668) (lf 1117009263874179130) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 1071933684510818316) (lf 15906676933) (lf 15906676933)) (lf 3539301)) (node (node (lf 87046201075363972919787536) (lf 774704905331245084) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 7305658335394219212826) (lf 7449960551) (lf 7449960551)) (lf 126450682494987))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 7527136367765052981292) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 792716001010696200) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 1071953475720118320) (lf 3260685) (lf 3260685))) (node (node (lf 10805715085) (lf 1117018059967332363) (lf 10805715085) (lf 10805715085)) (node (lf 4094124059) (lf 918834386655871030) (lf 4094124059) (lf 4094124059)) (node (lf 15101321375) (lf 666609716570521612) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 15944730714125) (lf 1008911876090232856) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 7822320312737077985344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599)) (lf 3457393)) (node (node (lf 1400995) (lf 1026906483658801180) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 1026932872743518284) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 828753601639006240) (lf 974931) (lf 974931)) (lf 85771236016156))) (node (node (node (lf 42334217805837) (lf 1008916274136809483) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8265096202707324796972) (lf 1450033) (lf 1450033)) (node (lf 14899789974) (lf 127554086502408) (lf 14899789974) (lf 14899789974)) (node (lf 3227927) (lf 15570763864) (lf 3227927) (lf 3227927))) (node (node (lf 801725406134829203) (lf 136348770959472) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 450607) (lf 9150611981338590085174) (lf 450607) (lf 450607)) (node (lf 123710025113761) (lf 693631314334793740) (lf 123710025113761) (lf 123710025113761)) (lf 3375437)) (node (node (lf 121506840682645) (lf 1026932871938015256) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165251) (lf 8486457142587358347328) (lf 13893165251) (lf 13893165251)) (node (lf 136355080093924) (lf 7674755343157132083220) (lf 136355080093924) (lf 136355080093924)) (lf 3416479)) (node (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 116555749605460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974903) (lf 828759099599880230) (lf 974903) (lf 974903)) (lf 94567329038380))))))
set_option maxRecDepth 524288 in
private def p29881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18143104f0380f23c0a76dc0e71db5025e03a8096812701d4049420d80ba08321ddc07b0775085602e821484230174108420f80ba083a109c05d042508c603c8230845701e4115422d80f208b2117c079045d0e1602f83848263016c098409180ea0242047c075011d025603a809482af01dc0ab500b828a06f2804c1a51e5b016c796500787d61142361c7610d8540161f78502a0070c4431a85ab03f93af631f8ebca003016c0d281308d1f01c40cc82e10d1e05327ffc63f1d7d1aee2d783f48d1f08a435d868e9ffb039c22846d18e521b427fdc631062d1bf636986fc8d131ddc3444ff981da04cc0914ff780620d9a7fac07703563f927f9c0e504e60a727f8c1a5018d3fbe0ee81fc9fdb0df42414feb84f217427f4cb1b05f62b1a335c2f3156902a633580a89fcf03a420c80c69fcb03a420d80c68cb319640424fe393860bdc4eb4fe184ea0a7a33bc7570ced3f7e2e984429fbb0c240dd4fdb80e219127ecc6e90c9d192602980730c923ee27ebc7650dbe1b741854f819f0206fa1dac32507693f5607486688def1bac376c7790ded19a603c8271018d199605486650cd21ddc3b3864f0dda01a4004836e9fa7017413980c69fa30e5c2204fcf9eaa06fa7e2c19900de3f127e6c0b31f97031414e4fc98f1a18e27e3c0a90cd21d9c376854506e93f160788fc3857219127e0c5b916b13efe059829e9f7b00e40424fb98806014c1928fb89f77014c7dcc39106e13ede21185cc9f6b09e42e64f3980f209e479c466f8cde02a27d9c3bd08810496029813902493ec60578faf81820a721dac58907693b562768ed49f5b194c3864f8382723e0a7d5c66501511aae08b84708cc319843554fa9818603042e64f23818202ec7914fa789da111a7d2c0c301823e8e2ab85d09f43014c09c81288d9f1d5c3674f9f815e030414f4f9d85f620aa7cdc67f0d193cde00b80a91e6e190a35ec7290d793e6603c8f389f0b077c7c246e38ece1b8a379c6d30de5196632c80a88ccf199c0544ed58152111c76a86649f2f00ec02980d302b601a47cac67302093dd603c8f749f273ddc1854f8580f23e127c8c053019602040348f8f8ca61972111c2e104453dae02e8f6a9f1b01c41114f8b9ed2086435987709f1303941868f789ed317bc7b44f8785d60a241854f8584e208c2365c77f0d953e0e02980d3032206ec0918f818cfe1a7a35dc7570d753dfe072829e9efb1c3c36986629ef71af4330c7290cc13de6139829e9e9b01d407082511e993dde3b686d69eeb079413b82309ee709cc1064f718c263dbe316876b0efe1df2359c7610d653db61be84849ed709cc7914f698bee184a7b3c25103153d961d084508edb1dbc3b6466d8cda02a2388c77f0e213d7e7af8b189ec33d8452b4f639ebe2aca7b0c2fb14853d7e17d82f315893d760e3831a9e4b0c7406f8f249eb710742e646738ce61de43284f59883a031a354c0570cd61aa405485c1040d1ae611280a91e6e1ae235bc7770d6d3d5e0ec8545040d1a9e3b386a69eab1a7c329c7670ca53d4e02a81249ea304e40dd464580aa191232dc7790cb53d3e3c487349e9b011c04746a58d4a3d2e3bc86b88cb319943bb86588c931bcc05486490cdd3d2633480a89e8f0c8405483710cd23d163b386ec9e870c941ba49a1934216fc4d24f4180f6105c0634f3f9e7e02a233fc7670cfd3cfe3358ef10245191605486690c8a19fc0954f2580ea05f4792467b8eee19ea798c0551e613c9e0548f270c9d3cf63ab868e9e77065c091468b8ef21a2a79cc1df04611ba63bb86e89e6f1de43334f358d3606f2799c0af05313cc60788f2f815219a4322867f02493cb607981308d031a043ab86a89e5719ec3bb864e8d3b041434e8f298ef219ca323c6470d551d2e3bf874a9e4f1ddc3324f25808a023a791c1dd04191d7e2eb864b8c961d7a790c3511e3f132c23541e983ce07a42f64f1d8af2187278dc4b5036613d278cc2a305693c5e30382d50c413c56303863d05ae1882789c1e100693c461478a969e1f077c02381fc9e1b133408b846c8d931e2c3644f0b898218d2389c76f0e251a1e07e85ec8c9b19343434f09809607f2783c1c70a1d3c162f68293805e00c429541b7852606dc1854f0384ee08aa780c4cb0b560d641fa472f8c2213cc22bc76d0ede1cba226c44d0166115a77fc5410c6611aa77ec47701fd3bee31d85869df302cc06181cc9def0e3c65b4ef580be18241c24001801200140008405071e0dbc0928ef38dde3bc63ab86809ddf0e142acc54f0ab217b2776c0b9017e00d2775c5f10a663ba631687390ede1e020f0c1e103c617b2773c60908fe017c20f83849dcb181430e4ee38bce1202312c63d0c493b863018622888b100c22247218eee1c8276fc0f30235075626383fe839f075405781ce9dbb16bc31a4edb89fe3b6620d84549daf0394186829e9dab1ddc3844ed384ea173a281c5050a0618d2768c4fd09f218d227dc1a70396073431f84fb0c693b3e240847f0c123b3620c805f073a0c9c1c24ecb83f607cc01a46158bf6125c30a4ec9899e18d2763c5ef0c2614c4762c76b0e6f1dfc39b4ec3847a3b0631686c30ec21e0a75fc5af1d7b131c31a47898f161e2275dc5ef0bf6185275cc2ed05de29aa75bc9f705d626fa75ac5a3051a176a1e6c5a109660f32308c5ef0c21) (ReplayFast.packedGroup 6 0x165485d88e8a1a30b9c41f50b180de01b48588170a16f0d64238416b82d622242fb90b71186124c308458f8b3a1dec3a0858ea19f183424250c78c1a0b2a847c07300e216542d588a311d2238c84790b3217105ae85b88c302d617dc3088489116a43161aa846ea16f05ac86290c7216e43361aa8472a19718fc28350c98b4223a2863c4c5216f22d485b8616a18b17dc44490c50c2116463c087490b2143160b5848d116a430e262846c82db1d0435f416b82da05ac45a84b90fae12c440ec81d118505ae2fb81170c2605b43eb84bb114612bc313876b0e96425431a816d0c5601b4080806f0d2605ac25a88c30c7e21840d887bea183422c47150bf85d220fa85bc4910f7d42d632187918eda3da20b6c16d0f2223a20b6d0b502da230c08090bf107e12f417290b6a17f17bc3c1869700de01b40b987d7103b207441f47918c5e42d40b688c3097a17dc039807111c616dc85c87490e961e443ad863909a217542158506a17b045c45a46cb8d96118a85dc8e3217316dc2c750b7a112218285ac8e30b2e23a2855c59d11c5207617d881d05e6218416985938c7e071c18c416d820205b445a848900e601c485585930ed542ae0b690ab116942ce3a086fe82db05b408b87d7216306cc3df416d82da17dc3df849709ee421e22b861082db05b424b87be8bcb0d5477f416d8bca22d42fb86110ed61dcc398816d210e42ba0b6c5e5116a1a4c080806f00da13b40b690af822e1f5a856c43b11d1164e388874b08c6178447185930b6e23a2843cf1b0f7d1b2e38b87730c211796080883f091217dc853806f00e601c436587110e96118c2f085e505c618a484350ab8912185a854c35307fd429e3b58610a14b1db423185df0c21428e21b83d38b420f4a850c5250a4600d2846c4b52119427e3a0877aa13b01cc03885970b1d426e3b68ebaa1330a3412050979ede184284ac5ab11c6422c469508f80e601b4847508b80e601c484550938b2a01cc03680710c5612cc45185af0b561fd447188d30a2a16443a986c7048542463b6874ca11f10dc1e9508d80de01b417681b502e1422e28a8590a11318fc31a50878b22238a842c07501be031a841c4c109593bce02480908efb01543be8ef3025542060b18080a0ff033c1e28041010941f6264818aa0f700f41c6837120f33f640345077a0ea393c1cc8e46a0eb0e341c98e4aa0e709d420e85caa0e31384253506f835203e40ab506d8b5e0ff2286c0b301621732284c50d0c621422835c1a9026141a60ce82b90245419e25e84d9094d419607a81a302ee055a831c1fd054a0ad2830c29d018a114282fc0e90539158e2af85630bd9417629585eca0b7133431a5059865e17b282bc3130c69415620c8384a0a70c3c31a5051a05a1972827c0e9053d41361cf8384a097101c37a50498a7a161a114c2fb0451411e01c83970792411603490439f1e020a820c1ad026140fe13a8298a07b09d414e4ff180b63fc281dc0c1039540e61348f48a06f132c31a503589e21102819c32106dd40c67ab8364a05f12dc316502d8cfe3d4a082c0ef020940ae1e48082a053132c236502789e206f2812c2ad0bd9408e20c844ea043095c31a418181c606041f68090a03f0c9c1b0501d83c207f279ac6f51e69406e22f81068d3b1a740de5019884e405e19383849f7b3ef4098501586420dc2802c091200a0742809c50303a5404636e862c9ff3167c3994fe7864e0e7c1b24fd18e1211027e2cee90a5d3ef607d82b49f7714f41b24fab864e0d8a7d3c0e307d6024a7cbc32706c93e4607381cc9eaf0cac2f64f43808e095c1f98092859f057c1674f3b81ce113a77bc1391e753bbe078812a9dcf1834164468f8cfe04aa167c0ef0d1d0b1e16385e9059d196603686588d5309b43544eb980be3bba324c40b0c913ade77384808d1f099c347422380e2088a3c5c0d71fa11e1e2038fa6876b01cc1da478584d63f123bfc0591ead1df62068f428ef303bc7cb477780da3e423b7c1911ff11d9e02f8fe6824b06440924761880a3eea3acc06d1f791d5e1cd8ef680d3014c034414d80de0532042c06d010908960388224829f01bc0a7415180de05421b8c05906e102060368080876301cc1d8436f80b20dba1bac05906e90dce02c8372840f015c103412b80aa04aa093c055024d04a602a81288247015409143af80e60eba1d9c0730765020e0368082879b10dc1e644678be6119a232c5f308c9118e2f98462845301c411446138bde184a30bc5ef0c2d11862f98460844f01c4113474f9d723ada299c5f10a6514be2f8852e8a6317c429847458ede1d12358c76f0d611ce63b787388e671dfc3be47018efe1c02360c77f0d811a4e3bf86928e371d9c38d46758ece19d237ac7771f551b7e3bb86f48dbb1b7c36e46cd8dbe1b32363c6df0d8d1ad636f86b48d331b7c34c47318e661cc238bc7330e2d1c1e39987068d2f1ccc34b47498ec21d3a3a3c7610e8d1c163b087048e771d8439d47418f161d2238fc78b0e811b4e369871e8e1f1b4c38746e78da61b9a394c7290eb11c9e3ab87268e3b1d5c38e46a18eae1a8200bc779002d1b863bc86e08c5b1e1c31647838f0a18b23bec77d0c591dee3bd862c8f031e0c31646438f0218b200bc643002d403e170819904ce0c0a79dc0f100aa3cea7b9c05d1ee540363018f1c8c43)) (q (ReplayFast.packedGroup 6 0x4426038825d0cd9441e0ee820ea09b0c9c8265105881e0c942a28374a20715141b95101877643fe26084a8a1fb01cc20686f4a1f709ac0d08f48a1f304f40944e3d898e38f287ac30d053543ce07281a7018d43b620c8450a1d738e41388e4aa1cf167c41f50e58a66438e7628612a1af11d482c50d586ee00d2856c05b2159434e28a852ea1a3013c818489fa1a221c419d889ea1a30cf419b8882a19b42442c650c98bae43063258770a17f0c94205839320f341e41b750bd99be04f466450bb893e1b4c32b50b1842e333a857c2171b3142b602f847ea157039c06f8cdca12b00e41e18082a1270e441b94f7b846e02047bd8f8ca117065c078814ca0371cc43c14f2f8086406a754c45f093519ce1cc845f0ce601a271dc0ed01e2332a339c673020d34ee02a8f2e91df013c01a48e98a4e238e30585ec87a3107c1e848d38bba18e212ac25505430384049429b854202c414d48c3899e02340c548b588523b4a451c5b90bad22263c4863890c306bc27a483f8a2614c240ec54b0e3f1c7c39a47f58c7a18d23ebc4c521111c0e262846a86d303d40ab416b8fea1f5c85f87030ea205ac1b487530d3201bc03687f50fae20fc0b981010e0e1d2443088c3097a20743c085f311690da641f869700da1fd43eb806f02e206bc1b48861118612f428788e90896168445148618d2e20fc3fa90b10fad20fe3fa87d7097212ec45a88a31e420da240ec36900e601b423990cd066a0d4446988a30b4a0f523fac4c30fea18d40b5c83f02d623bc31e82f310c11fd6474806d00e2165440e88d30b5a42ec3fa87530d8e0a2c8688240903b165447484c300e601c444485af11c6228c85c87510e0e34ec849881c9a7701cc03683d5066a0cf485548898fea43443fa85f10b2a222471d909511463aa43638d3b0c593aa63fa862f0b2a23a40b588ef00da01c4120827f051a218416c83169c7717c4317859511d205ac477806d00e21d4c3a486c70f020904869909304fe218446181c705b20c7269dc4b72179222669d8889118612c486f88b4911334ec31384c302d623bc31d90df0c6a22d487284b71112228c22585af212a143c47487f50ea6071c36390d310c134ee47484c302d623bc69d86350c7a2184179883e9a7734ec2ca807300da01c447190b90e92437c45a85f321ce1e0445190d107aa1fd419e85ad11a534ee03980711d521bfa1e7c0e308a50da6039807111d20da4396874b21a90da60b588ef079e18ec4618369116a12c471d8889090e23a421d863d10c218c403684f709e606d426887d70952129c0bd86051a7611f420b83d1865a0e121b4c3cf0c620da423543cf91120f441e784bf11690f461b490ab07a2230c84587f506d2222424386350b5e16b4451844d11a623a419c84351d25422e1b4908b215711ac45a508ba1160f4446185f3215612c43c08749217618d2845c16b11de0bac430871385b218821e8c16b11de0f443fa908b05de0bac3eb8861038e0b6418c43d191121c4c1e888d3211f16b431a43d191121c4c039806d0c6a16542d788a311d2238c19c83d0a11701cc036807111d2168c14582410d7e3aa63a090d48e2713141e788b486d30da438988b506b2234c19a88e30b3214548458e578a5e1efe39c874c8e270da438987f50b5e0cd471d8101111201cc03887bf118612c424384670e2a1d2486b47bf879e438a389ce3b06d21c4c45a90ab21a21efa71ec3e10c691efe19a88890f7e222471d8101079e395c46185f321ca38f272bc5f30962121c71ed0ed08cd1c4e1ac871311a6169c71e86bf0e82430271ec5a700da01c412143699c76228c1b48e3d097642ba1e8c435211642cc1e84e3d866a01b403988a321920f5437f87410e051c4e17790ae8e0701cc03890d686d3228c71d804d066a0404444807300da22d41b084b706520da486483d486d31c0c3898467090e419c461435f86be00841b44e3b9c76222486f88b521d6230c243806d1c7a43bc474843b1a760f5c2264e3d9c76222486f88b521d6230c243807321e6228c219844d1d5138ee44490df116a43ac46184b121ea121c1e7816b11de01cc03890f906760cdc46988a3211e38f471d906d0c6a092431e8e5710c20a3c4744e3d9112437c45a83cf21d6230c24384b121ea43e419d88d3211e42b419b88a302d623bc0368e3d07fe18d420b863d10c21154073818b1a1206d43eb4e3d87ba01c41258e3ca1f3222486f88b521d6230c243807300da3a4469788e908763a4c1ee844ca1ef1e0432585daa1eb222487588c30fea01b403888e90876168c14585db047e1b043ad50f380e601b469b83eb215a3aa2878c0e3012543be02483e306520d82875c88921be22d41e7816b11de18ec8758634a1db1c5c3c150eb9112437c45a83cf21ca05ac477863b0be6439c26c90670a0e142c874c4171ff9439e2ca85af212a1fd43a490d10f01439631384b71146438c84a85ab11c61d3446985150e720cec29750e382d623bc870c63b0c691efe24787be879f0f3c25e88c2879f12bc039806d090e130c3eb84c1114610cc19b83cf0e061c4c23381030f7d437e25f846c82d705ac86ec76b1ed105ae0b588d30e96238c86dc5992115436638887370a5e1784230416b80e601c40b5876b0e96435e47490d591c642e62cb90b8a1a7189c315806d00e2426285dc07300e2) (ReplayFast.packedGroup 6 0x10be217843d087645541c78391071223ec30b876b0ed21dcc38887890e621f6c45b84b108ce118427a85df08b21e5c09987c28f2f1e5c02e805b00a2317431c819304d63f1a3edd16f08760e3c21988a7070e459c8aa88fb0c2e1dcc3988f1b0fb6132c35583590b0d45be1c7839119853cc619283ae98df065c7984c459862311c616815d188930c68b78c3102be31ba8b7c16302b630ba8b6c4b109e945ae21b87c28243169c299411f8242047c79b51698b3e20a23e7c60705ae1f3a6fbc05f00b60e446d581391bed459e3db916588761f0a389c63d0e25458e147830aa2c3208410288e6a0f70c8483d4c8580be01741c7839b1909457e02f8cc50a8a32d28aecc5f026e312a6a3c05d00b6457462e81431a8d457602e813d026e31228adc05f00b6120a72dd04f1cb54566370833ea2af205c10288c0a29b45343ce4e51a09e39428aac05f00b61814241515398ee016c8a8cca3027631828a7c2070d0204aa8a6c2050f79452e31a84cd099e0d826f2c0bd015a0a7a63fcde518fd45262618634a28f14842b75145817e02b422a51438caa1bbc1c8836f001201a28a0c4c3031544fe190838b06dd44f637186f8a2773bb41c25139884e0e126f5c55d220d37966f582171bc944de06180b303a544d605980b10ba13dee0f4820c8d230b8411b8691029a00140098f7a8d231a4479e86bd0cbe088c00380809ef709747bd4eef832e3bba899c0df02f2023a898c3310bd944be1328206a0e3067409543b789820edc838512d8bda449e2118331077544763c087490b15445e1d6858aa14b0174107802b018d426e48d807f12053fde3b587370a5d395e30685ec9b130cec86c48a58a4222926a8c60d08f9350e2cf85b70a2a395c2c54d1b8b6a14642c54ce98b5e023412c435786920d5c01a48eb803a3fda44cc5a705d60a2412240978092025a411c31704fe175a40cc8191045211e2df854a90471f2c41181f70afd20de6fe8e090b12384a411c0b7005608343d88837104620d447548378f6202e405b807b00f220dc7198e770b9623942c48e84906f02dc3d880b90b9602dc015820d106a20dc742483b8e721d7241bc5b5103d20d61028e10900f180c3e7c63d0c3d1f2e3e5883b109a1ec440385fb0c261f3c2f787e9214a1dac39988470fd202dc055807500f20a741458d1b047238b23e7cce9106e22643e784b9106933a62588835a25620d2458ce331a5208dc72147cb85f61f2a452c5770a81228621a85d4907718f43d880b701560a7418b4829a03613d240dc63d0c411f2e3e58829103318f43d886208f9701ec3e582fb20ce206240ac29d06391f7e225850e8fab1c5c23047cb8fbe1f543e547e3899e0fea3e5c2fb09ca0b9c2f7911d0f96449488b881509621e0c398807500ee1f8c0d784c3030d1f8e25884f509a2130c03d807709551f563ea82fb11491f563ef8489096a0b9c2f787d5223a226a3eac2e70bde3aec3b587f90e651ec688a82d9224e1ec441d87d50fbf0bec3f147d591421f7c3ea81f71036167c84d87cb05d21f6425c88a5a25620523ecc5f71a011f5645087df016e00ac106830d03ee426c2fd82b30c261dac39b88a50faa167c89087d88fbf02dc015820d10460c34159807500ee060c3ef88a591620b846a848a180ea01e412c85950c6616bc2d685ef1b1222842ee85fb101e206c3e5853105d212ec77448a18c261dac39b88a52242228467487d4914b1f644528ce985d23dc241dc2d9224e201c2fd883b0ed6184a41dc7b10fd20acc88a82d9224e201c84d87cf0bf602dc03a8079005601dc39b820d0c261dc4359883b04b209fc18682191aa20ae46a1815b02be33a241dc5950b5a210c890883aa1370acc03a807900ee060c0c4830d1edf18cc12c47b185b2449c3d8880721363dba892c07500ee133408b8188913301d403b8898a137130c88c4f6fa14a17bc3e782ef213620dc25a8f6f0bf6184a7f6c6091fd942962ce8842a13701ec83347b1816e08cc055829d0f61354603a80771aa11ec688c863105b2449c3d8831b016a02ac25e81cc9ee312ec6804d5b8bf634062f78f70916301e489288b102ba057c6ad48b1a24a01d403c8cd102b634023d8c07500ee1ec444cc4c9038e061a3d8c8990f62133c6c448998986226244dc6430eda185a44cc8990b520b9c2f7807500ee06240808117113622c43dc88190922426c32148b18bde12243c186430e2e429244dc5ef0f6a20544588f6f0c29226603a8077095e12dc2598189022e22c23d8c2e70bde01d403b87b1101e226c30a876d225a190c25784b10312045c44c512d8b3a2292895c07b00ee12fc2564d439a8633240ae8d44a24f449c4264db38052006c08d4d8980ea01dc15981889aa3354415c8d431b12058c673454d8a9a17b26a8c07500ee36cc6a8816319e144a63c0864b0ba91d7e3af8780a24f0bec414512580ea01e403b8cf31b6a058c6a9512384b2427e05b909ea2431454298509f81560a7a3ffd09f0b191fe63ff88f50b461fe23ffc5970b3a1ffa88fd11f0b3e166447a511f91ae165c46e511d8b3a207a88dc45507f5446603d807709593e3e01c80691f1e1d6288bc8150912206288ac029016a04c2889c0b701560a72888c64b0f01425e2f79096a21f057c684510d84ee0794107510b84e6441a0f6c049012507ae0f581ed0bd9))) (q (q (ReplayFast.packedGroup 6 0x17c08088d90076341406584590d3a1974040823300be016c6c7805d1bc202f4056829905a60ae43ce469d80be016c6c780ed00ba378408088d90cfe41a222cc05f0176008c0ac815708b110be632810700be017410b8de0820f319402f805d00b634ac698869d020e064471c8d96820f319402f805d1b7e31942b8813f01a600ec1c3805f00ba016c1cb842f037a1a7c33a8d9b042e365c70a81071c41366e02f805b1c8e394c6cd8107886603b422d81068d3b36a42178c65073634c42b8813f01a600ec6d680ed03221a72217c4e5085d36b602f805b1b5536a66988d2b18ca15c402f805d00b6386c6d480ed1bca0c1415c8f829a6334ac632857100be05640b18dad1a623d3402f805d1b7f39b470d4dad8ae2056463283971b5a02ec01181569b5b056c0ac805f015a017400c84591b7e37446eb809107e20fcc74582171b9d34ae83b819100b6017c0ca8dad18ca15c409f8101070e23b476884f91a5641d40c58798a0ef0e1c05f80ad08aa31942b891790d3e45ec09f805f00ba016c83b8d9701da40b283bd175027e04041c380bf015a085c3cc8451017a02b402f88c307d60a7483b517b98ca15c409f810120fa34ac3cc517989ca31942b8813f01a606f4695c05f0ae231948ba8163070e45dc6dc8d2b073234ca8bbced1215945d60ac80ad003202441ee906698cb017c2b88c65196910be276842ea2df058c8b7401780e2076400b516f819a020a632d16f090e017c02d8c65026e1edc8b9c4d908fd45c628090aca2df040402f805b21be11fc26c9155115b22b424988b8a2a7009c00c84c522a5459e2658470a2cb02fc05e85cea0eb02fc05683ef08a1409602f805d0c1215ba44bc387112d3f1e30b90c10ba93eee30484849af702fc0568d7a9d4f14842a04ea5999e3a8610b8cd29d17414c6f24e638b72152264fce7b193e0e647314e7b87260e2c64e4e6d842e3932728c21720e938e610b8d9a9c3f085c7204df7a1823da22b8cc510ae1328602f8ca11beb37d41c983911cf537d6737839b1cd9360e4598cc3071e32f26bbce8d07323a9a697c38d07263a6a459c3931165314626890ac91670e447574571870e02f46288571204a387c6bb8391071a0e4c69788b31b0639ec76b850e9b070e1c1c8838d072634bc70f8d79817e02f40568ea108a134be8b28e9909f23a4a459d0251aee15c470f8d7907260e341c380bf017a02b402e805b00a2009431a8db91d32369c70c907509fe360c06a825f1bea11447488191077a16bc1f7840b045634bc4598e389af30e4c1c8805d1c46085c72c4d7798a215c48128e1f00be35dc6fb839b1af137de02f8c5d070e3a7c1cb8fc71d1135de02f8df71aee31426dcc0bf015a36e26fbd025073215c46288df709f2387c1c380bf017a02b402f84511ca23a2c83b8ea19dba0a72745c05f00ba085c70a48b3807222ca728c0ad070e02fc228857118a240946fb84f91c3e0fa431a4df79c3e0e1c05f80ad00be3a941cc839b1d163a847dd8df69c3f02f402f863f1c3e3ab48b384fd1ca1459e02f8de51c9a0e6c7274ead8c7e02f41c883931cb613f46f28e589cb7396c7564e1f80ba387c1c88393042e389c27e8e229c3f017c02e82171c3e13f4642502598a240941598ca09f8f459431a85391f8d4596013801908d2454e26383609943017c64f8ca3071e3282812c571215a017c02e84fd09fe409464f8c8122a618843e285f71ed21da43c48d5f0c7215143de50b7996e0e2c6575025856631427e3cd5f22aa15f27ddc02700320f9c23483609bef18d46dcc3e908a122ce11b8658912f227c44b83391165360e05f80ad07b611426bec02700320d942d583609af711442d585868ae335f42b88d7b07220e4c6dc838700ba360c8a28e229af735f42b8805d1af632246c18db99abe23026c1d155119e151e2a385451113184444487689afb314402f8d771af715c48aa8d829af30acc7364d77856639ba642c05f00ba38746428e1a98bb3a8c1cd8ea698a335dc02f8c511af631746bc4d7b80be35dc6be84d911d935de6bd83931b0a35ec2b88d7700ce1eda6bbc3871af60e3486184d9086635da6bdd1550ae231541c58c57189e35ec6c1c7b70932233a6bdc387218610ca6bac6ef1e8a3bc47a4800d1ea523b61c391448ae313942b8842f070e02fc056805f11da11546594cbf8a2a166429848ed8ae20e1c05f80ad08aa23b2643c5e7090523b62179155017e02f402e8c871976124c6af88ed0a8a173c65f47db8a2614ba2b8c57105661f6a6afc60922b515c62178387017e02b46af84551b0515b62b885e70ad9357e2178387017e02b402f8d5f08aa35e26afc42f070e45541c69145209235d26a7c0bb015a074a3edc42f070e02fc05687db00be10bc1c380bf015a0e4c22a8e6c914f39fc1c98e708fb7115473d4433804e00647dd442f80be10bc2198c9f073639ba22cc4591b72057c682445982c6056c67d443388b20e5c1cd8433087645946a78df722aa02ec05681cd03a605fc18887db0c6a16ac4534d4fa2ca11641cd842f00be016c6a781351b55353e217845918bb0e6c02f8d7a91e304e46a748d980be016c6c781351abd1f6e31a859511e223ec46c85151fee185a3e1c53720491e5e26590b688c317dc31c4459a2aa116424984950f89116602f842f196910f62d7808d07fd) (ReplayFast.packedGroup 6 0x142a8c6c1071125222e083888aa317167c44d5189887617527c9cf930c21461e304847ca30b1c5c39e4791a2f21e3e3c8878ea307179c23e518186a622928bfc0e708a939362fb8e4d0e993a9e2ba8ea6a2fb1d2c8bdc75b0ba945e62fe85b90c7145d68ba8bfea2ef181423e51758b722fea5dec5b70b7e2ef2606c5b70b7e30325fec5b70b7e2ff28b8c26f0cb145be2cc8b86a2a703040e9445788ae185a8a5c5b7111145161798b50978322cc5e051438896141a897c04f07fd443e0d180c6a207167c31650fb8a2a41aa840c7bf0a6141de2cb8c1aa0eb0cec872506b8bee3b1a828c271053d411e0d989608fa7041c3e9502ba12242e280dc10710ed16462f88590a0170e842b9857ea00f068c0e84ff78b2e16645154feb8b2e166460345918b3214542c84f8d9846167c60c469184c21a426fac0431be9365e06b8d969cc717f47314f8381ae450a7bbc05721f536a6069900a8efb067c3be464981ae19226bbc5991b512eee2158bba802f015c00b4d2f9a5e35da79bc19b02a13c0e20991029df703448154ead81d243b2746c03f2101379e06890468447099c111478781b61e1a1dac40b07691dfe134877e8ef304fc3bc477780721dda0f3c1e71bcd360e0278d829a63100c698443d899e10f273dc2751dad346e2cb8d1a9cdb03e4835475981961d6230ac5ef0c29093e31d8620830301140c0422b87ca093c72d8093003e008411580c50775396e05880b3045600cc1dd4e51885209e406344f3886e13ca726c76d0c25391e0ee820c9c7335448044e279a361d2c3ad85d69c43169c41f4e1b84e6084a70ac7370d5d37d622f81088ccb1994001801120f137b681483629bcf0af41084de183ba08426ebc01106dd14be2cf852e9ba3176c86086169b9f193c0344dbf9e5601a204ac0e3012936ee2118fea9b7307648974dad9cee3a142c48e329b530cf48694da79b4e36a42d0859f17b936a66d38c170b4a2f926d3c5970b3616645ef4d05921a24242468918986f30dc8878dba98bb03a4072850897770e4468248b38b7216dc5dd4757916632f43ab8cc2916722cc62e4d9b9076175a6cbc39b09e2111a6c7c9b313720cf44da4d83848e14f46bec1df03f935e60d583689a9f14a401a48898bee2222698c323077e0eba677c555227132860f28f02990b0a8c89845c98c1215a22e3c5c7018a172240ec51321ce16e440e4c6584e6083a620c049011d1b861ca83c9008203442028321227e1bac7a286e10e1a0cfc24584408f6f01bc07881971e6d1e662d2852e8edf17e42898ff70c2515c62d28ec686db1edc24491550f89041e05f80ad00b60e1c2b8810706da1dbc1c983911b5e11541b681070ae20e1c02d876f07260e346d383911b5e319467781011882364c0b1813f20fa1e62620c3870ede0e4c02d83911b5e0e346d38db90a051dbe02d8101070e31a41c7838b18ce318c6dc91770edd23b6267818a915b02fc05e85cc914f167c2ea47938202430a27ed01b09ed13e60c8879288673e3435e910886db0e1c219810706da0e441c9838d09f23a4c8a9805d1c46229c05e8c5109fa143c4568ed71cb122b602e82171c4513f608382171d5913e6219836d020e314445684f909fa0e341c9838700ba23b4219836d18a222b41c38db91da130de0b1815b19fd22b61c3810707260e3474c8db922a6422445648ed9c3235e472848ad820e0e441c980bd00ba389c10b8e5a88670e1c05f80ad08aa15c41b6810707220e341c98101070e360c74990df08651dbe1c38027003222b46c7436d8ae21dbc1b648ada05245544568487091a233a3b7c13700be016c23f84d90f6e455424987c486db041c642876f06da357c3de476f990a15c44768c7d00ba322408382b90edd1e4e06c8d3a8edf1e4c0c8805d191203b41c380bd015a01443b7867d186e3cfc06d80cd01b232ec6208c9718ca32b41908043002e3234124829c986f01741358c8891db0e1c08388ed19760e246568ca122a615c40808c369943229c08388ed197615c40768c85080a353c02e8c8900a20c3464b825f01ba0ae40ce87931e7d321645381070ae20e1c05d80ad026631f46428cad071232ec6618ca11a62074a695c5ab1d9132868a28d2b0a0532162b8813318fa229c0808387017602b40138019194207340e9831122960e1c3198c8499430e1c8a98571020204cc63e8c37986e32162368d7c986f45c431a48a78ae2229c61b8135026e328a61bc10700b631841c98da2914f32844538107186e39ec6514c37870e02fc0568455190a0ef42b888a7070e319461b803f00b631840768d3118ee0644828916e990b15c40808387017e02b40138019089e430c1b04c65817e02b480348a79942041c1c683931cd20e1c05f80ad004e00646dc88a70a7a0d8c1f386351df6115246cc3d708a1229e02f88a68d3b067c7a944599eee185a083cc6500be116408383871bea34c48a24459820e31941c3805f11b21a746428e4f073611647264c858d3a041c6428c649b1f437c1b04c85870e116410b8c8488b336e422c469d820e319402f88ed0d3935ee14682eb061523b64768d3189fe42b2695c2d91af5341674683971d45236605e8ed68d3b1a741cd83991d0d1a7674483971d3d116605f80ad085f140c22a410798ca15c402f81071bda10bc6f3845904a202f4056829c88b3)) (q (ReplayFast.packedGroup 6 0x3bb296fc1c720f92e9e1798930974b2e9425884b7174d454e05891529ddb44647768034a55f07ec9574bd98316061c0868bd8a5bb0a8c4744bc5892e2f1296dc22104794b6626c84a8a5af0d3c2384bd980ee00d25e7cbd917e612cc5e74bd9896212dc5ec51f5815602d48fa4c6980f631a296ac2f705e628d2969d2a31cad4b4653084b114c52db625884b316d94b3e05580b705314b3607281d2a59704340aa81889d333a6431b8e9ca593055425452c5818a4b12963c289043d3cce0608f32a58b02cc14c4efb80823bea961c1df045d31a6194803491e331a46b188f118a94b061028beca57f03b47a94d938912252a634cc7d18d204fc6c94c7d826604d463e52bd842e392a95dc58904494ae62128384a56f085c71452b585463b9a959c2a31cad4ac61dc83f49ddb130c0aa8eed242212b2776c4c3251612a41dd81551dd9054e0a984a8a55f3b2c95292aea52b182c95185ec95934a5456452af821a0ad2956c2f3154d4aae19392a4a5532e141798b3ea54f043401a52a5854a0a9c01a52a385524a8a3c7c05d0f1d3e9e0248fa69d633acc31b8eb0a5470aac01a444f8836113a5d7d2a312da125c5d752a3892212244b752319c7e0b846ee4ac9963a0bec56451fd89a24a2a8fcd1fd23f248c45f952a182aa12b294fc60d055617b294ecca51c864a6e10b8e108fc702343f1529981ae199602c8664a52f2c4417d8abca52b0bdc1798ab6a527130c0a984aca5231324870528f81ee17b2854c4cf21514a36267906ca517130c253418383a6060a944c0fb09051e3e02d82c688c31e3c23052878032009c02f8367074d4a162fb90e2a50717dc92b528187b618d293fc6090ad549f6241904108f949ee08387eea4f314542c552779c52397410b8cc2a4eb18fc0e384c90fbd49ce2fb8ec4a4e316dc8648616a31717c48c5476f866a1dba935c33d24d545ee39b917aa4df16dc923416d82da090278ec6030c763c72936c63b0fbd49ae19d8baca4d3133423652678a321632932c6090bda353e2938d4ea4c7475401a52618bf6495a92fc34b08e14976027836324b700cc0fe52598f1e47ba92bc5150b323b1a8d4d1a90a61495623883350a653b162cc8ec4a4a7013c80e52518b6e20ea927c177062949362d385991545467e2db8c02a3233df4220483b8b4e17c441d919ea243464491e443384ba10ca762c6111d8a4482925c73722412eae19e833b1755491616a92448e4f02a439384d6a4930b54770c5791dc1491e2cc828f1b364482840c08911d920ee890883b2101234e469858ca48b045c15a524380963fba920c5b70bad420628a85d7046a420491e52098e661b54904523f826a36728edd1db0b2e16742cc8a96a47b14542c64ee99dd2434a7ebcfd70bb5385670a821ea47720ec2ed4e25840a389291cc5190c0216d491bc2050a95284e7ab8362940f281c50952358be2467a8c2d1850a6548ce13d8f7aa46312545d944fd8be6122c27e522f851e2972916c6d51f0d47ee2d185b923f548ae24b9224a453181416a8622a44f0a2c2eb4fc78b6e3f1a912c4371ba30a2c6e852238b6e479a910c3ad066a0fd23afc28d0ebd487e16a8f18a43b481c0248188a43712dc5eb52198512175a90bc28b051e298a90ac62f0639484e2db85ff0c713f263998fc8a42310841dd520b8a42482a2e4c5c9241f09ec106520d86fa0ea2905c37d0b914826146830aa40f06140c480df012548162db85d4a40714844714ba5974a12cc5d75201a402166c2ce8a72a4032f542d48a8ea3fb47f48fc51ff89121234248896ea19b433430951fd8916123c5db51fb8516479a8fcc99712f2121c4c6511b80ea01ec05580b922351eae08387aa9c3f383470f8ca2a3ef14642da858c8d57133435551f583a6061a8f9c1850312037c0e951f186520eea8f7c5b708c147768ee859b0b3a165c53d51e1a3c216742cb8aa4a3db47b42cd859d14f947b655185a917cd47ae0e1831aa3d31494290913aa3cf43247b451e58b7217528c0c5ab2301478e39986d50615478661185a3154547768ee8be50b522a828efc4b509662832414c1b3105147762d085a314f1476e8ed85a30b3e2a528edcc170b4e2a828ecc045011d475e0988484a3ab182c29485eca3a7038404744fd85d613f28e8c46b066a438a8e7cec50c21393672691b0a39b2e3c25a89f8913717bc44d51cb8c1217b28ddc599237547268e48a110966289a8e4c4bb096a2f628e3d1c7096612d450449eb93d62dbc25d89ee93d712cc25a89eaa38f2f4425d8a1ea38b013c0258470a1c7166487190d28fab169c399473d8faa1cf28e1c5bf0bfa18e28e0c33d21b146fe2448af0a37b037c04751bb8b3a29928dcc4b70f0146de25889cca36b144c2fc8ec689fb06e427e416f829605ba8d9c60906fa11f2503c599140d46c628c85bf0b15284e50985a70b4a29e2509ca950b522f72503c59d0b3629d2502ca07236228142598a12a36312d425d8bc4940f12dc25884b9140d46be0238090a35b287425d8bcea357105c28351a99d8a185a8d3c3310a55469620b83baa34716943b751a1865a107c1dd519f8a2a16648cecee90a61447628a8599223938e671c847ea337105c22a5199836a06c44c751978c1215ca823d04713e14656249849712e1464e0da8914a10f421c27a51918e9a1ce4869518fa0ca) (ReplayFast.packedGroup 6 0x4e06248849717d54dfe8a28b96955f2abc56082fb16292abe17b82f3155d4cae99582f715630bcc558537da5aa28dc17d8a489bdf11d40f44d8d9bde31dc09e8d8ca5fb2afc17d8b129a8b04f40a181451a893d460698f5087bf0f7c8294925924a4bf29bdc60d0901054e26181529aff4dec6bf83c519b94dee1e483bf19b54de6608848b18010d9e02783669f1f032c7c74443877e110c2c4870b0dda0ec2221c3bf08854dde69d83f926eb00541b74ba7974e24ca9b9c2f326e30bdc5564d6b9ae2315c10b8d6aa6df083c1684c31828630c2956c2f725594db617682e513b14dae1c88389195d4da625c84bb17914d9e179882ca6cb1b0c1204d598b564d9261bcc371ab14d96265835925d14d8e1aa846aa6c318c48fa535f897a18d288ec5f122394d762d78ec88ad317a42f58568a6b716ac88d835325d14d6605b80b90b9d4d5e0ae81bca6ab16dc6d053538b56150298ac59b09761cca4edd31513ba12c44ed5315896a12e459b50838062420c98a84a693db2dec25a89eca39f473c8695351943a12c45134a15896a12c450a4d4387fe0fec19a83ad1a854d3e0708090a69b165c84b534b85de12d439953498b3e175a9a3c997086e260a872c59f21c94d1637487189fb33f647015343838e142a9a0c3eb1de54cfe2898fc4a67b035c83c4ee98b323ba299dc4890922265293fc60b05a148de93f919706fa161a300c601246d433628c85b521994a26944927ca67335e425352db85ce4b6a99bc2d90535436686c90a6a66b132c1ac846aa5d710a4975523ba47614ca999c05301aa0974054513d86460ec489e8340a663011c878532fa1861314026846aa65b03d4254433387720cca995cb1705f62b0a994c19301b619ba8a8c279046136de28380e70a1535762f984b90e65340e6ae815f02b6340a6aeccf902c636da6acccdf1ab205746b14d559aaa05746ae42bb8576176a18ec2b30639368e8a881450272368a993d327028a04e46ce5327a64e317a98bc3d7262d4c9e09d8c96a64b00b41b1532380720202990c0f11ea54c7e0f58230a63b15442f6531b8d4206fa98cc03900d14c5e20b91f0a62b06ac0ab531380e201bc6794f8183223e0409153118dce198a489ca21122606e44f9530f8c76143a813c0db204d4c360f28277041947ce8f981a503094c2e7f7930985460b4c02582b49f7f09d47df8ed2a06b0e3c81a51ab8652484231cc5d51a6249e2269c5bb09a618e2109c27b0425136e26d91ab094d4c1e24884b9212d110e2018442a60b18ec77253038c0a188a980c527070215ba97fc1171e314bee7368484924f12a425683312421249697d89270912249297eca891526122c49752fb892e124453f472389ae053c3458722a5f316dc8bd8cbea5ef16e441f873710471d6c41152458546491294ccb4105f62bc285ac5b721c649e41df85d4a13b0a8c1644d1b83fe0b2237ec2d31e31152e1748732878317bc17484bb21690ebe2db85f70bde14647b4846123ce36843b5877103420a14148874b0e8e192c84e8d1b0b1a15248f2840d00b20c94337854b0dfa0b7485a83c1075d45f628a873b0a61455e2db831b04fe479a8aad17d0b1543060278c68879f0f741e750878a8a39c2822c1a302ad3f7e2d7829a9cbf03747ef4e558d7a1bea729c55d2099393e208913e9c07102c192836e9c0303bc0c7814e99370e641e29044919f13ac0ca8da88ce700ec33948cb833e04aa460c4bf095122b632a806890d71814435482189661cca2a3c5471c1913ce25984f2901b208421b880c90fb0e3474a48578962122484342bba182184a08fc11f0575014645680508adb09fc18b405190ae232c02888cf020e21f42b688c10b72017464d915705b2384a64dc05d00b60b5c16348bf8f1a205e39b90e68adb017c02e85790ad9014642b88cb117e23042fc86130ed21e243b8864b0e8e1dac3a5805d00b645e42dc81a11b42014417d8817118f0b4c163405180a2231c2a5c5b90bf2165c68d85190b1a47948f3840d0a96076464d4da18516168c8f348bf9196017c02e88bf232d326e06e8432917f17dc083887d00ba017c2b68577117e167c2888ec690af232c42b828f1936017402f856d020e21f42bb88bf0b3e15e446791e70b6e231a64dc8cb10ae0a3c05680bd053e23047008e030406455446785850bf20e1c30987710ed2192c3c48e4f00be016c8bc85b91caa368464d85d9033a104409e92989c0723044658857051e02b405e829f00ba16e47014e4f851e017c72785451cbd380602f805d1cc2394c2a28e00a287131c8a1481d8bfa20727c1c4051f054bd609992f4a597130c965528d811a4a32936c4c724d949e62cc9278a47b166491e50d38b32434a756c3a11d593a360668e8ca5b312f496c52c989864b228b4c4bf08d5047e02a811ea05b04dc816500581c6401279fc5f122d135d602a8f3e87f301546ba43f787f218cc1fb52f583224afa83cc397007a01a2092c1391f060e447788125002a001483c52f380de31ba3eac5f10fa94bc62f88732a5df0a5c14a80c6a5db01341b052eb84ea43ca6b9cd73194604d46d151f580ee01d48fa52e980ea01ec1fe52e79a5e330a972c48325721202971c12d05994b862f480fe9103148c1a785408d23033c34847ad9102124c24b87ac91031ee424c888088b311641854eed8986)))) (q (q (q (ReplayFast.packedGroup 6 0x335416082110ab64c722e7cea51859153607c8ccb01d600bc9df91391e7a15342148ce11e6e0b849e3454da77e03ec2e7854d19c5173e2e793bea2734efc9e480f9199606649dd8ccf00ae01bc07d91d5006202a489c8ce12796101423b8cd8a79700c407d93bf01f2332c0cc806f23aa4eec6678057279202a40148023031a44e46708cdd1fca424a89cc407082233642b193a122714f260118029031a03249c980c7083a33729dfc0230052063467293bf01924e4c0638cdd083647fa9e3c23119a14efe67280f9199606649dd8ccf00ae01bc8ea80eb005e08c466882e127864efc05453c381f603e420a841319c23bf466c53bf9e7a05429ddd3952775159e2b085670bd94eee017820ca3ab47541378ce4a7530e4461651d5a3aa096c01793a9041d4756667826519a2096c01782309fab09b4672818d083a3f5282fc3d1185a13a4203939319c60e7c66b907903422ed6327872109ad11ee02984e9080e4e4c39341e59bde338466f8ce503ca3344134807108124e4c5da8e5319ae30b402981e908f6332485e819f1e4e41e25dacce519a2107c1bd8cdb0b1230b4274839b20ce2ed276ac1951da90aa615491d48f0b1024209840f19ba336466d807b0ecd1a160ce81390d0a1e14327867b1f411e169c9878500d11a160ce80552726000c004800502461a1433f910b0de6150c3b08cd90aca3394204826f1e91088e0d0819319c2333407282228d6f015c66880710c9e194c37a8f7719c23354111c193199a063418684d903a5005e32786e90ca20e1c1d083a319b2335c66f8321277633440ec801701d6088c13a8ce5082615141b84223a776334432a86a10c9e1adc0c6904f20be3b5c1828233199a088c0a2819319964e740dd53bb84e24f0a95dd10919993d6613a8f589f130c84209838b0a860dc43798657007a41a46668f89199e404c849d38f19a53e2601e832108260e2c2a183710de6195c7a280591f12334c06a8069217a0b049869387273233427c4c38b007a41a47c48ccca0d3034c0a28068a02703a40c68cd521ea0c347a3c253202538ee0d0841304d201c47a390690a8a38ea834c07104d2104c02c93930cde1bcc8494f4780b24e4c33786f30722150c1b948b587123d1a113c273053a08cc21088b519b63ee43758f4b048e334413485890c920bf41134f8184d24aea45ac543116a38ee8858cce916b150c2a288b519c90fe61fc836e9bdb333c6dfc55d19c51aa63238db8831b30b40c686a919ba1e161cd8cde86eb41e466b418d99be0dd466786a919ba06342038ce1035a332415c81a7199a06ac71d939309e204ec3c28f80831b06346164785815e03041828309053e334a0c6d3c7199a1aa466e939306ea333c0c6806f0006003466581a9199204e46df9068831b338c1ba8ccf04d6030c3c28cd91bda33942aa904d19ae1aa466e939306ea333c02b818d1e92194c9df90789bdb1aa466e93930f0a33641ba8ccf00ae06349dd826d1e92194c83c806919ae00dc193839f0a7a37b47f353c78d5233749c98375199e06340d281a3185a33246658e3b00de09ac15c8d75042e33549dd8cd31cf633929c9c0d718591e161ba8ccf0f0a3324135818d0352332c03786a919ba069466680db00ae30b41c884051e923d1406180c1272540ce1c49032a7270dcc781854327253ed67da8cd08f0b1aa466e8785199a101406d93c5824a30b23c2c6a919ba10141ba8ccf034630b466580d70f091aa66168ce306ea333c0c680c104d61aa466481a9035a06946658ce1199a01bc06993bf278e334c9e493cb0d364f129e5c375199e015c0c690fd0dea336c20a841119ca33641d0832d19dd4f26182904ea78f0dd485853c5837e13ac66f46a9a77e0dd466782b9031a04a41ba8ccf0572063406180c10d063bc4323821719a6335482f8ed7048e333466880d300e207646dc86a90a863b4c67253c3848e417a9e0c0d518593e962ae820e86eb0dd461693bb1f4a33929dec41319c90dd6060910719c6155c67293bd19c6155c672855d19b2104c6168f2319b233942a1818d056e04a434286f306e60dd40328011002a09bc6ba4fa59f4a338a9dfccdf217a05140d28ccca7774eec09c93bd999206b48ff53bb999a069c8ff53b98726337a9dbc24705394ed615b820ca76709841378cd319ca03a420e8fd2a763108467053af81ca3fc29d6c40306460ec289fc4050e1a3d1489f514f833a015415c800f1e9219143538013040d003e006800f229d3bbe12d8273199e076415c82070d023bba9d5cce501621024209841519ba3364670837d09b23b629d4c55719c54e8e0748cdd080a101c9d18cd8a74f04e49d2c13119914e8e23b8ce09dab101c76a53a199ba4e7e1d08ce2a73b05640ab539b8326098437a539980e2099c7a44fd584be09946698fd519a123be7ab88eea72f33541608cc8a727173c67251099efe1d561868cd48e534e3c66781dd01ba1d547a28729082601649c98543221a3344884819d199208449cac2c119a94e4e1c8939188260dca9c7c21718594e262529388a71b3d141b95387a70e3334800938b81f24e260cc8ccaa70f063c7368ccaa3ff18dc670508b84a23e9a7cdceef1f36422a2a6c5530a9947e61cf8cee975f2ebc65683911d252ebe1c4838d197526168fc8baf23fe12642498984a70b3c649c1c04b0235) (ReplayFast.packedGroup 6 0x338c0f28fa4915b1a140c690a48efb0634212877d04e61a14852477d884a334c23b8def199242f4838864f0cf6084415b819d02511aa67a8939d19951a3e09c93968d0b1a1470d468ba0823382342c0e5199a03a466e868399aa0adc1608685199119be2098263278219bc66880710cce1a0666f83931bc20b0466490bd033a4dda337d10d0ccd172e6688193273115962aa85ca802f1594616801719a6338c20e90b101623e8a2b2c01719a6338c20e818d0cce0dd613d85572149085619391f8802f338c20e80e904ea41cc00b845102a207a666a80e9209e414c2d7829c802f155c6678c2d070e0e8c66f8cd7007a335473d8ccd01a6005c834415188a2131c22a412b8eaa3332031c19521f900ae0748f58801f30b4007806319a6017c66c840b19b6335405e80ad08020a741298e8b1da20f64229400f8056063400782751fc900ae003802b003600b403d8cdb19c6102c66c8555074244ea031c05d2161003e6168cd3042e333c09582b7199a0c24616800f014e018c3068ccb1f4207a434186d1201e4f1a095cc2d001e391a031c4a519b6102c66c85651bde083a007c27b2161001e0038cd902a2332c0078411081633842528cda801f05446658063199247540758023005206340078ce102561a0467283750852031c10a8cdd21563fd46668cd3185a04e427c42158d0233943378ccf001e33840118029042a33349759092842b04ac0078ce1042a001c66c8063278a3322340c12b001e33840318cc90cde333c10a91d5000e1a2c66c412b8cde333c0038cd900c633248ea812b0d023394345c545229d04ae062866f199e001c66c8063199203ac04d939327823374669868f04ea09c40958ce519a21a0c2a286a88d0319bc667806319924754075827919a2067415c8fda8cdf19bc0a88ccb01fa1824340466f8cde09dc668807123aa09cc66993c100c633240ce80eb005e3a92337c031003a008c014802f041a083c33792948d0317b4337c55119c508560118029031a03249c980c708363372007c00f199e00bc33786812782334c13982150a86083a340c0eb00c6332433788cb0cfe003c667819f00aa4754322939919a209dc1ba466f801e333c15b8063000e13440178fbb0421003e0318cc905724e3c669800719b219bc67285450d02018c664819f23aa03ac10a800f0c891a060318cc901d609c466882b90d02232a337d38f19a6018c664819f23aa03ac13a93c91f860dd60178071278d05461ba815119a50dd61ba8ce500c63324037800719b247540118029031a09d49e4866f018e03940748c2d199a337409c840518dd19be1ba8ce500c633240cb806f000e336402a91d50802108c20e866f19b63374379832527520dba0a8c1510ccf4e3c667437582a2333c8498375000e33640a88ccf0a8a018c66482711dde33421bac00719b20544667854500c633241ba82b904290dd60318cc902a2333c15c83748a9b3ee466d4375800e199c66c4215800e33640318cc901d6008c014818d01924e4c0638cdd0836105c670877d19b505460178151042a4f046328cd2842b052c0a88215005e15341ba4215800e3364031802f0826339413d8215055603fa0a8c06302964b84017815127264f0466e8cd31ee609cc82782ab059630b418680d319990546671855702a2001c66c8ce50ccf104c1bac063199201bc0cb80eb23aa19120a8c00719b2339420980631992065c037805523aa03ac15b8efd19a64f04986866719a21a2c1708150824f03f42b3400780c6332400381271b7e0dd2347c063199200a40c688ac86eb00c41ba83850d1e4e82456c0e91fa6049a347c063199206740188063185a42f49c98cc901d63d4c3478ef108121954672907919ae47e4671468f80620dd41c2838700c633248ea80eb0d1e3d4c69d8ef1000622b2347c06321790dd600382b700c6332401780c5042a049e15c8cce800f018c66491d501d6001c2008425083e10646708cdb19ba067c03993930c89001e616800719a600c41ba8385042e37b2003c00719ba00c41ba8385004600a40c6868f01d21d9c7ac93aa800f00c41ba83850a86018c8ea939319be30b48098127217a0e6c66986831de23cdc3238655199e01a40038206a027018c0938ef1217a195483890b086eb018c8098ef10caa30b41ba8ccf1e6e334c9cf8cdd217a41c69e0907919ae394c6714f37805e063434782731e6d0dd661690131de2195410b837519a6027c347437580c6338c1d0839f217a0dd466e412780c6332407590bd024d404e0318cc901d641c2347c063199201548ea80eb0062404c1398271199e33440ce80710d1e3d249c98cdd273e0e142a190710d031a046dc501380c633248ea80eb0062008c014818d018e03240728c2d199a04e40c881231aea3bc403780030caa332c03480fd070e3ae46714f378f0a33942b2820e9dfb09cc01793b49d4b19142a6c2b70421018e2a6806319ca09ec66782752125018e9c5854d01f2332c03780fb23aa3a9466982731e6e018c6168ce31dfa156466c4efd999e015c20986672726034c66e90131999018e79b854d1d4a334c1398ccf00ae03e4665827119a20b849c5806f23aa4f0c3338efd19b21514616806312a13bf607c80fb1dfa47fa79bc0f9199615347528cd304e23344170938b01d61a2c0a84ea5a71e333c01780fb19c6)) (q (ReplayFast.packedGroup 6 0xe442028f031c060dcc6728cdb0a8636ec66882650cca065434541e7802e02c47bd403799be005c61681e5006e333c34286090c9e039466680e919ba032405680ab000e051483c8cd71ed6077416288ee806f1c64327801703ca039466680e919ba03246168ce319aa337c1cd814509e241a483c849b006e335c22d8d830a7a33447f3826519b21014111866483cb334c3338007031a4e540984151882e153200bc0170cce005c9e08c2d00a6001c02e8151016e096c13d827719ca334403881e719ba10242e981e919b2338c0ee87290412150c2ad85c50c6e162466a8ce119b607949c488b519ad082661680172782054412d827b19ca09dc66881e719ba07a466c840900e21a0466a41e983d2079c66e815104ee334413d8ce5018a30b46718e530aba335c1e8876719b507a60a8825b04ee33440ee81e719ba01c405b805d000e338c66a822719b207a4104855b03c9089e616855d08f61df467041e983ce0dac1d241e782a209ec6728017185a079c6718cd507420e8c66c8cdf19ae3e2433741e799c607a466c855d20aa0cbc6f08e5703ce3352104c05d000e33540ee8de1058607920f4cc2d03d2054413d8ce5002e19bc66a41e982a209ec67280b700ba156c1048c2d000e33540f28cd71f12337a0f2c2ad11dd054667191070ab6154466a8e4702570af42f64017985a334c671812b002e33740a88ccf04e615740f24151802e3374669812b00be06340a881e90812100c6728cdb04ea01ec06341e999a60dec6f68cd104ca005c66e9393185a014c0f480711e921a9c6dc82b7000e063415c93a483d333541118cd282a337b466881d904ca30b400b8cdd2726334c0958053018a1004212841f084e338466d8ce5034201c433686bd18dd005e669818d19c604ac20c81e9199e005c1d0845502a23ab47ef829b21c207dc2c341e984e61574852401799c604ac20c83a1002e33940c6805f0cd2334413481511d5a0ef41bd81d908860f6c1f48cdb19ae103c2c4832307621be437d86a70d7a08a46dc412b86f6338c66c822706ea005c67283b5025611440a885cb03d20ef42098c2d04e2334422183db07d2336c66b8589071a0ec437b83708b970c941908cdb0a9a335a095c3a319ae0c8461683a319ae00f466f838708260dc43798657025510a6228815108aa16bc84443b58d1e338c1ba822719b230b41da8cdb0a9a335c1c68cd919c6089c1ba83b519b6153466b8321002e3394209837b185a014c1b88f4508520a7c666827101a6172a2a6c3a311b110a61ba818d1e8e0a6a1daccd906ea005c672841306f60c941da83710dd63d2c14f829b04e208cc66881d91f010ed69dc8c2c86eb089c66c837b031a33742148cdb06ea334403c86691fa6333c02d8cc9185a0674135864886eb33641bd8c2d19ba10a466d8fb90de2191c1ba8ccf04ca36e42a68649056e4e1c664437599b20dec6168cdd0852336c7dc86eb0dda089c671818d06ea0ed4672468f9ef2333a214ccd919ba101461683912726089c1bd805308521a3c6688cd504464e349cc468f831a37943344429844e063403d8fd3199e33641bd842919ca09d4063805b19923ed42a6c405185a4e4c0298cd504460ae49cc86a71b7110a62028c2d07224e4c1bd8053000e06341368cd5061a33340c98dbf19a21adc9cc8f450d4e0dc43bf8009056e4e9c034422799b203143db829f1f9610041bd8c2d044e333c3aa8ccd01a61a3c66e88b319ca10a4211854d19c2336c7a280731eed22ce616826d19aa091c66882231c761924632468f985a1d5466680d30802031405f80b900a6063400b8fe5082e3f546728ce119b606540398f491e8a44122a6cc2d002e108c2a68cdc844f0dec20080c519c6442c2ab8ce5044e33747b592bb185a034c347907b19ae0e8c1f3844d098a14f41af4227818a30b41138ce11c76334498691090d0633323dbc0c5053a094c062829f0887414c66a437b9c36333c2a18ce306f63f84672854519b2110c1e887b719ba3ab476684190536054483647b786f64144671837b1fc2339470d8ccf0a8a33642a1844307a2336c6168cd10ece335c82680c5053d1d9e2c4842b081e00f41cb8d7f227a14b42c04443870e386c6678ce306f63f84672826d031a017c1d0839f19ba335c22186690ece3344670807108f51d9e0c6805f0cd230b401e8cdd2726386c667840908ee42f435b80688887109420f8ce119b601cc23d437b9c36333c2a18ce3185a0dec81e829d19ca031412d82710a8a334466c904d19ae00f43b38581070a0f4418f8cdb0886337475681510b560ff2221c40f185a4e4c1cb88b308851d9e6718c2d070e0e8466e8cdf2726102435b812ba0d204aa1bdce1b199e338c6168053031a0a543b38cdd272639ec7458cd900be0e7c66b803d06f63344038826503b211ec6708425018e01dc03d8ccb19b611dc20183230f6e332223dccdf185a068423d437b80be06341bd86689d17386c66785431d1539ee70d8ccf052a150c73d8cd91d1715142e38ce49cf7150c0c68e7b084a47fc2138ce49cf7017c73d80c68ecf150c671818d002e33942a28cd908321d9c1d08e7b805a0e1270dc543221537b66698dbf84e24eda637c29d04663e02632d3b119b5232e202819102760e3c465801126ed232e09d838f03220fe2456c405071240520f2c8ad084e) (ReplayFast.packedGroup 6 0x36dc0e5850a9e073c0c8614f5181fe353a4f6c9ed05e6276a4f6c9ed097212c44f74bc589222f127a7cc130916300a4c9c98f0b32264a7a5cbeb0b322fba7a3d16f17153cde0dc81b113b91ede3db84a69e632bf42cc8b06934b2e542cc8b9e9337266c4ce85991349266e2cf859713353c4e13582671bf9334e6698b8b144606c44c94995932a259c0da89169e1f2424783c9e9037227fa3dbc7b709513c0e96c84d9231d3bf62f4931e9def41142844cd7831e335a777c5a32431317625f8c5c98df169463748478bfa211a333c03d0ccd232e06d88ca9d9b0ee48414ec18b3a4b6a75bc0712665136e25e84da9cbf102472f4ead8b5642a2348c1990d213a962058f309d430efc9d649d781d2275a630c63f18c13a7e20290329d1716bc7854e8984963c3a743c0e9207d39ee265925e9ca7032c98c4e3b8c124c021e7c417079d38060ad8e009c3718ec8a14ded897e129a2adc17d0ab537ae03693129ba3038c9a04d8da016161a642c60d1909360e076902c9aff16a49124d738b4637426a5c5a3245531f609b8c7c99cb130495847df898e1f7a671c4b3214533862cc912099bf148c8f44cdd864e11c266dc39d204533660258f1299af03349ab4cb3832e4c82653c4c70a1e18bc1fa4baf846e4c8a46cc41711b109e613c822c844f089c5d78393071e0e2c6554227844e329c1cc83951965329e743839b194d089e1138e8899ab131c2d5844b06a60fd2669ccd3036606e44fa4cd3a3262592668c4b3067a122486c4457892e115c78d43e787ce414a403c579100d333e2d9846086f716841bd4ccd8372122c8b6447b8b4211ea665c8bf22f133268648612998313247834c6f896e4702365c1030d9531962d187d898c313249a14c5da2d24c5c2534c4d8b7230b6289860098430bbc2d18642844f089c74f4bb18aea1f3a5d5c59724e12e9e5d38c210b7e308a5d3c5b70b72307a4ebc41d08a922d67738130916716642d38a68908f1464423415389c6054a03fc2ef00fe12ec760824487630a2c1d8487f8b3e16dc8bd90d28d7301c435c47e389b24b6483383290f6f41bc75b4785890603cc93e477f851e390a3bec2d9049d1d9e25a89b48eab1d743a286008e53010419f931101051c6e24b86168e3316fc93346fb97562ec419c8bcc824b101409246f9832206f2378d37b1aa204b486a46eb8dd626bc17289ac8dd70bac17389d68d7b0bbc1768a628d6f0bbc1748a5a8d53017c955401f803e00bc08d468f816240ea345c113021a353a342c04d20611a0e9098f4f21a5029e2db923c813f126c38c871b0dd21a7c1b780a7013e06f2340c41109d60dbc9a2849a8cdf1bac328836f013e01a2085c45f0215199e1cc88cf1eaa41a2332c0ef0ce5191e02580470311080e11082028b9f106423f45cb85464b7493145c5a67212b22adc0df0aaf0114048454da54a17b223dc4351fad110e2cf9074884f00cc117441f8912425a1dac02f003a07f21d8c5a30b72366c710437b886e17521bac33d0f310d6e1ad916686e718c41ff43718546431c0fa812d00690b1671982e11ba90b0e1be9146857b0a8c169831706323fcc16442778c5e0c5a0eac44b03a909ce6b982731a96050c6304273827a04dc626426992f625f424489828453330431b8cc4844f2ebc1cb8cb48447068c0e6420f81d23b62104cda31b19080e2cb91f684030cd41d6928c83d30bac3ea41e7a6a212e425a8bf283cb18c431783f507fa038c047418d8b5e1f8a09cc40703421bd2095cba705ee048e17d8944806f0f7487880212349005e06d904a802716bc007c4c107fd001e003800f04d6333a007c00f199a001c00b80ab185a063413093b319a633743418f6a801f005c0728cd304c2001e0098007001e336400b80b3016206343c28ce519c615547694013800e004c2e7400f806e332400b84050826104466e90ab19ca003c670401383ba005c058820f19c637ac2ab93bd19b1001e01b8cc9002e03240598c2d00a606740918cd301d2039466e8ccd0272001c66782b90026338a003c12319a6001c7b54123800e30b410b812303ba333a091c017016230b410b820d199d001e0918ccf000e01c46688ce3221a33542a8860b0255001e15b80371992067400b80c9016230b402986f51e921a6c7a2867f000e079466b8ce31bd6441c66c85431159001e01b8cc9033a005c6168007031a337485580e9199a334c77b83090d51079600b80ad0156001c66a82bd058607744774123856e00dc664819d002e03240598c2d00a6079410b8ce319a603a466e801382461bd47a48d750c9e1a9c002801320f201a41038cd70722150c8268cd88247005c0748cdd006e33240648c2d00e2003466881231b063bc466b865520f1079601b8cc9002e30b409c8ccd01ca3a8201bc017185a07940728ccd006e051466f403783ce333c0f48037002e07940728ccd019230b4029819304d61bd40388f8519a107a600b93a303c9079e9ca81e5002e30b40f48ccf0d0a18240f341e9802e07940728ccd03d2336423b8ce1032a03a466e840719be13c4616839b18ba00dc0648053040608241be8acf10fe0802104caf302d6080610086f48407005c0f280e5199a03a466e81e919b2337c23b8ce1006e032461680530a86417c66d820300c507a601b86e9002e07940728ccd01d233740648c2d000e))) (q (q (ReplayFast.packedGroup 6 0x94257879100a20174628805f092e1c6c3b9873109ea06bc02884970531017e2fb84af00a212fc26087b30f5e0db48b5872e80bb31442fb8025095e18c43c880510266017418c8051017602b40d781cd10ae13343d9405d892e1c6c3b9873110c20c62012c02500ba4d8c6af857e80bb00943c880bf015a017c1d383a906a2114a013c0bf004e16bc1dd402587f206bc3c880510b8200943d9805d023e151c3ce405d8bee215a012c13300ba016c012883305f6231c40840258f2201442e0849702660fe40d7805f00b6006401284b100c217dc38d88570ee6134439884f7023e12a424290650bd20ad4188863508b2203208fc4d1177501863c88051096217041fc81af0bf6215c3c880510b82125c1fc81af1d761dcc39884f7080e1da436487710e8e1acc26885fb00be016c17d82ff0c6e1e542428609107a08143008f8b0436178c28d851d01ba018408f45c1826621242e082d305f620922e0c5c10f1e20922e0c2fb10910fe644b83f88a8f0bec3d143f98f22016c85684d122b618241fc82090f8a1ecc3de836d0a8d0fe63c890ad22b618242fa84d100a20e1c02f805d116e1f143d9879d0f7a4534258836d11120bfc2e0830110ce387464483f90e5d22de3c880510532125c24588b8912f04cc169878e912718fc9af485f8bee3dc23c8c4d9215911662d790028533016c15988f083a70a3c9a441338266413444b8791017a016c14c81d3056623c47bf84ff051e224c22c857911ce4594795445983a6225c09982b300b6413447880bd1efe13fc22c885f0afd224e82681d3112e0acc05e805b11e23dfc27f805d18fe085c09a8d6889ff016c64b829fa47e35ba0e9c29f209a225c05e805b05663dfc0e984ff0ff7050c09e8d4889ff016c8ae41d3a09a225c09982990566351c0e980bb015a0a7c0e584c90f220a3c27f88fb0af20b548b044ff8f220a3c826849108da22da22cc79105120a3c0fb87fa853f413444b805b05663e2481f41d3a09a1e4405d80ad00a2074c0dc8459053e40fa22cd04d017602b40e9805b09fd0a6682680bb015a016c14c81d308b213fe14f88f088b30144826915b092e18148c642999bca0a6482681070f2202ec056805f00b6009c00c8459112631d40e584c9111e0a3c62f8c93026e312c856817d09fe140461a8c950c6a4d7437085ad06c6324263ac459209a041c3c8805b111e0a3c9938c749127116408387911126325a22cd04d112e116463f81351b160acc6b74d8b912e017410b82b31ad131fe02e805b215e367222cc1070f221164449c28f111d1166826813d0286225c02d82b31a910a668268791017a02b402d829924f60a24993845918ea362c09e8de888b311cc44b82b308b111ce00c802503f9116605d80ad0396132405680bd0532016c826879124f60a2499382eb0266041c29e853b08e64a4480d889309221162099d04d112e02f4056805d02660a641598d6b20a204cc3c8828f05121fea14fc2b3112d04ce8268897020e02f4056805f00ba0a7c82f9063111e0acc6b59071026631fc28183a88267016c099813f18d541c68268791017602b402e805103a606e463f50638f220a3c02e80bd015a0a7c8268897056641446b5505f8c6616b42d788970566041c3c8905f051e223c2369286a0bf02f4056829f00ba35ac826905180b6326409a8d9ea09b1e4417987a2a09716d47775045880a0dba27ec4b109f940fe02d8d4518b604dc6234f2b80ba457c644486780be017402d88671b313a8e2fc85970b6a332204dc09b00d136ae7958cb299a316946684897912e1e4402e805b058e0bdc3ce4ccf832a06f22a3c05f00ba151c737489780b6225c1044bbb80be016c8674897817602b40e981cb112e227e0bb92d8912f016c1394877913e225c43b43f981ae0fe2435c5992495219e2a28daa8f23219c02f805b215a321c268915b0f2221aa42fc05d00b60b6c151927e8f232eec3c8885e9777017c02e8ccf232d21f617382e9138115be5dd8cbd10fa3a8a2b4c5eb0bd215bc9198568a077013c8314cb785ce0ba44d84bbb97764dac65b49c3946a0bbc4e1503386a64d4a816c57b06aa1874318846aa047179c2f248a18b4222823dfc7bf24f13b0603b910e8d8f1b1c76043f9a6ee00441fc4cfd80da01cc67e406389da018a80ac5891d41404e3068482a01f0a241478aa49efb17c42f98bf8810b100c1e184411efa0212805c07100da01cc68b4d0981a2036c6844ff3898a11ca7f3c2fb16353f961ec92809fc710242e984469b6f12f431d860509b236dc24043f187e23bca7edc5f9219908960ec826504493f5e8c191a1094d3f562bd93029fa730346074fcb99420b227e1c4230775394603c8e5080c7100c06d80631fa13eee05780c308a93dee7bd8ee28afb15f473f4a11a35a12e425b8a1099cb0d146724ea580e209747a44c4181d2115237bcea50dee380a1fdc3fb18820fd27dccfb917c216a454c4fb98b4e169453e4fb5a49a2a642ce8c189f4b17c42cf854a9dd317c477445db886e176a7d1c01b26493e8628c860093fb124424c89fc9f1335140a0813b8276310a7c2c5b70b2e44a27bdd2b9190d36de28581a51b6d3d667ac869e9ef3013c29e8fe6938b27147f14f7780de1034393469182be1a427acc67f1965271617982fb1389191620786448cb30f0c20186589b6f) (ReplayFast.packedGroup 6 0xb9452a4c4b9a4631425e8cb8709622df249dc93b09222b9247dc8fb18962f42733d1a1262e0e9a6a8cb7f0922258a4f0d369142d0eae1d58d5113e126ee4f089bb05d229524f0c2ef05ce2782732caf309122ba2592d381164939461738b129c3b18241be878508d9048e091893295b32b6456d84b715c937a657a84b115d52b6625984b115b137960a992c923ad368e013851b056927264e484b509762b6a693c9390972240a4e5cd2715ca12d44e54d9da13624da6c5c2fb162122ce45991bb172535be15a83b5270527264e484b3139928568ef8a2291df23bc56c84bb139523be25c84b713910b0e30482c2812f28544778bea812b025404b4d5f8a4218249978703069e1532570c5c521bd274e57084bb13a535461778a6496372c6c17282eb14b12c6e53582e71635353e2d58f0a9a9729141738ab49a932e3457b82f1168d351e25c84b7141d349e25c91b69a470b941758a5299b31f142844cd1869a4d4a64ad28f02352f4e023804b031527ee5e989fa8a4b395c29285f48b5b16b48444aa7a0ce46845534bd38b2e168c54d4bc997922f4c25b8bec9927324c5f884b31799324e258921a93174cec5f88497131531fe862811118c131d6072829c93f730742ce8a9c9323244c0d881b5132126c64d885a913f531be8d7825898d33c3c4f48f87136131861fc852325652f6e2918f7a8b1b281c5ed8a7517ba16fc28c858d04422cba1d5c2eb05da26e204bc0970755317e25b8a0a98a329941738b14979312c42598bc8962f299c1738b1685270a4c94f4b25931e12244c348218b4a2082375c6eb164a0ba41778a48918300cc01081fc8843230421085c4989712dc5f54c218c162f6615182d326160b222e2c4bf0b892f1e176931497770bac5284bb9a4860ad2525c11914952c9617686ea963f009c0c544858ac21212586c2e716a92b5616992fe959b4e140969012954f13646a8407f8b5201fa525c111006927fe0aa80fe91f712cc2588bc691df285425c8a1e91cf271c25d8aca918f0bb46ae48b981ea046a1e3c3c7024122de2db837a8d971244365488f83ea00d2445c3350e05221e17787d490e3136424044c7898e143a433c59922f9215e17387d48fdf219c3f782fb11151fbe443888b10e2215c5688849126a1fbc24b8acf098a223a3f7cad50b3e17dc4e38617212e12fc3b584bb0fde42243a58acb0b5e28e45698221014d225e3208ec8911721c442b8b23164e167c4458849128e125c3ec8b21095e223e31f8f0291172a9c2fd8b231d8a2c92438c87105f6215c43885fb1646251c445849716421c0c19a90e31649222e443887110ae251c7b487730e621dac3a589d91646222c5908f1b09a218dc6f683ad24f22c92445c5fb0e060cd48e78b24911318fc7ae48879e1a215a438c8571e1a21c2441c5b3246d215e42b886690ef1364630485790ee215c17d886090af215c30b876b0e6e0bec65f8ad290ef2c8c58f88770c2e1dac39b8cbf164921de248894690e32a9c17489c690cf2b5c17d8b2890c32b34248893490af0bec5684849a55a2ae4956883d85f62c32419c1eb045d20962f88fc4902312d468047358e6a1d0491e480d866a4392405ca031212125c4ff47ef938e12d456747d383de00d217fd36d05fe2c323e2c0b30186072a12ac18b009209523dec7bd0f8a0f0c1df8d228f8b39941e48d248f7b349c73a83c51ccd1ece878850e8f5f045c861406180c22c341758a4a8f5739b48f947a39cda36c200cc0191ca11e7600c8ec08f3300647a84795803233621b8c01906e11e4600c8d4e8f1f0064932468b80321a2a378c0190de1153600c854c8b9700642e5473f80323d0239ec01911dd1c6e00c90c08057006401546c980324a52363c019214119a600c92ee8c2b006497545f580323bb22e0c01918d1151e00c92d28a5f00645ec451d80324aba28dc019254913fe00c92a286af00641ab44f5803219a2239c01921e5116600c908487ff00647fa43f980323b2a063c019018d00d600c803486db0bb40d8830a820f0cf44b5405d97862eb402e8107176d0bfe17282e913d10a66315821b867a02fc2ee85df0e7a14ba099c5af0fe9047e25b833d19a217742ef873d0f31041e21b8e92817f31bc85340bb817632fa05ec59f22f902ee363873e815b3e6412c406185ce0b9452e405f81c6114202ecbb324d62ee202dc4bf124d01461a58f1e804f006408992a6803304cc00c82d90266206c00c40258b563af2011ce6f1c1a15147404019804646340118133004a041c44b880b0bf6006480d84911d761db402d80510c7e223c01387d3099218d402e85af0b5a222c43b90e31105009e099863f0bde12e483384bd184218d401387ee80b700940118019203612440838897101612c475d87730e62016c85684d109ea06bc14c8da28033008c012810700be0144030927b00ba125c05f80bd015a00644478455053a11cc6a5828b10e2132c1ac83ff011e045c27f406183ee008c01281071106017c44b880b00a218543b587370bf6223c2c3859f1d8e439c2889025110d017e0838023112e202c2fd81330c7e131431a805d211e16bc441888b10e214542b8405d8b2a041c0118897101617ec93d888f051633242db888a804b1eac011c0250f22014405d80ad00b6008c00c805d0f8a12fc26188b9039a046c24588f080bb)) (q (ReplayFast.packedGroup 6 0x259a485c95d0912257a249c1f7092627ac2fd86130ed61cdc3818909866a434c691449383ee27ac0f885fb00c227dc485849305da24246ad8599232a264a484c4af23a2263a249c90f09262422485c5fb0c261dac2f78f211472242c1768d01262a25f2485cf211472243c48584b313e127de483895f12c212d42cc89f18bf6404c68049eb85ee27ac4fb806093d70bdc0fb8061093241c42fd81f113d61d3c309876b0e6e17bc4f893150e063c8419a90d316e127c63a786130ed61cdc1748703066a434c58a474f8e9e27c24f5c061092e12444f582f716f527ae17b8061092e12640f885fb16c23c844f58b6f0b36400c6804a398b32166c4bf41f185ee018451c8f0d207e17ec7b487710e8e495c4b081f11aa248e44b34a3980c23c344fbc491252d26be2cd87d892cb4d8c5b0474f9116438a030c0610e9e3d8a4a0c96505e2254a3f6ce7b05691d3e17b806105f62c62030c0610e9e24cc3f689408e9f1d3c030860f05b626bc14d89f714720a247204a39948a0a3c3bf8ea3148215dc6f28a3893ef49cc55749af8e9e018451b9355158d1d3e0fb874f00c23cc44d787ed15f926be28a91a88fdb0a3c5d5474f80c249cc0fb8ac080c301846a482f71e16259a030c2f70e9e165c0308ec50bf618443b58d490fda1bac4d78d5d1e051fb62fd86110ee21d1c30782db13ee42a491c908326aa1fb46af49afa6aa26ba4fbc29b0b2e17ec30887750dba1dc43a3876b0bde073c91c89f718d24d5452e4c6998d226bc4f7843b1ae527de4fb8f6d0aee390c6f8828b0366298a7b6cb892696299a4fbc9af13e60a2c2bb8e428e9f0bdc3a748cd8a42472a3eec8cd211a1f723a7c0611a921d3c76285fb13ee3db48498b8d1ef6183c16d90a921562da2854c4c526c5429e0d88a249e174d5448f406180c204aa6f2c067191d018617b80611d8a17ec30887710e8e183c16d8d4905363f9c91c8f0b21064d54304860f05b61fb428e83811bc9420e14d858514ce0a2c7214f0ba15239041458a669a9307dc7624061a14e3b1430782db00c207dc14d8d49051e39026a4cb1b1a9101868538ec50bf618443b887470c1e0b6c0fb9083247201849a684af23ea1474018932b162f1824785406185b62c5c85480612157019c65150a98aee07cc760508397062c6c84141f18aee07c2853cec5214b183c16d90a0a147161473f50a18d5644941a7851ca1370bec5a74ec5955e17ec7624847840a211a52eca6314ba06cc63bc06718ed425e21e85c1031940ee08b903b0d55424e25a889aa10b2f2c2598bee817f2d3405f8b309edb16742cb8a6a9a9317ec6a48f6d083e16741788a58a10729ac6a4859d083d41e65308b8316fe080c588507585ca0bac526468f94be0b9c58744598d1e1162839cd85198604fc6fd50478b3a4d2a512c9f70372289252bca572332411c5c34c9b8196326a5edc52117b541c630787ee890b179c242411f8912047a7f1c0dd1fc52ebe0658bae9fb7165c7ed503581b640d2092c0d302490ebe2cb83aea0c715dc90542c38aee0b0a660c63f1981408e2bd90229d9b13047664cd18a46334267ec06f19f93df62f78f7c8c73167c31c441f8962107a82fc59722a9326e0208c9a8e47066c391410b8086042a332c1430cc9414606c939a802f065400b5035880a40d2826c59f25f119ce0a186729e633cc42cf859715f53d1e669859914ae46648238f4694af27c448881b9143d26f64de82ef05ce278a4d5c2e9135526f652b82e91379247617582e5123940fe81f8491091a256281fc95d09322d7a812d02514c20b9c588502585d60b945275013a0260bb41728904a037241c177891e8d7b1af44f75013920e0ba44a2500393de0ba45894a69a00629a41738b18a0070bac1728a569feb3fd458c82e913e93fd617682e513c515ce30485eb0ae6146a7e2d067234237922e2c135025510862e283bb01860da42104ecb9ed202f43b8497b86760ce44bd4a1383ea284a75dcecb0e052bb675d8aec9f332bdc17d8b469f132bdc2588aec9ef7259c5c1930713ed231e5ca8bf7118e28aa7b6cb8315da0bc459e4f5d826a36c22b9c3810ae53d6e5f784b514313d4615992549e831aa43c74e7b9cf60d6a795cae709622bc2787ca8b09622a02785c38124f90d6e1528a4b06b6146a3bccddd1b0a37ec3bc8cc29e070bdc6c548238b6e208a776c9d109722baa4bec4b512f928568ef8a1509762f52765c3471496430a53dc37d0c121e142374a0f941e0bbc53d49df9d96277c1778a529d970b9c17489b893cb3b2c4ef82ed162926fe77689e505ce26fa776c2e905de2962765c2e505d227c24c7c98f096a24421bcc1770a110cce2938379068a0cca760c2c3241e482a75dc2fb1679379626c8de491b723cc86d88da8543094415045e586aa11bc2f28523149533662628e1c98bb13648338c5d19b20eea26dd1691e42136c57083470775051e0a384d1023a18247b64c5f95da12444a04bed8ad20de428d4a2189b246ca49dc93b0912125c49c4a17942e12c425c8a20942f2fb425a8a1693c327849b48c5e9a8f351c50c84b71419351e25c84bb179531466a38c5084f7482c161827b1eb5286e0d984f68b93172450d84b517e1172625884b9144907c61be81f10a4217241614e75922212ec4bf4d2385ee2582628cbcd0976286a58bcb1705d6) (ReplayFast.packedGroup 6 0x49c16c82d301d243b418dcc5f0fdd072661b89d91362280c65b889a824f30fc0e482b305b20b4c0938311063607cc3cb8025130a2c6493b431b85b2049c1888c3f03920acc15682d320521fbc18d8ebd1d7e110c61c85cf809e2b4a221c3db20cd0c6e77c893718721d5c0279031064e3bd2093cc3f03920acc15682d905a6049c3cb8025119a261409fcde124ed049e16c831b0c7e30fc0e482b3055a0b4c81489850fde330c6c28dfb027e110c0ad8ddd1cda49dc7918de102ae472c0938c868393173c0fd8c3f159e30ec0e081c90566430c15682d3119a37845798c9f19b31d5c80f8c3895e72bcc228853f0832317c64f45cf85662b3c861835f187e0b6416985cf13e330e43f745cf85662b3c861835f187e30ec0e491af03820b641698af30b9e11448008e6d08320ed412687ef13e21a4672e8ddd1c7e36143488d3c98bf27c49734c3b98762b3a5ddc39918892b3e15682d905a630fc62f8985177629cc77c8f3b1c8e33640fd88cd159e327a66cc98519512eee16c8c5f130a30fc15982d3195207ec0fb844d197a2b3e5678bba997b41cc4bb4ca9889a017264fc5c716ea398466382171c5531a6159846e98bf0acc86f4c3f98ba14d415682d9187d317616c858680bb0d7c02e4c3fa39616125d6c46f1f561d5a2b7c583089a15bc8388ad7175a38945df4c3b8c7e0c6a61ccbbb18720e641ca8cbc987332bc1cd8e948b9f3b6c2e7845080bb2eec02e4bc3899e230c1888edc92ef25ac4bb897912de35fc490405da0e201725dbc41908a90176226805c975b2f0c5d68437176d2f1e26684cf06bd2c6658c8a7304190e461c88c808f7b36b43de4bc18b8e15bc5decb751d092eee74d8cc3072e3aba5d4ceb316eb2ef45e049938a36264a49ec4690696446c525491193921fba446cdad11192436706813d1b29240e64f893c8723381c1c88e0a8887245c4888919120624342fd844296571d5c3f74b199ee60c6a580c04d06c90a7e5808217053d2c066b481351b312bce2818f90926b251c17d893495d3012c0f085ed0f2a148c0fe4adb8a7a2b4a312c2d90c492b4e92d836495a33dac18b4acf86c21134565c3270ead2ae62c48eb294f700c4010811a94e702c406081cc94bb106462047bf8f7e32fa1c4cc39187e0e2461d4a3981a606fa4fbcc8b1962162465449f19a5e42da4f7c41b0a151ec616987b093d703a483049cd8b62474c1fb49c99cfa32941cb8e6a938f3acc72e85d31d5d26d61f49036902b03140598ef9102926be6528e7d072239c2293c5eb0a4e14a44c9ca4b056924f649e8e68931f0884544497d80ea01ec1fb4965856a012c76f495f8ac20b324aec2fb161125062bf8e84927b328c1c68e6e8f7b1ef45d4493996120bec5ad49379df245fa499cde125391d563aa837a8fc726d425d8a7086f32a9c79090c30e06419c96c84d90fc64c5c1bc490b8e6e1d2c869922124f11e4676684fe8d9323a43c886c89213189c8d891c3120f0eb48fe443d99d210f40c681df25921c6a480c90b092e12445bd48e7947612c451e48a1a37e2b9a430cf5b096212e4511485fa10a12dc2588bd4907b01e43b7c07522451d3e79087e30e051af62bb8ec08247048c1728bba8b3712fc9b144c5896e29ca249c0d700d10eae2598b2a86ab16dc45041f199a20fe2091ce5114c50186030812303e224fc24c8491092e2b4c5758af51e4213143818cd915be4d8c19a8b0123462bea0f8c1231282048c030849106aa018424b849905ee048c5b38b8b1e423364262870316ea2e649b1833503e10d565c082f1167507c68d18b928247018409181f112660d54941893d0756240c69382ed0b350eae49c848d126a24ec1d584930b371dbc3ec4493896e24dc96c84d908963ab40bc8508875724cc17581f712350d5609181f112660d5499a89370b363c3448182ed10bd0d5609181f1127a17dc35e41f18246018424c849103e224ec430876f09b246cc2498ae883e30eac03084970932048c0f8874f266a0d542629363138e239c56582ed135d0d5699a89cd159e272456d82ed06aa166c53d8d010bf22bca3a7cab921522afa0f8c3ab00c2125c24c81230e9e07c43818335107a4a14568483d8e060cd42f78f210bee184c871876b139e2f1c56e41f195e2273456781f10b320bb42578ee91a020cd42fc8a7b15e51d3e55c8abf0e063c841a38c5c87570184248849902463c3449d886107561d3c3b7c59718bd1d3e2498ae90c1246047e244939ed21dac3a591b1075a419a1d5c1231ed21dac39b8cbf15cd07c65788acf0b323874235876f15e5048e17b812305ee01842488d8b05ee1d3c24983ab03e217ec48f89072036167499a8f7112b51d3e8528493875607c42fd84930c261dac39b8f0d0e9e242478f474f907a17ec503874f1ab520f617682eb12011d3e73a86bda1c6163619a916889270eac9308960875707c40308499092e0eac24982f10b1a131438193630f5e1f8a2c6d33524022c841aa93630d5612bc6ad82ed05d626da249c3ab00c2125c24c81f10bf6124c26293631079124e53189650b3a12bc26686bd1a010eae17b8061092e12640f885fb0bde184c3b587370e96124c786874f0e060cd486983ab16c64c547908cd90b19124e5b08f211e1a2dbc35e931513dd07c617b81f113d6124c2fd890712ba12e48098d010b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c15a8f4d054e04fc1fb832d07f20d2a009c01f0392083c52e835900260f447a6804b061a0fda1acc01b00ea01ec3e583f703ee3e5a186c3271f2e0e140fb8fcc8027083c0e4801f00ba18241c18c411e9a012c158830d03ee40c4009430d85621824186434b8b0e27c2186cd6f05622ba42f680f317b5083e0e4830d00ba083c0f882b4841f182494441f18c121e120e4c01f00ba132c0e4830f041e16140f882b5027e459a0f8c20f07a2132c08c811103e20d2c1c2913b20aa02cc0f783fb0c5e20521a5c4cb069623041bf835920da021c214435987ea0fdc31785af139a3c92107c381041d0c3e18787ca841f149c1ad91ca8393007c02e81c910321fb402e801f039220642c2811103e2017400f81c91bc20d6408885850eae3eec09883df1d9e083c94e43df8b0a132c94e8f4d18823f3420b906c86b316148388bbf106a2b5a198c1e115d21cf42f687950b5e0cc41fa41c9899618240f081c90b0e15a415a91cb0232149c0fe830f8b5e446a0e4c30f0f2d007e02e881b003e183415193090dfa113402e81c920b20d641ef92b9192a259477143df80ba113400f86fd261207241ac860d054632544b2895e86b30a8c30690591cae04440f0879519be44ec03c807b1f46161c2b18c391119072622681c90b0a1d5c02e85850b8e2ef21a7c2c922160c520e4c01f0dfa017456682a311d2108200fc05d1036072400f830d80ba1614152c9851cfd072600f805d0c120c3415a82a7054a0722186c30d061f148415891ca861b0a5c00fc44d00ba0c342c2801f056a206415383df0fde0c3c09f89c8861f017400f830d1032161415a82a707be0c3c3f7401f861a007c08c811106b207dc88986c70b0a07dc88983f9069e3bfa1acc01f02324d3c088830d0b0a0174226835907a20f9c12381ef22760c9c1bf8ed318721ef21f3cfcd11820e121acc30d0b0a1134595430d80ba007c7b5830d056a0a9c1ac856907ce07dc88983de87cf0ad422687ef1392013c7d186a886b30ad42c381f703f614f488984710ae618c481e80e506310c3602e844d02320444158878f119a3e8c2c38910803f017400f81858b0a24ca00fc05d003e0ad415282a70bd206140e4c98524fa07241c081f703f61f2c01a401f830a0174186801e861f11344d7401f8b0a007c108929c861b18240c28985039214840258c94830b01740c28ef90629061602e830d056a0a940c281f703ea0c3c2c3899312660e042b4418580ba0ad415387cb06b216141ef88c1070a06121efc3f9110218cc96b435980ba0ad4153844d06b215a41c0813f07f224421acc5870a7a3fec238430d85620c3218dc11124f90c36088811900ba0c340fb8587061e1e3c499430f80f202ac05a8c6f039a4852186c05d022204643e5878f15d216142f3830d070a0c9c77f88c0861b1614226818507f20d3c5e041859bc249742b7413f809e1aa2093d0091f790176093805d030a04fa12ac2af0d09061631f81c7099e1364285413f80ba049c3d882d905a609546958311061e06141ac834d06ba261428d853d119a04fa0c2c5ab099e0ab41598185119a39b418d425580ba049c26782d905a6161c12a830d061e414c9ae87ef1f9a310461c83f311da045c0898acb06c9095612a805d024e3c341598bc30b9d095616c805d024e161c16986ab130a330c72e82b304aa1fbc61c8c5f07de10648bf88ec84ab0acc5e184cf1d920c445e98fef256d0176093805d061a095415981fb0542450218dc58517b6150212ac05d061a049c18d8bc706be414c08b82548637049c02e831b061a0c3c264850f0a1603a420d84508637049c35582d905a60a5e4c281c98b0e32a202ec1271112072402e812705b20b4c156853d0a6e472c6f08f0d130a49da135cd851eba330a0e4c12711120acc093805d0d560b641698985089a0ab40fd81f303ee23342c28c3912ee32f411781c31b0a330c04981350f461a4202ec12705b20b4c78681c91982261462e805c8393049c444844c824f049c18687b105b20b4c61f81c906360f9c1ef826b1e0207c42d58025130a0a9c82988cd056607dc579875709461de2135c12703920c6c1ef83e7187e0c3c18682d905a6131c1f682330b5e0a5c76e903707e226147b58eaf1bf6330c69e8e291d5634240c98053007209ac32c43ed86360724159804f20522b4a1efc3e107bd0f9e1f483e686370724093830f1a9e072461f8127061e0c3416c82d306363afc2d79037130a3a6c6fd8cc301a6014c01e89f1061a37ec0c9829704660ef421483ed13ae100469e91711d650c6e61f82d905a627c41da812705a603a44d881270392202c07482b311820b4c7b58c3f061a0b6418d84191dea36fc237887113ae26144788db11c52110c15c893e93633ebc09843ed87de0fb4829480b87b60f6482944439d562ae471f41c9987e049c18682d905a6110c56789b1055a0acc7a681f70a7e233482984af15e61d5c49a84a3097a0722251ce6d094611fa0e4c1c91016311461881451ac92bce1938fcd07092b3e2218c3f024e0c3c18682d3055a0acc46689b118722b3c2878509126a128c26e8ed316ea1de46c38143198d2b3e61f89b11872110c159846f03ee049c18682d9130a32f24d8c44303ee27ac0934443987e0b6416982b308860d7c02790c3089a2eb43f74443987e0b6416989f1187e) (ReplayFast.packedGroup 6 0x14cc2fb860f0f7a363a406ca7705de282a3f1ca070c1e17dc7638511236a15f462887e313c21ef640d828b122117ee03087bd0bf616942b886130a2a1dac39b8533066a0cf4406857d0e06286440fc2e9167520363818d468f7b004c2d2880d0afa1ef40f785a50bee3da42b8876b0a2a1cdc40f85331d760cf4575480d93a623bc8b485f71019119619e8464838716942cf81c292e325fc4c3833712e1041e4bd81068fc71f8c25b84b9136525de811902c92cb165c8ab495f8b3e4bda365c4b90d95066e0cd8f76927f036c76a493d860a264203fc28b00fd24de17d80be823f303c5f2811f17fd24ce17d8afc8afb15f468045db8516176a488cf8b0b66242e0ff923691eb0cf429948ed9c42230651d82fb149d226e09682ca810b0344042489193de143a446ca15141a152c59848858b2e488a210cae121be45a4194842091030ebc4dd487d9bee22da43dc4b321ed139e27385d487ab12ec1ea427b80c2004c2bb827b2419149672b85230a491dbe1738a9c8c030bec5aa88471f8218020c1c07923ea18cc3b740b5816a01dc37e80750156060a43aca9109622a1a438cf57102920d636385ec8d4b3fdc51443679eae0d9a112c6a504491ede8078ba3201e1eda11fc28b047d206e2d187848e6b1cd465f4819868a3b6240ac1e120b9191e3239206901712cc2588a70900732fc55942a1a4e62fea023c04705411fbe24b8d928fdb2d3c41f8b548faf2fbc21b8bca8a5f226c2978d008f9f12444a647cb886e125c50d47bd93860b9c4d547b7851629b2214d12b22d210a486f47b183f615dc5f647998bd61e623d1cafb15d62bd408f8ade817f02fc59d47978b4a2f323c7c1f503de264a3c2c28b19911de61478f928ebf04643c74757946212d460846918d2227e41748b1c88ab168c22a45999f1a166483b471f980212e451843f187e226a202ec05d17d10fee1fd8c188d6f340c6aa80068d532fe42458c088d230bb417289e68d1f011408d46858222046401a8f5708d5196668d881c8afb1774152457385e62cf22b7c2f3149d15a62ea842b121515262a4859f0b4e29622a4ca530b462d3a297c5f90bf63992293c4b11681146e5a384b11679137658984b11621131e25b8b3686b34dcc97e42cd859a131c0dc8a26861b0c341ac8a6c899b17c499f4359861a0d62263c969059a27e2251c919096a265a242c2f305ee2ad222ac2eb0ebd10a61a38a4a854f0a9c48c43e787da0f9a083c96d020e25c21fec3fd05f60bdc58743fd95520bcc55d43fb96a2088454c43f5a3360ff21f8c5b913450fb617382eb16390f9e52d82e514d90f7e28985490e3e14c210dc34f09623f4c606821a86ff30044c78b3e869f2ff48ba42bd857a0d3c60d435ba0ea1a3a1acc2ed13810d3e2cf85a517d10d2e26c87b686634a5c17982f715550a7614e8c00861f200c110884c861b0bbc17589f8859b06cc0d88b8e857b16842cf8be0854f265c0da8968854b17c48ce429d867a2f9a139caa505de28ca10dc5b91815070e5eb8489179906160be83fc824f3d3c4d4405d867a300a00fc6310626061a00dcb5d05f62c2a009c05d0026164c00d860d0026017497f82a32612049c0fb9031003e01ec05580b9251a10a440d89850b0e30e40e1401f80364c24151860d0026017497f812703ee40c414b88e920b216043e7801e824f004c00d86fd021a183402e92ff024e318405b80b90b9a061431e82bc830b02ac05c845500f6444c4c281850a6a4aca0e1c895112221d4442887b174a086a093c01b0026017497f8f150549007e2e389850b0e317c5d4401b802601742c9801f03ee017440d801f0026049c00d802d015602e489284290b0e1fbc1b28c38824f0174009801f052e049c0e18272852f07bc0fa8da28387017400981c30fde007c019803100420a5c67490970852031411842978b0e113414b84cd022e33744d7427380ba0c52093c01f00260a74318831304e6049c14b808d03de07d4297429da6ba0a5c129905a824f161c0198f731c76004c02e812704e7133408b8f66803f017440d87cb0026017400f851d002601748508985214607260188b16838341344c4401f803e017440d82a4824f26142be401f8026017481d4013802618fc02e8317003e183415180130c7e01740e481c1024e0af43818ebf03ee284a0e4c0130c7e017418c41278c1a0a8c98486fd270a32544b28029059a442c290848503921374334401f802618fc02e824f003e07dc5688587253a0174009824f003e07dc2c3863f03ea3afc12987d706320174127850319b21fba00fc0130c7e017418b87cb003e017415a85eb0bd2004c8618f6b0c7e093c18c80e503820a74093827509060a9c01281fb13d615cc2c2827319b224d2153d23707cd007e009863f00ba0c6483292d88027017440d80130c1a0a8c02e801f041f2594165401f8026083c0f7801f0b5e183415186fd00ba132c72b8111127a4ba42938331126e0d3a107c01326121bf400f805d0c1a0a8c10781c912ca2f6c64a420f822207845748d5903f907261518d6e830b01e44e3844311e904fe43e86b713cd004e02e8013030a007c009830f041e01741c1838103920ad4153813f07f2161c3f7830d18710c3e03c80750f963dbc18741c98392017415888cd054b161c152430da2fe0c52009c20f0392007c02e8a5d06b2)) (q (ReplayFast.packedGroup 6 0x293c2588a50812f025c4e582fb13b5025e09981e70fea04cc0f38627041e025c2fb8ec70a2a2182107c13303ce172450284af26b61484107828b083e07e43c88e568feb172450b83af10c1083e313922310c104ce16a87f50b92025c1078a05095e26bc20f813313d926be1d88a16869b16ac3038ea70a420d342f647f5895e28142d587f513d92656301861c91e323c44ca44ff89fe3b9a4d5c1391fa10ffe267818d07fe129a4d1cb5712820bcc5ce4997a47610ac660494192822c1417d8b5692832e9c1698993183e2d5c4a08a9f0442171c71a494183ee171c4a0499385460b4c30682989323034c79a498f9c46396410b8cba81ff17ac07f49878be60cc227bc1b3096a13da4c0c071207125ee009806092cf334428e493d8b46489a49bc93705e62c9a49dc4c920ce13647f28506926f004c5b448038c06200a491c2d5049d247e2d392268fdf1fbc5ca828b14c924565b582f31651244e2a3813092230bec4ab40fd8bda078407e871a8f2b3d5c3ca43738c5e0dca485c913127a06cc5c448f1944a06cc8538b8c91df2bbc2588af891db0bbc3d148c98be646e21e5c5f10b521cdc360873302420f2c12248c5925e08844ab41f186fa07c2460c47903c1226e23a81e084af4cc412b8ed0911b100c1df878a8d3b19ec374841126ea1a72445c03d00d24cf40698de290ff21fc445891e827723c46a2813b18fa050462d413b9a8a04ec623488b851e0a244964887910e0a3c1458a60910f2a1c1448b8290ff0a2c144896684a7094c14d486f87de143a060d2cd01823dfa42bc26b026e050c63548318c763afa410cf07036606c45b042ab85563c1240fce070822383a407c86f05e62132187c30f11f1203603d80791b5a23e2291cf19009607cc29192b2901705f412c48038aea187a3f7c2891e211fb69a389a88a47148c3f1c60d09fe226c01a47d7898204ca2eec60d0bb91f3e303863b0c3d1f2e027803486bb168c2dc835c8f47168c1aed111244d0d361a6835d09fd1e162bf87b70536171c5d38e608edf17c44104767982612c4601472f980212c4608460b8d1617b2100c87f0402417a2fdcb8d09622e0a20fc41f14fe12e44db43f587ea11322eec2ab25c515b6814836308dd136e5c284b1171d13162dc91288913202c2628a7e883f12c43b34319970212c45c5431380f201d412c420f8c160a8c10742a183de3c6453d837085333dd41644269896e2dea0e1c659179107061b28b012101051e0498060817f133c044912e8127051c04980bf023f071c264863f11264084129831d228102fe0a38f0d054202fc0e185f71ed23b1c3b585150e6e070c299811f04d22fbc3eb8497038109a6244833d17a902fe29682a10c2e1dac39b8cbf0f4617dc49b40938542051c05f84c9038e2f4c31f831905664b7c049804723d502fe1508147017e3c34307852d140e09a4492898b0ada17dc26d82e710be340205fc147054214b450391a90c2e177428a876b0e6e14cc19a86ab0c2e1dac2968a07023e217c05f8d010bf6215c14c8a788543051c1508013083e4d74188831319d207bc0fa80791b460d161a2860187724a3220fc08d099e004c461818700ee39b41598297068a0ddc94684a508fd0a860a3801324ea051c00982a1083e0d44355441f92760bec2b642a180263c8429691db1ed21dac39b82a10bee2bb47cc84b1083e352c3008cbf10ae2d62300c2fb14b10a86150852d23b6183c7b487710d6617dc300878505161cba300d2731ec117ee460935515d60bec59d42a18a5a476c7b487710e8e1dac39b85f7054217ec7cc841f1a9618043b787ec8c03144c30045fb9ed21dac39b82a10bee14b48ed87710c961d1c1de8013070e17ec8c587cb19921f3c14588031486290416e8fda8f9f30b493985688bf712c410d8461199217542fd84070342098406e88c511921c9a3e5c5b90b6e15a65a982e71535115e30b84570b6e1dac3b8862f0c9615a23dece6d09011d7e7d4802b1f6e0632150c8ed054115c67e68ed284d3183c5e282688adb1fbc3e78b3689b73da43b8864b0ed61d2c2fb90b488af15b45d5414780c24a0c2b884db0f963ffc3af80131e42004c7b4876b10c21f8c0a3881f0f79051e17d84891ed21dcc32687710e8e2d644a98c4d08ae06cc081814716a51f8e5a28fa5181d1d7e2968fff0ebe0ba455947cb93a20bec4f147bd8be221847fc8bfe8ebf2bd479884b50fb1136e7b4876b0e6e32fc26d463982221d7a2fdc5f721c63da43b8864b0ed61d2c2db92592446175431c80dd080e1b7c7e844db9ec217dc92b85fb1ed21dac443852d23b60bbc6ae85f12696004c2b887bd09b60bec57a44db802618fc17d84db1dd91ef67908b3a8e5f3b1c365c2190b66144448545fb8bee17ec94182fb13a117ee92b89e28ae31b2c314852d0ae217ec2f885f71ed23b1c3b5851511191b2e29685fb0e5e1b2c2be472f8a5a369a365d0fb142915c62d285fb0bee3da42b887730a2a1cc450a86cb07822d144a987cb16b11b2e7b487710c9617dc5118a2f122a0dec21b84970c6e1cba2fdc061002617ec3de81ef0d963aec40782fb10611b2e2fd8da70bee3b1c2f085151796283436589808f7b1ef45038f690ed61cdc44585328f7b17ec50391b50bee3b1c28885e10fc6283c40687bd05de29c436589228f7b281c7b4876b0e6e) (ReplayFast.packedGroup 6 0x32046ef80811c16104c06481e700a61c343848653002e000c03443ab882602047058fe31c260eac70840558102382c7078407019201b422b8d9500aa067c393445780da02047058e0f080e032405980b10156115c6ef93af190237fc02981390911136e70982151c21122620980811c16032438484411fc64a6c1e48e13042a3812042cc81007237fc0408e0b082602c40428165846608dc0b244579c1e065403680811c16101c0648727082b014c640441381020ffe70583b79c1a0d361cd8c8083f30d347044155872e3202040c0c901d2038c6858c810072055470981f9010201a410d8e1e875702cc0588564810305547098c810102086c70642699afa37f210dc3990726381470882151c0d02060738ddf032602020e1c4771c0d05961168dfc81033834328865b0c9e1ba40fc81551c2632040718d0b0072039c6ef80e91bfe03240e182691c0e0a541de81651cce0e8c7028e4f1c1e0d3410d8080869b057418cc4a51b7905960748dff01c6342c64081551c2607e414a8e0d0caa1a840738ddf184a0ef42158937089a16842728da902ca059c89442959f1e08061198237040109a60aa8e1301d20cb413480e90529070e0748e091fb2381c0e1829587424a720e1ce091fb2381c70486510cb605547098c8101c6342c0748dff2536085470281c3126d09a6677929c84372ebc119820184f237f20fccc8101ce377c0f3c1451c1905560aa8e0c83870a2c83f415582aa38140748dff04c6320402980e31a1600e403680e71bbe03241cc90690c9e070c7078415032a1bd20e1c0c901d2038c68580e71bbe05547028c8100720e6483486510cb637fc05881c31b7a05745d780811bfa08cc11641c38c9e03a46ff8c8100a6038c685806d01ce377c828840f031b1294704415581d237fc640805301c6342c01c806d01ce377c0aa8e07082638341c9906920a2193a0aac39d01d237fc1318c8101c6342c03680e71bbe38340a2815508ee36540c6840f1c120f5c26c844c831b0c9c05584f901d6226c3e541559902039c6ef8e0d01d237fc131805301c6342c03680c91c1e13ac20a81950e4d054e384869b01aa13c40df828f1b2d04ce28a808d1a8610ac1004097812e070c3c84097812e054c17980970386180204bc1f9026608cc0e1829b012e137428d818d051222142db8835248e079c2ba85c705aa391204bc1c3043617ec04b8154843704cc11981c305360a2c179821b0442221414a84da83f304cc11981c3053607e40c68133038607ac26e82890a3612bc88c88850b6e20d492381e7069a171c73041f984d2025c0fc429985aa390a04bc1330512025c0f5823303860a6c11082950c8234ac14c87672506172214cc1330176221443042958c0e0a8c16a8fcb1c5909a6257911903d6070c09980970bf60a2c10d88850176136c5e882d512cd086e0e1831883f3070c0c681f90962083e1798b8083f3070c0c682f3171507ae0fc81c383d6324c0e181330516221442f41eb83d6083c2579119012e0b4c1518f190d16395a107c1c30126083c0f59181002507ae0f5821b0386189c2e491b5131649cc60e421b83d6146c257809703d6086c9ad81c305f63e2423084d1259231820f5c21b0386368409941c38e262f3c3b38013038604cc0f589412302218405d872e83d704cc2dc893d0eb61d2c101872e83871c4c41a418d967612c45a2415597fe12c46074153955612c455640bb851602ea099c4af2232025c13481c3075604cc04685af03ee452416981530bd6179c0f0829919d20a5400f905707fe05545e986c9234d054e1d583b7095e025c0e18133075616bc13482d32232107c0fb8489031a0ee430681530a8e19a405f8ce91eea48dc6c6821b1d090636257826902660eac0e18097251a063488c84a7252619a43068e5719d207ac77e804f016220643fa42698912070c134809311de0bec41a4269826607dc107cf2b05f6079e2938b38826704cc0f382fb11cd079e0e182d3091209a41d581c3095e189c43a8013124a079c22b83af1e1e460410744e78c4e16dc27391ee8c17171c74244898912182c10783ab038618f404b8d2b1e1e21d40f388071e2e239a403d23910d61d0a305c1c30c160b640e147d785b2182e403801289130eac3eb81c28757070c24484af012e0eac31e908f11f6324c42f862705b2004c41188070e962f2445f890887572f3c1d58097095e189c88c81f726121bf447d810d236a172c5e443ab812607dc47d41c3838607e60fc82f30755070e0e1860b0b5e225c04b486197f212c46044835967e12c45a447f5a54200d2305c13305e64b42178c2b700c109a654484b11525070e0e192d104d2239c178813284d3070c04b84af0c0e47d490f82d50226148c80e41c38f22025c0e184af2232131c0fb8f891e5609a4300cabd09622afa134c097038612bc88c84c7051e09a46f444c7811a4b2c30382a305aa07bc39e8601052d09a631385150a621cdc3ad924083f32db41348b6e83871fd40e188fb095e025c88c82a30c0e131c0aa81f91069131e30389270bd9070e64987f50c0e12bc88c809705460b5430581c287570eac2638b2c875712c41d5460b8c0e487c151860a8feb2b643c8c2fb05ee13723afc1a7259917265fb84b1180d107e20f82750ebd107e79c8ce8841f2a342588a8283cf2a3c2588a848267))) (q (q (ReplayFast.packedGroup 6 0x35c9798dbd022b05dc6bc40dfa2d201348958e0d024a382c08a84f11bbe402406f84fe822b38340928e0b071e016c087c08112dd016e70883871c1a0494705845b01023c840c68e0703f2045408786ab068e32047c18ef10e3a126c27884e91bbe383c2ad81a702ee342c6de8165196638246ca807b00b6244a0fcc1251c22063470383871c1a382c22d8081000a32047c1871d093613c42748ddf1c1e069c0e6418d873e45a20c0d33d077e0c8c8ac8650824b001409281f90302113c6f64181831a07e470483871c0a0c8c22d808108d606046858041078a0cfc37386571ca632020fcc12503cf00140f3418d824a00140c681e7882e114a0c6c18d19020e1c092800519b6381c706845b1c12079c707841b08a5079e19280810d0205946ef81c38ab6342a0c6c125089906160b28c80824b04944da8f1e82cb0e4c093cfd91ca5049622d8005024a377c7068f1f06a20f5c6408e09024e2edc7034127810200141c983250d023b6470741259e42132c09283d71db6129a092c62f22fe105c0c28ef881c34ad480440818102243464040b18c6e384a040c0b11bbe06940708f2d010103f613a84231fe102066b38081190103862ee80b11bbe069415188b481bf0cac95940c99316049a059c409080e384c30a8e0e8163079c64040a587921ca2040c1431c1901561e491911df500160028e0f0c6e143470940058102382c0028e0500aa320499e864f0dd219ec36f8e9f1c0e11dc6ca8cb31b7a12946988e0880ab001470280811c1632040528e07080a383437080551a15029623b890c800b02047058005080a381c20484da800b00142f585e9082602cc05880ab00aa342c0528ddf08e632046ff82611c1a03240cc819d1b7a365423b8e0701be394c32786e91c0603f470440df828641946b340c99902014c03680050826032437a864f1ca6050c1588d66814b32040c980551a1601b420980811c16032402980391c1a13c40a2801720d2193c32a867b0dea1a8417a8cd71b5243e46de815920de365202ac4130102382c06480e101be32046ff8ddf0612064c70680170006054a00bc4f1028a3f3c83440058826020470580c9002e383464080a51a16038406f8dff1bbe13c40a280551c0a049400290690caa0c240c9931a824b102420284031c26381c704847507c644b2002c0551c0a029468580df1bbe320400b80811c1602ac01d8d67000a384c0b28e07024a07e46ca416580aa38140528d0b01c2085494e4005800a00240018e0d1902029468580df1bbe05140408e0b09e203846ff80170826098c7f184f90e1a36547a2847706de381a0a9c14500a6064c828815280ab383464080a51a16037c6ef81450102382c27880e11bfe104c02a888b0cae1c3c1d540a59902383400b80811c16080470280a5121a1b840e140a5831a02ac0598017016202946ef84731bfe320420981651f1d08060c680ab0166005c05880a51bbe11cc6ff8c81082608047c78233046e37f40278d7d0a7a4a6a12ec4031c11080605580171902383448681431ace07e607984790f29063600b80811c160ef41e183c91c1246ac70240a5990200e470680170826020470584f120d2051432886550cae196c350870f19ae36f405283c30319029620980811c1603240418441080607e2042c4771b29018e0c68dbc80ab32047038413019200f4034864f0102382c3748e9e802f02047058e0f002e13a470640179c1e015470380631a1602946ef80e5002e02147044017990203946ff80170102382c203841301920974220870b0cb608043ac425d8102382c05983bd0792115a052cc81032a02047058407014a1c9426b40a58072104c32984dc802f384c0528dff01ca377c02c84130102382c00b85bd0f0e1c342e184131e8a4e4200bcc810072377c03680811c16104c00b864f09b9029603680590102382c20980c904c63f8c09c870880c7015470380591c1e104c0408e0b01c2037c6ff8ddf014a382403980631c26098c2e9893e80c7382419280df1bbe03846ff8c8100b202047058e0f082616cc03182791c09018e01e888d077e1c3438580630dc61bb412e834084f3382406f8ddf032a03846ff8c810102382c1408dfd04ba09e43244281809203841258d7d0a7a4a72052c0df1bbe06540708dff00b2020470584070826032405284411fc60ef47088e13091237f475283211e8a0a02244d1271b76154c2f6432181660c8422bd1f11c090a0620980811c1603846ff8fe31c2632043b082798a8644d2052c0df1bbe01640408e0b080e104c38687091e8a02946eb8016814b03846ff80b304c609747098dfd014a0eec0199150814b03846ff825d1bfa098c13c8e1280ab383c02a84571c120cb40528d0b01c237fc131825d1c2637f47e18279810e09e2052c0a50cba198c329870f075637fc07284891901029670780551902115c70482811bfe03940524281865a098c7098fc3077a0a043ac40a5814a02047058407176a122228dc15d1b7912266ef80390826137222bc0811c16101c20984570e1a1c2c32986e30dda12246ff80e101ca342c6ef8c81007213768348e0c8913098c12e827f19024a7470984130102382c10a8e05007a0efc19183419d421cd41a044578826020470580c908820f0c1df8d0b1c0a03846ff826309b5015670780551a16038406f8dff0756) (ReplayFast.packedGroup 6 0x5ec6de818f00de056400084e50102382c06d81bd0d461c3c01c8e0700b2101479a839100c6111c14280471bfd00e664080091a1605f46ef817b1b7a063c00084e50102056470580db037a1a8c38784c9000a00e47a190e100c6011c94e839f2091018e1de83e304ba110201cc0e11c150026000815909ca32040b28ddf0012382c07080178196020472980630caa383c3508cce801305946ef8c81001238140008e0d019605642728081000a00e40e18e070726394c00b865483870e7487640398072032c1de83e901063b4432f8e0f0d42233a0b2c89f000103861cd8e0c801300240658c8080130024706405b88323d92004c009009b4b640004041894a383a004c1771bbe01040ac800109ca020400480830cbe005e3508193037900261e28e0902b212940bb8e0f1bbe199c6404001810200241c38001002e3814026805b02b203841de83dd1a160104640815d9ca6032c82140e18002079c026405b809a0004002805b07ba155a02dcc811a16016c07a8dbd00120e1c0408e530ca2196c06580171c0a0104000804d082e001422980e1077a37fc7c78083046e08cc0ae8dfd1bbe29cc11640e181ea36f400483870102394c328865b0196005c70280410002013420b800508a60ef47c78083046605747d881cd1bbd016e02d9382809b38347088c811c120004004838701020e84703804d1c12002400083a11c0e102c00b8e05000a0384640803d00a601cc1c3807502ca05640be817b1bbe36f406990690cce063c3278e0f0dea106c0d6817f84b6031a0b2c04500b63b7c070ce09000200241c38081000a36540b283a11c1a381c64080e1024e342c2ab83bd0ded0596706804b1b2a3824004838700b6020464080e1022a193c33d8cb3117236f208acc810102394c94e8f4d1a15038600b8e05007a00241c3808102b2326c685817d02f6377c6de8dab20d101360938d0a802f002400083a31c21000602d8e0b1c1a005c702804d01c2383c00084f11bbe04540798edf02ee05fc460871b095904566ca8e0b1c1a00042788ddf01c2383c0048387010205947038c811f063bc46598dbd094a382437b8127077a070a000c0171c0a382c0048081022a08046ca8001080a100c7038e09073e01ec059929c840303cc80487b90c1a0a8c3ca4001822a05947038001032e41946de4165802e38140c88008800338347058009070e020400081530c9e124c64041538dd219ec1b780151ea504567058ddf002e38140268e0d190205940a981151a15054e002855707c6382403984031e9a054c6ff41659902382c6ef80e11c1e38340048387010205640318d0b02f636f40c7902702ca3d646ca406381b6020472986510caa196c350909519ae018a0b2c159190203847078e0d1c1602040bd8dbd031e409c35084771f06381a070c0171c0a383470580090402056464080e10446377a070c16501c23652111c081119e1a847c181f882cb382c70680171c0a059400442019c16383400b8e05009a002402d8edf1b2a05966408387010205940fcce0703230e7c708416581ae067c000869d1b9d045602d80811172146c48740179c1a382c04080171c1e13a420381151bbe320499e86670cae056438781d10f15045600281651c1604546ca808119663bc432a933d1901045600281a50229005e00280171bbe069c7058115990204540e64017866a002400b8d9508ee0e9200bcc810322382c70684f101b600241c38081000a00f499e80170caa195c18286a10e1e1be40ac81d10f161124204828f1c263f846ff41d1800a0ef41e485571a150456040815902fa04520b2cdbd02ee088a08acde71a150026706805b130a04543078e0d0012381404080050c4218f476c8e0b072a320499e864f0caa1ba433d871d1d3e127c70384f108ee377c6ca81a7196607440bb8dbc822b183c310862f0c6218f46408e0f1c1a00247028081000a00f41cc80df1bbe04542748e0b07ea3eec022817d200904560408e0d001238141cc896e81bf13ac85d9068801304547038081000a3834640839304020ef40fc8ef102ca382c202823101ae377c0048f450de61c3432b84411ca613a46858e0f02fa069c00981d080130ef408a8e07009a016c04080051c060dbc704800921de01a4685865101be196c6de80831966056413acedf1b2908c62028393206a1c347a2865306de0024834416581020fac1eb8d0b02ca3822100c1151c0e0e4c02d8081000a4bb41948e0902ca380c68586ef0ab63bcc0bd86a11bbe05646de88cf031e383c813844f1c1507e632a808107263e0c7298e0b07d6342a092cb750b8e384a08ac04d00b63e5c1938361077a04546de81f9024a00bc07b80f31b2a2334193808107a20e1480c8e09018a1004659867d0dda0ecc1188836824b36cc02681251f2d07e602d804d064e0d847cb84cf26b6016c0268f97064e14720c6c83712e9045602d8114824b0c9c1fc4115809a3e5c03b80f5064e1474026811a81bf05dc009900680b702040928e0b1c1a016c1a6896f024a382c6408e0d01be36541a68081000a13c42748ddf1c1e069c08a8dbd19663bc432a8e531a1605f40e6410f8caa1c7424d40df9c1a0494705834d1c1a0494705805b01be381c23b8e0f09d2043a06fce0d024a382c202836b0102001489580df1b2a11fc27184e1018e096c4658ddf1902)) (q (ReplayFast.packedGroup 6 0x1a24054869b04b601360dd83050506413c6ff4041a0d23d546d4403f8002359c0ac81631ba2342a00cc0091c1200046b38e0f1c1a0064205840f1c0e384c01f8c81007641a4327867b08ee4bd46ca403f8082383200cce0d007e384c00c80418436320200cc03f1c26064c7068e0f0012382403980011ace0014640803b01a641a403186510caa0984789865b0d4237fc00c8041009a06ac68584f11b7a0924705815b0cca3e9c7024041832600046b3808102c6002c7468059037608cc6ff83051d0d00fe0c98e0d0012382403980011ace09bc0208d0b007e03340428c8100c7014c03140858002359c0208d0b019a09bc0c98e0d1c1e002470480731902014c1c98f491c0e360c0424041808238147068091190200141cd83931c16381c1f581c2812309bc0c98e0d0012382403980011ace3204029803b01a6018e7939068808f05640318ef2808309bc0c98e0d00123824039802b9902014c1cc80d31e4e0492005c0011ace058c005402181a63202004c0091c1e02c468583ad190200ac06c80d51c1637fc1ee8046801300040588d0b00420f8c7028d67008236f407783dd1c1600046b38e0d01020022010c09100424842048c09f1c0a00046b380411b7a03bc0588d0b1c1a0204002809102b23cbc0678670813f02c407b8d0a808301041d6809f1c16036664080d70055027e0588d0b000a105c1ee809f02b2036204fc0050162342c1ee8417013e036604880210775027e0588d0b094a383c1ee84171c1a05e46ef83bb09d600046b38081063e0ca41968e051c0e117c1c5809e81630eb40588e0f1902383418c80cb0002359c0af866501b203d470240b3894a1202058cc81019600ae704802b19023834705839b0002359c040803b00d2193c39084e9080e068426b402b9c1a320400284170056114c0008d670076020400283bd07ba0f641eb83db1a1638141cc815d02b2058c0af8ddf1b7a401c82b8dff052a02c2015ce0d0002359c64080810056112c1eb91671c0a0e64052c45f12d900ae6408005014a054446c929d073a011c7038d0b005602cc6de40a589ca38340008d6700760204702839908be043c03440178002359c01d8081082e106470490bf1c0d00560828dbc8017002c94e800b1bfe320400a804f010214f41ff8777046608dc134400b87fe320400a804f0002359c05280ef1b7a01dc0768d95001603ac70580d1007e0204002815d1ca60f0c3298e090b8212940ef8e0f1bfa101c00b8ddf01fa384c0d08980814b00540008d67007e020405280f519023e5472940a59c1a382c0008d67007e020470483c319020e6c0ae40159c1638140aa8e0b1c0a02040008d671c1a3bec32e867501a2117c7978015014903660408e53094a03646de40f7800a0f8c779807b06520a5c0f640178002359c0b184ed002d03d61c38005076e236470540d98002359c0af80ef0c9e033e3448199029d016606c8fdc8057105c272800501ea377c0d1879d04b60684036807b00b2033c6ff802b0161016620880590e4d03d6036841100b200046b38081000a065406681631e6a06f412d869f0e7e19fc0d492bf1b2902ce0008d6709ca057c0008d6701de10443914051877a0f0c1b080491a1501360008d67010206b40d381ab1b2a377c6de815b0df100e699e8fad11190026640933d0ca23ca46fa4001800200240c28e0500723654079804d1c1607443818c8101661a3c685404d809a381c20c805101ea38440268e0705623ae207ac185001200043818a7a80a3013470380458742384201cc04d1c0e00240408045006203dc07a8dbd0072014470580df1b56045206fc41907423ae2028cc81008a03d46de81851c0a02046d5933c807303dc018804d1c0e06147028e0d070e0e5401c4045830a3814706804507323202022c0df1b7a04a46408ddf030a38147068009000213940408005024a19543508cd71a1601d402291d90aae046c028878e8253037c6de808119663bc432a8c81030a381400480010102001499e8e531c16342c28291d91d7e155a06fd0650402383c0cf8e0d030a381400084e50102377c640803d024a037c32786550cf61a840948a39056e0c140304201801235e2092c03d20d10136000804d030a1c0a026c009009a342c0228275023a0dac8b98000809b088c00082011c16112c0c28e0d1c0a0e2c040804d19023824065840b20f6150c09242238446382400280090aae342c0c28e051c1a0e2c04081271901088e00280090aae342c026ce0d030a38141c580811902394c32786e91c9e383c252804c840338340c28e050716002400084e5080a0744068913f0881061600084bd0309063e7038e0d072632020c2ce0d001202040c78e070402382c6e88d0b04460614704422384024c5c7054201831e10ac00084d903cf38e4284418f864e00240008e11073e0d2a059c0811c1a0e6c72986570e1e195435080cb0002139422084070812100c7078e131c12129403d82951b7a37fc66b80b31bbd00e67058e1108323ae2004c0391c0a0024685817d1bbe05ec6de818f000205642728081190200f406981bd0d3e194c03480e18732383201cc0091a1605f46ef817b1b7a063c0ac8001000a00e41f581c31902139404080d3037a1a84070416587263832070cfa707d6422c12582571bfe37f440f8eb680730024685817d1bbe) (ReplayFast.packedGroup 6 0x25dc99a8b21165a2d1c147847a811f019c4a640858c7a0d62040c5b923cd01f61798ba280ab034402a406982f21162031c5151049002e2bd800a80b315d44ca405180a227f468240519232280c2478a1c809b16743ec404994b60bcc53640478b6e133c2d78132808b165c7e34043a58a3ccc27a400fa3b6165c2d0859f17ba165c2cf8bf5001e010c30b876b0e22133c31380450202119c19a9119251a0ee41598296808b230c0d787750dba165c2cf8629169a458c17d8b930dfa3cc2021c4911335003e2cf859713362fd431384910086185c3b5871108c6177c00740438b3e010a007c4910c221dac388859f0c4e003c19a804308cd003e248859f001e010e08186a4801f184426085970b3e16543148a29001e42245c981b10ef1003e2cb859f14521dcc398876b0d26189c2ca8629180a13dc0d9842b02ea01f40074039807200fe1518f19007e07bc02188e906e1010e0fb86070b02188a01ccee100724c0a01fc1831b6500e60fb858103ee0e1c78b863103ea181c30781ef1e320a8c01585c7069e0a4c740938523ea395c6d191a70de20c7c82c8e7909a239cc205836f0dde1c7424e8039037237cc0bb84ac80732dfc5be8ccb170500ae015871300722dea01dc28f0b3e4bc43578d1b043100ae01d8beb17e600ac0a3403b807607dc53f402b966e00ac5bd8bf3007629fc04b82e503ee3d2c3ec402b97e600ac5f78629060a0adc01d8a7f115622bc5f88f69110a16dc3b5877108c21d2c32581a104c2175420380dd01521b3c18182dd014e00fa015cbf1007629fc5f9802b0b3e00fe0fb8bea807700fc5f98097007631945f8403f80722dec01d803f05ae2fbc5f880970b6e20ec5f58bb10b8e30ac3d1403f95ca2fbc5f8803916f6025c2db87d70b8e4b046f08c270f4500ee1738b3680730bcc59b402b812e1f62010c5230056000415b807700f201ac03a807b1a5232947198e771baa032c132802100763694742819701e21912010c02b058600e400080791c66099465280751a52032c03b8dd500f639dc02b800b007600844068dad08ee1f0473f8e83092e066a01dc0b9016e00ac16185d0807301ec05c807911ca4a747698dac805700ac29081dd25661af2015cde1220e02dc2914021a10e3a1200ac5f30f45002e302800b002a120c07d85ed0a6e0e9a00ac00b260a181400a83a706a60ea420d8453015607841ab401580160e9c1a4930308fe0b5488a83f880173b9431886050016120425492291cd9002e0fd81f71dca18bc98186050c7a0ddc3e185410bd6226c23b837d0c6240b498282b305aa446401a80ff13fe12940f2809523ba073c2e384d1012e1bac0058cd311e216dc6a089871f9217fc2fe890b1b39002e6fd835900130cc4002c48b0255000600280150002064470240019c1a00141c380011ace320401d801500123824040845f0302011470540059902001470280e1000a38140008d670102383423780a4800b00ac0108e0b19020204706839b000a383c274896e800b00847058c811c1a0e6c01c802b002a0c9c0058ddf001238240008081000a069c4b581cd24d2014201ccc810042382c06b80091c12005470882151c26103c0008d670076002c6ef8081000a0ef4706839b00d2195c3878e5f088237fc2748e0f034e109427a818c80570054708800121863de2010c015000a10642288005002a10640058ddf07d210ba00cc6e50cee042200ace07190205940008d67007600640ac80091c12381c192800b1bbe0204093866f1a163ca40bc801480330064010800b1bbe06940008fbc8043002c6ef8005003206940e580010df900666ca8e07001238240008d670102320401d818f1c061bbc3798ef10cae026c95f4017872601a40a9864e801702040028019032a005c705800b01b613b468580391c0a00841de8ef302b206f434f80470032005c70580391c0a008401584d1001238241938ded00a1008620a8019002e382c27680db00123824206819500e600046b38081007e3cd40ac815b1b7a005c70580db0012382400c840d032a01cc0008d67010241bc0108d94807f005c0058d0b00723814024802b00ea00fc023804304de384a023c0171c0e0e440048e09064a3d1400b90451c15010e19390190c12157c2a6403f802e002c68580391c0a012400c8e0b09da036c0ca80091c120204002869f0e1a06f40df844502b20a1c04782511bfd00e600b80191c1613b40048e09010200e2015c019002e382c27680091c1202040158e05007300e4640402b83f20e1c00b800b1a16006470584ed01b606540048e0901020014192802b1c0a383482286ef1e8a1a843868047204d00ae0048e09064a006400b8e0b09da036c20683bf08821c347a29044804303b469d40178042002470480171c0a0064206819500e600ac7064021813a005c64080211902381400c80011ace020470684eb08be0e644b78ff312d900860008d67002e3814021801901020e1c03486550e3a38342758ea8802f00640ca80011ace020401f80171b2a4bd433f869f0042096c04e804c8043006400b8d950002359c07680091c1210340ca80730102008469d4017807e320402c8dbd00ee06a470680d300a600247048019081a06540398081000a13ac00b817f1321016664080d30002359c029803f0012382400c840d032a01cc0408e011e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x22a447e8ce30dfe1d0485c88f682b7056c2d188fc82b70bbc25a806f00da056c45d85f30c5a1a640b981030f8d056e00984b500de01b425f87c7036605c434c862d0be24d8c46f41539ed21dac39b81530b4e05562c6853282a708cc29681470c1a2f640a982eb120249cc1198a6882a7025c2d387d882a300a40a7c061159105360708012826b419c26c93172342079a070c1ef085100a615181f7005245a430681e110e23fb4096912b0e7900a607081f70546183443886ab01c207dc01482a30c1a004c72b88710a221c0c0a681cf0b0604d46f8414d8c1a0a8c0fb80e110e231a209ac13514ae3d1c83540e1897e0a8c0708471225618e2070c1f7238a004c15188e906c616bc76e80e1107a18e2070c02921861902014c0e10052052615185371cad03860a482a308da183489580e0829300a4151860d0c6211a47ab8815201a013c2b6402988d618c478b401d825a3fb41498031003a00a429b8546826b0b34153413380ea01e403b82c511621fa2094c59903ee478206cc3750bc20362093c53d21a1049635b8bbb186d045680080fb2395043e087915d192d043e3fd829e8217117c08584a10da619e2084c937051648ba082c2a311d21e3a07ec2ed20220db2077ca3f0126291a034c06902f21f1201fce7f056e01dc03c807500f6377471f8d3d007e36c41608e29246207640cc80fd1b0a03bc0af82cf029a110c34686a726b2150c6dc40fd856639fa01fce7f007e0acc6c2403f856e01dc6ee80751a7a01e40af92311f3500ee07e808f01ea00ec48284b5007e251480981b5021e255414791630daa1b64075864b129e03f404780f50af615d404f8951087616e42ec40eb8be23fe201fc0f50c7a004c16c81050c4900ee07a8115007618f4084403b807e045407e808f01ea251448e82f71262491430382d50546252c04b895501d600ec243894f0af6027a01fc0f50f4e00fc0fb894f022a15e44a88955117e45e42688713251604ac8bb84c72341045607a8625021f48a4095403f8026251407e80f505ee24c478682d5007d03f607a863b01fa03d431280f50c76042600982d9020b1f5c2bd895112aa257c4a740fd9e2e04aa07ac0f5129204143b8864b01fa027c4aa835512a503f64aa81050ee2192c07a894901fa253c084808f06f616cc2dc906312a1042607a89490b4204143b580fd129e255c2f790a9129612dc399906712ae04143b487890ee2192c3b5874b01ea25243d083ad12a616842db91ef0b1642e42ea85d70342147c11a8439085a10ca082cf6912ad03d607e894f12ae254c07a808f12aa165c082918119aa25441d68e4c820b254c4ab80f512aa04144a587a50f42027c246804522962eac21f843103420984393410581fa4cd44a740ff8b4a1cdc47a40fd92ae3da43b58737197e254a07ac0fd21ba1cdc07a8cbf133903d686e873701ea03f407f85b7075e266c7b480f108c21dc4268864b116e17548c484e9013e04140848147133225fc304837d25f643fa084c3af05a607bc76587bb133225fc1998370820b49cc4b040ff997e24a207ed0dd01ea03f40fb891b125a0ebc1519203125503f67b487710e8e0adc03090dd01ea07dc00981f3108e1af449540f58bde167407a82e70e66411c7b487710ed2192c3c484e7122e17bc2ce80f505ce1ccc27280f79e1a025a07ad35512a9027e4ba8935013e24dc07b8921051603d449e875b0e6e32fc05280fd12e615d45d8829b053103f607b8921126e24f43ad874b0406251a07bc013126e25640fb926f014903d64bc801301e9029e2cb8f690bee16dc44287d90ee2204423082610976192c05385d481eb256449b80f1851e221201cc2d5007103ae14d887f1c8103860f08684810b18ec0424069834601a206cc4b708c9033e17580ce81ab165c41140d18b42176a067c5a3213103369c086a88197013c56d40b1a2d207aa055c46d0c623b92054c43710f5029e06e84071355029605282f3164502960098b62813f16dc49b409b8692229204ad11d22520efc41240919b3e326409a8d70811f02445a4808f16823da43b58737197e2d12047cb4701222d240fb8a51013617dc047828b103602042d99063168502460488713162502469b8830501222d247b4876b0eea1b0436e8095168207dc528812305123e1c04d87d9048a025c0b38f0d13b9026e2d18b46812b2d1c0488b491ed21dc432581d30b6e2d12048c08f05aa02447708b4105aa181c5a382a30cb22d0a048c00b011f02445a48b47011e025c04a801303ee29440918c6481232c845a3809114a20a2c04d8b43129a019c10f86b50eca02948258b4481372c845a3894d00ce02542ba809114a20a2c64c9337194902460fb8094811f02445a48b21013e026c5a185f90c221dc43598095002607dc5898a510512023c10f409b81360254151920281370244009809a814b004c589409f813e2d24048c095129a004c7868b1313ba3cdc1768090813f2c8424c894c812b004c052809f01290296590894d00ce004c5898b411692126430b876b0ee6029432680a7066a0ce459691670202045c79b8148814f2d242fb90e3168902964a68499168200ac04b8d89001e2d1a04fc01316262c8416a809f25fe25340e78f3718ed027e16a8b21168200ac19d894d00ce3274303809d8546434204dc061169102569b88b128123) (ReplayFast.packedGroup 6 0x660018017060a006446a8f690ed61b0402181f70fed006600c805f002d00ce2cb8732802f000c00b86130bee000a00bc76b0e96005c46d88450ed61b04036807103ee1ff417382430b3a23ca00bc017006e1dac0208003012623540fb803280831d2c0398071217100ce3b5874b00e601c485c876b0d8200cc3fb40378ed61cdc01b859f054620fc298816b0a22238a01bc76b0d8200dc0fb803300321fda019c5a3006500de00c88d4806701b4038823e8033000c039807120563da200bc86900e601c400b876b0e96010200bcf690005001e7b4909121b5000e003815b00e601c443480030d7e1d04020400382b6001c00c80030fd60bbc03680710b460a2c12040078006028400c82ed00de01b40388289000e005c120862702e21a5c36d8f86800f001c00c81b105ee1e7a00bc6c30db23e1a003c003002e001c0ad806f0c0e00cc146829b05aa0a8c6e6906f059500ce00c82ed002e001c0368071051208ec362869712461f72006c5f12205000e001815b0131000e001801900e601c425a800d211a1a543a490b900230bcc420400d82b601cc038882b10c60ba42c881f710b9000e0398071001a42e43a987510e921a6438380110032000c0194019800e056c3e682f30fa10046008801702b6214c41888588023005c179808f106220ba006c15b006d000e2cb8011001a000c037807300da01c417684bb07aa23241e9859102e605c421a81b100320d0a019c15b000e005c0af8db710b1001e003801782b621b4179884a800f056c003803305aa00cc00b806f00e601b4692810b1ba500ce0198058802f005c02c801700670bcc0ae4017802e00cc252860700d601bc036921f021a0b541518cf722620fe47444017806612940378071002e016416a8dc280b3028c41540178066129400b805905e61f9c0378071007606e41448db50ebe3702051c2fb1011028617987e6808701b403888f3019e218a020d0b910c500ce02080330146010c050810b82f6487a021c0a300860282051c2f71f39028640482f31009010e036807105aa344a020c0170c0a20ca019c017008208b411780c500664402020c06f00e2372c6f583cf1b8e01642748dc8802f005c050806b083e4b2c9ae804107720a5c30c81e1111d0106039806d1a7200dc2db8098802f028c02180170082017a051c86910b2010442940a180b2023400b8041013321a402fc2f31089016642c804385e6023a020c15f006f21041798862802f214c179882e800f001c00b863b0992408200bc63b26ba00dc6f5900b2342005a01bc24d2521005e2529176800f18ec0ac815b2522005c02080372586001c1f283ef07e602240519133194d001e0ac806d000e402c71e8098806f4a4400b85950f5e05942d887af0086132431d805901420f4401b805f031643a41134037831200dc11340a182b2028402f80a28143171c039806d000e34b469b8d3908be0d3a02fc4c90c7605e4987889100bd010e050835e8083056c00b84c90c763c74020810b243a045c0218fa702f2143a021c4c900e601b4038818b038a345c61e910d0086343c10b8d20822f18ec2528329234a141a085c15b1e3a0104786816b070e005c90f9291099213940ac806d00e2045c0c480071cda042c0b38d19194236ec8d08d111a7e1514699416780da01c40b38d1519d6328409b8d0d040a1e7a0b3c15b08be215417b8812821701cc0368d2d1a6e33b409b810a81330264006806d00e230cc68c86731a29045e0ac8099001a01bc038811702f2028c1158d531b9237143398c70822f1324998930e81470264006806f00e6045a020cf1d002e4a44264863b02b20264006806f00e6112c3ef8e1b1fbe0104051817907ca045e6ed8c731aae19cc6ec40a3831212941fb40418b8e01cc03683e107e634dc69a8d39000e30f469085d30286268200bd2910c760104051801702ce1f7c1f0817719f9028e020811702264a44039806d00e202841af836507c20fcc2138d16814314e49824041822e4a442ca80a3008202840bd816502ea0a6c0b6417582ea05f403387a905121e6a0bec07300da01c41c48c3d1866105c72d845082eb01cc03680712342345c61e8ca1042e343a0b6c07300da34746908c35071a468468f416580da01c442787f110f221cc175828926ca2322050c4c900de01b403880a1030e33cc61781c51942010c678821719e9028602084c9022618ec050404181464a4431d8fdf099213940ac807300da059c0b281770a1e0f6c69b80411a5a0e6461e4167899205f4437416580de01b467f8cf9185e33d41cc8108814718ec49d80178c763c5c2648387022613940ac80a1002e05dc28584a5008102862ad87b2802f026400180a3014201bc036818719fa33fc617900919ce468409e801719f5010600180a100e601b469b8d07008230f20b1c0590fdd057641582f71009056e0ad877d02c618cc2ca88f702ba1f840ad807300da01c40b288df0b5a200447e82ef21720a2c0b6416591ee436c3a68739197d058e449815a82bb056c2c982d3104e0bec425415b8e2623440ad815c82bf01cc036807119c642cc85c415b82b61f8403980711e1a22ec04b88fd0be623dc09490b90e921e040af88df03ee2004173884a82bf4944023880082b7234425a815b100223dc0fb88df00e601c42c882e910950576039806d00e2)) (q (ReplayFast.packedGroup 6 0xb4c37e930913260b7c16e88b91b8502fe05f842b008902fe04685af03de02fc9659096821700a45fb41098026005c16d403f870e00fa082c26304da086207ec227074a028a07dcf21012d03e6790801681ef183463f80e981c24072071c59f0f2d037e24a80a281b30c0c368803a80ab015412240cf85a60082063c27f0856134421e40c58676028a05ec0370206036205ccf2101410136173804c816f07dc88f81ef0dfa4c2405b803525660cac8b4811a816f0b4c37e82a301e6431a05ac59b002d02be1ca80a2814f467c60040a596ba16dc5ad400da2c61b7400640a38026005c42440958a2a0252050c013002e018204fc5130a32306204ec41d1ff9026689b8ff0812308946dc4039807201ee5c28f690ee202445c181f716fa02f45c04039812201ec5bf833101323c7401c4099802e0cc2048c09114c201ec5bf833117060a6c14582d5002e15e4721409194c22e045c29355170501ee5c185b900f62df40fb8543170629845c090790e961d6c49e403b81ba101c01d407b970601e45c2881d0662181c0ff82d5213901e62cf91b480e717bc39940038006029a038c003027101be001872680d7000c994404f800635d2025c0030de900ee001866c805b2f9c53e8221166900862bb8020802f00b416a8071002d00b695a8017007e0a8c306804b25fe3c6408981dd024e00ec016807b009e4a342fa403ba56a0a8c0258f19021a00ec00b8e5718c215442c1404b8c1a4ad401d80171e32012c0fb80290b0607d42a88c94809700fc0278f19256a0a8c863812d009631847f7404f802601dc03c882d10a21fcc9678289009d00ee1518607059200ec00b82a303ee16042a88e56807700ec30382a317720b22027cdcd05c238b201dc03f0026148c9b38850802f00fc49b82a30026005c01d804f013207dc15a80a50b3e46d417f857d00d61dfc42889e916ca12e40828b5e80d702647a68f9f048e34a41b48dd5058a05844ec404f807e24dc027828f002e00ec04f8f6901e21dd436e836d1401013e00b803f126e013c0fb80a50b3e004c04e404f856600fc04f80130536042464c8d710286397201dc017007e24dc009803b009e04244428b66809f005c009803f007624dc0fb80a50b3e027201dc03f126e004c147803b1e32390c025810d213e4ad42e5910a8077005c307804f0992004c159806b0536094c12881ef03ea18d483e81890a02140c9bd80f90076425c7eb406b856600fc49b828f013e32640488d710582050c0354017802e01bc01f8013122901be009860705aa1f3c90f861f009604349b085cb00de182a00bc017007e01cc5014017807e24dc04f801302b201cc5b5828f05da06c418580a10daa1b5c36e80a50d821ac40fb82190536026453781ff002e0acc2d182450c5a05a46b540a1807e24dc2cf809f002605640398b6b03620bb41478895014212e418584af17661b5439b90e71ea2268c082809880e70b543e780728143167c2f8828f01f9027687d8b6681330a6c0848e4280e700fc00982d5013e073c4108df080df00fc5ba404f807e027c009804f1e1a2612027ccc31cfe0acc05a826b20e60b048a99137275e01aa01fc06f009e00fc62f82d500e30a8c2c385351cad01be027803f1205013e3068149009e4074151802921a100fe01f832705461834037807100e60e142b382d080e703141c1936e80e34acc01f806f025a01c419383850a42183404e85210052494a038c60d054602e439e406f83c64aca028c209056604ea01fc03f05460cbc72b403f807e01c416a8c3900a20e0c2c2405180de0e1201fc60d05464154039806f007e02dc105927f025a0aa42b1803504fa07d4419403f80e20144009841905aa0264063803f101e123424c87ad0e061ed204cd055054604bc2b3927e80e7004c03980b7209d01ce009829b2566415415185290ac249fc096888e80a34154151807300a204b493f405180e603a407380e3015e01c416a82a30566450423780df02ae0494028927680e74154151856680e301c430690550546159c1644071939201c42c083850172148a038c9c900df0a8c2ac406d85f62d42035d2b71cb9017e15f80fb200100ee73682bf1cad00de01d803700d501662f9902e806f00dc4c1805f133e17c4036892f00b2246403f89a880db00dc4c1805f133e1694009803b0f9224444a182d303de01b475d8593131a2464508833d05d23baa036c05f133e26a401b87ed209a269a02fc03b03ee24bc4d4805f13460fc4036405f802607dc49789a9051600dc4c185a90f9207cc037898d0be612dc02f89a680df15dc2f24037806e267c03781f7125d01be4d48013006e267c8c089a307e200ec036c93d0eb61d2c10189a6806f26a401d8071007600dc48c82e91ffe01bc91a89a6806f3c344c685f31352004c01d8037004a46040fb806f07e201b201bc9a90076267c01b8071925e02ec4d3406f81ee128a036c92f05ce1e8a035c2f312d1017e497803b118a0b9c7614059925e260c2d480590f5e263419e89a90516265a02cc92f00be1aac19a805880bf260c4c6833d00b3260c2d489a90fda0a2c91d4043829a0542020c7810e7635da01bc9a9008e269a00cc311163d005e2f880a503ee004c5b585f1014a0a8c5378289053623342c28c288023015c029821c800f167438c40038032000c0038011002d) (ReplayFast.packedGroup 6 0x7c01e8f690ed21e243b8864b110a165c90291ef04fe10ac268843d011e010e0008042807b3da43b8864b0002023c5a68035916e036200fcf690ee2192c008801d023e0284000801f11ae301401a86fd26122b540f7810d004e003c1a28bdd0b9610dc8f28c14806b000417d8afa803f3da43b487890ee2192c08f8001110a165c90291ef04fe10ac17d84d1087a007c94c88b715b9007e37e899305a60c5413b880a803b00043078f690ee2192c00e801f006a00f41458a8b152a22dc17d8a75017e03ba01ec001182e2a5c17d803c806b0bec8ed8001006a305c54b803d95fa013456a8096806b0004442808115f6308460a401f8002007400f804b05f62bec4428afc803f09fc444401d9e1a00045298f690eda476c00085ef003a025c5a680cd0c8500760008b4f0c7e071c00089651699004600080110fde000400f8885003a2e4a00fc00100690046000801f002200d600e8b94802302847908f690ed21e243b8864b0002003c008801d85e60072008c0111725007e6d38f690ed21e243b8864b000200741798b9310b62e545b88885116e48148f782850522101c17e806e803b00045a68b4f01e22c52008d205110a031c8f74001803a024c000802900210076008860f02a20002008c147002200747b4876b0e6e4a0c07b82a30a5a369c7b4876b0e6e14c42888be500f2238c5f1401d80220a8c0718f690ed61cdc29885111cad004600880a1000216bc00e844b19c9007600081471ed21dac39b80a11e42004465f834514f61bf42f78097006900467b4876b0e6e32fc00081471ed21dac050801d003e3c842d785ef0022224c7fa80350c4e00f46ae8054807b278c17989f4806b3fd43b6876b0a5a190c075803d134900460008147003a007c0f78011011600d400080870b5e183c74584c10c821bf41698f4d265a13ec18a4011800202843078147003a07bc00885af03aa3a2c32082d306e1004600081f50022028202ac20f1675007e04681f525961f4a00ec0a11e4200047b4876b0e6e16bc03b8075062632fc42182f310ca1bf46d9801f1d91004600e87d280033da43b58737197e01ac2cf80550022024c7b4876b0e6e0adc296860f26120b4c98581fd1afa439c299800103ae078c0488e330afe01cc35686f3110638cc7b487710c96229c71a88ad0aaa38ba039cf690ed61cdc87387710c961acc15b8207050a04149a4406b80aa3da43b58737197e2a8202ac1530022024c296804b8c7e0b4c151831726160ed41638fb11169004602580551ed21dac3b887370c9600447778cbf007b0bcc5ac40119ed21dd436e87710c961acc3b587370096054c272803d077a02841c38055022e183c17980f5002232fc5ac40119d6a0a342de85bb036e110417c801080ab012c0a9814706f200e47b4876b0c1e045c3ea84d90e6e14b40508121144211742e3857f1d61012e08b852d0bde028402a84e51ed21dac3b7804b01a63c8404b811a8097015427280a1022e14b4459804b01f61f6202ac0a100aa29ac53180791442299a02ac2f301420e1c08b852d14b215243f28a49051e17dc7b482bb19921f643ba85bb0b7a1b748b184ef01b601ac3878fb30079012e08b815314c63da452f876f0ed500f601e80731e1a3da43ba86dd0ee2192c359876b0d821cdc01e8159022e02841c3804b007203fc4ad8a5f16ee0a2c48f84910b76048402a8d728097012c04180ff0ae5020e1798b32809702841c3808301a60a347778eb51af6102406d844104de064c008c7090022012a069c2f31499020e39b81170bde03fc399856f078e3ad2039c52d23b500f6050803d1e4201cc7b4876b0e6e0552039c52d140d00f67b4876b0e6e01cc01e8cbf13e900f603982f1022e00f417989ac807b3da43ba86dd0ee21acc3b586c10e6e169c0908e211f0e0a2496388990a620f2c11e8219007a034c041851704ce1984103411ba3b61cca039c1171ed21dac29691db00e61cdc25c811b197e262208dc1171ed21dac29691db00e612e401c87750dba06c4443830a822f3da43b58737197e29a207bc5a511e903361739355169d01b619b80a280bb011402e904d053901160229145172e004c470806d15fe1834169930901ee0a8480e4045a6fe03347868877181201144cf40cd823e302408b8be1057a3c345fc8037183203345a8811b0dfa0bec57f411b983612cc2db810106f61d6c3b187110e961cc423184f30bc2445c8fe4117898623840468013068a045c0f78b1e822f4d7447083110227004c07cc345052d011654c80f9022628b47da8bf9020606cc17784e5019a12c47be80450c5a134434c816f21fd044e5a88fb517f212c47be8a9905ce1e043bd87490f123ed460d8c1907f616dc85c890711a503e660d8fb916a22fe454c82fb15fe18345f0843709fa2f645cb404585de20a2021c04310fa2cba021c04309660bec56e40438bde0bec56e84371f0a0b9c30784e515ba28fc02184371142011206cc5ef0b2e3da43b587710ed2192c3c480bf165e221427382f304fe00cc2a582df05ba2dc450482d30dfa264c9278dc2817f3da43b5860d0bde139405f80d9006603e404b40d997b2312a05fcf690ee2192c3b582b70bde13942cb8029012e00cc05f88390b6e4814442846109aa0c1c13080d8817f13940148b2509ca00a404b85ef1ed21dac01980bf13ca))) (q (q (ReplayFast.packedGroup 6 0x1ee0e0835e808714b408340359126025a001c0030116010c01a90c28087000c3a7808a80770bec01d40038116023402280cd0006460402184b9004a005c03d82f7010d010e045808d008a03340019181004a005c02182f70075023600e80a7019a022c2db8cbf248e1cdc3ad893d017a12e40218fff011902f60418fff0071029e00f84b90125000e04585ab014e0d4c2258002814f161406385c702123a12045c0bd012e3c84009801701d60bdc03a84b5007501ce04382fb00b90076039801d05e6022a000c001014d01160008044814b0004052402d800200b201bc001006d0436000812880fb000403e404980020122085c00113450416000830e81ff00043c240fb80021a4207ac001061903c600091ec81df00041bf40eb8002473200dc0010035038e000827281b700041f340d980020fb2069c001027d034600087b6819b000450840c780022e9a05fc001255102f600091c88173000447f40b780022c72058c00115c502a60008a7c814300045bc409f80022fa2049c0011465023600089c0811700045d0408780022bba041c001151102060008aa480ff00045494079800229b203bc001182501d60008af880e700045ad407180022cd2037c00114b501ae0008b5c80c3000455b405d80022cfa02ac001109901360008a46809700045854043800227e201fc00113cd00ee00089d4803f0004601401d80022d6c01f8a3105d200ec38f8c010be6007c02187810f061cec38b801d0c7e3ffc25e8be7211e02f4022401d803a010e000801f016e257200ec0011846004c00f81f7003900fe000801f11f200fc00cc019002500fe000801f1846047c5f3803b012e300401b9379007a00fc23381010dfa24e201fc00118221c5438887050e5a0f3448384f2807b000419e81f7008900ee0a6801f80022a8c009801f146200ec2cd8c010e3e17cc01f8be700fe308a01dc0011546011401d89a30762308a01dc00111f200ec98482a3076a1b2201dc0011271007e000801f002600ec2cd8097007e47b401e403f8002004c2cd8c010be62a8c5ad82e72302308c1ae89a2807b0004009803b0b3630042f9801f18222a8c5ad82e7012e1e043258be701a2308a01dc001003e308c0008aa3008a17c47da8c1100262d6c173828b0762268c0548be71e42025c3c082a50f461acc365401f803e33040008c230f5e30042f9801315462d6c173844b17ce12dc1ae82fb1346033c584401f80021ebc0098aa3008a3ed4660842b0896308c145805d24750076000801d18023c84210401d80021d5c51882e9008a304422d801f007618241be801d036600da01dc0010eae28c41748c11008a03ac3c6845b003e1d0c2f889a3013e0bec8bc8e63098a2c241b584ed0c1a007200fc00126f200da00ecf3f09a211f2008c011153a0a3c533401185120a2c5cd400f948a0a3c51b4001801e00042cd80a0801f003c00e827b0001003e00e800f012e007c00889fb0a5e15a401d8b0d153900ee9aa8a5505f6290200fc01d001e00040fb8f690ee21d1c00f8f61075e00ec17d8a44803f17dc04b801f007a0b9c68085a305f62c1a01ed1fb16b1007e7b487710e8e025c2ce83af003e14ba01dc8471469007e4238d4a803b00040fd82a3003e149400e86fd003e043400081fb001e133c9ad86c72565007e00e80a100020b4c01081f303f607dc0078f690ed6025c2f7801f0e6647743fc8ecd0fc5007e4de8881137d00760078001003a16542d5853f003e02c43ec401f800200742d581f71ed21dc4325800f024629a41ad88b71635007600e8001098212bc0fb91dd0fb2130c00081f70dd50076007860f0c8218d2007c00103f6003c05080610c1a078425e84d922321bc2007c011001e000405081fb003a12f4449853b09b2419c73390ca803b18fc2d5835303aa46f43ef401183ee0002007c00f10ee2a9c030400f8142112c00085ab06a6000e0ea84bd09b24b6428490cb00d10006000801d001e000c3ec80b9140d00060078011000212bc00f91c708da00d609a8702803f02e4007401d8006004400089de801f0004008800313be007c001801d0fb2004400180010972003a00ec0010039007e00191da803b2a045fa935517ed003e51489b926aa28aa001c011000217bc7b4876b000628a460b801d17ea12e4007854b1699007601480e112f5000e008801d0142007c0008003169e0ebc5108b4a8007369c1c38001006a0bec0018aa7139d000e00082e9078222740014035800228ac1e08bde803f112c00f8a2109b2183496c82ab1ded007e2d7889300c100767b487710c96000400e801f006a004400e801f1ed21dac000860f007a116c01d8641118e3a2c6d3403b800228ac25a8f690ed617bc05b803a807b0074000810b003f000400f909b15f900ee2a58b4e803f00047b487690f121dc4325876b0e9617dc2f784d323de2214273804309a2135414880330b6e165c119801f075a42e42c582dd03b620e4219401f8982129a00ec0110002301c7f58a1f25323da43b4878923de22141428001117a06843b8864b240a00ec368829100e21c2420380f1056e0c0c1e0803f08810066261808d26ba044c1a281ef00310046008801d0002183c00f8c1711ba2d3c01e86fd26120b4c4c981ef021a172c95985c70afe469c6d6403d800224ca00fc001003e2d34008801d023e) (ReplayFast.packedGroup 6 0x9401680f3208214241ac402d800e00646c88c67028a04aa012c007003200946298c7b028204aa012c025004f00640114025828a050c6b04023800e04aa010c007003204ac003806719760334198401f819a037c015401d80ce315200dc0070661006600082d50009005e00080071b6d00563ea922c8027019c62b400580021c4c00240078e260002002c001000a005c9248001000a0a8c30382cb059200048868013000e00a4310812d0c5e18c49c2910b03ba47d490f8f09004e0964642817b0959004e0008fd5002d0016000812b000a004c03381f70af625dc14d8133253a378430188030f6214840fd862f03ba0ad464a809b1b45004e00281f705364df40098c8e800b001400a800500520cc40038359014e328a00ac06702550016557800706b200540148331000a00042bc932b0c423784014833100320a6c7df8023073e0e84734833d04a20dcc1fe4019800215e46f08e1e802b4c0c000401385160a247f44007849e0002001c1430255000601480070066006c00e85b7000218345ec803313260b4c009801b0042171c71a81050a450006003801d0b6e000c003800100360bec026808705ce0052001c003011e006443b80328033001c00d806f000200742db805d0be623b401f4003800e00742db805d0be6000400d810d00061d6c39980d3000e00742db84e500061d8c398800100ba17cc086875b0e661d2c380801b00de00dc245801f00e2006427984c309a2129c1d683d3047242e200fc01b00de001c000801d24a201142db80030eba1d1402a8033002646040858fa100c20b4c2914003803601bc003828b021a175a000c033012e000400992750005000601980970c7e000c0e38013003602ac00e8001006a12dc2d8802d01d60bec00f80b0800300740198013000602ac04b863f038e006c003808301de000405d82fb008a021c00fc6fd05a6264c18e80210ae238d200dc01d000e07dc022801b0b6e1cd4826801f012e006416e9234803f001c019801f03ee011465f873705a618fc06a401f80e6009417d801b00e207dc022803b01ee1cdc012801b014a007a01dc0330076004a012c00703ee011400d8033002602c407b87370eb6009403a803b94420422012c8b70039007e3ad8007021a175417d8018803700cc00d81f50982001c00e85b7003e0eb4001810d03ee011401286bb066a018c25684a70e6a22e426886fd0d060b74030402583ee011400e80070856413200fc01d000e16dc0fb87bf0089006e003804700390066047843700e1001e003801901260ba403540198066001c315801f0172043403582e70102047c00c809f03ee011401e801b0dfa0404064918508cd001e0128097000e007c2f98033021a01ac01d80930e661cb4260804105f6012c37e93091171010603b84a909a200dc0648f1a807701ac00380330076010417d804a808302e400982d301f100ee012806b0066020400e801b04420b4c4c980c91c610096003803300260094510803a800f027c00e801f000e011408685f3096e0102003c10d003e17cc04f84b70f021d24019801303ee001c03582fb019e012a003c081003a042c003822100d500ce03e801d009202fc2f9810d0b6e000c07d80330f021d6c2eb80d110ce02d2024c07f00fa043403c804901b60b9402e8071051e07dc022801d014a366c6bb404980f201fc02482f301550126024807900fe01f408680bf00b20bcc03840598be60252024c059009101e601c807f0142043405484b700b201e42f9807d012b00742db8095016902a602c80b700fe028403c803900fa007405480b583ee0112054c5b7067a0b746704059815200e403f80a1096e17cc03e84c3021a036405b805911921ccc36687490f1a00742db82210ffe163c46985e3075a134408382e28157017425b8070815301f403f801d0b6e0bcc02e80710be612dc22a407f815201f40a7810d002e0074055810b018e011c06880ff00fe0eb4713404783ee011c02240ab803a005c8c08045008e007405d8048815301f40a7810d002e02dc147801d014a175c3ad874b0152460493780448153007408591b1075a01fc022804701fd01fe2d58cd5112d018e031801c805300a403f8012805302ac014814e80ff02ac03f90a9015200ec08580450e060cd40708f2101e23c3400180f5099902a605a802903e101fe05a802903e202ac0708f2101e200a4085859b008a144c78680030186038c2dc83b100fe02a43aa804c8187011428982a4816b49a423790c501c202ac05a860924a502d602285f100060cd479080f102161f6c39d80d30f0102ae055860521be046407480c30052181486f831b02220c9c05a90168223030c055846b0c62160477240c38052181486f831b03e207241c180c308d618c43108ee5055e3ae2061c0290c0a437c18d8111023211a488c8f408157030c055853d08dd030e4bb860500520464088831b19be0ac42f640b581863cb49724029816a1834014811302324072089c60d0052494c237407d80fa01aa084c1f7007715fc01d80c70b8e3a141598d86820f052c2554043808625c201dc7130f26040437e80730e2621dc08086fd006e040c01d803e81d716dc04f40a3872e028a032c0650145019e03380a2819b123c05140bd8736028a053c4870145026686b8eb8811b454c04c408b8202215a01ac45b0069)) (q (ReplayFast.packedGroup 6 0x11e015935c808700ac03c4039805223aa009c0cd002500ae0678006803f1604003401380ce325c0418cc4801b01340124007804e001c00681030032040404a80810026027c0458006802718c403b400d8052006400d4007800e0064006806f03ee00a40338013000a030c657400d810200a40068039002a122c0168d84802b0064055400d803202ac01480190036122c0dc8019009601dc318804f008e1344666872b0f120bdc8bc8ab0800f00640128081005200c400f800d00720054003848b003236140f880110b8e00847594015805a35c2006c029012e0064024800d002a00ac0f482f70eb600ec0e9402b80324b5200ac5f30176005417b8a3e802b00a404b85a305d60bdc02191e2801b00a404b8019009200ac0dc800d002a2a02006c029005606e404b80a10019013e00081f11ac5007e0188019003d012602580190062002c00fc0290102007c024804d85160232025c019004b1214012404980ce325a023c06f0f7a12a2021c1b915e100ee01d85b700ba0bcc559403b8cd600ca017c029007100862dc80210b7e0064583402185ee16fc2dc8046802f008c00d848b0155003e62c8c6d026e3312002c2550009002602f800480070ab400240018052001400b8009000200ec01e854306be027407e855d0a9e003c0178043000601240188ed704e208cc12d91a10042322c4fb8091056e0ae408a8c628043015c05e8e971c6e3a3c0ec8589081e024403280208093324405e8e488087385c05e8c828007003c000803b001200f400b835f04be000c65580dd005a313c0028001007600f400b835f0012003c655809d1962102401780fd0ab2017c631819d026e013a001c02f000200ec00480bd000500be00780010076002401e801706be03f42ae8cad1c324af400280010076005c01e835f013a003c74e800901fa157470c826d1d2632b406b80530812150c13f80311dae43ac11981d923423a442c4809100430c0435c400f800a000401d8009007a005c1af80fd0aba02740078021005e028c64b8c89198a00c476b8271046632348d081d91972405472a8f80805f0084000803d0076005c0048cbb00ce010a010c001007600240578002802f008400b804a80430014014800100760084039935d0195008600c80010076002407e83810706153c4be806b022a008401780890a9900be00284cf03120fdc157809922010086004806b00d202cc1fb40098052039c000803b1db601ac004805b08f9003e02a828f0df62f7c0368bf68013000401d800f083245fc05b8001007600f40638009000a000401d90f5007a001400c85cf056635b46488e4b0286008a004c005000200ec76d800f0aaa00f40398009016a03142e780b1019a3a62007c00100763b6c8c34001800a0acc00c806b00ea01c4042800103de083405c804b010e003c03f862f0b9a15ac0fa879902f202b2000c0290001003e038804b0c62029a000c001007201ac03a80710042021463a8019011a003c012c0bf0065003e1458e5d0916008a000c06b00ea0004038804b010e009400c8097035e003c00a82f714750056175801505ee2b9a007c06b00ea0004038804b0032025c0d7800f05d60232007c06b00ea01c40438025005e476c2f991e305ee003a017c5f305120c2c08d86d4804b0014318862f00d61484017809b07f20acc3438646804301ac03a80710032025c0d7802b0be6008405282f701a50086035807500e2025c000802b004a0294035807500e200842d185f30c861ce4005804d197e0122069caf7147a168c9044001803201ac03a803100e2021406980011cb9034e01880b1003e391c93b409d8076155404e80fc805f00bc81940d180e2142a053d009013d013e07682b9009d000600080a70035033e03980048193006480040c78032030e00d80c50125015601c80c500da0152003c007242d003e003800e8023001c00840c1800e3d7a05fc0071fcd0216003915280d3001c0344001810a0002005c00b000102ee00387ee8173001c06040b79062000205ac007110d02c6003887e8157001c1ac40a9800e0ff2052c007024502860039024813f001c3d54095800e2712049c007155d023e003932a811b001c9be4087800e4d82041c0071f7d0206982800080ff001c89b407da4da000203cd00d000101de772800080eb187400040738c360002038c63b000101be302800080d7180c0004063800e27ca030c007173101760038ac48073001c01c4059800e2dca02ac00716e101360038b868097001c0e74049800e2e2a023c007173d011600389628083001c5c8403f800e2e6a01ec575000100ee2bc8000806f001c5614035800e2b02019c007158d00c6003829a805f15ec0004025800e298a010c00717190026000800702c5000e0168003000e00640108009025632ec000806700323abc2bc8de1131d00860108009800e00640044021803213940109115004a37e40038019025613940d989c509861eaa012c00701ca0232010c019000e360465d85c51b5d000e0018007000200840128005056600641ac83310256360408189c52522094c4c74025800e000400c8de11e3a0d62001c02d000600640118137027a314a001c021004a00b400c80030002001c002805f0c0a40042f68031005e002c1ac8f1d0a55000e00380191a9a000c633402d85660012012c0070032) (q (ReplayFast.packedGroup 4 0x14400484df097a0342004c0050032001c0988f2d0072006c04980a9067a31e40a08c4e8007009c007800b0012001400c800700de00b40018c43009a318c22f801a80130004002806f008603240048f04801702dc00080050086476c0028019011e024c006800a801f0004021800f000a09fc00c8025011e024c2cf800a801f00040038137023a00640218011005a312408782b9005200842e3800e802300646f0400b9c2a20fa003c0010086171c00080111912001c65a800b008633142a2803f0b6e0182008c0010032010c1098012800f000400c8043000e08441098def0451001e00280010016010c1b5801d008200bc003839f195a0cf402c80110062130401540118002010c0058045005e325c008802d008e31540818062803b0014644800b0032081401980350b3e00ec2fe83de80273314010808e801700640008043004a023c1478c970106008466240058016000600c804b000e006c0118001007a0014047828f0042004a000c001003d0016003803d0032023c025802300ce006c06685c7018216d46624001800e0064011801b019a019c0378001007a07240278cad000a012400e8103012900de00c808e805300dc1478b02802f00a400b400580520012027c029018501360148366809300a403d402b80563b7200dc0290035) (ReplayFast.packedGroup 1 0x1008600dc00180050096167c00388a3102e1d6a003c2171039001600280190125000e00184e50032005c0034003802a0004013800300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29881 : (runProg 6 (evenMask 217) (s29881,get4 s29881 0) p29881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4247,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z922 20),(R Z4998 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1977,(R Z5784 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7586 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,Z4488,Z268,Z268⟩,⟨(R u20 Z1183 20),Z5271,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R Z6808 u28 28) u68 68),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3427,(R (R Z7765 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z440,(R Z4734 u76 76),Z440,Z440⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5499 u117 117),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2490,Z6934,Z2490,Z2490⟩,Z3672⟩,⟨⟨Z696,(R (R Z4855 u76 76) u117 117),Z696,Z696⟩,⟨(R u107 Z1805 107),(R Z5613 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7163 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4358 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5037,Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z5866 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7616 u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z4532,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5307 u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2268,(R (R Z6843 u28 28) u68 68),Z2268,Z2268⟩,⟨Z3472,Z7824,Z3472,Z3472⟩⟩,⟨⟨Z499,(R Z4772 u76 76),Z499,Z499⟩,⟨(R u1 Z1663 1),(R Z5525 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3750⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4895 u76 76) u120 120),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1850,(R Z5648 u117 117),Z1850,Z1850⟩,⟨(R u62 Z2786 62),Z7247,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z3993 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1100,Z5217,Z1100,Z1100⟩,⟨Z2052,(R (R Z6727 u68 68) u108 108),Z2052,Z2052⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7693 u28 28) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4654,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z6878 u68 68) u108 108),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3528⟩,⟨⟨Z559,(R (R Z4810 u76 76) u120 120),Z559,Z559⟩,⟨Z1735,(R Z5566 u93 93),Z1735,Z1735⟩,⟨(R Z2607 u122 122),(R Z7036 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3784⟩,⟨⟨Z794,Z4935,Z794,Z794⟩,⟨Z1926,(R (R Z5702 u117 117) u120 120),Z1926,Z1926⟩,⟨(R u63 Z2842 63),Z7332,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4451,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5237,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2157,(R (R Z6754 u28 28) u68 68),Z2157,Z2157⟩,⟨Z3378,(R Z7732 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 Z1461 31),(R Z5461 u120 120),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6898,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3633⟩,⟨⟨Z661,(R Z4832 u76 76),Z661,Z661⟩,⟨Z1760,Z5591,Z1760,Z1760⟩,⟨Z2655,Z7077,Z2655,Z2655⟩,Z3830⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4974 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1956,Z5741,Z1956,Z1956⟩,⟨(R u57 Z2945 57),Z7416,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,Z5006,Z956,Z956⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z291,Z4495,Z291,Z291⟩,⟨(R u20 Z1193 20),Z5275,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2254,(R (R Z6814 u68 68) u108 108),Z2254,Z2254⟩,⟨Z3441,(R Z7799 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z464 u26 26),(R Z4739 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u31 Z1614 31),(R Z5504 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2502 u108 108),(R Z6942 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3689⟩,⟨⟨(R Z703 u94 94),(R (R Z4864 u76 76) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,Z5633,Z1819,Z1819⟩,⟨Z2735,Z7173,Z2735,Z2735⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5043 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z6525 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3192 62),(R (R Z7628 u52 52) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4547,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5420 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z6857 u68 68),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3503,(R Z7833 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z518 u43 43),(R Z4778 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1692 65),(R Z5530 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R u71 Z742 71),(R (R Z4901 u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5659 u117 117),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u62 Z2792 62),Z7273,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4414 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5222 u93 93),Z1105,Z1105⟩,⟨Z2056,(R Z6735 u68 68),Z2056,Z2056⟩,⟨Z3328,Z7707,Z3328,Z3328⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z334,Z334⟩,⟨(R Z1389 u95 95),Z5441,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩,⟨⟨(R Z572 u28 28),(R (R Z4815 u76 76) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1741,(R Z5570 u93 93),Z1741,Z1741⟩,⟨(R Z2634 u52 52),Z7042,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3801⟩,⟨⟨Z804,Z4955,Z804,Z804⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7339 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4459 u120 120),Z163,Z163⟩,⟨(R u7 Z1145 7),(R Z5243 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R (R Z6760 u68 68) u108 108),Z2180,Z2180⟩,⟨Z3385,(R (R Z7744 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),(R Z4699 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1510 62),Z5468,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2459,Z6902,Z2459,Z2459⟩,Z3642⟩,⟨⟨Z670,(R Z4836 u76 76),Z670,Z670⟩,⟨Z1764,(R Z5595 u120 120),Z1764,Z1764⟩,⟨Z2660,(R Z7103 u108 108),Z2660,Z2660⟩,Z3858⟩,⟨⟨(R u65 Z853 65),Z4979,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1962,(R Z5750 u120 120),Z1962,Z1962⟩,⟨(R u121 Z2957 121),(R Z7440 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4330,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5848 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7595 u28 28) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z295,(R Z4504 u120 120),Z295,Z295⟩,⟨(R u20 Z1201 20),(R Z5295 u120 120),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2258,(R Z6831 u68 68),Z2258,Z2258⟩,⟨Z3447,(R Z7804 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u90 Z476 90),(R Z4745 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1651,(R Z5511 u93 93),Z1651,Z1651⟩,⟨Z2507,(R Z6967 u108 108),Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u7 Z710 7),(R Z4884 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R Z2744 u61 61),Z7197,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4380 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5052 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2036,(R Z6716 u68 68),Z2036,Z2036⟩,⟨(R u126 Z3202 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4564,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5426 u93 93),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2360 62),(R Z6862 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3510,(R (R Z7849 u52 52) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4799 u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u18 18) u52 52),Z7017,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3762⟩,⟨⟨Z770,Z4925,Z770,Z770⟩,⟨Z1894,(R Z5669 u120 120),Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7288 u52 52) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨Z88,Z4424,Z88,Z88⟩,⟨(R u82 Z1114 82),(R Z5228 u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2079 u120 120),(R Z6741 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z338 7),Z4667,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u95 95),Z5448,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3611⟩,⟨⟨(R Z625 u45 45),(R (R Z4821 u76 76) u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1749,(R Z5575 u93 93),Z1749,Z1749⟩,⟨Z2643,Z7055,Z2643,Z2643⟩,Z3808⟩,⟨⟨Z808,(R Z4962 u117 117),Z808,Z808⟩,⟨Z1947,Z5732,Z1947,Z1947⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7355 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4470,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5258,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z6767 u68 68),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3412,(R (R Z7752 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4710 u117 117) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1554 31),Z5488,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2472,Z6919,Z2472,Z2472⟩,Z3649⟩,⟨⟨Z676,(R Z4843 u76 76),Z676,Z676⟩,⟨Z1788,Z5602,Z1788,Z1788⟩,⟨Z2664,(R Z7126 u52 52),Z2664,Z2664⟩,Z3862⟩,⟨⟨(R u82 Z897 82),Z4985,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1968,(R Z5771 u120 120),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7451 u28 28) u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z5017 u117 117),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z5858 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3104,(R Z7608 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z302 7),Z4516,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),Z5301,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2262,(R (R Z6837 u52 52) u68 68),Z2262,Z2262⟩,⟨Z3458,(R Z7812 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z486 90),(R Z4749 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5517 u93 93) u117 117),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u57 Z2518 57),(R Z6978 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3725⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4889 u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1833,(R Z5643 u117 117),Z1833,Z1833⟩,⟨(R u62 Z2777 62),(R Z7223 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4397 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1084,Z5210,Z1084,Z1084⟩,⟨Z2046,(R Z6723 u68 68),Z2046,Z2046⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7663 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4582,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 Z1358 31),Z5431,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2367 62),(R (R Z6870 u68 68) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨Z551,(R Z4803 u76 76),Z551,Z551⟩,⟨Z1724,(R Z5545 u93 93),Z1724,Z1724⟩,⟨Z2598,Z7026,Z2598,Z2598⟩,Z3778⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨(R u109 Z1902 109),Z5696,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u63 Z2830 63),Z7300,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5232 u93 93) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2091 57),(R Z6747 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,(R Z7723 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z342 7),(R Z4682 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1433 90),Z5454,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z6894,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3617⟩,⟨⟨Z652,(R Z4826 u76 76),Z652,Z652⟩,⟨Z1755,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1755,Z1755⟩,⟨Z2647,(R Z7064 u108 108),Z2647,Z2647⟩,Z3824⟩,⟨⟨(R u1 Z823 1),(R Z4967 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1952,Z5736,Z1952,Z1952⟩,⟨(R (R Z2903 u52 52) u64 64),Z7371,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4475,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5264 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2234 107),(R Z6785 u68 68),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3420,(R Z7758 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z424 65),(R Z4716 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5492,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2482,Z6924,Z2482,Z2482⟩,Z3665⟩,⟨⟨Z680,(R Z4847 u76 76),Z680,Z680⟩,⟨Z1794,Z5606,Z1794,Z1794⟩,⟨Z2700,Z7153,Z2700,Z2700⟩,Z3868⟩,⟨⟨(R u82 Z909 82),Z4989,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨(R u57 Z3020 57),(R Z7479 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z924 20),Z5000,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1981 7),(R Z5786 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7587,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,Z4490,Z269,Z269⟩,⟨(R u20 Z1187 20),Z5272,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z6810 u68 68),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3428,(R (R Z7766 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨Z453,(R Z4736 u76 76),Z453,Z453⟩,⟨(R u31 Z1574 31),(R Z5500 u120 120),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2495,Z6938,Z2495,Z2495⟩,Z3674⟩,⟨⟨(R Z699 u94 94),(R Z4857 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u107 Z1808 107),(R Z5614 u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2716 u84 84),(R Z7165 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4360 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5038 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R (R Z5869 u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7623 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z4535,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5308 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u109 Z2325 109),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3475,(R Z7825 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z514,(R Z4773 u76 76),Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z5526 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6993 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3752⟩,⟨⟨(R u71 Z733 71),(R Z4896 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1856,(R Z5650 u120 120),Z1856,Z1856⟩,⟨(R u62 Z2787 62),(R (R Z7253 u28 28) u108 108),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4408 u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u18 18),(R Z5218 u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2053,(R Z6731 u68 68),Z2053,Z2053⟩,⟨Z3319,(R (R Z7695 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z331 71),Z4655,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,Z5438,Z1376,Z1376⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z6879 u52 52) u68 68) u108 108),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3531⟩,⟨⟨Z561,(R Z4811 u76 76),Z561,Z561⟩,⟨Z1736,(R Z5567 u93 93),Z1736,Z1736⟩,⟨Z2613,Z7037,Z2613,Z2613⟩,Z3786⟩,⟨⟨Z798,(R Z4952 u93 93),Z798,Z798⟩,⟨Z1928,(R Z5705 u120 120),Z1928,Z1928⟩,⟨(R u63 Z2843 63),(R Z7333 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4455 u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1139 7),Z5240,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z6756 u68 68),Z2159,Z2159⟩,⟨Z3380,(R Z7741 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z364 71),(R Z4695 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u61 61),Z5462,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z6899 u52 52),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3635⟩,⟨⟨Z663,(R Z4833 u76 76),Z663,Z663⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨Z2656,(R Z7078 u108 108),Z2656,Z2656⟩,Z3831⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4975 u93 93) u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1957,(R Z5743 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7418,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,Z5007,Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z5843 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7592 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,(R Z4498 u117 117),Z292,Z292⟩,⟨(R u20 Z1195 20),Z5292,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2255,(R Z6821 u68 68),Z2255,Z2255⟩,⟨Z3443,Z7800,Z3443,Z3443⟩⟩,⟨⟨(R Z466 u26 26),(R Z4740 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5506 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2503 u108 108),(R Z6961 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3690⟩,⟨⟨(R Z704 u94 94),(R (R Z4865 u76 76) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1820,(R Z5634 u117 117),Z1820,Z1820⟩,⟨(R Z2740 u61 61),Z7191,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4371 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R Z5044 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R Z6565 u28 28),Z2030,Z2030⟩,⟨(R u62 Z3193 62),(R Z7632 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4561,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5421 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6858 u68 68),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3505,(R (R Z7838 u52 52) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z519 u43 43),(R Z4779 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),(R Z5532 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z7009,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3758⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5660 u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u126 Z2815 126),(R Z7274 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4415 u93 93),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1108 82),(R Z5223 u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2067,(R Z6737 u68 68),Z2067,Z2067⟩,⟨Z3335,(R Z7708 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R Z4662 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u95 95),Z5443,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z599,(R (R Z4816 u76 76) u93 93),Z599,Z599⟩,⟨Z1743,(R Z5572 u93 93),Z1743,Z1743⟩,⟨(R Z2635 u52 52),(R Z7043 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3803⟩,⟨⟨(R Z805 u76 76),Z4956,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1942,(R Z5713 u117 117),Z1942,Z1942⟩,⟨(R (R Z2874 u117 117) u120 120),Z7340,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4064⟩⟩,⟨⟨⟨Z194,Z4462,Z194,Z194⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5244 u120 120),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R Z6762 u52 52) u68 68),(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨Z3386,(R (R Z7746 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z387,(R Z4700 u120 120),Z387,Z387⟩,⟨(R u62 Z1515 62),(R Z5469 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2461,Z6909,Z2461,Z2461⟩,Z3644⟩,⟨⟨Z673,(R Z4838 u76 76),Z673,Z673⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨Z2661,(R Z7105 u52 52),Z2661,Z2661⟩,Z3859⟩,⟨⟨(R u65 Z854 65),Z4980,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z5768,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z7442 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z5014,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5850 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7596 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4506,Z296,Z296⟩,⟨Z1202,Z5296,Z1202,Z1202⟩,⟨Z2259,(R Z6832 u68 68),Z2259,Z2259⟩,⟨Z3452,(R Z7808 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u90 Z483 90),(R Z4746 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1652,(R Z5514 u93 93),Z1652,Z1652⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4885 u76 76) u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1827,(R Z5639 u117 117),Z1827,Z1827⟩,⟨(R Z2745 u61 61),(R Z7198 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4382 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5054 u120 120),Z1076,Z1076⟩,⟨Z2041,(R Z6719 u68 68),Z2041,Z2041⟩,⟨(R u126 Z3207 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4566,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5427 u93 93) u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2362 62),(R Z6864 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,(R (R Z7851 u52 52) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z547,(R Z4800 u76 76),Z547,Z547⟩,⟨(R Z1706 u105 105),(R (R Z5539 u93 93) u120 120),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7018 u108 108),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3763⟩,⟨⟨Z771,Z4926,Z771,Z771⟩,⟨(R Z1895 u45 45),Z5670,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2825,Z7294,Z2825,Z2825⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1115 82),(R Z5229 u93 93),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2080 u120 120),(R Z6743 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3353,(R Z7716 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),Z4675,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1421 90),(R Z5450 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2409 63),Z6890,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3613⟩,⟨⟨(R u109 Z629 109),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1750,(R (R Z5577 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2644,Z7056,Z2644,Z2644⟩,Z3809⟩,⟨⟨(R Z809 u76 76),(R Z4963 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1948,Z5733,Z1948,Z1948⟩,⟨Z2888,(R Z7356 u28 28),Z2888,Z2888⟩,Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4471,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5261,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6773 u68 68),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3413,(R Z7753 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4711 u117 117) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5489,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2475 u64 64),Z6920,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3651⟩,⟨⟨Z677,(R Z4844 u76 76),Z677,Z677⟩,⟨(R Z1790 u43 43),Z5603,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2665,(R (R Z7133 u28 28) u108 108),Z2665,Z2665⟩,Z3863⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4986,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R Z5018 u120 120),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z5860 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3115,Z7613,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z304 7),Z4528,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5303 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2264 u43 43),(R Z6838 u68 68),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3469,(R (R Z7813 u52 52) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z488 u76 76),(R Z4769 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z5518 u93 93) u120 120),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u57 Z2521 57),(R Z6982 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3727⟩,⟨⟨(R u7 Z720 7),(R (R Z4890 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R Z5644 u120 120),Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z7241,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4400 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1097 u18 18),Z5212,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2047,(R Z6724 u68 68),Z2047,Z2047⟩,⟨(R u126 Z3302 126),(R Z7674 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4583,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),Z5432,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2368 62),(R (R Z6874 u68 68) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3522⟩,⟨⟨Z553,(R Z4806 u76 76),Z553,Z553⟩,⟨Z1726,(R (R Z5547 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u82 Z2599 82),(R Z7027 u108 108),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3780⟩,⟨⟨Z779,Z4932,Z779,Z779⟩,⟨(R Z1920 u117 117),(R Z5698 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2833 63),(R Z7303 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4445,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5233 u93 93),Z1129,Z1129⟩,⟨Z2136,(R Z6749 u68 68),Z2136,Z2136⟩,⟨Z3373,(R Z7727 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z343 7),(R Z4683 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5457,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u109 Z2429 109),Z6895,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3618⟩,⟨⟨Z653,(R Z4827 u76 76),Z653,Z653⟩,⟨Z1756,(R (R Z5582 u93 93) u117 117),Z1756,Z1756⟩,⟨Z2648,Z7070,Z2648,Z2648⟩,Z3827⟩,⟨⟨(R u1 Z830 1),(R Z4969 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1953,Z5738,Z1953,Z1953⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7384 u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4476,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5265 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2235 107),(R Z6788 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3422,(R (R Z7759 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R Z4722 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5495 u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2484,Z6925,Z2484,Z2484⟩,Z3668⟩,⟨⟨Z683,(R Z4849 u76 76),Z683,Z683⟩,⟨(R u107 Z1796 107),Z5610,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2706,(R Z7154 u108 108),Z2706,Z2706⟩,Z3873⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4991,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1974,(R Z5779 u117 117),Z1974,Z1974⟩,⟨(R u57 Z3022 57),(R (R Z7484 u52 52) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4242 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4315 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z5002,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1984 7),(R Z5839 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z270,Z4492,Z270,Z270⟩,⟨(R u20 Z1189 20),(R Z5273 u117 117),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6811 u68 68),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3430,(R (R Z7768 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4737 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨Z2500,Z6939,Z2500,Z2500⟩,Z3675⟩,⟨⟨(R Z701 u94 94),(R Z4861 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1814,Z5615,Z1814,Z1814⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7168 u52 52) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5039 u120 120),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z6409 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7625 u52 52),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4540 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5310 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u109 Z2336 109),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3500,(R Z7827 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z515 u43 43),(R Z4774 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1672 1),(R (R Z5528 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z6995 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5653,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u62 Z2789 62),(R (R Z7255 u28 28) u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4411 u93 93) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u18 18),(R Z5219 u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2054,(R Z6732 u68 68),Z2054,Z2054⟩,⟨Z3322,(R Z7696 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R Z4657 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R Z5439 u117 117),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R (R Z6880 u68 68) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3533⟩,⟨⟨Z564,(R (R Z4813 u76 76) u93 93),Z564,Z564⟩,⟨Z1739,(R (R Z5568 u93 93) u117 117),Z1739,Z1739⟩,⟨Z2632,Z7038,Z2632,Z2632⟩,Z3787⟩,⟨⟨Z799,Z4953,Z799,Z799⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨Z2848,Z7335,Z2848,Z2848⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4456 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1141 7),Z5241,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,(R Z6757 u68 68),Z2161,Z2161⟩,⟨Z3382,(R Z7742 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R Z4696 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1504 62),Z5466,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,Z3637⟩,⟨⟨Z666,(R (R Z4834 u76 76) u117 117),Z666,Z666⟩,⟨Z1762,Z5593,Z1762,Z1762⟩,⟨Z2658,(R Z7080 u52 52),Z2658,Z2658⟩,Z3832⟩,⟨⟨(R u65 Z849 65),(R (R Z4976 u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,(R (R Z5747 u117 117) u120 120),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z7421 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z5008 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5844 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7593 u28 28) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z293,(R Z4500 u117 117),Z293,Z293⟩,⟨Z1197,Z5293,Z1197,Z1197⟩,⟨Z2256,(R (R Z6825 u68 68) u108 108),Z2256,Z2256⟩,⟨Z3445,(R Z7801 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u90 Z472 90),(R Z4741 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1649,(R Z5509 u93 93),Z1649,Z1649⟩,⟨(R Z2505 u108 108),Z6963,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3691⟩,⟨⟨Z705,(R Z4866 u76 76),Z705,Z705⟩,⟨Z1822,(R Z5635 u120 120),Z1822,Z1822⟩,⟨(R Z2741 u61 61),(R Z7192 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4376 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5045,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2033,(R Z6713 u68 68),Z2033,Z2033⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7633 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5424 u93 93),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z6859 u68 68) u108 108),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3506,(R Z7843 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4781 u76 76) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1698 65),(R Z5535 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7010,Z2560,Z2560⟩,Z3759⟩,⟨⟨(R u71 Z749 71),(R Z4923 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7275,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1109 82),(R Z5224 u93 93),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2077 u120 120),(R (R Z6738 u28 28) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3337,Z7713,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),(R Z4663 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6886,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨Z620,(R (R Z4819 u76 76) u93 93),Z620,Z620⟩,⟨Z1744,(R (R Z5573 u93 93) u117 117),Z1744,Z1744⟩,⟨Z2640,Z7048,Z2640,Z2640⟩,Z3805⟩,⟨⟨(R Z806 u76 76),Z4959,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1945,(R Z5714 u120 120),Z1945,Z1945⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7343 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4463,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),(R Z6763 u68 68),(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,⟨Z3388,(R Z7749 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1516 62),(R Z5470 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2463,Z6911,Z2463,Z2463⟩,Z3645⟩,⟨⟨Z674,(R Z4839 u76 76),Z674,Z674⟩,⟨Z1771,Z5598,Z1771,Z1771⟩,⟨Z2662,Z7120,Z2662,Z2662⟩,Z3860⟩,⟨⟨(R u65 Z856 65),Z4981,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1965,Z5769,Z1965,Z1965⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7446 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5015,Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z5853 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7605,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z297,Z4508,Z297,Z297⟩,⟨Z1210,(R Z5299 u117 117),Z1210,Z1210⟩,⟨Z2260,(R Z6834 u68 68),Z2260,Z2260⟩,⟨Z3455,(R Z7810 u52 52),Z3455,Z3455⟩⟩,⟨⟨Z484,(R (R Z4747 u76 76) u117 117),Z484,Z484⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5515 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2512 57),Z6974,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨(R u7 Z714 7),(R (R Z4886 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R Z5640 u120 120),Z1829,Z1829⟩,⟨Z2772,(R Z7217 u28 28),Z2772,Z2772⟩,(R Z3919 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4384 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1078,(R Z5208 u93 93),Z1078,Z1078⟩,⟨Z2042,(R Z6720 u68 68),Z2042,Z2042⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7651 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4571,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5428 u93 93) u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),(R (R Z6865 u68 68) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3515⟩,⟨⟨Z548,(R Z4801 u76 76),Z548,Z548⟩,⟨Z1712,(R Z5540 u93 93),Z1712,Z1712⟩,⟨(R u82 Z2590 82),Z7022,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3775⟩,⟨⟨Z774,Z4927,Z774,Z774⟩,⟨(R Z1897 u45 45),(R Z5689 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2826,Z7295,Z2826,Z2826⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5230 u93 93),Z1118,Z1118⟩,⟨(R Z2081 u120 120),(R (R Z6744 u68 68) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3355,Z7717,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R Z4679 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R Z5451 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2411 63),(R Z6891 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3615⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1752,(R (R Z5578 u93 93) u120 120),Z1752,Z1752⟩,⟨Z2645,Z7060,Z2645,Z2645⟩,Z3821⟩,⟨⟨(R Z810 u76 76),Z4964,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1949,(R Z5734 u117 117),Z1949,Z1949⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7360 u28 28) u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4472,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5262,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2232 107),(R Z6782 u68 68),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3415,(R Z7754 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4712 u117 117) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1558 31),(R Z5490 u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2477 u64 64),Z6921,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3661⟩,⟨⟨Z678,(R (R Z4845 u76 76) u117 117),Z678,Z678⟩,⟨(R Z1791 u43 43),(R Z5604 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2694,Z7147,Z2694,Z2694⟩,Z3864⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4987 u117 117),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1971,(R Z5775 u117 117),Z1971,Z1971⟩,⟨Z3018,(R Z7464 u108 108),Z3018,Z3018⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5019,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R Z5863 u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7614 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z4529,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5304 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2266 u43 43),(R (R Z6840 u28 28) u68 68),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3470,(R Z7814 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z493,(R (R Z4770 u76 76) u93 93),Z493,Z493⟩,⟨(R Z1658 u94 94),(R Z5519 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2522 57),Z6984,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3729⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4891 u76 76) u120 120),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1845,Z5645,Z1845,Z1845⟩,⟨(R u62 Z2781 62),(R Z7244 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4402 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u18 18),Z5215,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2048,(R Z6725 u68 68),Z2048,Z2048⟩,⟨(R u126 Z3303 126),(R Z7678 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4649,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z6876 u52 52) u68 68),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3524⟩,⟨⟨Z555,(R Z4807 u76 76),Z555,Z555⟩,⟨Z1729,(R (R Z5548 u93 93) u120 120),Z1729,Z1729⟩,⟨(R u82 Z2602 82),(R (R Z7032 u52 52) u108 108),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3782⟩,⟨⟨Z780,(R Z4933 u117 117),Z780,Z780⟩,⟨Z1924,(R Z5699 u120 120),Z1924,Z1924⟩,⟨(R u63 Z2834 63),(R Z7322 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4447,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5235,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2147,(R Z6751 u68 68),Z2147,Z2147⟩,⟨Z3375,(R (R Z7728 u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),(R Z4684 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1449 31),Z5458,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u107 Z2432 107),Z6896,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3619⟩,⟨⟨Z654,(R Z4828 u76 76),Z654,Z654⟩,⟨Z1757,(R (R Z5584 u93 93) u120 120),Z1757,Z1757⟩,⟨Z2649,Z7074,Z2649,Z2649⟩,Z3828⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4972 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1954,(R Z5739 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R (R Z7393 u52 52) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨Z247,Z4486,Z247,Z247⟩,⟨(R Z1177 u95 95),Z5266,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R Z6789 u68 68) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3424,(R (R Z7761 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R Z4723 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5496 u120 120),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2488,Z6926,Z2488,Z2488⟩,Z3670⟩,⟨⟨Z689,(R Z4852 u76 76),Z689,Z689⟩,⟨(R u107 Z1799 107),Z5611,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2713 u120 120),Z7155,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3874⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4992,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1975,(R Z5780 u120 120),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7568 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4316 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z5005,Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5840 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z289,Z4494,Z289,Z289⟩,⟨Z1191,(R Z5274 u120 120),Z1191,Z1191⟩,⟨Z2253,(R Z6813 u68 68),Z2253,Z2253⟩,⟨Z3437,Z7798,Z3437,Z3437⟩⟩,⟨⟨Z462,(R Z4738 u76 76),Z462,Z462⟩,⟨(R u31 Z1608 31),(R (R Z5503 u117 117) u120 120),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2501 u108 108),Z6940,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3677⟩,⟨⟨(R Z702 u94 94),(R Z4862 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7172 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4363,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,Z5040,Z1047,Z1047⟩,⟨(R u71 Z2022 71),Z6445,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),(R Z7627 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4542 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5419 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z6856 u68 68),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3501,(R (R Z7828 u52 52) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z517 u43 43),(R Z4777 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1689 65),(R (R Z5529 u93 93) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6996 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩,⟨⟨(R u71 Z740 71),(R (R Z4899 u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5656,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u62 Z2790 62),(R Z7268 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4412 u93 93) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1103 82),Z5220,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2055,(R Z6733 u68 68),Z2055,Z2055⟩,⟨Z3326,Z7705,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),(R Z4658 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1388 u95 95),(R Z5440 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2388 126),(R (R Z6883 u52 52) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3534⟩,⟨⟨(R Z569 u28 28),(R (R Z4814 u76 76) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1740,(R (R Z5569 u93 93) u120 120),Z1740,Z1740⟩,⟨Z2633,Z7040,Z2633,Z2633⟩,Z3789⟩,⟨⟨Z800,Z4954,Z800,Z800⟩,⟨Z1935,Z5711,Z1935,Z1935⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7338,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4458 u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5242,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2162,(R Z6759 u68 68),Z2162,Z2162⟩,⟨Z3384,(R Z7743 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),(R Z4698 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2456,Z6901,Z2456,Z2456⟩,Z3641⟩,⟨⟨Z667,(R (R Z4835 u76 76) u120 120),Z667,Z667⟩,⟨Z1763,(R Z5594 u117 117),Z1763,Z1763⟩,⟨Z2659,(R Z7097 u28 28),Z2659,Z2659⟩,Z3854⟩,⟨⟨(R u65 Z851 65),(R Z4977 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1961,(R Z5748 u117 117),Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z7437,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4328,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R Z5009 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5847 u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z294,(R Z4502 u120 120),Z294,Z294⟩,⟨(R u20 Z1200 20),(R Z5294 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2257,(R (R Z6829 u28 28) u68 68),Z2257,Z2257⟩,⟨Z3446,Z7803,Z3446,Z3446⟩⟩,⟨⟨Z473,(R Z4744 u76 76),Z473,Z473⟩,⟨Z1650,(R Z5510 u93 93),Z1650,Z1650⟩,⟨(R Z2506 u108 108),Z6965,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R Z4883 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z5636,Z1823,Z1823⟩,⟨(R Z2743 u61 61),Z7195,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4379 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5051 u117 117) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2035,(R Z6715 u68 68),Z2035,Z2035⟩,⟨(R u126 Z3201 126),(R Z7645 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4563,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),(R Z5425 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2348,(R (R Z6861 u52 52) u68 68),Z2348,Z2348⟩,⟨Z3509,(R (R Z7844 u52 52) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u107 Z538 107),(R Z4782 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1701 65),(R Z5536 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),(R Z7012 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3760⟩,⟨⟨Z758,Z4924,Z758,Z758⟩,⟨(R Z1893 u45 45),Z5665,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2818 126),(R Z7283 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4423,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1112,(R Z5225 u93 93),Z1112,Z1112⟩,⟨Z2078,(R Z6740 u68 68),Z2078,Z2078⟩,⟨Z3351,(R Z7714 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u95 95),Z5447,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2394 126),Z6888,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩,⟨⟨(R Z621 u45 45),(R (R Z4820 u76 76) u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1746,(R (R Z5574 u93 93) u120 120),Z1746,Z1746⟩,⟨Z2642,(R Z7049 u108 108),Z2642,Z2642⟩,Z3806⟩,⟨⟨(R Z807 u76 76),Z4960,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1946,Z5715,Z1946,Z1946⟩,⟨(R (R Z2876 u120 120) u127 127),Z7346,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4464,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5256,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R Z6764 u68 68),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3390,(R (R Z7750 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),Z4703,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1520 62),Z5471,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2469,(R Z6913 u108 108),Z2469,Z2469⟩,Z3647⟩,⟨⟨Z675,(R Z4842 u76 76),Z675,Z675⟩,⟨(R Z1787 u43 43),Z5601,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2663,(R Z7124 u108 108),Z2663,Z2663⟩,Z3861⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4984,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1966,(R Z5770 u117 117),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7449 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z5016,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),(R (R Z5857 u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7607,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z298,Z4514,Z298,Z298⟩,⟨Z1222,(R Z5300 u120 120),Z1222,Z1222⟩,⟨Z2261,(R (R Z6835 u68 68) u108 108),Z2261,Z2261⟩,⟨Z3456,Z7811,Z3456,Z3456⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4748 u76 76) u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5516 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u57 Z2516 57),Z6976,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z4887 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨(R u62 Z2774 62),Z7220,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4396 u93 93),Z35,Z35⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨Z2044,(R (R Z6721 u28 28) u68 68),Z2044,Z2044⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7662,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4578 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5429 u93 93),Z1341,Z1341⟩,⟨(R u62 Z2365 62),(R (R Z6867 u52 52) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3517⟩,⟨⟨Z550,(R Z4802 u76 76),Z550,Z550⟩,⟨Z1723,(R Z5544 u93 93),Z1723,Z1723⟩,⟨(R u82 Z2596 82),(R Z7023 u108 108),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3776⟩,⟨⟨Z775,Z4930,Z775,Z775⟩,⟨(R u109 Z1899 109),Z5691,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u63 Z2827 63),Z7299,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4442,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1121 82),(R (R Z5231 u93 93) u117 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2082 u120 120),(R (R Z6746 u52 52) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3359,(R Z7719 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),(R Z4680 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,Z5452,Z1427,Z1427⟩,⟨(R (R Z2423 u43 43) u45 45),Z6893,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3616⟩,⟨⟨(R Z646 u93 93),(R (R Z4824 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1754,(R Z5579 u93 93),Z1754,Z1754⟩,⟨Z2646,Z7062,Z2646,Z2646⟩,Z3823⟩,⟨⟨Z811,(R Z4966 u93 93),Z811,Z811⟩,⟨Z1951,(R Z5735 u120 120),Z1951,Z1951⟩,⟨(R (R Z2900 u52 52) u64 64),Z7370,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4474,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5263,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2233 107),(R (R Z6783 u28 28) u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3417,(R (R Z7757 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z421 65),(R Z4715 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5491 u120 120),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2480 u64 64),(R Z6922 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3663⟩,⟨⟨Z679,(R (R Z4846 u76 76) u120 120),Z679,Z679⟩,⟨(R u107 Z1793 107),(R Z5605 u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2695,Z7149,Z2695,Z2695⟩,Z3866⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4988 u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1972,(R Z5776 u120 120),Z1972,Z1972⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7470 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4356 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5036,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z5864 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3119 u122 122),Z7615,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4530,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5305,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2267 u43 43),(R (R Z6841 u28 28) u68 68),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3471,(R Z7823 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z496,(R Z4771 u76 76),Z496,Z496⟩,⟨Z1659,(R Z5522 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2525 57),Z6985,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3732⟩,⟨⟨(R u7 Z723 7),(R Z4892 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1847,(R (R Z5647 u117 117) u120 120),Z1847,Z1847⟩,⟨(R u62 Z2783 62),(R Z7246 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4403 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1099 u18 18),Z5216,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2049,(R Z6726 u68 68),Z2049,Z2049⟩,⟨(R u126 Z3306 126),(R (R Z7683 u52 52) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4650,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6877 u68 68),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3527⟩,⟨⟨Z557,(R (R Z4809 u76 76) u117 117),Z557,Z557⟩,⟨Z1734,(R Z5549 u93 93),Z1734,Z1734⟩,⟨(R u82 Z2605 82),(R Z7033 u108 108),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3783⟩,⟨⟨Z783,(R Z4934 u120 120),Z783,Z783⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R u63 Z2836 63),Z7325,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5236,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z6753 u68 68),Z2151,Z2151⟩,⟨Z3376,(R Z7729 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z362 71),Z4687,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 Z1450 31),(R Z5460 u117 117),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u107 Z2434 107),(R Z6897 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3620⟩,⟨⟨Z657,(R Z4831 u76 76),Z657,Z657⟩,⟨Z1759,Z5588,Z1759,Z1759⟩,⟨Z2651,Z7075,Z2651,Z2651⟩,Z3829⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4973 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1955,(R Z5740 u120 120),Z1955,Z1955⟩,⟨(R u57 Z2940 57),(R Z7413 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨Z267,Z4487,Z267,Z267⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R Z6791 u52 52) u68 68),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3425,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z436 u105 105),(R Z4724 u120 120),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5497,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2489,(R Z6928 u108 108),Z2489,Z2489⟩,Z3671⟩,⟨⟨Z691,(R Z4853 u76 76),Z691,Z691⟩,⟨(R u107 Z1802 107),Z5612,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7158,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3875⟩,⟨⟨Z917,Z4995,Z917,Z917⟩,⟨Z1976,(R (R Z5783 u117 117) u120 120),Z1976,Z1976⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7578 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4244 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29881 ok29881)
