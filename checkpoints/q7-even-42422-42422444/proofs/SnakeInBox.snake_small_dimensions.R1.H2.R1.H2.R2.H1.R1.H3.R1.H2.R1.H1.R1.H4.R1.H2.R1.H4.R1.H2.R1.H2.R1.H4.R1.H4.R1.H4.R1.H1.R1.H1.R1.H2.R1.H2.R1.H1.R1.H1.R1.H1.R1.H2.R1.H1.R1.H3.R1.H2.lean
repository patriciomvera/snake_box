import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38972 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391869) (lf 13557497930) (lf 155653)) (node (lf 8265006124671490523280) (lf 9150449835259330035736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023060679) (lf 8486466144289054965814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1062978719843958954) (lf 5903633720499123699724) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 614411) (lf 117656804573224) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 7822284264148849655836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 9150485886046581620800) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 87970996813846) (lf 8121147495) (lf 8121147495))) (node (node (lf 1728659) (lf 1008911878707740736) (lf 1728659) (lf 1728659)) (node (lf 132504104607917) (lf 954868679756480552) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060220711062) (lf 8486511196778003169364) (lf 122060220711062) (lf 122060220711062)) (node (lf 3490077) (lf 936849887898239002) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953510063) (lf 9150449846254446313516) (lf 12953510063) (lf 12953510063)) (node (lf 1013431976714698912) (lf 882802292242808880) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490133) (lf 111061680865316) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 83565568262155) (lf 122058944790596) (lf 1204363)) (node (lf 24741763391523) (lf 8265105198911463276568) (lf 24741763391523) (lf 24741763391523)) (node (lf 128106595147973) (lf 9150639002936354357302) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090855) (lf 7305604284502109274124) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 837764098019508268) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8043735265026314502172) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 8855419045659984740416) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007707) (lf 6494019608349008805910) (lf 1007707) (lf 1007707))) (node (node (lf 954848893111255172) (lf 981894679258415176) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12550856883) (lf 963886874261880872) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 828753601639006240) (lf 3195179) (lf 3195179))) (node (node (lf 14832378013) (lf 774702701744554008) (lf 14832378013) (lf 14832378013)) (node (lf 175926222913568) (lf 8265105209906579554348) (lf 175926222913568) (lf 175926222913568)) (node (lf 23891558436) (lf 5903588682303826657288) (lf 23891558436) (lf 23891558436)) (node (lf 3490145) (lf 882806693175001126) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 1053925885017407512) (lf 122059347443786) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 9150638986443679940632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521091) (lf 9150485882748046737466) (lf 6107521091) (lf 6107521091)) (node (lf 202317723713616) (lf 93467883945996) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7600842271574581133446) (lf 981884783385329718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 819749693805658152) (lf 3154468903) (lf 3154468903)) (node (lf 102157552558725185994768402) (lf 8634031099575349706824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3178761) (lf 7674755344256643710998) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 1008922874092453972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1396180759362191382) (lf 1035951066443415592) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332690001999) (lf 8855473106447699329120) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391803) (lf 127555698163744) (lf 3391803) (lf 3391803))) (node (node (lf 1302679) (lf 7822194189957278826520) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 8043618185729653817398) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 828752500516749320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 1044931881982099498) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 1008892087498440732) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 6863008536317934354460) (lf 1400875) (lf 1400875)) (node (lf 182523896823820) (lf 9150566947541339553850) (lf 182523896823820) (lf 182523896823820)) (node (lf 1085497268139327664) (lf 8191264172823892541452) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805715081) (lf 963872583899070522) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 1008906378532012072) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916741) (lf 8855446071655795523656) (lf 14295916741) (lf 14295916741)) (node (lf 3227927) (lf 8781370839695903424538) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349897) (lf 1035947767908483083) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 8633895976193365557292) (lf 16711622809) (lf 16711622809)) (node (lf 14967038159) (lf 101165405528090) (lf 14967038159) (lf 14967038159)) (node (lf 3293511) (lf 7453232293481722200100) (lf 3293511) (lf 3293511))) (node (node (lf 106113677910169) (lf 7379535382582227583000) (lf 106113677910169) (lf 106113677910169)) (node (lf 954873085387358340) (lf 7896107283534492270646) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136355549880520) (lf 8781442887394336833544) (lf 136355549880520) (lf 136355549880520)) (node (lf 3391859) (lf 108863462883376) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 14899675230) (lf 548883)) (node (lf 2886000675) (lf 8265042148516679974936) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 8265123229802647207990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 6493929530858903093260) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 123154362794024) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 8633941003393546321948) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8486457142587358347328) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1053947875249963072) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564880044) (lf 1035933474257109032) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765696389844703002698) (lf 8634112170965712289876) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244321) (lf 1044942876024799258) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 1117024658312331376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581215) (lf 8265042159511796252716) (lf 1581215) (lf 1581215)) (node (lf 843875) (lf 114361558327376) (lf 843875) (lf 843875)) (node (lf 3490135) (lf 15570599972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 837753102634795032) (lf 1071984267817238596) (lf 1597587)) (node (lf 2751766533) (lf 8265123213309972791320) (lf 2751766533) (lf 2751766533)) (node (lf 128107132035269) (lf 8265006138411358617658) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194343) (lf 828750301761896460) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302673) (lf 963864887317676076) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 8043744272225569259548) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322158224) (lf 8855446067257749012544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1933532) (lf 96767089967126) (lf 1933532) (lf 1933532))) (node (node (lf 30238650343447) (lf 1053952273296474184) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 1080980466318344232) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 9150639020528540401750) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 1044926383752790048) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 900803493189976088) (lf 2214846491) (lf 2214846491)) (node (lf 12953526433) (lf 8634058105779951190060) (lf 12953526433) (lf 12953526433)) (node (lf 65428391780423) (lf 82472499068936) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391845) (lf 7453367402570055188518) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1351813) (lf 85770966990876) (lf 130855843250256) (lf 1351813)) (node (lf 1035923583015338118) (lf 837755296490520604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 8486457139288823463994) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192107217) (lf 1044931879968833548) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288473613) (lf 1035927979182309430) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 954857684640038952) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8265105225299742343240) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 1044949472826228758) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 1117009263874179079) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388647) (lf 1053968763756265512) (lf 12282388647) (lf 12282388647)) (node (lf 123710025195735) (lf 9150666047623862812768) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 1044942876427452448) (lf 3522875) (lf 3522875))) (node (node (lf 18144022470681) (lf 8855211858086892765208) (lf 18144022470681) (lf 18144022470681)) (node (lf 14161633475) (lf 8855274924974350483510) (lf 14161633475) (lf 14161633475)) (node (lf 1044962122311188646) (lf 1044925282630533128) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3162479) (lf 107763548586026) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760605864921497911300) (lf 1116978478555529244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 9150593969139103825978) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 15570403340) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 1053944576446644282) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 1116992771199516712) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470487) (lf 9150620998433449492552) (lf 52232641470487) (lf 52232641470487)) (node (lf 3375385) (lf 7453232287984164061210) (lf 3375385) (lf 3375385))) (node (node (lf 32437539397651) (lf 1117012563684425818) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414197357163462698) (lf 7822257251347178405932) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 53332689952801) (lf 882793496149786656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 93469494558756) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 8264979098121896673304) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561655931012) (lf 8633977046484216512566) (lf 116561655931012) (lf 116561655931012)) (node (lf 13355992209000575549482) (lf 1044942874816839688) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3539315) (lf 1044946176036126768) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 9060024331) (lf 7674737355146901635140) (lf 1138821)) (node (lf 15235063971) (lf 9150485864056349065240) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8486511180285328752694) (lf 1646665) (lf 1646665)) (node (lf 62129856929871) (lf 7674521151578461880332) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 128651921014824) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 7896107269240841109532) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 8043744292016778559552) (lf 7583965257) (lf 7583965257)) (node (lf 25233924214) (lf 7453223278585886048278) (lf 25233924214) (lf 25233924214))) (node (node (lf 1745043) (lf 954873077803057159) (lf 1745043) (lf 1745043)) (node (lf 1466419) (lf 954873077803057192) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 9150639019429028773972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211559) (lf 111061009776666) (lf 3211559) (lf 3211559))) (node (node (lf 156132798865434) (lf 6862891440528599253016) (lf 156132798865434) (lf 156132798865434)) (node (lf 1532063) (lf 9150485875051465343020) (lf 1532063) (lf 1532063)) (node (lf 7181492323) (lf 936856482887630916) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 93469628776486) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 8781560015069509140550) (lf 2483101701)) (node (lf 11611185285) (lf 8486511163792654336024) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249747652) (lf 9150449853951027707962) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943847) (lf 87970325725196) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907620) (lf 8486511165991677591580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898621072) (lf 9150620994035402981440) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195139) (lf 127555698081814) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 1117002666804314119) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515685) (lf 1035945568885194792) (lf 1515685) (lf 1515685)) (node (lf 14832853149) (lf 8855446081551400173658) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 7305703374689027883040) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1008889885857480728) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8634085127377715462188) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 6051252706886319079432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539301) (lf 111061815083046) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 819740903148535836) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1008892084880736284) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 8265105217603160948794) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057856721) (lf 12349177868) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957257) (lf 1053942377691824182) (lf 5435957257) (lf 5435957257)) (node (lf 1433771) (lf 1035922479140667432) (lf 1433771) (lf 1433771)) (node (lf 14698569923) (lf 9150548940839411433544) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 6051252716781923729434) (lf 3162383) (lf 3162383))) (node (node (lf 153933775577096) (lf 1008923973335646294) (lf 153933775577096) (lf 153933775577096)) (node (lf 828762948696850582) (lf 1117021358502264872) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321431) (lf 936823497538797576) (lf 15101321431) (lf 15101321431)) (node (lf 3440961) (lf 114359947362336) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 7379517368183718068248) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704851525) (lf 7896071254737473241142) (lf 5704851525) (lf 5704851525)) (node (lf 132506789404873) (lf 1044926382142177288) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375473) (lf 114360618450986) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7379382255801213173892) (lf 100064618266664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 7379535384781250838556) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 9150666026733141884986) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 84672461881366) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1116994971498381370) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 963872580610506792) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 8265105231896812109908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490073) (lf 828755800259641370) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 1080987064931844192) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824107) (lf 8633913990591875072044) (lf 12550824107) (lf 12550824107)) (node (lf 1585320401457250336) (lf 101166076616740) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490125) (lf 7453277329477995986980) (lf 3490125) (lf 3490125))) (node (node (lf 123705863905425) (lf 9150422813661565763608) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687948871) (lf 8043735279319965663286) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407546245291) (lf 8191291192222633558024) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424633) (lf 130853695766576) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 128652189450247) (lf 111063828348996) (lf 1138823)) (node (lf 12013887651) (lf 8486457120597125791768) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 8634112154473037873206) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 6125012663782550487052) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 702640716170477700) (lf 136348502523944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351106279510409228) (lf 8633977032190565351452) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573321) (lf 9150548936441364922432) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712007864) (lf 6494001593950499291158) (lf 16712007864) (lf 16712007864))) (node (node (lf 1745049) (lf 963880280480464968) (lf 1745049) (lf 1745049)) (node (lf 1499315) (lf 1035937872303685672) (lf 1499315) (lf 1499315)) (node (lf 121510733373595) (lf 8855419057754612645974) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408169) (lf 6493992592248802672672) (lf 3408169) (lf 3408169))) (node (node (lf 10805813403) (lf 8486204919017992585240) (lf 10805813403) (lf 10805813403)) (node (lf 1581121) (lf 8486457131592242069548) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 13959651408) (lf 15772442819) (lf 15772442819)) (node (lf 3375457) (lf 7453277330577507614758) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 1008889888475185176) (lf 15570878534) (lf 4630814725)) (node (lf 56628540153895) (lf 8634112137980363456536) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747592) (lf 8265042167208377647162) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 7453232280287582666764) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 900819990092513334) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7896161336625625464904) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 963886877550231636) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396146124410372118) (lf 1008926169741606952) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1008927827197329564) (lf 8855491117547673960538) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408183) (lf 891813892027105312) (lf 3408183) (lf 3408183))) (node (node (lf 14966595743) (lf 1116976278524985368) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 9150666019036560490540) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 7674566185375712411656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457383) (lf 15570616358) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 900805696441352220) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 7379472334386467536924) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5033730061) (lf 8265123232001670463546) (lf 5033730061) (lf 5033730061)) (node (lf 1085498367919587536) (lf 1044942875085275148) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 9731940489) (lf 9731940489)) (node (lf 1958063) (lf 864791188308672552) (lf 1958063) (lf 1958063)) (node (lf 186922681647172) (lf 8855419050058031251528) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349911) (lf 1080981567373705302) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184567) (lf 7379517379178834346028) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070935) (lf 792716006044074006) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 130852622024736) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 8633895965198249279512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 565253) (lf 8633941017687197483062) (lf 565253) (lf 565253)) (node (lf 136355549880550) (lf 7453277314084833198088) (lf 136355549880550) (lf 136355549880550)) (node (lf 3482023) (lf 12349472816) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 105562444922920) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 8486340029205837201436) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 8265042170506912530496) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 6125039690877872898070) (lf 1859795) (lf 1859795))) (node (node (lf 10109185075051814371347) (lf 900825487919087680) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106114751783085) (lf 1053944574500093992) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 8265123246295321624660) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375389) (lf 828759098794573850) (lf 3375389) (lf 3375389))) (node (node (lf 120407194837147) (lf 1080990363466727526) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953542839) (lf 7822284272944942678060) (lf 12953542839) (lf 12953542839)) (node (lf 123710025113761) (lf 11141079078) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375445) (lf 12349374500) (lf 3375445) (lf 3375445))) (node (node (lf 8264866511433774596240) (lf 8265006119719660945432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 118210990497987) (lf 8855392018564662329398) (lf 118210990497987) (lf 118210990497987)) (node (lf 129207851638955) (lf 130851011411976) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539321) (lf 127556503666756) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 127556906319946) (lf 286725)) (node (lf 2617548835) (lf 7822320290746845429784) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 8634040096878999814198) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071985919098699946) (lf 6051207673089068548108) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155211) (lf 117657073008680) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 7896071240443822080028) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 7896161332227578953792) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 8191075027137100775446) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 963875879145439272) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917328870719638) (lf 8634085149367948017748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522845) (lf 12349292570) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 1080992562489983082) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953510047) (lf 7822320301741961707564) (lf 12953510047) (lf 12953510047)) (node (lf 123709957996704) (lf 11812167728) (lf 123709957996704) (lf 123709957996704)) (node (lf 3539285) (lf 114360215797796) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 83572212170776) (lf 15570862148) (lf 1335435)) (node (lf 2751766563) (lf 8486466127796380549144) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035271) (lf 9150666024534118629430) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194347) (lf 7453178237092054122508) (lf 16175194347) (lf 16175194347))) (node (node (lf 81605370723245044590002182) (lf 864785695515344940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 8265096193911231774748) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178546321) (lf 9150566950839874437184) (lf 132505178546321) (lf 132505178546321)) (node (lf 1007675) (lf 828755799991205910) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1008916276754251848) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 981901273039798312) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 8634112172065223917654) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244331) (lf 7453232291282698944544) (lf 3244331) (lf 3244331))) (node (node (lf 14832345229) (lf 819738698689347608) (lf 14832345229) (lf 14832345229)) (node (lf 175926222913568) (lf 8855401020266358947884) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719646969892) (lf 76974940848136) (lf 195719646969892) (lf 195719646969892)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 1080947482513244184) (lf 130855440597066) (lf 1155205)) (node (lf 127005875298467) (lf 9150666008041444212760) (lf 127005875298467) (lf 127005875298467)) (node (lf 7181393995) (lf 7896161328929044070458) (lf 7181393995) (lf 7181393995)) (node (lf 202317723713584) (lf 1044928581433901068) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 837764092583575592) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 8855392028460266979400) (lf 14430150867) (lf 14430150867)) (node (lf 3211529) (lf 111060741341206) (lf 3211529) (lf 3211529))) (node (node (lf 7896026205551489900678) (lf 1035944471588290644) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 1053965465221333032) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001951) (lf 9150621011627589025888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440955) (lf 7453367399271520305184) (lf 3440955) (lf 3440955))) (node (node (lf 14966579351) (lf 7895981166252251250712) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8264979114614571089974) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 7231862342004387381256) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 909828291207708714) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134926082057) (lf 1035913685262712860) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026571307) (lf 7084369465202851627036) (lf 58827026571307) (lf 58827026571307)) (node (lf 182524299477004) (lf 8486511182484352008250) (lf 182524299477004) (lf 182524299477004)) (node (lf 1007735) (lf 1044946173620207628) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 981886982677020730) (lf 11879456905) (lf 11879456905)) (node (lf 26941055115281) (lf 1035927976698888232) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832804037) (lf 9150593976835685220424) (lf 14832804037) (lf 14832804037)) (node (lf 3277079) (lf 6272631660065350516762) (lf 3277079) (lf 3277079))) (node (node (lf 828750302635278472) (lf 1053962168632688730) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1116998273120780440) (lf 9150404810258172526636) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14967038111) (lf 747685507328426016) (lf 14967038111) (lf 14967038111)) (node (lf 3342663) (lf 91270471270436) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954585) (lf 7822257240352062128152) (lf 123705863954585) (lf 123705863954585)) (node (lf 109964384813188) (lf 8043681236124437119030) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 12349145096) (lf 1925227) (lf 1925227)) (node (lf 3424627) (lf 1044943977012838448) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 1900728) (lf 548899)) (node (lf 11208532131) (lf 8486403077401597247512) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 8634058111277509328950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957302050988) (lf 828744804203675660) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1155085) (lf 126452897726504) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8855301932278463594524) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8634031095177303195712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1080969472745799744) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328720) (lf 1053947873035026472) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765696389844703002650) (lf 8855473099850629562452) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 7453376403172240179226) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 702645107438092312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550856863) (lf 8486403088396713525292) (lf 12550856863) (lf 12550856863)) (node (lf 876643) (lf 1507451) (lf 876643) (lf 876643)) (node (lf 3359067) (lf 130852890460196) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 837753102903230488) (lf 7674755370644922777670) (lf 1597603)) (node (lf 3020201989) (lf 8486484142194890063896) (lf 3020201989) (lf 3020201989)) (node (lf 114912455598217) (lf 8486367067296275890234) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192058063) (lf 7231844329804901122060) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 1008900883591462956) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 8265105201110486532124) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 9150593972437638709312) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1958111) (lf 1044931880639922198) (lf 1958111) (lf 1958111))) (node (node (lf 47830836387863) (lf 1080973870792310856) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416606373) (lf 1117009263874179112) (lf 12416606373) (lf 12416606373)) (node (lf 999919527894007962) (lf 9150666042126304673878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 828755800662294560) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 954846689523728408) (lf 2214846487) (lf 2214846487)) (node (lf 12953460897) (lf 8855419034664868462636) (lf 12953460897) (lf 12953460897)) (node (lf 61029808136231) (lf 1044917586049024008) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 107763280150566) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1613957) (lf 85771235426332) (lf 15571075166) (lf 1613957)) (node (lf 1035927981061849222) (lf 864776894657396764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 8634031091878768312378) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192074449) (lf 882806691430170636) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 1053942375476805639) (lf 5435957261) (lf 5435957261)) (node (lf 1450159) (lf 963864884028997672) (lf 1450159) (lf 1450159)) (node (lf 14698602707) (lf 8486466154184659615816) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 122055857782806) (lf 3178765) (lf 3178765))) (node (node (lf 153933775577110) (lf 1117009264881107028) (lf 153933775577110) (lf 153933775577110)) (node (lf 12282388631) (lf 1080990361923141672) (lf 12282388631) (lf 12282388631)) (node (lf 123710025195727) (lf 9150639029324633423974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 108862389141536) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 9150359763266782461976) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 9150422830154240180278) (lf 15235375299) (lf 15235375299)) (node (lf 1071984270166769830) (lf 828753600028393480) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3285391) (lf 1044942877098541098) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 1116978478823964700) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 8633895967397272535068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 8855473085556978401338) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 130851279847436) (lf 1007715) (lf 1007715))) (node (node (lf 14027202705) (lf 1053944576715079738) (lf 14027202705) (lf 14027202705)) (node (lf 35737416572945) (lf 864793387331960872) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 8855491107652069310536) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408153) (lf 91269800181786) (lf 3408153) (lf 3408153))) (node (node (lf 50029725442067) (lf 1035951068658057312) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414197357163462682) (lf 7896044227642150830124) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 193520556818512) (lf 936836691678330912) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391821) (lf 1044928583044513828) (lf 3391821) (lf 3391821))) (node (node (lf 123705863938193) (lf 8486340027006813945880) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8855337975369133785142) (lf 1630279) (lf 1630279)) (node (lf 13355992207350703931434) (lf 108860778528776) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3252619) (lf 114361021104176) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 117656804573195) (lf 108864805060676) (lf 1204357)) (node (lf 11476983971) (lf 7896161310237346398232) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 8634085132875273601078) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897103) (lf 82472767504396) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95117487743109) (lf 128652189450280) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351106279510458404) (lf 8043681221830785957916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7584096337) (lf 8486466149786613104704) (lf 7584096337) (lf 7584096337)) (node (lf 25233924214) (lf 90170020102166) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286297) (lf 954873081225707592) (lf 1286297) (lf 1286297)) (node (lf 3959873587) (lf 963880277192015912) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 9150666041026793046100) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227943) (lf 1044949473094664218) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635340) (lf 7379400274593406222360) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1499311) (lf 7896161321232462676012) (lf 1499311) (lf 1499311)) (node (lf 15772475619) (lf 13154345028) (lf 15772475619) (lf 15772475619)) (node (lf 3490139) (lf 1044928583178731558) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 954846693215076376) (lf 114362497499206) (lf 4630585349)) (node (lf 94569074278532) (lf 8634085116382599184408) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 7822320309438543102010) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943823) (lf 90169349013516) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695883) (lf 837769595309211702) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 8634085118581622439964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 8855491103254022799424) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 1071957876451164182) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 1117002667811340360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12349489316) (lf 1053959967663112232) (lf 12349489316) (lf 12349489316)) (node (lf 15101305045) (lf 9150593986731289870426) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 96767761055776) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 1035911484024356888) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 9150593961442522431532) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 6125039683181291503624) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 114360350015526) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 819740903416971292) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1053928081825529884) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 8634040099078023069754) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057856689) (lf 127555697999884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 1080963975187660854) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1053936877918584872) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 15101321423) (lf 9127813128) (lf 15101321423) (lf 15101321423)) (node (lf 3473729) (lf 8191291205416773091360) (lf 3473729) (lf 3473729))) (node (node (lf 87045020344130017658339344) (lf 7822239225953552613400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 598085) (lf 8043645207327418089526) (lf 598085) (lf 598085)) (node (lf 136904835915977) (lf 6494019600652427411464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408241) (lf 15570649130) (lf 3408241) (lf 3408241)))) (node (node (node (lf 900799099506311300) (lf 100064886702120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 7822257242551085383708) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 7822320312737077985344) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1044919786011836438) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 900825483422728199) (lf 5570224147) (lf 5570224147)) (node (lf 91880723694654925561987088) (lf 981886979388424232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104422856248672278) (lf 8634040113371674230868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522841) (lf 7305676349792728727578) (lf 3522841) (lf 3522841))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824091) (lf 8855274919476792344620) (lf 12550824091) (lf 12550824091)) (node (lf 193520556703776) (lf 936838890701586468) (lf 193520556703776) (lf 193520556703776)) (node (lf 3539277) (lf 96768029491236) (lf 3539277) (lf 3539277))) (node (node (lf 123708011454617) (lf 7379562404179991855128) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 8265096208204882935862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 1044949471886704648) (lf 130307900137643) (lf 130307900137643)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 702645113813434392) (lf 1044946177378304068) (lf 1204359)) (node (lf 15235113123) (lf 8634031073187070640152) (lf 15235113123) (lf 15235113123)) (node (lf 1477224663142154308) (lf 8855473083357955145782) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 110620845065368920025317422) (lf 6272586616372495335436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774698310208405636) (lf 136348770959400) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8855337961075482624028) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 8265123235300205346880) (lf 132505178595529) (lf 132505178595529)) (node (lf 2039992) (lf 7453232285785140805654) (lf 2039992) (lf 2039992))) (node (node (lf 1286277) (lf 981894675969933319) (lf 1286277) (lf 1286277)) (node (lf 1532083) (lf 1053952271081603112) (lf 1532083) (lf 1532083)) (node (lf 122610245066955) (lf 9150566962934502342742) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 90170691190816) (lf 3457321) (lf 3457321))) (node (node (lf 10537361549) (lf 8633778871607937433624) (lf 10537361549) (lf 10537361549)) (node (lf 175926222913568) (lf 8634031084182186917932) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 1900667) (lf 15772442787) (lf 15772442787)) (node (lf 3408225) (lf 96768163708966) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 1008889888743620632) (lf 130855172161606) (lf 9463472261)) (node (lf 56628540137507) (lf 8855473066865280729112) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044949476249731208) (lf 8486403096093294919738) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8855513644349823500462) (lf 91268860657676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433759) (lf 954863185621057590) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 8855491083462813499420) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 8043735289215570313288) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 1044942875756363798) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 963886877818667092) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396180759362289702) (lf 1053962166686400552) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1826911) (lf 9150639022727563657306) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 909828290536620064) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 6862963498122637312024) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 7379535399074901999670) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 87970057289736) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539303) (lf 1044957170481479718) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1237127) (lf 954848891969896476) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 8264916049926136627228) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436383245) (lf 8486484160886587736122) (lf 5436383245) (lf 5436383245)) (node (lf 1085498367919587504) (lf 7674737324360576057356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715085) (lf 864793392096739386) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 900819985864507432) (lf 1450033) (lf 1450033)) (node (lf 22817710162) (lf 9150566955237920948296) (lf 22817710162) (lf 22817710162)) (node (lf 3326223) (lf 87971265249306) (lf 3326223) (lf 3326223))) (node (node (lf 10805780617) (lf 1117010363385823239) (lf 10805780617) (lf 10805780617)) (node (lf 136901614297241) (lf 7822239236948668891180) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099679) (lf 101165137092630) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972785569808) (lf 8855256894083166552088) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111478853827) (lf 8855301946572114755638) (lf 117111478853827) (lf 117111478853827)) (node (lf 131957033582792) (lf 96766150443016) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506545) (lf 127555698294832) (lf 3506545) (lf 3506545)))) (node (node (node (lf 106507) (lf 109960223064104) (lf 106507) (lf 106507)) (node (lf 129204361715875) (lf 8633913981795782049820) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 8486403099391829803072) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 1237139) (lf 954868683179196480) (lf 1237139) (lf 1237139)) (node (lf 132503030849709) (lf 1080966172666970152) (lf 132503030849709) (lf 132503030849709)) (node (lf 122060220809414) (lf 8634058127770183745620) (lf 122060220809414) (lf 122060220809414)) (node (lf 3391773) (lf 7453277323980437848090) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 1080990361923141643) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953542831) (lf 7896071249239915102252) (lf 12953542831) (lf 12953542831)) (node (lf 123709890896033) (lf 127554489901094) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391829) (lf 127555698196516) (lf 3391829) (lf 3391829))) (node (node (lf 8265006124671624773784) (lf 8486367048604578218008) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007083520195) (lf 9150539923744552026166) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071986469458690250) (lf 1044957168468213768) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3187075) (lf 13289062470) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 13960151120) (lf 548869)) (node (lf 2885984291) (lf 7896107267041817853976) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 8855401025763917086774) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 6124994649384040972300) (lf 16175177963) (lf 16175177963))) (node (node (lf 1269899) (lf 119855827861544) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 8265006121918684200988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 8043735284817523802176) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 1044923084546768918) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1035933474257109003) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 981890277923356712) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 8855446078252865290324) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 127555698114586) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 1117021359777448042) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581239) (lf 7896107278036934131756) (lf 1581239) (lf 1581239)) (node (lf 123709823778976) (lf 127555160989744) (lf 123709823778976) (lf 123709823778976)) (node (lf 3359063) (lf 1044949473765752868) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 774702707851493400) (lf 130855037943876) (lf 1597579)) (node (lf 24741763391493) (lf 8634040080386325397528) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455614601) (lf 7379562422871689527354) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090831) (lf 7674539165976971395084) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187979) (lf 900814492534374444) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 8634031075386093895708) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353681) (lf 8486511185782886891584) (lf 132506252353681) (lf 132506252353681)) (node (lf 3113082) (lf 93468555034646) (lf 3113082) (lf 3113082))) (node (node (lf 30238247673875) (lf 1035937874518523976) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 8855473100950141190230) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 7674593220167616217120) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489084556) (lf 837753097467265048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 175926222913568) (lf 9150548925446248644652) (lf 175926222913568) (lf 175926222913568)) (node (lf 23891312676) (lf 5903633718300100444168) (lf 23891312676) (lf 23891312676)) (node (lf 3539297) (lf 12349390886) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 122059750096976) (lf 11074117765)) (node (lf 127005875364007) (lf 774704900767809564) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 8043735281518988918842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723467824) (lf 828759097855049740) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 864785690750451752) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 9150539933640156676168) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 1044946174291296278) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551422750854) (lf 1035944469373550603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639143) (lf 1080987063388209192) (lf 12416639143) (lf 12416639143)) (node (lf 52232909938719) (lf 8855491120846208843872) (lf 52232909938719) (lf 52232909938719)) (node (lf 3473723) (lf 7674728328156437577760) (lf 3473723) (lf 3473723))) (node (node (lf 1826975) (lf 8264916047727113371672) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 8486340043499488362550) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999238) (lf 7453223270889304653832) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3506539) (lf 999900283755282474) (lf 3506539) (lf 3506539)))) (node (node (node (lf 79790579942186610048679940) (lf 1035913683047514123) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 7379517370382741323804) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 8634085135074296856634) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 114358605185036) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 1008908580172857402) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 1053942375476805672) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960574963908) (lf 8634112164368642523208) (lf 120960574963908) (lf 120960574963908)) (node (lf 3293463) (lf 6493992588950267789338) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 1080983766396960858) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 7084387488397454164012) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 792721503602212896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408201) (lf 1044926384021225508) (lf 3408201) (lf 3408201))) (node (node (lf 106113677893785) (lf 7896044216647034552344) (lf 106113677893785) (lf 106113677893785)) (node (lf 954873085387358340) (lf 8265042165009354391606) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 127555697967112) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 7674755358550294872112) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 15973417070) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8633977029991542095896) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 8855419040162426601526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 7231799293808627335180) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 126450682626059) (lf 1946263557) (lf 1946263557)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 1253523) (lf 1116998269764829248) (lf 1253523) (lf 1253523)) (node (lf 1080969475564880016) (lf 1080969471201902632) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765696389844702937114) (lf 9150621005030519259220) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195173) (lf 8781541976481743814682) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 1286173) (lf 1286173)) (node (lf 1532087) (lf 8633977040986658373676) (lf 1532087) (lf 1532087)) (node (lf 811075) (lf 15570763899) (lf 811075) (lf 811075)) (node (lf 3391835) (lf 1044957170347261988) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 864774700399067160) (lf 111063962566726) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 8634058094784834912280) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595131529) (lf 8633941019886220738618) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194319) (lf 7453205258689818394636) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695889) (lf 1035922479140667403) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 9150548916650155622428) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 8634112159970596012096) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1949918) (lf 909828289865531414) (lf 1949918) (lf 1949918))) (node (node (lf 47832447000599) (lf 1080973869248479243) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515699) (lf 981902372551442472) (lf 1515699) (lf 1515699)) (node (lf 15101305051) (lf 8486511200076538052698) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 93469226123296) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 963853888912687128) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 9150566939844758159404) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 6051225685288554807304) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 108862791794726) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 774704906874748956) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 900805692213231644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 8855392020763685584954) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192074417) (lf 909828289194442764) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731785) (lf 1053942377423388726) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 981879282806915112) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8634040106774604464200) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 15570485270) (lf 3195149) (lf 3195149))) (node (node (lf 153933305790472) (lf 1117009265149542484) (lf 153933305790472) (lf 153933305790472)) (node (lf 100617327796375) (lf 1117019159478976552) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321435) (lf 9150666050922397696102) (lf 15101321435) (lf 15101321435)) (node (lf 3375425) (lf 7674755349754201849888) (lf 3375425) (lf 3375425))) (node (node (lf 53328528777241) (lf 6863008534118911098904) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 7305658325498614562824) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309935) (lf 108863060230186) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110511187435657) (lf 94567060045864) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532267569981440010) (lf 8855256896282189807644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 9150620990736868098106) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 6051225692985136201750) (lf 1007699) (lf 1007699))) (node (node (lf 7674638256168252833928) (lf 1116994970222804999) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446953) (lf 900822184887795752) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 9150639012831959007304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424537) (lf 1044926383350136858) (lf 3424537) (lf 3424537))) (node (node (lf 50031738724379) (lf 1035951066443415563) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414197357163397146) (lf 8043618180232095678508) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 193520556818464) (lf 10738425888) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440973) (lf 828759099465662500) (lf 3440973) (lf 3440973))) (node (node (lf 123708011454621) (lf 8633913979596758794264) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 9150485880549023481910) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245347) (lf 111059801817096) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375481) (lf 122057602613296) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 123154362793995) (lf 1044943978355015748) (lf 1335429)) (node (lf 12013854883) (lf 8043735262827291246616) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 1044917586317459468) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293082253) (lf 131950455947304) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8265042150715703230492) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 8634040102376557953088) (lf 62128917192777) (lf 62128917192777)) (node (lf 3080313) (lf 1044925283570057238) (lf 3080313) (lf 3080313))) (node (node (lf 14295474329) (lf 954873077803057163) (lf 14295474329) (lf 14295474329)) (node (lf 3691405347) (lf 981894675969933352) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350219) (lf 8265123247394833252438) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 15570518042) (lf 3309863) (lf 3309863))) (node (node (lf 156132597514252) (lf 7822122132363240767512) (lf 156132597514252) (lf 156132597514252)) (node (lf 1499295) (lf 8043735273822407524396) (lf 1499295) (lf 1499295)) (node (lf 15504007363) (lf 13288562758) (lf 15504007363) (lf 15504007363)) (node (lf 3211615) (lf 828759099599880230) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483134469) (lf 963853892201398296) (lf 8191291226307494019142) (lf 2483134469)) (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 7896107285733515526202) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 1044925282898968588) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302663) (lf 837769595577647158) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 8855446047466539712540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 9150639008433912496192) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 1117002666804314123) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1080981565829988392) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 8855473103149164445786) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 1044931881311010848) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 1053925882802274328) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 6493974564656153624584) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408231) (lf 1044949473899970598) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 837755301926486044) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 1080949679992406044) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432453) (lf 8855401027962940342330) (lf 5436432453) (lf 5436432453)) (node (lf 132507057660081) (lf 7453367388276404027404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436088337) (lf 1080963975456096310) (lf 5436088337) (lf 5436088337)) (node (lf 1433767) (lf 1116987273641295912) (lf 1433767) (lf 1433767)) (node (lf 8043744303020015894674) (lf 8486484168583169130568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 6493974574551758274586) (lf 3244303) (lf 3244303))) (node (node (lf 10268893321) (lf 1035945568885194763) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 6863008545114027376684) (lf 12416639129) (lf 12416639129)) (node (lf 15101321375) (lf 720652914447876108) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 122056528871456) (lf 3506497) (lf 3506497))) (node (node (lf 87046200935750735069642768) (lf 7896026202248525037592) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5704851525) (lf 8265006136212335362102) (lf 5704851525) (lf 5704851525)) (node (lf 136905372803273) (lf 93467615510536) (lf 136905372803273) (lf 136905372803273)) (node (lf 3441009) (lf 882806693846089776) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900803497552822404) (lf 102263909990440) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102815948431523) (lf 8043618171436002656284) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 7896107289032050409536) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 8781343815899115896854) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 900825487650652224) (lf 3422773267) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1008908577555300392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631495) (lf 8855401042256591503444) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 1053968763756265483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550758555) (lf 9150422824656682041388) (lf 12550758555) (lf 12550758555)) (node (lf 123710025212113) (lf 101166210834470) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178833) (lf 1044931881579446308) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454609) (lf 7822284261949826400280) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 8486457137089800208438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 122054918258696) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473785) (lf 936856486981271620) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 83565568262151) (lf 114362363281476) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8855392002071987912728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477224663142137864) (lf 9150620988537844842550) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13503521126143398363182) (lf 6493947545257412608012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 774704907479523466) (lf 819749699241558060) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292621) (lf 9150485866255372320796) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 8486484164185122619456) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712007864) (lf 91269531746326) (lf 16712007864) (lf 16712007864))) (node (node (lf 1745053) (lf 981894678989979720) (lf 1745053) (lf 1745053)) (node (lf 1466531) (lf 1080973869248479272) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 8486511197877514797142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522857) (lf 1044925284241145888) (lf 3522857) (lf 3522857))) (node (node (lf 14832345243) (lf 8855139800492854706200) (lf 14832345243) (lf 14832345243)) (node (lf 21475369008) (lf 8855392013067104190508) (lf 21475369008) (lf 21475369008)) (node (lf 1053968771877191842) (lf 15972917358) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3440993) (lf 1044931881713664038) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122437) (lf 1035911486239457304) (lf 8191291228506517274698) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 9150620972045170425880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 8633977048683239768122) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 828755799320117260) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 954863185889493046) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 9150638988642703196188) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 8265096218100487585864) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 981901276059746388) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1396180759362289686) (lf 1080983764853276712) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332690034775) (lf 9150666044325327929434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 936849888300892192) (lf 3522871) (lf 3522871))) (node (node (lf 1302683) (lf 7084324427007554584600) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 7822257256844736544822) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1044923083607244808) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359083) (lf 828759099868315690) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 963856091224653852) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508168) (lf 8633850931400998748188) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 182524299526212) (lf 8634058113476532584506) (lf 182524299526212) (lf 182524299526212)) (node (lf 1085498367919390896) (lf 108861046964236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 900822189115768890) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 954863182198259752) (lf 35737416622121) (lf 35737416622121)) (node (lf 22817710148) (lf 8486511190180933402696) (lf 22817710148) (lf 22817710148)) (node (lf 3358995) (lf 8191075029336124031002) (lf 3358995) (lf 3358995))) (node (node (lf 12416458905) (lf 1117010364392734806) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 7896026213243641315372) (lf 12953526425) (lf 12953526425)) (node (lf 14967070927) (lf 936831194120192022) (lf 14967070927) (lf 14967070927)) (node (lf 3211591) (lf 7231871364596804927524) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 9150404799263056248856) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853765) (lf 9150449851752004452406) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 8191147077034557440008) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539313) (lf 107763951239216) (lf 3539313) (lf 3539313)))) (node (node (node (lf 221195) (lf 116557292929064) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 9150422815860589019164) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 8633977051981774651456) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 963875882433953856) (lf 1269907) (lf 1269907)) (node (lf 132504104607919) (lf 1116994970222805032) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060220809366) (lf 8855419056655101018196) (lf 122060220809366) (lf 122060220809366)) (node (lf 3440925) (lf 96767358402586) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 1080990363735162982) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953542815) (lf 8043645201829859950636) (lf 12953542815) (lf 12953542815)) (node (lf 123709958095056) (lf 101166479269930) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424597) (lf 107763145932836) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624773776) (lf 8633941001194523066392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118211393167559) (lf 8043744286519220420662) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071986469458690218) (lf 1071984263790706696) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3219847) (lf 127556637884486) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286739) (lf 3473789) (lf 127557308973136) (lf 286739)) (node (lf 3422855203) (lf 8043681219631762702360) (lf 3422855203) (lf 3422855203)) (node (lf 7896134315035445444742) (lf 9150548930943806783542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726061) (lf 6272568601973985820684) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 119856096297000) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 8486367050803601473564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 8265096213702441074752) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 8781370837496880168982) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1053947874981527616) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 1008911876090232872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7674728324857902694426) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539944263818) (lf 1117024658043895920) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581231) (lf 8043681230626878980140) (lf 1581231) (lf 1581231)) (node (lf 1859683) (lf 108864000188486) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 122056797306916) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 819738704125280280) (lf 1044957172494745668) (lf 1335443)) (node (lf 3020234789) (lf 9150548914451132366872) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147913) (lf 8043645209526441345082) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 6272613637970259607564) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187975) (lf 900814492802809900) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 8634085138372831739968) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1941725) (lf 1044928582104989718) (lf 1941725) (lf 1941725))) (node (node (lf 47830433718291) (lf 1053952273028038728) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 1053958868151468072) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253801626) (lf 9150621006130030886998) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326251) (lf 91270202834976) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 864774695634141208) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 8265123224305089069100) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 127555698212902) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 15570960464) (lf 13221601413)) (node (lf 819750800901554310) (lf 819740897712603164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439491) (lf 8265096210403906191418) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192107241) (lf 96766418878476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 900814488306286632) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8043744296414825070664) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 114359276273686) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 1053958870097805396) (lf 1253401) (lf 1253401)) (node (lf 12416639127) (lf 1117015860944044072) (lf 12416639127) (lf 12416639127)) (node (lf 12913148743045081579550) (lf 9150639026026098540640) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506491) (lf 107762877497376) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 8633850929201975492632) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8633913996089433210934) (lf 15235342531) (lf 15235342531)) (node (lf 1071984270166999206) (lf 90169080578056) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539307) (lf 127555698245674) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760533807327459983364) (lf 1080949681536499740) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 7896026204447548293148) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 8855446063959214129210) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 122055186694156) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1035930175722176523) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 1080963973643681832) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8855473093253559795784) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 90170288537626) (lf 3326231) (lf 3326231))) (node (node (lf 32437673631771) (lf 1117012563415990362) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 7379535393577343860780) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 101165808181280) (lf 1843297) (lf 1843297)) (node (lf 3490121) (lf 828755800930730020) (lf 3490121) (lf 3490121))) (node (node (lf 123705863938201) (lf 8043618169236979400728) (lf 123705863938201) (lf 123705863938201)) (node (lf 116561454579844) (lf 8486403093894271664182) (lf 116561454579844) (lf 116561454579844)) (node (lf 13355992209000575549514) (lf 107761266884616) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3506547) (lf 111062486171696) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 83571943604235) (lf 130857454469230) (lf 1106053)) (node (lf 12013838499) (lf 8855337958876459368472) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 7453160222693544607756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3020136461) (lf 126453166161960) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 9150539929242110165056) (lf 6510223433) (lf 6510223433)) (node (lf 25233924214) (lf 7231862349700968775702) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286291) (lf 1116998270033264704) (lf 1286291) (lf 1286291)) (node (lf 1080969475564863632) (lf 1116998268757737512) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765696388194831515674) (lf 8855491114249139077204) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 7674755346455666966554) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 6715317487938654404632) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532079) (lf 8855337969871575646252) (lf 1532079) (lf 1532079)) (node (lf 811043) (lf 130854232744046) (lf 811043) (lf 811043)) (node (lf 3440987) (lf 7231889380094826070054) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 900803497418096664) (lf 8191264204709729747014) (lf 872488965)) (node (lf 11611185315) (lf 9150566928849641881624) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035209) (lf 8855301948771138011194) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194287) (lf 7674566187574735667212) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302667) (lf 1116987274648551468) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609906933904) (lf 8855473088855513284672) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3187075) (lf 12349259798) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 1080973871060746312) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466533) (lf 1008923970718318632) (lf 1466533) (lf 1466533)) (node (lf 14832853205) (lf 8634085152666482901082) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 828759099197227040) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 981868287690604568) (lf 6375596059) (lf 6375596059)) (node (lf 106115221553312) (lf 8486511174787770613804) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400238163494748198) (lf 84671522357256) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 7674755353052736733222) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 954848888546983964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212746) (lf 9150539925943575281722) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507191877809) (lf 936849886958714892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 1053942375476805643) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1008900880973791272) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 1071984264730230806) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527685128) (lf 981902375571374166) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12282290327) (lf 1080992560946429992) (lf 12282290327) (lf 12282290327)) (node (lf 123710025162959) (lf 9150666053121420951658) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408193) (lf 111061412429856) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 7084369463003828371480) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 91268592222216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342703) (lf 1044946175633473578) (lf 3342703) (lf 3342703)))) (node (node (node (lf 684626317392527492) (lf 94567328481320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218878664867) (lf 9150404801462079504412) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 9150639005135377612858) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 828747003898052630) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 1116994971229945914) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 954865381221548072) (lf 62125695639569) (lf 62125695639569)) (node (lf 65426780905495) (lf 9150666034429723279432) (lf 65426780905495) (lf 65426780905495)) (node (lf 3473689) (lf 6494019610548032061466) (lf 3473689) (lf 3473689))) (node (node (lf 50031738740763) (lf 1053965467167572064) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104749883086422042) (lf 8264979109117012951084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457250336) (lf 1071944680499691552) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457357) (lf 7231916400593078714404) (lf 3457357) (lf 3457357))) (node (node (lf 106113677861009) (lf 8855274908481676066840) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687883331) (lf 7896161326730020814902) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245323) (lf 114358336749576) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408249) (lf 15570698288) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 126452897726475) (lf 7674755369545411149892) (lf 1597573)) (node (lf 15235080355) (lf 8265096191712208519192) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 6051225687487578062860) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 131950724382760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 8486403079600620503068) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298454544) (lf 8855401031261475225664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040040) (lf 6272640665065582018582) (lf 2040040) (lf 2040040))) (node (node (lf 1253509) (lf 954873081494143048) (lf 1253509) (lf 1253509)) (node (lf 3691405331) (lf 1008916274136809512) (lf 3691405331) (lf 3691405331)) (node (lf 122610379350171) (lf 8486484176279750525014) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 6125057710773940551712) (lf 3326247) (lf 3326247))) (node (node (lf 156132798865420) (lf 8264843990133075312664) (lf 156132798865420) (lf 156132798865420)) (node (lf 864793395251757214) (lf 8265096202707324796972) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15504007331) (lf 13556998218) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 981868290710913048) (lf 122059079008326) (lf 4630618117)) (node (lf 30239724216359) (lf 9150593950447406153752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 8043681238323460374586) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 6494001588452941152268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 864791193073483830) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 9150593952646429409308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 9150666030031676768320) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 7674728322658879438870) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 1117002668079775816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 1117010363385823272) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 9150621008329054142554) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 882806692772347936) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 1080947480969150488) (lf 1319071) (lf 1319071)) (node (lf 5570601027) (lf 9150638997438796218412) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777095) (lf 828750301493461000) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424615) (lf 122056931524646) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 864776899690758172) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 1116978477548240924) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436432397) (lf 9150548933142830039098) (lf 5436432397) (lf 5436432397)) (node (lf 132506789224625) (lf 107761535320076) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 837769590141796392) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8634058121173113978952) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 828750302701420570) (lf 3260687) (lf 3260687))) (node (node (lf 12416393367) (lf 1053959969609433174) (lf 12416393367) (lf 12416393367)) (node (lf 16711622839) (lf 7084369473998944649260) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099727) (lf 127552745070604) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522881) (lf 15570567200) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919820304) (lf 8264961083723387158552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 696389) (lf 8486367065097252634678) (lf 696389) (lf 696389)) (node (lf 1117024664621465800) (lf 828759097586614280) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457393) (lf 909828291610361904) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900803498022609030) (lf 105562176487464) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129204227498147) (lf 8264979100320919928860) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 8043681241621995257920) (lf 14027448523) (lf 14027448523)) (node (lf 13651140118577370775602) (lf 6051252714582900473878) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5570256915) (lf 900825483422728203) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491159056) (lf 1035930175722176552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 93468823470106) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 1053968765970890854) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 7379562415175108132908) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025212065) (lf 882796794684669990) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195219) (lf 882806693040783396) (lf 3195219) (lf 3195219))) (node (node (lf 7084274890716363292816) (lf 7896071238244798824472) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 113812943986883) (lf 8634031089679745056822) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407411962027) (lf 15570370568) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506553) (lf 13154844740) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 83571943735320) (lf 1044949475913236548) (lf 1597575)) (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 8855491097756464660534) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 828747003226963980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907278172292) (lf 819749699509993516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577771) (lf 7896161312436369653788) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 8634058116775067467840) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007723) (lf 1044926383081701398) (lf 1007723) (lf 1007723))) (node (node (lf 1745029) (lf 981894675969933323) (lf 1745029) (lf 1745029)) (node (lf 1466515) (lf 1117002666804314152) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8634085150467459645526) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 6494001599448057430048) (lf 3162411) (lf 3162411))) (node (node (lf 10805813389) (lf 9150287705672744402968) (lf 10805813389) (lf 10805813389)) (node (lf 21475368992) (lf 9150539918246993887276) (lf 21475368992) (lf 21475368992)) (node (lf 23891558468) (lf 5682227753418909384712) (lf 23891558468) (lf 23891558468)) (node (lf 3473761) (lf 8781442903887011250214) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 1053925884748972056) (lf 1044949476315889738) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 8855491081263790243864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 8855337977568157040698) (lf 6107553867) (lf 6107553867)) (node (lf 62129856716849) (lf 7453250294686092181516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 963870384875814966) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 9150666010240467468316) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 8486457146985404858440) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 1044943975268007958) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 1008922873824018516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034719) (lf 8634112177562782056544) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 12349341728) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 7379472332187444281368) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 7896044233139708969014) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 96768432144426) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 981870489734168604) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 9150359765465805717532) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 182524299526156) (lf 8855419042361449857082) (lf 182524299526156) (lf 182524299526156)) (node (lf 1085498367650955440) (lf 111060070252556) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026940557) (lf 900822189384204346) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688745) (lf 981884780365135912) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804051) (lf 8634085142770878251080) (lf 14832804051) (lf 14832804051)) (node (lf 3162391) (lf 1044923084815204378) (lf 3162391) (lf 3162391))) (node (node (lf 12416393353) (lf 1117010364661170262) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 8264961094718503436332) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 10067337238) (lf 14967070879) (lf 14967070879)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954589) (lf 7084387477402337886232) (lf 123705863954589) (lf 123705863954589)) (node (lf 116561655931074) (lf 7822320307239519846454) (lf 116561655931074) (lf 116561655931074)) (node (lf 1117024664621465800) (lf 1044931879700398088) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359091) (lf 1044942877501194288) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 116557561364520) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 7379562406379015110684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 8855337980866691924032) (lf 13893198023) (lf 13893198023)) (node (lf 15168323762) (lf 7453205264187376533526) (lf 15168323762) (lf 15168323762))) (node (node (lf 1466515) (lf 981890280943468608) (lf 1466515) (lf 1466515)) (node (lf 106114751766673) (lf 900825483422728232) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211594469526) (lf 9150566961834990714964) (lf 118211594469526) (lf 118211594469526)) (node (lf 3473693) (lf 1044931880908357658) (lf 3473693) (lf 3473693))) (node (node (lf 120409073885339) (lf 1117019160485757030) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581243) (lf 8855301941074556616748) (lf 1581243) (lf 1581243)) (node (lf 123709958095008) (lf 101166881923120) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473749) (lf 108862657576996) (lf 3473749) (lf 3473749))) (node (node (lf 8265006124671624741008) (lf 8855301930079440338968) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007486189767) (lf 8265105215404137693238) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458493610) (lf 5682272791614206427148) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3375485) (lf 936859785516154954) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p38972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102602f8408827b016c09e414380b6050a0a2c05b028901c602c807080ef016403b40998106026204bc083012d0276041809c8283016c0a0413f80b604fa039c05900e541660429058830b02140c24183810a060a0c4c0850311102e02f840a881b017c206440780be101a8a9c15722a542761e1909ca11700fc845509181ca4242127c05d049d45ae16c913aa243016c0da81590279074e0e980648e5706d402d815322411bde2cc802c881f1f64395417580fa05d2136c05f081d05d60ba86f704d91c9630382b28def1c9437b50b9807e42e28b4c07b01920a4401a8090a2cf00a41f35165841608ca8b1c40109fd41be043906ea2c312142e6515f8ba201ca8aec4b920f1456e25a9072a2b303ac8abc47b0181446e3ad86c08ed31f743ac875707491d763ae87fd0ed1113e044844e8dc70c0c06040a381461b8c09a44538112114a3f0c0ad06191cbe028841707e51b6e36d80a2892f15a424b46d18da2028a38ad11b047d1b9639782f68dbf200c3f086768d93195c186423d80a2094c018806482671b1439940078292033412a82bd00a204cc3cb8715047a001c00186de8267014436486e502651c1600680a30e0a1ac28aac64d2111454e07d91388ec71d2c3b147758c9a0c32369c6d30145125e05184970eea1b428a8d1470749074e89b81d2a257082c895514f897214f4285511180ba4442134c07f04d1453638d87f4a2970b841d2474190061d02392c7cb0e4944c604180dd054e44c28a4c1f30b09451e3f88750a28b0b2412346918d22450e35287ef1006200238dc7d90e3545061ae89d880df02a405a806ea27f12dc88446bb8d761e02888c2c922211e36401878c8e9b0bb41ce473f8e7e20343a647f18fe61fc236cc6d901451dee401877a8d7f0e7435f873ea27b0ebc88ac0db222944ee23e80c0a273016c0e0834702791c7e3fd871e8e271fac38951378e121b163f586c4a26b203439f50af807a42ba366c7fd0d9941ce33b86a520e61f7a88ec677223a1e9a898c045012d1c8603f8055041244c413587110e1f1ff439046b583da0eba357c3d32149001638787150d5e1ad4360876100091b5636a80a2800b0014034475f81460fcc36a87eb0ebd44ce38a87970ec144c6104823ea25f03c436b413380ca00040995091807e424217ac2f501451cd604882f30d9a1ff4398406f807a01ba36bc6d701451b863f586e08dc71b843f586d48daf1b5c371813285eb1b6417a86b50e69001600283f2a22b020c0cf9114a25b014c01880cd0292445e03280a3222e1b02895c2d500ba0d141235129868a0cca88fd11f0e1d449e0d68132a24b0164037475b8ff61d6a382c7fd0da5075638281d4830f02140c3512381520c1a890c0fb02791b7e09980650dbe447e3fd86c0a23b20343ef5119810e44623dfc8030f7d446e38a80a30d6a1b6288cc2d10505445e3fd86d0a22b010c04b511380ba0b54888c20b048d01d602c80748faf190c35cc6b90fad10ae020842a8e7b038c185418b810a062a35ec6bd0e79443e10a82170cfd443609682391d39442e2e98696a213136c349c7810d261aee35d87f6a20f07342b6474d8e9a0e7a882c13906a1440e340868ea20305b40c846b78fe21adc3a8839ca1e31a942b790f1100143fe1ab869aa1fb0d6434d50fb8f421aec3aa839ea1f3428401646bf8d7e1d3287bc20d008a08ca87ac74d0e6f203439b50f38ad61dec878c8030f3543be096833ca1db08e419d47e38fc619da875c6fd0efb1fcc3be478b8f16203437c50e981d20eba378c6bb0de1439e0318da8a1cb1e4c3d18746a1c71de4870c80d0f15437e2e78696a1bb175434b50db8a16436633b878f0fe61f8a278c4f121af1de43c2c80d0f094356869867e85fb0c1417e80c0a1a7009c014859ca1a3086c1698280a19f1a2c09684f2a19b0b4413f50cb859e0a02864c68f218f15ac258c7f10fe61e72253c4a7015a12c2862c6a709c9430e25a84d8a183004c01483e0a17f395c1488fdc841f083c1068376a17b0ddc85dc087041a0b4414050b980b2038c03750858786421285bc08908fe0f0c229472f8e1e1fec39750b5890a070c27c8564a16702b405e81f8a16313fc84b50af80b203840ad80708dc71f2c37150ad881242ae2d9867ea1530c6c19950a7816602e401650a58b4a428e35287ab0fe62012850c20f213f084433f509d80be11fc203509b8202135284cc67909f9425e0dc8564a12b0efc1e0832f0cfd0586070805902c201ba849c0fb0241080605380b503f907ee10080a903f5424602c842f00e5423e2bc908d88f612ba845c05901c601ca844c0e7075a0c323bac7fb0ee9421e086822f00594216044847f0895420e2bd86a8a10315d4354507f837207e42bb86a8883f11e402f841f07761022215c05901ca10ac039507d88f21094203507b8d4a0e7440088030e9d41e6350844320ef142483ac6a50f1641ce40687fea0e317c4837c2d3050541b6109827ea0d71a442d090698fde1ea640187a8a0cf0a4c832c6a50e561f6440350638c6e1712830c6a10886143a82fc4990942030282ec6830d25416e1ad869aa0b3042c0c250578cf217242e282d7048d415634286928993131c264802ca0a70b9c32250518d460c4c1b4424f84260b3c127504f8d4214f425c85088837123c20d504d8472096220dc3ed0835) (ReplayFast.packedGroup 6 0x14443c887c3241d241630686ac86db0db44b6890512c225ee29686a8920b1a8483a85108dc70bec3714817838e15fa3e3c62f0c5a030443284a50b0117c631780c08a2317c41b6896d0a22241440b87c692ab1a3c4a2d147073d205e2f8836d12da1444356862d0c5e241440b807910ca160432486a890cb07ac0ef80c08f8f2194354807d010201ec90087c70f8a1c0c3b8845f032612340e385808a2301f4040853b0a9a15444b08955097214422f8c36d12da24144a289610a9a25ec29386ad05b248340de82d906da25b440b8079010201ec03f863301821aa42f88e3f01be47dc2c0497b86da25b42a6897aa4230b6431d520d8c76482e23e857ca41312342be497b8d5a0b64241863b0bde1aa24a2c36d12da241403e808123f6143428789450a7612cc25c895509f615f420f84e4920b01f4040852d0a6625848fd89448df344d437c48e784f217f23b9c6a50cc61a3a1b6c7730d5201f4040807b06da219429b8531128a25848fd87910ede239a1b6c36d120a482437f87030ede25ec4b086a10d4925ee040807b0a5e2514473c3d708c10db61b6837f11cd25d6180865c86db1a8c03e807f23120db23b9c77312f6480430287bd12ea1a7c3f348ad841a0a023b9d20d0ee6020403d920a8ee71dcc396807b00fe483c446c9750c0e2234456520f810201fc8ff520d810201ec3e287712415223614b82271119482e249845ea41301f403d81cf0325481e8a7878f240b1fc4347520388f612940605201810201fc302897523ff162c2f551fd890618ea8fdc4b70a1d47e604084710da147de04180db01811b762d687b90db947d60238098a2370fcc88d8068a2af06e40749156a3e7164c2fd51f1806610541f9911b00cd47be7f08f43882a3f72716ce2d08b63d0a8f6c2cb074e1b228f5c03b013147a6166864f08fa18ea8f3c4cb0a4547960dd81030305478e28e9058a3c3055c09e51df81fa06cc0cc8182a3bb060c0c3810b0a45421e366870f210d476e19683c0a07b166c37b502fa05e11a4239902aa05f40f4233902ea3b316f433f51d78c9e0c328eac59d0cfd474e29b86a8a3a315442be43438686473e1e383c50cfd473623c8408a3971f243c78508a39318b435651c780be03028e2c31906651b2607586c8a387121413651c1884210228dfc05b038203028dec57903fd46ee0e1813ca37343d41ce51b78c661ab28dac0e3230146ce23586d2a36318148d7c6230bfd460601e91808cab195435451ad817e12a28d5c0e7095212ac32a9082a35307141cb51a78c120ad28d2c37d0181468e16581c522b1468609080ff0665467e2c98600a33b1894060519b81f605128b5c1c100b645aa8ccc3c107c9074e017818f03a5465e1a5867ea32b18143004799a1c21e642b5519388f2101a8c8c4790951463e32886a8855b0ab4354518d81be068c04c518b86d6462689a87e6a30f00ac1f15185a14208ca0eac6d103a9460e3a48676a303057c892517f877609b28bec31b06ed45ee1cb917985b21ab2403c347100d45de1d983f2a2eb11e413651738c0e0ac28b8c1c122bf03ec09e51338eae1a92896c49f0cc11e263c48776a15b438428450878122000c135480d87760f8a405c0e903f120263528757073d0f061e083bf0cfd201e89c8143020a0ddc402c39705b2200e2a886ac82b703840ad803d224920063ff87a10ad51ff615e82510e6b032401a82910e691fee07484a88fe71dc43ff47eb87a213623f4d13307e51cd603d87348e2b015438a47e380be42b2002c05700091f660d5912c8f9f045c84347cd80b2457a003c1ab000d1cbe233872e8e430b04390406980a201a2032c05100c9019e02880668bd71a7c2f545e98d3e17a22f3c69f0bcd144635085108a1b1a8428645098d4214220b9c07d02e509ae03f826a87e7015c1f9409180f602421fac05707e9090602a8240847f015411f413780a604da09ac05302691f2e249845c888b020422243698d460da2287c6a10a1d142e350850a86df1a8c1b7436d8d460db21b5c6a306d51f263f987e28f6f1fcc3db47878fe61e1a39dc7f30e751bb63f986ec8f571fcc3d547a390061fa23b5c8030ed51ca640187288df7200c37d400d8fd60032368c7fb0da11d663fd87c88eaf1d643ab47498eb21d22396c7590e591c763ac871c8e071d6438146f38eb21bca3d0c7a30f411e4e3d187928f131e8c3c447818f461e023b8c7a30ee11d9e3d187668e031e8c38047c38fb21f0a3dcc7d90f711dbe3ec876e8f5b1f643d646b3901a1aca07cc80d01f11ef640687bc8f6720343d9474b8e961f3a3cbc7970f991c2e3e5870a89831ff426046b18ffa1ac2386c7fd0e191a9640586a48fff202435247e990021a923f3c7ff0d491f9640386a48fbf201435246778fd219da3bbc7e70ced1b763f286768d671f7c33b44c18eee130207cc6dd01f10036359800c8d631ac400641d3819a01440e9516f85a2188c1bf8286a24f03c40299126a2db036401d9124a28b01748a2514f8d42453a868c08721a1432e04390caa19b021c866507d80be41f2847c0e9211d112e044844a813f020c04f409b8106026a123c05d048d1136044844c88a30224228424b80ba092a124c05d0491093602e824c850f021c143427f810e09fa140c08705010a0e0438282a0db021c8364285810e0a12838c08720e1)) (q (ReplayFast.packedGroup 6 0x5d670f92ff11e2079445a868510aa1a3c3428087010a1fbc3f687370f461a84337869f1afa356c6b0833b058208240d680f102e94c4634f91af11d53dde3bc878509e5387e97a92ff03ca3ddc877896911624c440418085011e05b470f5311823a21aa987c6890b2241ca7bbc1e525ea4bfc44d894d11620094008802307ce08cc1eb82271eed4c3611385a4a61712443204eb78b1241ca708c63b0d59383675b8e1108aa383275bc45708b23ada0e9c1a903a54c261dc8704a60f192c25753058046091a981c49310014c06937856ca5ff079434d52fd8986499a97dc1f3075d46be30291aea5f30f5c2cf47778eee1e0426c52f78fde415297ac6a325b71e8c450c7ef0d29227e2c986310c05214e3bd84da83cb0d7c0f2885311424b6c968889ea5e714ec83a856ca5b70e9c041808706620aba8c5c083010e0c0497148a186be079445a88531142462c34292f321de238c951c6a10d21385e35382b290a70d7c0f288531c2e22d2771c083010a4bd270bc8750d0a089c95748c38a5a230a36cc7970db1110621f84410e09374e18992a291931a1434088c8917b094c1288dd290a70d7c0f288bd10a5367e11392ce91870224042854d0a4d214e97990ef014a460401183310162091c041808525a2214c43988c302da023c6cf8e169c3b020c043808502da023c7718e1d0516386a70cc16d25b5367e70c82531b3d4bd629a81ed034922f6351811d117a25b63ff87df0f0225b245ed27b11794bbe2218508a3c314f476550ef8112021429791e09b5b1a2c87741e590aa23c46d681e510d605b44b492ef0a5e4bca977c8f110aa36b40f2886b02da25a446c8089010a4ae4293852912be14ec25984c5129a4bbc86bc68b025a13cc86b84daa5e70084008835d0241079619881e50a6e14c44a689691e073c0c978c4b709b54bbe1ae88469e071a8c91641e591b23c0c45886a3010602140d281e5023a253497792b9256a25a2977c8470106021c4af812d1c263a4c1478ea49dcb162c13284430bd53b8e0418087010a385c771828d1dc947862628528a3170cc4781c083010e021415782b5075a3b5635381a49cdb110c77a4dad86623c0c1ae889b014a020c0088087010a211c89282271c2e39b47718dad051a0e9c1d481491da93c0e46c83131162020c043836b0e861eac1d382b3055e181c10f92cf130921560578021027a4bac1ae80af10aa47847818021028a4aac351869b10d623644b4831323154bb60178064a5d702bc0588396a5d316c433f52e78fca1ae432052e58c0e1aa2971c60905651f5e3eb87e4a5c31f9496fc7ad0b3d4b76113924ca5b708e477652d98f8617a296ac2b301624b5296bc08305664b56052830ca5a749cc34752d18d0a4b1635186909e07478442a81231e064b1442952ab8112021495551af8112021c8d752cf8b161682952c6a325494b361ce875125971fc434a52c98f461ce2963c7410e714b1618992c38d0a0cf434786bd0ff14b0625b92bf89b64af63c087f720a9462e0b6918aa57715442bf52b9811202142658528a56f1aec26d48559e0621548f0c021015e044c09e4f03a3c21cac78152b5896e483690687dea56748b426c4f03810602147818e51031e3cfa958c6230cb94abe34787ef255b1ea43d1866b0b41478601080af23c14aae26585590a554aa6164929ca54f0f4c58852a584ca4a8e3f3913506d1086610c821b0cfd4a8633f821b06ed4a7e827853d0f1a1e6c2b6529d8416092294dc75d0889470607584ac9b430eec8e040c98192034c6d05299836e030294bcff70832401294ac48708194a4e163829b2523083413f528f805249742648120a51b162c835528b8b4a4a26834868ea50f13341e3867ea50b0fe4016527580b649d2941c4cb24294a062c585a2a4ff01348cc527da4da030404283768cd319a41b1527ba286415293cc2e720f549ce32191c78d721fd2334d273063619a493981b703fe07dc29a869b06ee02140bd9121238d49de2258602a38f0e3c2a886ad0afa140423e91c68cd306dc0ff81f70a6a021c2a886ad0afa45ac334927580be1402334c1b703fe49b42a885010683121c3564339867219a41a05273836e0e5c40280ab03fd05ce0d680f102e549c61658396a4df1e843ff526d810e0b44060526b85aa091a934c10906e615640c552678aa213f2932c1090315498e35886c28147014c0515261809a00b292fc205051e09a292ec5950cfd496e05f80ad0492005403952598376040c0a25257890a103291bc47f246d49560de837505a20e5a929c37521990c3e15580dd01350c2618780ab061149461d791a30b09493e3d6924d8b121682925c4b509b549263d987a6a48f14d42bf52458a661aa2921c53309c949062658524a47f03f40c1523da1d6065291dc4c509c948e630286a8a46f0f0c204523589224072919c7ab0f810fa607481fe87bf0f7c00b83e8a4631f9435c8644a45f037c04d522d8f021ffa915c3610d3548a61ae869aa44f1dec3d4859f0ce21362912c49f0b09488e3f287c30bd5488613c8376a43f1df43a1521d8a62485290dc7010ffd48663cd856aa42f04e427e521582fe1492909c4b10d1d48363be84daa4031fbc34750758f361e743bd896d8fe2136c333868e92c30f342cf488d898a148a288c6650d1d0db61b685110f22103c03d807f111a) (q (ReplayFast.packedGroup 6 0x4e049b9812f00ba0cc444c938504a6095c7d986571f354e167b18f8304aa195c7b95383882202e405393730952411a863d0c70d294e069b984110172029c2549004a6ff0fbc4ae537b9ff210547fe5373a6f610449b9805f08324da4809537d8b164c9434a537ba6e64de602c805f1bd54dde1d481fea6eb01646fb53738826105c02c8de708224da29b8c52f0d514da600f800f07c54d96302844ca237498c0334f778d1612d47bb84d88017002c001911aa49f089c927535f86020eba1acc11d03f104a61ac887c824b04a4092870492f30d7c34c412f87e204ba2b8c25304aa4da41d68f72825f4d7c915812f091a02dc05a80a700be01640ff8571103e21ec9b184390baa3d5418688951e6618fc3558f588ae34db405a922b014e07fc2b8935f0d361a5c9b2882f23ae0cc44bc5365816e029c02d85d50ba60c349b291d704aa3aa40a48f32a6cb029c05b830d00ba20b46f89371108515c69af922b016e02d4053805d00b2373c34d869706be07fc6dd935d0baa174c1868ddb06ae37c49b2857126c54d7e915812f0d360d7c1ab80b5014e07fc208805f00ba016c02c801f001e4dd46d48deb1b9e36ec2098de726e64d7c09683e5023a0fbc42e88fd039e25429bac05f00ba105c9ba8fad26e74dcc86f8df0a6eb017c02d84171d7a05247a5537390721254421537185da3e6a4bcc0b7014e094c12a8f7312f20c329b6c35726994d3e17683a4a3e30ecc8f84f5f91fa0bb44ac4dcd80be017402c8dcd1ebe095c7cb4979a1be43749a7457192f20bb4481412f8d360d84097423b84a2094c6ed412f87e204bc34d857100ba0d5c9b6823b1f663ee402e881f016e1b247cd825726df0cc47b1423b903e02dc0538df104aa437c1868fef04763faa9b6c05f00ba01646f78dcf1be208ec9b5c6ab0b9515c605a83f1014e07fc34d805906ae475c2b88def1b764d8c198936904a2376c8f68df68ae302d405381ff23ae15c49b1825306624da22b8d1d700be016c740833126d2094c44493510ae213fc1f7879b0966214c43e536980b601649acce931b8e052478d51d780ba016c02c8dcf10233a740a48f2687e30d7c34d43ef80be016c1adc4c309fd0d664a18239117508ee05c80a721be174c257412f8d360d7c02d8ecb208a1dd405a80a7025e07fc7aa814900ba3edc05b9359103d04be02f903700ba3edc02d8ecb208a0d643ba869b016e013c1ad9359102221c4098812f26d21ab434b91d70ba610a47f6888b20420af4067823b07e20fbc0198704a6d3017c81b835926d2437c43d83ed11154d6612a904b0d923fb2983c8c512d608e44444df1903e4d64413477580b237d21acc05d1f6e016c02f850111021a6c1ac8df10d2e1ab405b80a704aa1dd47f64df180b6017c28083a71102377612a8fec86b31a5c356805b00be140434d80591be24c1c32591ed0ba625646ee888112a60bb411c88fd06b222fa9b4c0b9014e12bc82253678172029c2545365a6be08e49b1c88903a221da9b0c2511bbd4d7e46281d1116d4d76491882f03a223d29adc05f00ba18a42e55359847220f28ebc0b7014e475a393c7271b794d5e14d8306a6ab14c4354535380ba01646f98fb504a63e129a8c81f110204b44384f6d84aa094c7b6534f917208e4492534d80ba016c18c8350a697094c6f95219a33e4862983c0b9014e4c1a38ac2bd0e290016002823ea69343d41cf53478cf219f410e534584064d0e162823ea683429c204533f890e102299ec5930c054cee2dd929c8e4f3cd412a8f2884d700d41618205051e0034391826a8e4314740c54717a21e091a09bc1ad01e204da387c3cb0cfd054e0a9813e8db3012c21c83e28c37036403942e980ae16ac171c0810bca08241718715047e1c8438b82e90e96186a171c2e304d61c9c387874b0da60bbc30d42e385ca0b8c36c861aa673074499bc9450d294cd62be927520bd4cce074857ea663069407e818aa5fb120c2fa83cb0899107e2a8880325764bf42be872b0696130c27d84e523b2107a997c865262d4cb63f287c30bcd4cae3a387930a154ca63e18790a64f0174124802301814c963f793238f52167a86dc6a1062605b486d478b8f16064a4bbc08f12ed4c8631486aca63f130c33f5175886e45d421d531d807a01d298dc3d52633162c2cf53178a6a160298ac4cb0a4648dc281531387a6167a97fc1b724d9467e1ea9226a2cf1a9c807c1a50086026a7e3c5890b3e117470fc7710f5d35f604787e50ede118a3f9c7f30f95358630785910bcd25de0cb90eb09b1235600991669193089c1708298808f011c04f489b8112021c8cf42c183ca1a6c160488f8f621c7412c42c182ea462c2ec80b10046091c0ba918b03ca0b0446a8897116a25f2160c175231607940448083010e226c160888f0c0e180415982b50bfe161c16d821f0c1a190c4c085a0911f223c05980b1112618ec307900e858323240ba918b03ca02cc0588089010e0b047e390030d1e1fbc3d48d610c7625dc2f2900e9ac3022404180870c0e180415a85871ab7087c2d042c18162008c12381752316079405988b50582356c31d42c18162008c12388b50582403a6adc2c10106021c30382b3056a0b6c10f8643249a26063d587d485830224043860d0c1e0b04468489b8162008c12381e51302236444d88b584723e9a160c6070bfd) (ReplayFast.packedGroup 6 0x4f7e3e487c10bd54f761ea90c2a7b717342e385d3080d25164a29054a7b3073c93753d7819a2162489c0cd12254f560e78190a40b1a0c90253d384260b3c14353d1884617342ec53cf839e32da911c69f0b16488a174c2bb05d14cc629a933084d701ec1354fc787a63f1a934c1c524d14de630393788d630154358495192a240e29e6c1e7248d435e25a90d6a79714c49e55155859a45520a9c1b502a5032606780c8a50714c4941410b837e042a988c6a32621186e01d861aa3c706fc8f1518d80864632868c5f721a141b6167906ca42b113c226802b0792485414240058b5600129e5c17f0a4d3dc63538dd982fe149433e83769b8b37646e282551ee1376612882531bb14f26249856aa62f07b498b53c78416091a14ad06505294f163e98642a7870b2412653c1844e096c92693bf8f521c629dec20b04954eee8e791cca77319149dbd1c70d294ed633e83508cd30ea433453b3875a4e12005c0df013900160058004a763132c2ac84faa75f156492053ad87ae4a029d5c3d714394ea607580e70b054e9e071830ca74b0ddc14d90bc89d737dc275903889f313e41a853a387ae3432390c9810c85042e0858720a3d703648f553a1841a08ca9cfc4c50a494e760df923ea73719fc1e093958b2e00b29c9c5b7267d01c6072842f00e1432e10990caa723042c290818aa71b040c89c5389860e1824186538581ce07dc0ff8307061a4e0629a938ea6f309e4158537780fa03c40d68704a6eb1a042c49325a64a1a3a9a1c5ab26854da625b84d88e2b080c38a47118e2208fa937d26f0ae547e626a867ea3571e842b950c78aa2140281dc3a50ae640de3d087549e87016c757493985ce0e92409c6a90ca60c2a358c07f04121ac23bac7f50d1d1b4631885cc8d8f471c32046bb8fea1a5211ec26520a104a635d8694819b033411e841100be01646f18ffb271210547fb40cd8d8e08f4066853b24ea104405c80a700be017400d800f0da214b429a8533095604841b083550eea204c990812912860fb47d64813819a14ec93a823d0da214b429985350822007c00783e1003604841b083550eea0cc402e8059096a136c3c087f720ba22641e88de71f56094c7be47759272253c4ae88bf096e41541e886bb09b11b4620893670d8f08f4066853b00be40dc36386d10eea4de49c890331e9615a49c647758a761b1c368853b24ea017402d8775082e3ecc763833109da3e0c12988808da302d405381a102ba07e2363c01b001e160c29a853302ba048211ec0cd0a7608f436390370da24de42be80b5014e1dd40ae93768da340dc368805f272214ec02d90331fc23af42348255057a0cc47bf857d272a3d2c2b488150fb11b4681b853b24ea017402d84171f663b1c7f5833101463e0c2be93848d8f104405c80a700b61b443638ecc8da303343688411047a40ec20a881309da104429d927526d2431c7a1481380ba4da47d546d18822017c35486d10ca240e2368c0b9014e12aa051c473009e06c427688130003033c12a82bd0da2028c360800100c9431e12a8880a077104405c80a70d8e4dd211ec059047a378c02f8ffb082210549b48ff6a06f017c9c08ffb082e401211ec23d0199254620a9022847b14ec208805f0d5208f42bf9367074e13bc329903909d61dd629d927500b601646dd8def1b5215a4276895089d7105c823423d817202d4053815d075a07fc8d5857c819b10442758775019a105c20a823d271240842ba901c847b1dd4066823d082a104405c80a726d2408c363d18f095508f620a84170822007c00783e3203903363ba80cd00be104400f800f206610641f19012819b017c81c877500b6017c75e84eb206e15e47a58149019a01747d68ffb218e1b1c11e93928d8f016c02f8ebd0af23d2c0d58149019a01747d680b9016e013c00f86c10d8e1c2c0ec83990d923f8415e86ab0a9a40ec8fc844b20594e6644a82e710ed4e5e1309050a06f017c81b539386623dfa3bac05f00b21dd46f580590822007c0078def08260f8c6f3477589d64e4c3ba47318e1a1cc29c9c0a7082202e4255857500b2463c6fb538f8c121aa238ac2510e294e2600f800f09c60f82277c0b7014e0c32275d393218e04bc4b9805f00ba4e5c2758417271e4e6c4b583ef12a21a0c34787ef0fea1ea435c93890b9a1834314864112e113ae9cb9393218e04bc4b9805b00b236a46a9939909c24e6c4b583ef12a213ac277868f00be01743f787a92712173433f8631062225bc2c586dea7370fb41f78950a733104405c80a700b2379c20984a91bdd4e5e8638059127e4e5c9cc83d51bcd4e66863812f12e624fc1e68695244e1fba9cbd0c72726104400f800f07ca4e3e20a8417082202e4053805d204640747d584af0cae4e3c7a15395816a029c02f815d03f207fc0c6819f07321ff472e5393a18e4e4402f80591bd63fec9c6c331271a3dfa9c8c05f00ba3eb29c7c25511114e361298888a7171acc3f65389879a161c2cf50c78ace431a9c0c0591bc54dce33c84fea6c34d846e850c7a18e4e049b9538790d2073c486538188224d9a9b9d37300b237ba863d373218e4e029c1c5890b3d4e069c09373082204bc05c80a700ba4e0c2578fb306623e0c1298898a70b01747d982bd04a6016c76380b5014e051c0a48f5103f207fc0c6819f07321cd47325383a706)))) (q (q (ReplayFast.packedGroup 6 0x94ca2e8ad29753538c5d4547587ae31f44fe8b0b091e018c80bd2270eca107250ac50502260c6c69c838d0d3e519c50a817f29c2525c1c88027023a4c7409e901713822d6c5648b8327e62e4a50ac11d1429519e1eb954a8a0b34e428294730d42044ca33945d023a2e6aa2ec7df0f5651d41e9848f261a51744da5475941a516c58d5467823a322a871c2272a853f9622186a10fce488ca3a95449f8f110c1eb936921c61dfc0b287c328ce0dda282c505299a34e4aa786a1023a110c7f290df202e2e0c7e38b98a02f1f7ca1487ab044e4a9c98c4fe587be129c18494fd202e3f941e992a719860bb4639555187820f8aaa7c4b72a79534e1eb94d2a8e70f5ca394d39a1ba34e2aa6c53d0ad9529625c94a4aa9713743bf87ad2631551ea4b8377004e551aa52c53d294a453aaa4d1cf04d9551e01584d5043134e630586a9033a34e2aa2d0e10f7a53e2aa1c3d726d25506a0485a4aa7f1a7c85193acaa7b0f5ca4154bf84723e6a69cc60b0d5214c429b811306360dfca4b83770432098425981a11a72537c50a94bf19162e6c50d945b164d52fe2219222942b2e546428b2328b6285269cd4bf1a7154eea92856aa97f1a849064d398612483434f94bf1a7228b45d481d12a730b9c799550786360d7ca83553787a2407480c84571cad54d6248845caa670b5c38b55318d3e1ffaa97c6b90ea5481e3419206aa5b02f4254552b896a04a2a94c3ed2071549e170904caa4b1834a755523a5822f52a90c4932461547e17693b8aa3b54042b5551b81d207fca8cc0bd0959545e17382e5160154561fd85c4aa27471c3225511a89219fa3ccc7990a11516e0e8945b0d49543e240844eaa1b12dc95b550b899a19faa84c49305ca4ee2a83d0bd06655416870850aaa0714f40e89300a967124ca5950f387a2123c8799368aa031e843ed54ff8926123c63f54fd8926123c66154fb897214f486754f988864184286867129ef14eca2854e3a9c61d3ca6b8b3aa9eb0b9c32147d18f661f42a79c2e705ca2c1aa78c481089953be316849b0cb11c8e86c906084d30814006872304d153b620085c4a9d714ec356542b8a7650aaa74c76f0efd539e1e89368a9c71dec3d186a10cda1a7ca7184d89a5f1a8434f8d2ea9cb199c95954e387a2335aa70c5592505537e350869f19f55376342868117e9536e1729230a9b30b94149412982521362a6bc2e10739535669984b71a0d3e0e78d8f870ad23e0aa69c4b5256520be066882ea9a3411c7ab85692095533e0428023292d53362279469890251a2a65c0ad0ac9532629e8d2aa98f15a47f554c5864e0ca401654c383fe0692a0dc0bf015a0c2a85bd0b7089e506c28154c18d421a7c69d54bf8d421a7c64f54bd8d421a7c60547738ff21dcaa5dc2ed17b92ffe341868517fd52e605f8564a96f1f9c8709060a09f14f43cc904ea25f014c89754b58926123c66c54b3891e2e3aa58c4b309c952be26184e4a95b17242e38487080d51ce3509472a957183432154a98926023c22f54a78d021a1460c53e1a7c21a3aa52c78f0f0e433aa51c4c309f552863c3878ea93f04f4281549d85c22d0aa4dc4b90a1138060968e00a933165c33f54938086037404b546d8cf2524a190c32128da03f41bb549786ee0b441405495891e15aaa49c2430b99524629784c509ca0ef402583e2a91f034c38a548d85c241eaa45cb9725ba2c92a44c4b9172525d630489748d6f1adc34754878c1a0b6c32e5289a5124c62a42c6a120f5520ea059318a90312d4a3fc3d528164c6aa3ec4b728f712d468d479787ae438a3b0c7970ec151e623b844ea8ef1eac3a8547582ca09841bb5473896e4acaa38c3d7244d51be113906aa8db0c841bb838b030951ae24f865ea42b1f043d5924c9ee31a9c7b8921528d3120c356546784c247faa32c4b50d6550e6a1c87aea8c71ecc3f654618b121a04835545f8d121acaa2ec1d124dd516e3ab914a8a43148433f5459817607da90bc4cb242d515e2e78698a8ab04b43c186f30295514e20084faa8a31ab430685e6a89f387c98c4045808a027a230c3d70ffe1f7c91187710f56118414793ac9bb314c46ec470f87921c3aa26c0eb060d512e0478296a89312cc26d5447a0ca0a5aa22c0450131510e0e78808a8830b6c158543f88ee15f2a1ec251073950ee06f8098a8731e0426e53e988ee4fa2a1bc4d3030214927e3c48f1f8d50d623b844ca8670f5c9ba522da45a1372a18c3c308fe1132a17c431008210e2a16c4b920e550ae0b2850ca8531a7ca13c58b284b428c2d0532d8d3e162c99654238a7a4c02a10c1cf1335484e909856ca3bf477c2bf541f819a24ca47ac0cd11e950760668926a1cb43941b7541b817a04f2a0cc6830d214ade95b8694a82f1f0c8ff5415899a00b28a8d1510d1d504e1e58452a82303a40d2540f8dc61972a06c48d0c81502e26c94098f021ebaa03d0e102da47eaa02c67909f5500e0dd81030309500607484aea7ff0e3412353fda436065a9fdc58925c14fe63df87d30c814fde075830ca7eb0bb452953f3825a439a9f8c1cf15794fbe84d867ea7db00b419493eb899e19fa871c4b723f6438c26c5147a28e1a3a94bd2971bc54fa6241865ca7cf10049d853e5a336058a9f1c01d016e0a1a899c2ff056d0e8689983a0896312c434a53e1896215ca349c6932495) (q (ReplayFast.packedGroup 6 0x56c6007801f00b2017c1f38432a79748749e595af89a21132ad6c00f003e016402f83e7086d56ae163830aab53121421c55a787aa538aad2c3f90871568e27f91bb09f5568663a8bcd025a27caacfc439285e449264acbd913fa04b464a559d8bc2402aacdc0cd114956660bf8528ab2b056c2194f8b984234a40968a409f033da47c085e51f1555fe2be85850aa62192ab0c3bb081554c624e84a524f9513e2c585e682ef04740bb542b893e10e268cc4b7096a34627b8c4b516592fd60968eae82ef0c6c0bb4bf1880210da1c5c38b24f905deab081771ee20e345f8946728e655fa5f8c38d1ee2537ca278bf124f654c43ef87e50f261fc43e18443220647fc5fa8261264250ac1bb4bf1972a2fc434292071645558619485352a09541ea838332aa8f1a7c93d4c91896e12d4648544fa4f62fda9e6c3cd26e905de18d8176a507154499041eb8aa207aa0bbc177279a513c19492832982533e3ef877d2af9513e0bb93cd06524a0c29a8d1119fe110ca67848d2a8e33141e9944f08b9551e24f95058c161aa2a67c53523a14a0e2a49282a79b0ca429a86a90c161a5c85fc64710053f960f685350b092ec65d893688cd342fc7be41eb8a6a1a6c9e6857f03d619a2679d5050fcd2ff6ab08298927b14d435444f3a23a49320bbc93d1ee2551c0bb8165299e3f9427984b7097233ca279c3290a6a1aa4305838d0d424834679894717ee1f1c089868b0a7613cc50d493d9ee224f44b1d4c117fa33fa49ecf712b2a258c49e894f2b2f1a7ca6955959ee2551c0bb83290a6a1aa430594cf0f8e154c34b918f071e21942c247c78a6a1f1c3565489896e5222ac9c68b22b5564625b84b919ed563e30795769ee30ca429a854d27963dc4354558da6524182ac5c3cd086d42dea8790b6ab130bf41d754b78d3e52daabcc67f272b16549ca5563a93200b2a58c3cd2961548e3429206a93b01341f19465805608ca903c58b28dd3f1e35d85a0865304741944d2f8ba255e25e8d4650f4d2e9e30685ca88c3133492e432986fe3f1c2308329071a2d7a194c3291f8e11845e894e1174e4b049034461a40e0ca45e88fc7071a5384697952308c2527483d4461a91a118459c5523a9c2548c64d52079f8e0ca45e894e11a5e0e3493d8bf286533f1c1948d0717a2538419492069f8f2f447e39562ab0f50249b455858c524c8432d91a30cb13f1e1bf8fc6ab071a543fb86f102953f1eab78fc6ab03087c5e946bb8f5a1aeaabfd571181555f61eb84dcaadf25b495bc66d256d3f1e18d94e1065255bc5db8fc7175955ee2b086acaadf0ca4a7094c128ce55baabbc7a30fce50a43e987bd0c860a2c2f4556f996a41ec1708b50aac70dfcab18bd1071a55baab9c22717a72f4c34a556fa9c2537cab7927b16b555bea7094df2ade2f3c83d82e115b955bea7094df24f5558e5e8832929c2537c1bf8c8f0f461d3c089839f03a2287a5e8c37f17a1540e251865e97a741a49674bd1aade2f441948bd3240e34bc1c68bff0d21481e6a38d3308c22eca5f7c6830d252f4e1948bd11a0e33c43418d030b162e5ca378b2497a355bc1948bef02260c6c1c68bd12a06558c0b29571297a2f4c9038fc71805540ea608bfd2a060744a118fc71a51540e7e38a4097fb534c68d4bd186362ff4ab1816517a2540c9038fc71929540e64892bf896a4afa5f7d56f0226537c194838d2ae6540cab1816524f62fbaa81ca1f19ee540c67f5573991e320c64289f5179e12e429e9055219e1e143f64bfd99463f1c65a4bd3a8322ff25e8cbd3240e2f42ab8c6852a971a3c3f7877b09b619b44b64bef97e22fbcaa58bf6aadf0ca40bf838d063642f4854950782260d8a279c12d09e54966a0493aca15b12e4279c4f30a153a3e3d8871d20992ec6a0492808a0b42b43d3432986fe047492c8505194e2ec468183d71686089c17083291a5e41ea194c38d1826044c519831b02fe541c85e92a11a3e0ca408d84d1025a0f9c74744618d3e118292cd259023a0fc418d85052ade55c418d957721ba3f94ab994e2aaf310042e555778d3e55dca14822724f22c1aabbd429044e2d12390c2ed0e424b3aabac7b10eae0e72ab9c3d319a555c67e38ba6aadf3f9467c55638636551aa83c4cb02fe558a92cc17f2a0e047492c544985da3aa292cc69f0a0a1e8c3a792590d3e1f7c3be817f063651249505259972e321c1ce82e116491d9e3b387ae865349640a080270652525a230c44308c1515e1ab9456aadb01248b2556b8a6e52baab4c49324dd559e17686428bd3162c2f45565aac24b3aab1c31b25434a84a4b55618e5a1ec2aafc2e705291da63b48644a77f4b3c9df825eaabb0b9c829952faa5e0e72aadd45b16394f0611c93c0a3571f6c0e891aaa433125490c5559a7261402aabc4f50b994b663f2858b25b155562c886890c1e554e11c85acaa97453c3c99530aa8b159470854fd8e9e1ca414954a18f524c62279d4a109e5538e34f90a326310ff62b083fd0a0151d62408564a8bb120c3878452a7e747ec865d3290bcd34e611990a1175300ac26a4a1587fa18ea282c37f0a0a044c18d8d39071a28545d490cb02fe5384a4b8391004e047498e813d143633045fb8b2727e633ca865c11d19f52ea650a850502260c6c69c84d707ae0f7ca3a8ba902fe0ddc85e90cb263a364c7be8fab1bce) (ReplayFast.packedGroup 6 0x2f1c1bf8bd903963d4422b819691a3172c2e38595080d232e0e590ea8d8f12340ea814711a24edc363855110060b64a5e8be91196307c31d895518421a6c34b85b70a0213ec267913892ab200c30686410fa61f543bd87f129ce1a3c20f86670fd62fda465c8d1276e1b1c401855103aa233425293210c961924b128bd90d2e30844aa81cb127a29aa363d3b718061b1c24f8be9212a192c3148c19081a54a2363c8cb183e300c246860d16c2450461094a718321b1c88154a78c72529a5b0d3b7091a07540a384ab015203ac06f80e502862d828e3c641238e41725b0d20b17d21aac2bf86a70a6614d4a738bf714d61dfc1e8876f08c6023c5b082b70662444c34d85e1000d529e46888cd2282417c61086830722529aa5ec4a1093e1544b1d5141893e4edc8859211119542564658be91006300c84a8c21241658dc82e50958d5a15d4467d18f0d2d232e9db8c1f212a1ab42a694bd228207540a388030d5a15540a193b72416233c465514191a22334250962515ca58d45ec48cf8b4e300c5f484ab081a0fb40728f4b1bd6052475e48cb8d5a07540a388030aaa050c9db854d089e302c46888cd2346300c46788cb1832442c5f484ab15ca030c072806321ce37e46ed8ded02560afc21f86db0e96187a84ac80318063084341868f0fde58a435641d5a12a4edc0ea449daa261a3a0ead14117b2425490588d12c661274610963903aa15fc29694bd0956506460188032c770b648b5863b080214020ead14117b258e460f96330ace234446788cb119a14ec2a685510aaa302ca5e8c03018212e415c838f178e1ffc352907b0f261d5c178850b0a120e7c0b6816f087e0752b1cc49d18424254905849f17d21a54b1bc7ef0ef6539cb14857ea9cf14b42998c0b29ce2fdab14c54d297a1e8a24ed629093958ce4ec849d212a129460f848d06c23084a8f8ae4a283450424e5537843e0984157449da12a482c46888cd093a54dcb15c80307120e1c23e80c101d60ebaa9bc69b1842300c341849d06fe529e9628bc6a76f154cb10449d93b21a6c6109095241623345ec93b7093a129424f900b0c96195c40186950d5a1fe457285550eae535c9f2926d16c2424430d82aea76f1a6c61093b717b242542468c1f2c66191284ad20b0b0a2764b15853317ee529c4018c030a5a302c25c963717d21fac3bc90e10a6a29ac90585830a7615542a9850b27ca113c0b691eb178e54dc854909507c3012c1f05637a94e200c601852d181612e429a8a6b0a662fdc90588d1119a160c29d85550aa64f9403680c109b61de487096370a1558ae4ec94a71006300c29694bd06c2506461052018972214c900562788aa3d42900c6832401529e90586ab0b0544ee0db82d90afa03a489d520ba416589c535520ba94e1ab416c962b11a223349058864ac670bb45725627a94e06dc35682d92c4e58ac46888cd2c6627640f8920b018158ce0c681472c6607dab1bc16d071e2f1ab1ac2ed20f558a61b089d8a94f1534a5e8553038e2344466962892ab529c4aa563381d215f2b18c2e125ba51dc1cd5629ac5258be0fa9624ac5b1a8c3d145f18c5a17c2b15d62b2c4f0ea4b13562b8a5a52f40e3962990122f62b13c37f178e1a8c46688d103ea58942a986ad0c6e589a875c4b709b643ac88056278d363084a538690ac4b0e241c380c0ac4715342c0562188fa1ab2b0fc1cf0ad9587615b82b505f20a1a899c0952265586e0208074ac3317f4b0bd06d0b99530e04280832985585604280890a511bd64a88df68dc304ec9b94173ab8e4faa09bc17309da1bd43708136ac27036404d561188ee12a2843c657252d1b4e84386d2ac1f3e246fb82531f71583615a82b705f60a1ab05c20b2209581e0d2810f2c0d497618c925c8527099414952418a924902b04c6210bf9581e042802cac0b02140438376a987029405794c2abdf0224af74e419c823efc723828f1ee53906b02828b05223902b02ce33051a3da2adac0a501620c1a0bec17d2b69580e265867eabfb02fcafe5601858e09faaffc331201554b6054952c837706ec09f54c7a98e3cca891c0bb224557f60568306abf7083414255f98376040c09e55f789521972afac1bd031537766fa8ddd1f6d57ce68d84431a5157c67d88ded04aa3f9aaf7c3bd005957b659282391a0140be18082b688df11bc81755eb86020ac4af4c2d1050d579e1e4844aabcb016c0e08107282a0512af1c351038204faaf0cde31fb209547d255dfa20a577616a8248abb7121420440079eae37dc7f78ecd000e3ee2aecc3190cfd0a5e1328296abaf473499f865eabab14c4269817d2b7a53c429455bd8a6256f4292844d02fa429aa3dd59128f633faae9c1790a4957469f4844eab931984ae4865a9edb571c33f4f5bab9619fa6e5c3bb2b9537066e58dc11eda3d6aae7c351020e19faae6c10f0059572e18e831f0059571e19195c69baf132cade4dcb9b96375aae4c47d0951571e192802cab8b11ec2544f979f2e13b474c55c3819a21eaae0c2d704910b8e16282e2800301540004dcb84ae09446e54f959bca3f6c12a8fa69baf3e547b68dd681ff03fc080867eab7f02b405e81feab7b14c429155bb8d5214c42254105820a13faad9c48f2b6556e604a81a4ab6f21940608095266156d62698524ab670f4480e51a5812a0aca1bdc37b2349))) (q (ReplayFast.packedGroup 6 0x11ec1d79659082210a40338de48387071c2bf80fb0386051c95d4e71843209fa0ecc37f03b136be10c90cc90c304cc17941d98a66071c2bf818d273a59344308411018e590c0c7847b2cb20e642b383af22a6597c73881ab03b21c243628ee71b5d598635585cc9dcf00bc1988ee6acbf36bc0a48e709dcf36bc77e8ee72cbb095c032486182220464299964310c1596632a965781d612aa430c1c70afe063c1cc85672cae5964430565ba3b60f8ab2cc57f038a4aeab2bc1c5031a0dfc91f52bba57604fab2ac3b908da0fca033c02f00cd21860638daf1ce200bc0d5814910c20762b29c6850d062f82b28c0a9017a12aab27c107028959360e38954ac9718240478b90ac8b004cb22564986260daab23c1c30285591601483e2ac87071c299842b88561612543c60712792666558899903a22a1ab20ca6914a208e455842cf84260b3c12342c9a78e00fc05591248377038c164830c8207040c0dd563f81c207fa23fc47f078609b2388c05300aa0cfa358c6b10e2158f630482b0ac7714b42a68524ac73055ca1f563785ae0932a1fc1c10285152e2a5943f0a4558ce16d8644ac5714bc9d7562983e61544b158582ac4704e40b1560b821a00b2b04c533093e15f2a37c3550632582ca3752afa55e19943319424abbf19e42928529079653c2accc6ad0ab254a6240844aaa2719f427e54e989220f4c4c0c6411302167a9f4c5930b8d18969f486250bf5539e2e18436a94f0d4c8e24dcd8b161eb43e18dcd0b414fe69fc85e6a8df0d54aef4dd78ab2375a9cfc6a3039a49ba9bbc7cb29d2430a0d9c1b303054db627a8218a687443c125486f810e020c157886ea61f0a0c13f821b0bf54c1e311865aa587188c2fe52638a5e4e7a89bc1491d25446e0ff81d112e7017c02d8e8109da3d2a4b7c593117925ae75484ed1fc124fe1868dc0924705247aa490180be016c28088be8fd311d410187e891d310f42fd48e58d461a7c47448c582da453a455c0b9016e181c304863a91134e3c1944861a26e019a40ac3cd091a10ca339c05f00b6132c2ac85028c3349242d7414f81a203540a742eb839639e2092d26300d103ce44480f3024a25cc06690dd12450496339896b127e240409282db0d021ada092c125071a2394351867312d60b763408690824b19cc4b58681127e2404346868f0fda1cdc4629307236623943fa87b9019a03cc2c485af0b5a11d445587ef0ff21d5c38d87bf0df61ea4304881500ba0164027833b06720c5c18a8125043e08a415882b71b824de4130808b06c625bc8ff8113073a18641dc886105d64ddc0ca41258b46096c12c83b300660b741758125223546ce189833aa2871ea43df924d1b9b37342f4493f81e622ac304867312d6162434080a7001e4dd483583d7043e24fc354902f0a6e02626e6c21f04c20ac2455c67312d61624340946f115525c630483010cb5239e04c82b6907304b474f467381e6033449182df8ba24d6a079c67301e61a5c4b940f391ce231406689230ce625c4079860d00be0164342868f23661fd435c86430c820bb42468901086a0d741e6883925160b7c17748e792e203cc306805d00b64db418c89731b9a0d42339c8e701e618344b880cd1246174c4b98673261e23126e6c35324e62402339c97111ce033449185d312e603cc30686850d1e1fbc3fa87a90d72190c176890123660d7441c82df22860bbe16d821f04a2373216fc97101e61834342868f0fea1ae432086430fde1efc473881508ce0b7c318896f08aa513a16fc2df05de1a1434787ed0e6e1fbc3d4928b0b3e088c11482510ce61634092833ea36725c4079860d0d1e1fd435c864305b61fbc3d488e700ba01646e0821f22874b3c318896e91cf25ac473897301e602e405b936d118a1a24983863b0c1a029c2c485ad0f6a1eec3d486bd249a4b7419d821f11560c44189833311ca0d7c186937891cf25c44b580f30c1a1a0434787f50d72239cab3890091cf03cc4b586810d1e1fd43dc860d070a4c1c2d6866b228503cea89934301e625ac340868f0fda1cdc1c288c5260e0cec189837f11c922f630388e681e725c402e805f2686205402c804f0b9a0e142c3867b0b2623144b7868506fe1a7c347906b251223949f187ef0fea1fb410f822906261ae439b833306761b7c96183a9074e094411b8253117a0edc0798db52772190c35881ab01aa46ca9a1c05d00be539c2e58971019a248c2e98973294e4d0c462551392e653ac09754e792e224044b580a7016e0c34176805d1f360bb402f8fe10b563fc2a53c97112020bb405380b7061a1a3402e8335294e25bca7393070bb23e72a73c05f00ba52f62c985cca94f1a1448080cd1246547c24693b780be016494483cd08654d0e34a87f9070a1d5c3a68900a61f49cc1c28900a4e71a541769272a51f170cae0446f8a7611ba920c6052c1148ee2989598a41714b4920417d8a6205f28a0c52f2475054e07d8152883f14cc20f50c180564a3a092c0530249425634f930e8883020422046d780a61b5a403c1c1100d1fa62d587e9268508fe20c803300cd000e0328003047d307e01f90f898171a8c9164b6185fe0be406049558a661612363c52d2c45142e02590c10241075636381d5241616142c1852d0a6614d429d855118162fdc5358c030972136c3bc878321c21c0c285850902da) (q (ReplayFast.packedGroup 6 0x285c11f860d24e5096618c931f0222047c9ca423f84b2084c4d8823f044e271407b821f04be28cc98d8a09080220ec07986bb0b2a165c3ac86e100591d6602182b5056e0b1c1c682868d770d142e6425f863220ec07985930bfa09e48f9960327d6542c13b89e9087a28a401686a302361f9ca03899684b303dc1ab86bb146d08fe4d880f706ae0d4c51b89f917a6481c51a82ed0b4e1aec2d285a10cca1a3c3fa871b0d72097c12c86430c8a034411f82c508d61b043ac861e8d6314ac8f28502842b0b548898247042a0cca07bc0f70d3628da104c2d50e2d03de109883b01e603dc51985930c6217f48f9820913ae0c6433f83c9238a0124106834b81fe00b2104c21301ee28cc31891f30d5a1aa428a8a2925ee065635087a281ef0d2c07b89d72b02471207bc7c5138a27a42c5869f0bc6481c51a82130b4e1dd43d693190b42087c01c8333063a03dc4fc86a92c3a022c0d180430d4a265c8d08703032a05b42978a2881ef0c4c342868f0fde1fb43fc87410dbe1cdc3ab90512c920edc8d9839d0576082407b82ed0d611dd634287748697162c45087a9069616823e2d36128510d2e10f90a88427481c3e292350426442c51b42138f8a285c1eb82132a562882109c21308020d2c51985930c624ffa1a5c2130f8a285c1eb86a726321e9c3de94510d5a140c86281c100521654a85834b0279514629d85590a0a28a29ffc40124a719fc887c5cd221e56aa862c5e30c1a18dca27844d088628a42ac852284271f1450b83d7240e19e486284cd099628a491a82131466162c22193190a0a1e9c29d87bd28a1084e20086310c0e56642e6860304260b549ff906ca46b285c1eb8a351412129c1ef9234a18b12cc3e28a1707ae4314a418a32a18b288433c87c5142e0f5c31886070d5a2714862855d0a361344301925313d241b435193db283228da929d207146a0dfc4fc82e724a6557e335839d26474c8c3a75253a40e49e451a50c58c621ab40e28607138a481c51a8a292c86159435080ad0902180c13090cd24a60dfc4fc95bf2abe459c04789968f8b43142628a29098619f433c84b3240e20ec079811f023a13244cb96431466182c221965b0c1a513c3e2879320c205940b689e904ea0ddab2dc6792c8628cc2c589971452288433e84b30d5a071429d91e30aca1214a3685cd13ae084c34590db06ee27a2b21c6310d5a07142b28485090217341098602a18b20ec07990c52c860f6c1ee95cb02224e6ab21d2072c861784b2d565d8c1a1902b2dd207146a282424884a7208d593631885c4ac87431402590c522160f8c1e0832d0d35461e00a9186ac27178480f55ab85aa0d24123537d8086027a903c83b01e6481c2ca859726fa0f5c50b8111023e00b29bed2070b2628cc98c87ad0fea437c34a8a36a6c3089c4d85207a40e437c51b5207ab56181451993612b561814519937d138a18a42e885c5080228843419207136156ae314937d138a03cc41d95850ba226c4ab98a330e1610f49618227264214ecad589d7059e1a142e6868f20d642743f786710ab21e342848a28ab574b0c168870b01e620ecac285d126fa18a4990838d2c3209fc9b6909ca6fb4c8441d80f30c1256142e785d1146e4df495d936114654df6079883b0c1256142e88a0907a6173c99081c50c521b8c32e95c501be4df451992c304f227a435182b7043e42929beca3726c328241e9937ca66745148889305863a0cca0b9c17300594bbe31886aca577122424091f2a4bf18c42e34f658996579a741ce8326c23722741ce8304aa094c7ba4e839eca095c7ce4dd1835a06a40d78e829b73033c06980d71b711cc61288dd0840b033c15d820500620a2c12b82f30e6208b2430c32d06ed0286050825710c149068d186ac9d4b1a0c29e90c89b5714b429a8184807700ecb09429f853e0c22282c4b70b160f5c2cf84430a09213e299884d80961392278d0c3096a13c239ac4b925dd148629083768e3f164c920470b8c4247ca002c47500091b3e16982868d9b1a24365c23923651afe23c840c83b31afc82841d79ef63f6c1288fa683874ccc2be41a7a60a0302050c0312cb9019e08e80668123095474e4067ac86070c033870703b20e642b386cd0512598c063803501221b2c367871f0e16075c0d380a1035206acb2f923f06ca497c1ba8ea48d9b590c0e180670e0e1b34b3147079bc6052475746cd8d9a14cc0e3857f0b0a5934214964303b2071c29985850afe070c03386cd0e0e0a3c07592251d9a0524ad58dd48e0f213442791a28d9b1c1c03381c3038e14cc2c281d92c860e642b391bb0d9a4aec89b82910e6a296412b84291b554aee0e3916986620eba366c0c72c86070c03381d90732159c0d5814903ae1b346f14707838e590c0e180670a6616142bf81d92cb64aea366c70706621b348b49136acc70cc489b565b8822593623d9658a57746ec0e380c70732159c1d78331226e45a439a86cf0e16075c0d590e6a26f44dc6e34735818e45a439a86cf01421c2c0eb51bb9d5205246ed4709a21e0922033c067038e1c22773c02507c51c26299857f0b0a11ecb2c83af03b7012cb2d40678732159c0ec80c703b61c2436281c70a661614b2184110852019c6fb41c38a66071c2bf81d9018e590c1cc85670386076c38486c51dce03ec0ab835323753b9e29985850afe) (ReplayFast.packedGroup 6 0x2e2c3ab86b921be2e3c1768645074a1234a5981c712aa2e2208ad6ff09860e6445388a5022a5bf45c49037170e1a8435287e50e061eb42cf83cd2ad629641ab81110232047c19681cf032e568cabc81fb08b248dc8e791cd1e9940deb7f90372281045608a96ff8d4e35560ed94ae822b5bf45c48d5503a2073c4df811514b15bf62619243206f0f3481b4d5587320d8481b83cd08b655ac0fd8a5926fa355281bc59f0f5a1f943509371170d15b6306863f0d5a0e8c81b856cadf718349ff50f5a1ea0ceaa37d46f2389485e2ac9216adf3118401656f78d460c4c36f56f58faa1edc3eb5195a07a4652b79c3d707a6330a457c05d00b601644578899108a089c89b8db0ade305246d146778b121a1c33b56ef8b7258dab76c553250b18dc3564ea189fa13ec09d92849b97017c6e54e8b830606240df85228117383475a40378116382474582911d4100d60178035006e370ab75d1cf080d5ba600a802702415b9e16a91a8a8b302aca2c56e58236043c9ca56e380964662953c3d7254d036e06d809cadc30d7419956df83820b541cb56dd9872074461256db88464642984c08126115b660558396adaf029405781fca82b0404a0a56d588f21402ab1c31924ba558ab69c60926e15b4690d9100ad9f03f40c2543b808650ea717cf4d08b238bab66c0db2d97010c04c4f1fa39e102a78cc26105653c5e0fd8f3e9b6b02fc16682c724ed36ce2e795849b6336c46d98db504a63c7a6d9c25704a236ca6d8cf191b62095478b51678c12459a9a5c027002608ca5fec03f00e916865fe85a09f77181c13c82b49f1b124c3204dab9b561aa27c2c3cb08a137ee6fd8f1d1f1a15a47c24dfba69637ec1298f290ad23eea6fdcdbd0ad237ea9a5d34b1f695b260e58944a33b18844b7514d8c120c04330425b8d1e453412d46278c4e4672b63c66b20d55b162c98017002a173412382cf017e49dab61c049294d5b060e58808ad7f072c99b56bd8cce198c90656bb86aa4712882c31906aa4412a97d52f0c855ae60f885829c87198c96d4e359772124c5d9428d851a392471a828b1c8551d60df9474a7fb5a3420c8dea8adb14ec2a88b8903a215b26aacd5527f95ade30484aa930316244c056b581d64232b59c7071e7d511e0479446ad63183c32056a38c0e09e4300529985b24a627b5c0d32d610a361468fc1051e3dd2146c291051a3daab40c0ab048d4d5e16396a2a23f0b1c9ab4241848200c488f525b80e6496cb4056b1857e1b528bbc467082645dab48c3bb2d215abe30382b6ad5b170433f56ab8b7e19fab54c5f70cfd51b6211919286470c8ca369498ad4f16ac1f956a584320a1a1fac6e70ec60fd2b51c29b06155a86243826cad3f07040a2569da39e1022171c47105c5447e88f8068892f11a424b569b884e16ec92d8408ad33016407180c0a0fb473c83e526187824982b4bc1b727095a56217807681a30344034569381ae0b1412a841700095a462109392ad1f03042f891c908f61972b46d68d1bce105c80e568d882610546f746d38d3e1b4ab45c3332d130124090568784ae3e22b42c5890b5d3826b42828f05163822b42ce03051a3a32ae9c099055d206629895d28da71a843518c5c80f301e416185e508e22064369528f890e4a3c2e1802b04d95a0e2e685dcad03005c204567f8aa64722b3ec04d07cd4fa631093e89ef73dec7d382531bc959ee9e182cf0e3d59e60de837683c7078c2c1567783c615fab3ac0df2b892946b3a8a5103a207345254a51960e072c52856759362269c0e7898aace704240c1567181ca01dab37c53503ce4892b36c31325493ef61328fbc91d71a8c34f88eaa4df1a7c937566b892615cab34c2652ccf0b9c0ec4e1b84ca02240418087010a023c71f8e1b088605b447548e38d421a8c47151a78106021c8d35665a1de006404180250042004401181210a62581ab31c6a1298614dc95a894cacbf020c0438724a197110c8658508acb70f5c605489b8c0e226a99ec089010e4cf2b26c67b0b894b8e041808725c54c262369308ac871a8c0e783a0ab5702c40578175072d45f6043808522f956662c9964cab03132c29555658d3e1e8aaa9c29d05960ddc0de80c0a8a309e49bc9441856a501e06e8098a7ff1564356536187ae4c6298dd18b02e947c606891f0a5ef04cc17b42418406094c12047bb86721af43dd527381ee28c291ac1ed0afd447688e859ea40f15848e450c59b9a2e0a06cc0df01b210e2828c1f10b092f4e2e385cd08021782514c6070b2617f2510c27904fa08ca3ebc6892aa51f162c986310bf91d66828839d04c2510212fc095056d08fe0e2856484270bb43ba40f7842618c4519869f0c1a1d649038a35136203dc1af89f905da1f5a109c759047e481c51a89b104261ab412f89c5044e0b943e2837f13f2535c956874e8f8b26c44e2822713d21f1451988a1aaca0a4a3e2c59323e64aecb0c85fd07860b3c6d784f527b5097e9038a351362097c4fc82ed0eea27a44b78a330d3e41ea3bac6a320f5097e12f8759847e275c07b8a3706c641543f7837f2c5a27a2082c1052b45097e1af80f6847f03dc41d80f306ae0c6451b823f14421a0c34787ef04be285c088811f023a43040169499098a0654514425f97de288212cc77b249508fe4d89207146a03dc1a989f906ae28dc41d80f304b2))))) (q (q (q (ReplayFast.packedGroup 6 0x45b4105834b0b6a164c7648e0d089a3ad422d8e0eaf0700fc89280ab253a029410585c107f60d2abc0c42d2bfd3b7609181ab1ba206c476e5031841617142ca955888cb119c235846520615dfe5a98ad505ce2c3abbec15501f601bc09f577ba7ee02fcbb057458a5a132c34d85492e8a13f20dcc585037215f2bbcc4e12135432e2c8860f21955656912849f2b2944ee89d857eaeef470c219569b8d424feaa62c449298959ceb5182790c0e4884b3c86a90a32416433f525b817a112a88bc4a50cb93b8663f8a9b039e3382028c14900a137ce6ef863f1be539d6303859b04ee17f20d6c1ad1d0e06a473a41ad835a06ac770472584f21c92124c4272d3616ec015925b015609221b9c1bd06e659ca028c0cf00a20afc23a9116818b03140025775815202f4257577388aa179abb8d68100e50d2e02c803d06955dbe9538ff8aedb01041f3576b899613f2bb4c5d720155d9e86b8d2aaecb023c70a5763838204f2930c67f0202498236ac3190cfe13848cc42bb80fe0aec36a576181d612ba9eac67d00be13fa90dd21b27a9168617082270b4150e61eb943925f15d7e33d85c6a06f12e40b69036aebb4aec2b2575b8b124c4a904c53b20f1117629d920908b95d6613b821caeaf5bac2e650f5a1ea0e7abaac3d50eed5d4e0e690eaaea3073c0b6873ea58f592496386cc8e7f1cfcb24574f87760d04204574d89261912ba5c5d105d14b2e29d961ea203055c27e46fd839a440496586fcae9318c48f955c7ab8e00b42cd931e9dcf00447735747836e45eaba2c57f02b206d4b9c574382da12dc995d32b2c915d0602f843911e95cfe84295e709fd4bb606292ec80f3063c0d480c700f15cf6261931f0b6613fab9dc4c324855ce60e181f70afd5a560729694ae6f0c341575735ace643540c14a7783a2072c53b53af899615649d791e509f95cce2ac962b2e1b06f48bd4ab3a842329c55981cb1465267651a89ff039e26729e7cd49279e2afab6fc99314fe074454a56cda5fa148ab46c62327fd59d633e96a4868315841a0563d8c6249da822d041208a115c7334e8b9d1614a2084c1090311413e249904ea0db164c836560d81d25c32398c2570e6146f60dc91bc8a9714b42a546258c0a1892ac2c0272b0957ae25096b8869f0d3cb6f50f7854243daaeac5752ce94fa62e793e8a4bf164c92f55cf860258f2961c605258540be304902e911b14bc44655bb833e5b32385c6050e15213e261884ea3eb037c8fa50c1804a43029e8d3d10bc1307e02c8c1eab1f1824af54325864a573aabbc6092c194d969b295baa71b1a7cabb4807a71a201aac2c0132ba951d634f958e85d34d6cac242e388ea0ba202ac05505c5147e28f9474a1f3012487c47fd9b9e371c6d187fd1bb54ff6b4693fd20255cc6299857ca123378c8489004ae5f5b9c9905421a84207340e88a88a84350844fe44b18962441ab96c7df0d221eac332931286d719d41b554e5a9ca1a4281dc1cf20751d9e2ac852f276250c4446441b8ece106ab95c5892813492ca0492f89aab355434d48898a622222b94c60923a55c9e2ac93af271a4c52ac1c68b07da162411c85ae87430bb41d0553b8f4612543cd953b25cd514e0969582942b514c27d838714295c960f483aeae4714ec9095721a1464b72b8fc55d23915c762008432a2ff10ec8bf8438ae37090c10e5719862636b20a2c13f20b60512b8bd19b20b65c5607d813ea4a314d4928571382da33cab88c5e109d5528e20094a2a46b14d491a5633ac660ebab87c5890fad5c3623e9298ae171624b84d0a326255c1ea04859e92ef0f5c25a8976a7fb4ff48195705898a5c0e0249184ae03153435656ff838612ac2be569183820d3c8af5559822e582aa24c0c120cb15748db455b8ab6206214cc08f20ca0a62836c63123e6180c303906c9c134204b3a82b69c0f164c2cb8286806f00dc7048e06971b039c0ff4b8b89fe03ecad14a59a7624ffcb489140914b08e4384c12d067d1c0e13e821c822b5bf408a456d86a20b5438441158d2e15b45ac869b06c24c744df8ac70b9e2e2c11c8115170a58e40968e931b523a7412b93c31d5104562b685cf17162d6408a8ac704722e0c381801500560f9445288a785aa0932452c3d71f551c0e2b685cf0d360d8419688a7114a092c381810f023600b4a0a91cf2b451c0e34d856d16b22b1c2e78b8b04720d844df835f16ee29640e58f27289207ea2b6cb8d0ada1c0aa24c69722a6200c9338551099a55622b6cb8f28922b1c0a3931d07320c2434d82ed073a1d4c35c91530c8619148dd856ca8930fc4a248b8cadfb0d5c8e25449828e2ddc5c28b8f21fe2d64a1f812d158e0c24a244b8da45626fa08ac1150e070fc45bb4115823a0e64381811914b2044408f88a7114a43fc34d832d158e04545c78309171a130cabc8d598bb61a5a5c6c9bf03960bb41d2875716b22e14a1f812d1ab21a9208ac32d21fe047408c89bf14b2047c30290df022a2e14a1f8b8d2aa245025c6cb59025a2b1c5c58239171a2e1c37c844316ce0e3ca66824d1d351c0e92287028df305b40e591010df25922381c11d14b22e249b88b870d360d7c3818b76a967137c35452378a76498a81bc4432b1a179a7a6c16d2c9125562c492f8822b1a6c1af811516ed1c0e0e781978d42202208acac7022a19ac2c486a50fca) (ReplayFast.packedGroup 6 0x442c48642ef8a76119448185bf120e241417745bf80be0174237c5930da10bbe43b853b0b1611bc02e805b00b21a0c83592d304ae094417784ed1b4d125e2d58ebc88cb5494232446fa4ea23f2232c6810d1e1fd435c853b1f1a03cc02f88f500b6140447e86810d1e1fd435c87ef0ef60164320848d086615f41e68533218623ea1fac2571b9d0fce47a849f00b21754ba043b18a6648921c5c1e92b710d960bf834d2442531491d434d8cfa3b2413e837686931a0c34288be85731a9c15c43218a7a01fa16bc4b9180d0b4e33d867d0b9254ccb2642b98bf618041698e7084b70b44b3a4249891e124c61f4245aaaa06ee3e88642835b183cbb98640826f03fc27090f8826b5d3c27f40f1a63248cca2740cb838a1ab203cc72d0525002601f820b001201ccbb88bfd00f2029402c8319239e556203cc20b007e0024bb8807301564a7403c85b90b7e03c41c680ca81e300fc004820b070a5dc2065c03f00e60164052831924ba2ff433f84c909660d5434c86292b32517493086d3007e01cc072908b019603549068c7281ab408c81c8413208d032e64286d3043e032c90686af1989032e906972d198602061768b1080ff12e4b894079807e002403980ab253a01645fe80a504165dc481885b50daa01e4030815f212101e60048bfd0c3601e40af8e5080f300245fe845b02be3fda004c137022647ac02c803f041604dc122824900120ae494e93c70b6a16e4089832f00f21e5c208814700da10bc2e88081066a169cbc0807f193e0b0c15f80cb224e1b9c3b18a831fc24d5c7e640cb9dfa4d5c77b4081a0920b0c15f8fd126ae3faa03fc13700120ae494e93c704160164bbe4009a226082caee82450ba206ec0408137041600fc12295dd0226043408c91650b7216d48898349085e056c004853b049201e409185012f0201649298e150f2e03543e783b123d616e42d383350362051c208834d01e206b403f80cb04b503c623785a70362051c20882d706ca03c4276813481ab009404184d51c2e149a040c20b007e0914aee91650b7216d42e8911306920b54004853b049210bc09b806d00b243dc9ab82a31c2a2a24245838a80ff01fc06b83f480ff11a40d880531c563c3477e8ed91de618fc03f84968013082caee8245026e00fc10580590b6a044c197879708ca1044bc0807902b604dc0a38245085e09242d385b50416044c19791eb064211ac68f81ab1c4a03540048335222500260298e2b00f61b6c36b876300120fcc78584571c4101ee03d80811c4538ae03e912e9c4b082c122832f0b6a385268fcd1f1c5a3856044867f07920d2a68fc45708aa38aa190c3211e8a3d4c33f851b1c5d0c8673281ab018e407403d8459064240d4815867f0a37146c24095e688cb091421781372f0211942dc811323d6412464fd02508b639aa232c13702be082cae0900c835b0cd40a381230822082c2d385b50b72044c197977d0f2e11940d68ff101ae410c04080530db61b5c3b180f12caa3c32544c5fb2df106ee1c281ba950759548bb90188f2f02140de925d2d9d0fd606a8f3086cb1e5c80842d79e0e389422c8f0e826b0fd409a42458416577416b813704165e04122803f021a057c0368059072a5df41b2808320063fe422c8e5286cb4e5401680c107f6418a16bc03f026e082c0868059048e02c416b93952a2a00b2164cf351c92063c77f413786620b2401f912501564a7407280c3015a029419a806f22da42e40ad807902465e04208820b00c2016454482490b6a16e43af9165065e4974929834b07920ec4860818d026e0e34adb41378b7216d42d38565026e0a8c1a690911fb20d94541902086cb06c48068c9f1ff504de15985fb27a60d941ba8edd190a04dc0408d1f08aa412464f90329a3f40948098c9f857e096a09bd02d208204dc7884c859fba3f9c22a8fea951300fc89280e52f025e0c2184a8388b6115473047979cb61164815461d88d60afc31f861c8ebf13fc9b9867d02e511d62218796884b0b841768bb8869b01fc03d80811c7d032e06580d51c610c861d9825a82e7542c0b94079869a055410580792bb9096e02b84750ebd01e6190820b2f02096c1a6803f00b2056c03c842507f6582c0418089011501e68189165010a021c0418089267a0a247678e151d0a3b1475380791ce50c86bc0825b069a01b402c82d7278e170c16b843108fa0c841ca80c08643020c0448ebb1c2a1164762425b8416096caee42a78972321212dd1131d6a082c01f834d06aa0c6408c815b022609148b285b90b6a174c03687cd085e5e0410f823500c201649d3978501060a9c1509559225649745148ec106420e1412d8ea9193e2a0c5448a8d0d064a3264fcea327ea2aea12dcea3193e3a040e78d1f1a8e096c5a14c9f993e30b47818c8a9d473a8c75985e51d855e161059781069a10bc75a911300b2022cbbec0891d825562b7cd3d305654e9eb7c8385274d5be6b7c80870106385c2c256f982260164aac8ec123d6022a92ec67f1d93134c764512ba82a458a764c4d100593ad60aa834d9d6a0b241a6803f224a02ac94e80a50416016407d96f92ef93b061e4925c84b71a0c12d4eb5a2563ad2045ce0d01163b047074eb5859200fc89280ab253a03948b697811d6a49741e48e0b1c1a022c760c45b1d813ad601f912501564a7407280ad014a)) (q (ReplayFast.packedGroup 6 0x20b629d9274902b4f3402f80592b862254219848d093e03cc9b18572901f028c40f449780be017402d84971d391f46066887b22061fbc3d485890b3e0f3431e868d0b4e017c02c85d9086d1eee02e805904ae09446e746e78bb23a0a051c00106aa000406680a30dce0d8449946e7819a028c45c86850dce1f44407864d0d1e1fbc3bd811302324f5c48987bb249603cc4018918901f028c3e880cd0dce22e4342868f0fde1fd43d4871b101e0b6c066887b014e087c88f904d259e249438f8926901f0334051887b00ba0164b0747d1819a028c45c87d1019a21ec177959b0d0a1a3c3fc875729ad1f4606680a310f61b9c45c86850d1a029c00786090fa21a3c3f787a90e82203c15b81130131203e066821f0bba4b3c493919d0e3e4e5c46e47d18c12033445c868500ba0164741821f0d1e1fbc3d492cf260e249a373c1190146033449588b905de051c05b80a710f60c3417680cd125621ec342868d00be017402c801f001e0f942f08fdf1fc63e746ef849d08ce08e48f842018d421f7a051c0a303630cc40004199879a4502051c0b70362029c18681990146017402c82010d1a1a1434787ef023221f4ab28e830fa2251a100c199000204641b0894a83630bbc08981990232216c05181b112961a1402e805910fa1b9c0798201039e36c416d91508fa316fc2ec44dd895a56c20ccc11309ba028c82a87f90eae06641ce82ee833313740cc80a305de1f443dd80f3257e017c02d880f218e2202407c05f00b6431c7af47d190920bb443344dd8332028c00084dd06c21f4405b80a700ba226418694be8fa3261c17782ed113113760cc800109ba0d844bf44dd89ba174c277898711320bbc1768d832c69137626b95ac8333135c37380f3014600040cc836109ba1f443dd897e8fa31744ad644dd80be0164434886309ba1744ac547bb85de073c4a246e7893e56c20ccc0a300020d8434484d700be017402c95b1093e03cc1008331033210dc1e684dd270e226411c8f2689bb4af426e4199893e0804079805d00b2195c0cc8db12a9622620ccd54b270d028e0cc8113014622fc0d888d70dce234c34182ef014e003c277868f0fde1fd435c8465091a414c04c889d2aca58b44668725116511963f7877b0d06017c02c8433079a430c23288ba8dcf235c02f8059093e10e421985d1079a4dd446341b186c20002051c19909ce028a0ccc199023222ea0ccc1b10002492c3c087f720ba06620d8c2ef01e6240429d812f11ae046445d90752c3e044c428419986c2235a051c0a3117d000634d8199000206c4422883107de20d434186e722824a8c41b46e78d3606640d88845000220c41f788350d060f34349d375107a16fc944883e8363016402d816303620464000934d1176071c4a282ee88cb5cc42a692a3118106c6000869b0232252a000c1990d360bbc02f805b00b2000442281b102c6071c23284b7096a259c4ae85490a011196232839e88e71dfc2c492de88cb214c3a741b18d3600040cc884502261a6c0008199108a08043b14001833206c400080f317de1abc41a41b1800203cc9a68bef00b2016c0b182ef038e0e7c3a887f10d1e25141a480a38aa22402000d34d0ace1a4c00081b106921194089819905de017c02e805b00b2080473d8f391e4236dc05191508363017c02d92f30a0100063498bef0ace0bbc0cc80b5014e017c02e805b00b2203c0ff88271cf63ce47908db70d0a415490987f908e606c43ab800107451a4e5f782ef0332071c0e786930ec6209c82a87ef0ef606649788673106d1a4e41a811310b911961a4921283331e5c373814708ca1a6c05a80a700be016c02c81ff03ee0664349894b0f7625749ea920b24ea0ccc4b391bd043e12dc21983cd2a8213623ddc69b0d263d0c096934d11ad1a4e0e382ef128a02d4053814703fe1abc373934d069222fc34988ba8dcf051c05a80a70f2e04740fb44658dce11923cbc05b00b25aca232c05b00b211923b1c05b00b2058a373c69b283e0bbc0e380cd269a251445c446582c65acc41743f39102492c43e42ef91ea119417783f30bb21b9a177c2ef0d35119623286e787e60bbc05b80a700ba016443b830d1f29119623282ef0ba624349a688b70d0a41ac2c585bf120d1b5e02e80591b8111961f982ef016e029c02e8059043e24fc43b43f387e6240c16f88f487e70fcc17780b7016a42a48e2839687e7087ca30846511e90bbe47a82ef12160fcc232d0dd12190fce43b83f301e623d4177890b05be240c05c80b5014e003c88187ef0f524b74451860908ca23ec1f7937123a623f42b288ff01323a9429e937508b6399a232c8f505de242c16f943312050fce47a82ef12160b7c4818059093e16241f9890d0d02017c21983cd26490bbe43b8465016e18f4053830d05de1b5602e80591bb911963738465121a1b5447e86d70a9a23fc900811911f51b9e232890d0daa23f4341868f0fde0d8c1c6962d11b51b5e23286d505de03cc48688fd0d061a3c3fb87a127911b56232890d05de23d402f80590ce623fc93a855101e60fbc47d86950fde1fdc3bd87a126d220542b5446585de04bc23288fd0d5f154493a446591ea442c481805d00b60d5c1b088b7221a20b2177c87708ca240c2c4853b05de243493a88fd0d5a18341ab8361116e20b409687d704721eea232c8f505de) (q (ReplayFast.packedGroup 6 0x28c42290550fde0dfcb16882886db1b2c41440a3a4ea028a068c36d01a2000419b8147014e017c02c84670ae207b42bc907f08660f34357895d20aa41a4277457180ba016c02c83311b6246ec3dd913688cf0e9c000436d866e000402e805b00b2119a068c335066e000491a927506da257409680d10a6615fc1d6809180b601640488da886db49d4000805d00b601641b68467825a36a474e83310ae10db64ac84672e620db2233d0550fea1ae424689050c810db60a380010036003c98b8120866f119c1b686af025e210c82a87ed0fea1ae4342833500be017402d88350b1a1b0441884b51b163abc7d28ffb066e37c427686b32012161cb3046c1800214cc2c2848d2c651636000805d00b20eacaf0436d88ce04bc000805b00b2006c00796b306da07b409085330d520fbc82a87ef0fea1ea435c895900be017402c84ef079a490c21984370cf21234b2e93d089df4c6498689570c0e22a2233c12f0002016c02c801b001e2114b5981ed02424dfc1b6c12d1e850bbe1ea85892e0e4f720d8c589096a1dda097c00100b601640f9816282530e1400041278a721aa2068c4e70146026442240a3800202d402c81f306ba4f9204cc01b001e051c090404f8a5a48e2000c0010662013c0518001016e02d402c80991b8e1eec0688dda8133026402780a3000202dc05a8255024e03469d980d08133026402780a3016e02d402e91d71ec64e143dd8f9a81a304bc09480d1016e13bc36483b12b6104be177809901e6074405a80a3014e07fc0278059025d04a604c804f0146033405a80a700b204a40ff935d025f36ec8eb81b104a63c6a094c0d1014602dc05a801b001e04a409784ef0d924e049c285850a660482097c04f0146016409781290132033417780b5014e376c176892b270207dc42c81cb1b7504be000812f0662049a097c04f000201743dd825526dd024602e805b01223aa2094c04f05de0004acd82e1014e02dc18380590662376c093c04f00ba3dcc1298f9a81a3013c00080b7014e017402c80d1060e04a2068c0b70146049c02780b5270a03440d8805d00b23c74095cdbd04a63ca2068c2ef0132074407981cb01a2182449e880f27ad049e06886090132013c06682ef00ba0164093912d0cc2420c39381cb127a2162094c3311d05049e04c804f01460bbc05a80a700ba016407981ff03a21c9a068c05d00b2013c05b80a7061a06c47414099809e028c17780b9016e029c02e8059003e003c00e80d127120264741821f04660a8c3048607108620fc22682ed0e423fa42f28fc081330264051882f009e0bbc2ea85d3108620f41768127104a55d496e412785de013c051882f0132175442182ed0ba620f405b80a701a24e2402e80591156181c41f860f0e423e7c1298de081a30264051882f05de02d4053801f001e034441a812701e607fc097853d0d5220dc9b8853110620f9c40d84b507ae073c6b492b2824f028c000882f0132034441a804f05de017c02e805b2216437409384ef10860bb47cb83571be1049e051882f0132013c86e84ef0daa028c41786a92102049629995b081a349d41f7853b025e4204ad840998002028c1b1838d10521a8c96d8844809f033404c87690fa2225402f805d00b6222c0688125009e049c440927526e61aac9e841278ed21f440668099112a222c092804f091a034482e87f50d721904306885b0d3e5062092c89901a3174c43d404f8132017c02e805b009e0344440927526e65982068c0cd00be0164492895308660f3402f805b07de13fc4a184b30251013e066887b10c6205402f805908660f3402785bf1121013e341868f0fea1ae43f787a90132028c066805f00ba016c02c883d06da4a2c2cf86430c82163c2c680d7009e37ac6e78da908ce04ac38a404f80be016c027803101a2049436081270eb61cbc75e4863902a1a34306885b8fa21da402f805d0bb252f444848158d064edcae147d18ed2026405180cd00be017402d80590fa2172c30685bf0b924dcc40a885b087220bc4958919283a1a0c9468ecd1f7237dc969812d019e090242dc81500be016c02e87d10ed217249b985870cf216fc2e5860d019a0164246885b10ce218c434891912ae10dc32083cd29421f4a434c48d238d218e05180b5014e007c007801d12b2260c431905d12e61fbc0fb87bf2b7a179c221896490cf216c8254863838e028c177884303a2072c079924710cd216e02f805d26d61f42429c12d1d01205602f805b00ba1f442e493730d2e172c4ae88530d561a5c0518845016a029c02d80591d9620546fa81ff1245214e34b80a3108a0bbc05a80a70a76205488d80f2902b1a5c0668933014602d4ad68533023a5ce23e8c09911151da604c80a3019a0bbc02f80590ed24d6c34b8925107a25fc21c880f091a03cc0e885730f3a41d43f8894320ba0fbc4a9476991161744ae1409990a61f4444c95c30baa16243b4809910d91da644a80b7014e0c34051881f05de017c02d8059273220548dd87690e9e12343d4896108650266ae185d5112a026442d8890813302dc053830d0002003c303886301320cc415b48638c0e02e40538a87095a474cad8485b80be016434f860f2aca1f4c320848d08660f349fd48538fa21a5c44c481585de016c02c82e7237624e2407c05f00b250aa3e8d1030fee1e843e88815101d) (ReplayFast.packedGroup 6 0x3cc066801d00be016c02c87630a02071cb914059825208da00cc01d2b86006400e8899066e017405c80a700be016421b83cd095a4dd49ad888a80bb03cc246805b00b210a402e83590122207c0b181c727c10246079805b00b21c1c9f0405d81e600041a982370d1e1fdc3d0805d22822214752856b105a220202ec00106a608dc34787ef0ef621f4097924b1101006600e889900020cdc246835b003e127c2148091112a207c00c8353046e1a3c3f787f50d72190402e947110f90176306801d00be017492183ef0cf24d442e684971115006600080b7016a017402d805900320ebc383857b0af2026499a924311024ed4a29887086b7570c1ad86af11010d6e048848d00be016482e87ef0f521dac3bd8437079a0d6c42490c308c621f404785330d5221b4303931911210d6e27380010d6a48d41a9853b10e24d4408e8f7710f90d669a68236866f007400f80cd00be0164219833710fa0f34097952b110104be097887c866f0f341f788810d06417494487ef11221ea49c185bf11150b7e3398884846f1a14438412f8ce604a443892c11109033600e88988133000400d800f0d6a4bec090401fab86007600f941f003e033409488b90d0a007448990550fe2442433687de803b033400f8129117241543f78099003a4dc40ca891c813302640978001003e029c11b83012b924d9c2ee862912e908de00f80cd013204a445c80f320aa1fd43dc87ef0f5202e4053892b095e178411b892705be087c92685bf12490b7e2499352846f1a14066805f00ba016494695550e6224945d392d2825f03cc066801f025222e434293670c0e1824a0e85e112564a34249821f26a50266066801f025222e434280b9014e017402c85330d5200749c7860706b65adc2f0941d2512162c835821f1d064d4c155845508b6398a00ec0cd003e04a445c959b013202dc053830b003e017402c800f003a08cc051c5e11d050266302952328390246000835d025d007e00f835905be026404880a30a5e20dc350941881470d64048809905be028c079905d0fde1dec34180b9014e017c02c883121860f342198437091a432429d82370d59024604c82df014603cc094835920ba1fdc3d087ef0ef6007c19b84650122492c45d409180b604b475784670121119607980b5014e14dc29781f910be07344b99106866f41743fb87a10fda1e1429e84b9220e433c5f788510a6e22ea04cc2df09ce04a41ac801f014603cc05c80b500b6211446b812d0132259c2b291e081332114297853101310b7e19b80a30252235c232877f0ef21dec35c87370f3615c416f897f0d1200041bf86cb11dd15c6079858d130d119619b895d07de252c33992f112cd0cde0948359066e1192277c48d219111962328826866f007c05180f3000213bc19b853707de253c42e837f0dfa238219bc01f0ae2016c02c81a1066e5aca349c7f70f421fd435c858da79254947c6457186b2006c007812089df0d6400f80a3016a029c29884ef03f20cda277c0b5014e016c02c853103f25aca1acc00106ba016402d858d02c508de32584ac803f007c11b80a301e602d4053811906b252bc08e81f909dd0d6600f934d046e046405180b5014e016c02c83cd0ae20d64b594571908a209c342869289df017c02d80592d6645042198845106a20dc2468ea4869304b4045401f89de007c2ec823707de00041ae8331014602d4053811d03f216fc000835306ba029c007837f27c623941d395d3115e0d24348401f89de08dc051801f003a174435492390c8e16741f780b9016a1ab42b284c5065a19fa277c0a30172029c02f805d00b210e425684ef0caa3a0a277c00f003a13769c78232846f029c05180b5046e13bc0fc800106ba028c05380b9001e00742b88233271e13722b8c0a3014e000405c805d00b21b5c7bd8571060213722b8c0b7014e204a277c2370036003c27781208a0b14f4b8944ef8002016c02c835d02c50d6e05c801f0c0e113211bc001046e0ea42c64237822604a411b835b108a1196342800106fe4b14414435b8f2e0cde2338570846f235c45d823717de22fa11bc6732a1a2302092d2390651034618982370675028e05180d1093e182492295b081a3028c24f81250146127c02f8059003e003c00e86a9247208cc40785d10ca6167436b95b108660cb4270867e814700040518353269a028e05180d110a200040f683370a6a1aa43039235119a14ec2a688c10a0a047445d433791a6000405b80a700ba016c02c800f003a0c2c44e8233075e0b941138db11d1a36fc1ae8149104d034606880a3066e235c1ad86a90c0e23341b6c69f25b50d6e29685331182543445d40d181a20d6c0978337031a006c007812100ba016429986a9055257821adc12f031a028c02f805d00b6016400d800f1ef6471446b8333024219f41ad9243117e10a4232905c866f02dc053830b066e00041a980b7014e0c2c007818d012e028c469889d05ca023c723433780ba0164007801d04663702068c3530001028e000833706ba0cdc06880a30d5e211441a90550d0a1fbc3fa87ed0d721cdc277854d106e12e4360860d0daa20f4000837f06d91b56000805f00ba17342c3837f2dee20a2360d0550fea1ee43f7878d0d5e20d436085bf0e6a20fa360d70f107913be42186ad0c1a00041d4940d0b05028e19a80010a76)))) (q (q (ReplayFast.packedGroup 6 0xcec87a83610e721cec50786fb0ea20744a6b835b171d024609481fd016e0e3433786630d360d8411b89d113520bb41ce87510ea61cec35c833b2e9a08e404892ef141508de09480b7071a0d64176839d0ea21d4c39d86b9046e0fbc5f294ab2e010fbe094866f0cc60cec19e8dad0472048c1d98cc91996153497743b38ab25daa1adc129016e181c910816502fe06046d58a95039606421acc001025202dc8be831b06b20b6c1738ac726f24884118822f03021bdc92e4359816e0e3456d81290cde198c1ce87510ea61cec35c833d1b5a5d340918b13162e132c933433785ce2b1a16fc63112dd07f609480f30d3e31f467581fd2e02337c58d823785da0e743a986b92e9907f634f8ceb01e631f430681fc8133046c04c41fd8d3e2c6c176952e826307f49f24129866e1d44350812919a603cc63b839f039e2a4c350869f19ae08dc66c860502620cdc3a882df05b61974246812919a6198c1ac8cdb29d643221acc0010d4202dc1c68be3071e1a7c66b823719b218148e98cbb124236cc58a824d19aa0f7c1eb82391aed0cde00086a10d3e335c11b8cd90c0a248405b866f0cc61fc439d868f19b636cc1c68b1519aa43b45f142df8d4203cc1ce8c76846f1a840798c7702621ab411b86a10d3e335c16f80b6846f1a8431e812919a603cc63b839d0ea61ae4a5a864482631a840798c770d3e335c05b860d0c62188c66a8cd9071a0d6a062c1cf018904a6350869f19ae02dc1c781290aa646da094c6a101e631dc11b8cdb066e336409883590d2e04a434d80010c1a071c350869f19ae02dc8aa80c5170e1c940db91f6818b031449c41318d420cdc11b8cdb0d2e000435080f318ee336434f8cd70c0e2e1c1738921016e0ecc40186ad198e15541c680c117c6030c09843b38d421a7c66b86310bb50d66350833719b208dc66d81290d421a7c66b863119aa18341d9905b06b2281a1d9c6a101e631dc1adcbe3162a06ee33582ed03761f5a1acc6a101e631dc49e8a93039635b2094c0010d420cdc66c892110061ab42aa80c101861a8405b838d17c6331c0798c77025204c635080f318ee247c48d869f0cde198c1ce87510ea61cec35c833d0676190c3228131058a11ac36d8b150e9608e430f433780021a8411b8cdb01e631dc34f8cd7124202dc33786630c4618146d98b15071a0e4466a8be3018208e488b833b05b646e211bc0010d4203cc63b869f19ae248405b8663046e336431186050722030488b82db0d6d08de35080f318ee1a7c66b80b70cc61a3c3fc8757046e1834356839d05bf0b9c5c3860704f222f42ff82498b3254a211bc6630d4203cc63b92d302530bb458a40f386fe02da066c605260d02de06681c70d421a8c61b80b71872017e296805e816f1a8c46f86a1186e1a7c61e80b7184a03cc0948c4100021814311866320ca1ab41c4853b05fa13bc32e412980021a8c05b8c250d3e30f407983851776181446f8db315da30ec1c38239049a35e2079c6a30492159c2538d98819b1a8c05b8c2501e6033461c84a7049204a41d48d88825f54047c641298d46129c09440cd8d4603343508c370d3e30f483280f30a5a5bfa066c0f30d421a8c61b80b7184a1a7c61e90650a9a30e406697610d460eac094c2491ad5033635586a10d4630dc2a680f3187e02dc61280cd188204a46b28d6f0c7e129c6b5412987521a6a079c0010d421a8c61b80b7184a1a7c61e80cd1882419446f83850c4618146d98bbb15da1ab461d83872c4a08e412683051ac6455c32e40cd8cc61a8c34787f50f7202dc612869f187a03341c28bbb0cd61ab4306863118761f5c57640cd8d421a8c61b86630a7615349098c38816f1a8c34f8c3d0d4230dc33180b71882033429880f30d5248e43038c3f16ce451c49c40f3838e1a843518c37019a14c41cc80f313c2017cb6e40f38226033635186a1186e033461c854d0a5a205c35180b7266e3102066c6a314e2073c0668bbb0d4602dc4a28c40819b03cc1aa80cc81e71a8c53881cf0ace0e6407940cd8d4629c40e785670732359c0fd839f0d4602dc62086a1186e1d443f8905d242e30d205bd22b0d460e644f080cd2dba03cc35180b7023a30ca05bc6a3019a30e43508c37025214c405b41298d46278406683992dba03ce0fd8d6c819b1a8c34f8c3d0d4230dc29680cd25ca2d9a066c6a30d4230dcb80869f187a188c61f860d05ce0e74062c7530d7253d205cc5732a02414a05bc6a30ace135c34f8c3d2472092425383df07ae364205ac81922f5029e87d8572813300046ec921d04ea3b22048c54d14110176350907680b70d14167405987565a5a00fc0010236573200ec2430b8d003e2c986072c2e180a000c001001e0d7c34d800e80370b14062401987661fa2007c059003a226440f800f01e604a443890550fde1fdc3bd86f1003222049a8924b029621f40e6811d10910066007801d00b2207c44c812910e241543fb87a10d0a006402d887c803303cc93a853b023a441c424400f803e006400083ab003a003c43e85331132006416d83b10b0a225424693b8801f000400e80591132006c00784d7024214d40f6805d06a621c4342913f110a017e2a6857e80bb000402c801b001e135c09081ed003a1e5c40f405ba27e0b7a02cc0cd00b2007444086830d1e1fbc3bd811907e50166357800106ba) (q (ReplayFast.packedGroup 6 0xf5c0298be30be633542578239270612cc25a87a72686331c3d98fa9240e58943eb80ab0bca5a947c7461187ae553c30890fd17d1184625b8053095e33942f9c5cf12f10fbe2c883ee8baf188c30291af0d5a0e241c3824908ce4b944ba84ef0a7211ec1af810a8b7f4b7411382e100f301e43d845a986264252277c0012cfe480ca07446785a24c3c2228dae82e308d40078171197613bc66084670acf437c65f446798e6159c25c8cb90886014c2d4905b1406119c2a88cbd03a220222d4cc3300a62f7c3ef873b0d9a2c422b8ccbf1b664c84304853b170614249948ee48acf4824221846788ce1ab21f7c3130d121f248e587c129ed05c611a800f09de05c41eb954f07de437c6724511986e553c61e44ef8c461ab40e28249097b0b4487f8396849346c412492c28577177415d42f18c52164c178870a895f162418986892239125e11c8fb8846b08d465d8cdb04cf0f5c02994e4846b003c029826728e6330466284430ffe1e4c11a8cbf264214ec28486670d2111d62c58443096e0f5c23a924b0eee1dfc1b3941688cf183499643b9888603c2133c267001e014ca398cc50d4a1d2411a8cbf26421c2c38f853b087a098402e867506d10bc6842844524a50aee00086050c46196406691af2481099e0078c41186e30cc25b83d704ce30f4a9e8c3284cf30dc61993690f021fdc881905518762eec2c9870b063206fe222867e821700041c4962516c25c92007c00f021632ec0b8c3d708cd05be25a94828217003c08594cd0772553c661817118e6245c48a844300a61f943f387ff265a488c3e186b921c21e8430686110c1e0994a7c86ad070a32fc5c1816502da05bc1c3853b151e14240df84b3094e32f438b942909265d342b7948f1f5d05c6aa78911122a110c02987e70fca4cb491190e10f7a1ae4306861104ce53e4356816f02e214ec284949b097a32e44018cbd0fe65d341ec82f1001a0aea1dcc00f077233ac24b80532c6a2c6a24bc3f118f9042e61e810b186511c602992da8773003c02983b91976330422187e7265a438430686ad0a76526c65c8cc31976330422186ad1006543c2538cbd0926178481f4467a9c6335a1dcc00f00a61f943ef87ad0fe20f5c98c92f90a2233b20dfc0012dda14d41c596248217553c61b40b98c1a200a007c00f017235649778593021606fc932867e8173119c1dc83d701723354674958725f21994aa540f3ab0e4e0a05cc3d727061eb43fa95872206336a007c0b90cf219f4079844508e24bbc318974920da227c0078607219a473c9b6848527b511c66ac80f288db009c5d440f381e6119e2f08465ab32497c842906c81e703cc1dc4445abce146c8db40f3817212cc1eb8053256502e605c86a7088a03ca22ec0532c6903ce6ac80b90d4e03cc222c5930c625d2421fd08524a503ce05c80f3077332fc66282358d020ed2079c5d707be0f5c784823507720f5c222816d01e50ee6677943319cd03ce1f78a970a6a129c66e8493203d02e605c908501e651a422583cb1ab219fc318910e876b014c34840f38172421407985e12b3103ce05c80f3197608d666d943319a903ce02983b501e6175c1ef8053096e08d461f8cef19ce5bcc34085891e123f2c1b3911c846b12dc21e805307ae1fcc1f78cdd0ffe01743b8845c81e717cc35440b981e6227c6ac80f3113e0f7c02983b900a6175c1da85e300a612dc1eb8fcb01723c2480d843f088a0d9c35586032052161c2cc82c3223a576c80a85a9046a5952222cc41286630ea1f9c5512276200a1f7c05327f50ee665d80b719a90ed666282dd197d08d63b0861e8253162488e40f385a21aa43038e708173409c80d85071e1102de1eb93fa8123073c05c40538d3e03cc11a8c7d0122337c05b812900a6222454c81cf073e1d543d083b525961ab21dac0b70d3e08d40488cdf071a2fa409480532e3e03cc63e866f0cc61aac3148ce527962a640e790f504722c6a048c0010d3e08d449481290a9a14b404840d78a5a035a19dc69f0d420ee4b2a846d2535093e1eb8cc4846b08d409480b70d3e1a8419d83df07de156428a838d1b2e364c1da80530c461c2c8d88d9d24ae093c2388d951af211143ae96a687df014c1adc6230d590cee91c8052846b04a4a488119025214bc87784c501e602dc34f888d247614a42a681fb030235b418d811f046a0cde33f8237800240f211ad42119bd07f629780d7800215344618091a2765c02029c0b707220e3409480f3063607f402980911902035c1b0823509960ecc9ff95f92d520dda11ad5a10286357a06bc05301e6024434d8c8081231a340798053016e0e345e681fd0cde198c57f868f0fda1cdc19d8235047208dc63d405383fa02dc18d8391071a04a40798091066e169c318859312de5c0433f8309094e132cb2787731abe360c6ce8d990eae014c30e846b057e035c31f839f0e9624b40d586da866f02440fe80b7071e0e34079824d0d1a177c05b866306b21a3c6c6821f0ff20d8c3ab815f073a0b6c3989379066e2c721acc6632d8d02460fe80b7071a19bc331809117da33bc58f82ed073a1d4439d833b046a08e467482378bc2497a048c1fd016e0c6c09480f301222c7411b86310b2625bc33f8309171e1314b7982e107be360211bcb1d016e0e345f581fd06360e441c7866f0cc6093467382391aea) (ReplayFast.packedGroup 6 0x51450142bb9986044c65e8a0303a22c4424982ed0c8a1f6c3d0966a8133016c639809907de0aec9158a0285772a3c661814580a61e8c3a786c11621026602d8c730576044c0078cc300a6026493c8b828133245c0a2854d013105165438cc10722280c37b8cb919765334221810f028a0e345ef812d1d850aee1f7805b80b60aec63f86db18f10aee02d82bb001e1d843988b7707ae1d8c3bf87ad261a2bfa398c3d70ec61dfc3d68731263231f23b1d24b09b231d425b974518ed1d8600786f718ea12d41eb924b2a7a1dfc63e87ad150e16945bb822715fd1c1e878952525cd016e02d80532de648b21b2c1cf1271016e1b2805b05760f7c253922b0e0e014c3d187d30eb628244d4875d85da5d323adc0532d811c1e0fd96df152a0f5c2498f4487e700041f946fd838e161202dc365057648ac007831b00a60f5c3ad87ff0fbe1e043d587070dfa5d1402d94e32d822a623adc2bb06ca0f5c915800f00a61d6c3ef87ab0e62538cb608a0c8e630c6c398475b8576003c18d875b2e8a2a4c02d954f15311d6e1eb8a91096a430ca9e877f15321eb4398d6730b0e4be2360c2ed09e7072c1d24365801e1b041b28ce10226283c39884f3171d1cc6000831b125e046c0df8ceb2a9e33640bf85312bbe0ddc13a925c86cb0aec00786c107be0c6c08983910e620ca41b294e100b71d2c34d86970bb64bbc31885932a5219fc30184f500b617323a5c5992a151cc61c88113037e0d94a7086db19be553c6694365a1fe050c1eb86db1d723324504812d17c906fe000811b22fa0c6c303827924420d940bd8237037e1802360c2bb0d82003c37b80530ffe1f7c3c087ab07ae1c1e8618b85261a2c4a37ec9bf261a26a2360ca87001e1bdc02987ff0f021b042a6924b0df91b06000800f22fa1b0237ecccd2a9e331a37bc38d03d51b0629a913b0d591a4e96d8c808bcb17840fd96df1ead0aee15d84a707be11c437e42bb8bca200c0298471049e1b0431893fb19d10a4e11b88bc846b073c05ad54d240a1e72040c0012afd01e6a18844d0a0600a409e400f801e0fc415d400f8002003c48b82350576020402980790d4e36cc65f8b110fbe1eac39d924d0d9a087cb7e8bde80f3003c15d808100a62c4434b87df0b9e1eac65f92dd0eb5003e03c8081001e02d426585592d1a4c8430f874a816b003c14982bb010202d4349429380f2003c9d782930d271c1ca338ccc8c3f06f40c184d32e6912f62a6963b2b5e149a149c00101020aec30291af1b66014c9c78692816b188c356855f0a2a12f48d840798102003c15d823500f20fc4298938f1706014c63986a50e5a48e46608b11044e0b84149407985760fc4040800f046a1bdc298938f00f2132c2ac93ff1bae4c8405a92fd232e4c5203cc61f00a61f7c3be924b18ea333403c8b128def00040078081057614c49c780530c0a46bcb468db30d27187c3ef87ab0efa1cc496e92a72705187e02994d3170901e611382e100f24eb215dc001010208d400780530576245c30f86930fca1d7466086f7240e4ffcb12860d060a4ebc96c86a704ca43123aed68d0def331402986f68eb71aa43048b828c3f33146398693151e035c30f469380a61cbc66087df0fe21d6c9ff86931bad1d6e662905d19711d2e3a5852a8ea742742e6474ba8624ec2397c53124710aee15d956f0d83093ca718cec8bcb0f5c2f242bb801e02048d7872f0575179602987df25661df433386910d810aeeb4686050c46014c15d85e50fbd1cbe00080bf015a02f4a2445e58efa1794360d24b19a117963be87f120aa440c39786c10bca1cc69258cca8577188c356938f0a2a1c2c15d472fa4962f82279c0532ab50d1e2c4868709e5099e1a3943e810302041f882668e4f47742934081846a020466196f318150206007805301ae1e8c3e9872118e632f4040974c8e43014ca67470780a6534a1dac68307691a4e30686928def506465c46cb8a9a15f2349c43d2659099e37b8267198633143658cbd070a2f7c342869284cf0f7c36584a704ce1bf6677824f19c6124cb0946f780a61bdc96d8cc48def014c36586f70dfa33bcb7994e48dfb003c02987df0efa11c41278ce30fe6124c925843d19a2375c9ec8a9c8def55bc64046cb81ae003a34cc0012dda5892349c6930d1d08d636582350dee30cc1ef83d715da0d7c34c83850b9e2eec61d8239042a3e8237bc6cb001e30cc61280d718720f5c37b86ad0c46538c61e46f7a8e21e6c29d85592c3e30d453884b50a6254f491c8c3c8db70f5c36bd2270dab1e6c3e9858c8d9730fc619800f07be035c2538c3909260f5c80e46c186325baa35bc1c70d8d19d62c486748d6b00049758db28d5f33745f39751152d19d618986890ce7460cb2446658cf60c7486692c286d71f9c89a816d264214ec1b58cf28c3f32f40e780530fbe4c043f8853b22064c8465f461d8fbe14ec3f89321220631ea308c35528dd17ce91e92f08bcb164cb0c45d782da4bc42b8d21f2c91159e8b295e28a23510c66944af8aa64c5a1f7c471198908d62388c4082e30bb458f400f846a003c0b885d7299a12bc65d8c3319820e1400084431622245c5ef83ef096612e465c92072c4a02ac38b856704720d7c7d143ef8002110c48b805307de15c2257c235001e05c42eb94cd07be0e1400085110c22335c2c58b151242))) (q (ReplayFast.packedGroup 6 0x2f34ad0814f18f64c84b2383632a1e3ab20a7c4b90886162c341868f0fde1fdc3d4876b0f1a1efc36f86f1259e4e0c22f90610e6a17aca278315062e08ac1e7814f08d606bc131870486d70dac0078693031a05c4463804f098a58ec2a693210c3d231e00786931882231c20f8cd11722336c25c88d711c233b246bc8d702e10dae007841f0d260dac0b848e1ab1a3b921b5c0530f461fbc82e9103186a332c1b586292e02331a46fcb8500a650645c848d78c46181402786ad08cf119c12448bf82da52920b8c17107e222fa469c2391dda479474f48c782ca05b44638cda917f003c08c869308e2284446988bf1881234e1bf8170917f003c02987e70e6e44d40b8838517da5c64b248cd102ca05b4b158cda8d271c842388a9c87371e9c3de85e882e31c840b8839b117e1a5c63f8a7f00a62bfc2ed869316ee0b9411382988d271a6c1b089f321fe0e4418d8697001e29fc16f869303f631e40e688d322be5cf2469d5a102863a02349cc7d0d360d8487f88f90a66107c0fe81772b425c5c63b950f0d2522fe0078119073632043908a7f001e27cc45f81fb18f2073446f48bf80a6107ca0c8c748bcb4144060439b8736117608c800e87371c8445f85e5001e107c29988d3125e05dc2aa97170aa614ec390817108ba283c0e58ccf03fa0c6c1c786a901822c7446b8b8f2d9e0b84113837707360984a7e48d7941e43fc5f5812d0d362c7466c811f0c0e533403a8ceb0e6a110c3c78e7f0e76039c19c83311b89234e390845d00a658d440481cb1351117654d845d14991a4e2218ec28bcb235c390869311a61792349c00f0e4205c420f869311c123761c8854d2e711a4e02987df0fe2237493d838d0d25237602987a30e9e28440e5839e8d272fb482e8be082e305c4915869282e305c44f98c7f0e4229fc00780530d2643fc5e688dd18f20734a7f870691bb309447c8533083e23740bb8c7518ee23f629d84b902da4caa349c17100a61a4a47ac4c310b905c60b8869b06c223d439088be91eb23d40b848fb8cfa490a47ac00f11ba107c39090ff11ea30fc5078a9b17d61be466c48f591ea23ec02987df0e7658d44d48b132e322b6a47dc05313c22bb40e583a091eb29c44c98a4d14ca2a4417691b92e3105c639088e508e231046778ce302e22a72477c52f275d239600788dd083e14cc39088e100a611c4620893719a2336c25c97130a7605da470c41f00a62a74a0c8a9091bf17847ab48dd8a661314b1d854d23bd236e0b684b9296d235e2388cee91a7014c96d8a1119c6072cab448cd97c214f45f1417182e2590a463c4c52c75230654a899311022a4245fc0530f461d3c1cf907b1dc20bb452848bd838a52e41cb48bb815a02f40fb48b9ad4a0aca45bc561018122ce0a48f3304ae3c6a457c8af0292379c6f784551bd922be7a396271e9d22ae45588af08ae115472548af9fe6116c72648ab9c9e3ffc22c8ff491530e14ad5882c91471584942489d9bae17bc9ff48998a7a43c244ad56b09865d3c5c5489197122d645c28881137d222e8dd8f32910307449a497188e430474007451f8c6241ba0ecc26503b106fe33c867d2ead05de44086ac80b7481c416400f801e0dfc02d40818a6a020202dc72118e605dc28f805b001e2c4465e8053037e2a3c0e7930111161a5c29d87b50b9e1ab41c68cbf0c1a5c3c5ef41bf96220e441c7891700a6044c50181d128b62e0c30481bf10924d546608cbf1976110c94f8cb9240e0304371809505660adc130821f242a47fa0bbc51f0e42016c0bb800e8bcf16242d0417782ee2a3cb3f838f18e6245c1c88b1101822244660858b0b422e0c9c7852d19760e3422185e717bd168604785a08bcf59fc48b86090dc6212488b8cbf0c1a179a448cc732456280c0e5967f122e0e3c1c880c10c461814027923905761ab488b857717060374446c08f1c61147e0078721198a147c3f7888b80a61e8a28fd055071a2f7a1a6c38f0c4646bc28f86ad0722159405695fd107d0006000834c826f000409b475f80021d7a444c00124b922160008ec89103000489d4173800205ca43ec0012ef921ee00095c690ef000487c487180025832436c0012ab121a6000925090cf00048ca486580025052431c001265d217e000939490bb0004abc485b80025b9242cc0011d4121460008f5a909300046d948458002558a313c0010c4d210e0009298907f0004b47483d8002554a41bc0011ed920d600093ec9063000492041a78002069a417c00116c120b6000962490530004b174827800258a2412c0012c1517c600085f0903f0004af7481b8002581a1bdc00106f51f1e00087c690330004ae54817800254c240ac0012b6d204e0009588901f00049cd47f380024bfa3f4c00121811f6e000926c8fa3000493e46e380021b8a3e7c00123ed1f2600088648f83000490147bb8002468a3cbc00122b10bf600082fc8ee300043e740c1800203023b4c00120bd00b6000802c8993000426447638002415a28fc623117a09e433d91b106ee147c35647618c120ba2398c58928711bde11c8faa8d831ed43eb45e78fae179c1f7c7bf0f69051600081448577188c13c82490d5905de29a9381247205da0a2c55110060e442f884a52d710266000831b240e15441c783912a625ae493e405b80b6330c639809905760fbc9158a8f18e6) (q (ReplayFast.packedGroup 6 0x3fc09049039a32136a316c62d0cb124061a2821c91ff1a8c34f8c2c91f315442c048f78ab2479a479c4c909c91eee2bf87bb0b09239605580bf095923868e090e90959237e056917e91bb121cacf48d79332072c0e78a3091a35114159487192e221c48a648cda1a603fa01dc047007610ea463c009086d2306221816d27e519863718660917b00ac00b8232917307cc91248958986140a448d263090221a20eec1dd0a6205e4807455b8996156a434c4c50a5e14a674580fd0a51210eb8a8350906f132433f47e9899a5db23c5c39507261d1a3b5d4b30cfd1d6e262867e8ea7132441b47478936128c060452787f61354b564015802a08c4021957689a71344269844d0366149a3a2c0170fd11d0e275800e8aeb1a9c2ba86588a1f047c2874721822e08ca382c609012608c415a45c38b86140237fc6790b82140a36fc6a70cb51a4e31583ff0b95187e23c96ea8c2f1da421d45e5adda0e4c131418981fa06220f8c1f1108514468e784368a1f0444016426384c61da42f244718a6a02042bf85550ed10ed64428844864b0c94af1434d86320d541a4c77106650bae266885c852703f409041fd9bee583cb4391451fdd06360e6966a82e30c6c08d922102f60a4a0a1c4490bf5049616785c6822b07b477188692469040e3a991f280ff09940c6400f801e0fc4081400f820643fc007817100fe040c0a181fd024a14bc9c790ef098a0e3c18d922b023e5c1438b92390cfe4a840fd81111aaa50fc08a816510be0bac57f8c792b4227cc53f8227039a39da175c05306920d3490d82ea869b014c54a945b13250d260298b172886293215dc1cf1119050e081922b00fe040c0b8800f0576050c90390df0d2e130c44a831b07225b3c950874b0fc62e2a0a1c2bb00fe040c0b8800f06360e440a18349024a5b3c1bb82cf069a533485e9497254200548c394b3022a027c86f86970ca211c42878510869b18141a6434980fe040c1c8814302e2003c8be831b05760e3c2998697076a1f04354923921be04742c28653299a0934b6780db08e242f4a4b9187022a0d24288caff2b42089c7068e9086931b7c1a48a0b0bce26a21a4c349044e0b847b9434986922c4a15dc07f020605c400790df05761444903869709860c6c33f90d32b46473c3f1451180fe0e44081817100fe0e3c00790df049a4e3c15d94cd0a665ca40a184710a1e31dc63d8aff179a31f4ad0823908863a6a287c1fb00a6510c175ccdd162e33245f28a09047204b417544718a1e2a4a03fc10321fe003c0b8810300fe5c7cb9984710c52173cb9788d088e305c437f800f00fe1a4c238852f098a0474b9a94910a5111c68bd86230c0a0e5c05582cb2b8a197203fc00f020648ac37f847102e21c1403f86af023a187c2888c770c2e2f3230fc70524561abc08e85110c3e1c84b2182e111211c8666e8cd30cea2f9203fc171001e11c437f8705020604746aa86a700fd1c160298c2515da52345b346ff820643fc37f44678c46181423346ff820648ac0b8800f0d2e0ed42aa8533023a463c2c29459072d187e5268b1502da187a36fca6517ce179c56d46b59d1e4b72357c8bd264111c6007817102065b4c23846938abe06f4931461782da1a4c33a861e8a2329fc4608a6488e308acb94860908e243fc03fc0530d6a185c30e807f0a2231da03fd4cd0c2e05b4349807f0d36130c1b0934303f61abc963805315fe510c58b46af979a2f9456d8be92c86073ca14844304a23c8a03fc16d0c3e19d403f46938d5e31ea33ac16d258d01fe0298be5119a01fc5f0461f80a62b6c5898b19097219d230ec6230d5a07141cb82d10491185e0298a97149a299429fd2c90d9911c60298c2514e2510c61c43b58d2e1ab43259730845714cc9c7410382060dfc11542f58a7a12e486d422b88e208ac5c88721153a023c4728ce31882040c0b8800f02320e14508845f17da073466d816d294a064c66886ff076a1f0c7728cec845711c44728ce3020605c400796d32e520e145f680531882336c54e822b19d205b41c49649030e1d0c3a287470f561f0c3c982f484570bc411542f5926e336c8a78cd100b6030c1808609051224c449a83990c7a162430e8ced2ba2110ca2785eb1df6143416186170a7e0bd230ec3010c12188c4ba86ad1ab63822287ca9714ca2a645488993149a11ae221812d04723a6a22fc4c50a5e52440888e8a84574e3c1808609045511761328ef4876b188c26186ad1b5e0922115c629264208ac4ba83870966575445c436b84ca4f7a18bc16d097223820c6c443097205b4872850e82070634007810302322842092d72902490c5624296ea824b14dc09242638aaa59da115d3210a765c4a0d7d321038a5d720c6c45d031a06bc08189f31412014ca21418d820611740c6800e835f003c08c8103001e107c1da8a04831b04744c941038d26040c3ad8c80829f110c94f41038d26040c0b88053029e31e40e6861d2601053e3ad86928207003c20f85330d2606340a38171271e0dac922923902063204b2581cb11ba33b4668818d028e336c25c8443035e05941c6814f025a2fb20d7c78b0a1d053e18d9497287e00ac2288e0f01b639fa081c41f0a664e3c0c688df2472051c3ad808f029e1314b1d811f071a040c04f95a106c6382a0a7c8df071a31f463b844318ea23cc47b814700a6) (ReplayFast.packedGroup 6 0x2f662998697098652bc2108b8a8ae732b45ec8b0b04723254a1f88a71d390f4691589fd0ae631f465984911616018c1e88c8b21fe107c58589fd192a50fc76690e72d2a3b1a1e8c3d1202d15ce63e8cb3194e12549158ca718fa2acc0fd85730f36467c64589fd18fa047c585807500c636ea0c1c3950a5a0e342a697010e4e120c22684bd0052060a5f4c3d7190d29ae22a845b1cbd0d661ac836d03aa0d641b68c1317b223fc53581cf266d156ea70855a954b55bc5de4a9785c2360a1cec08325a90d66aa386850d1e1fbc1ce811924f619acb1687a9152e0d64552866b25f2537a552d2ad043e42a40ae805e952f4be46254359aa8e0e7447f8a9702321a1434787ef154a0d6493d4be782ae0eca1acc39d17ce42a410f835897cf057495b8d03039e35b2552d47115492f96304974a952f551c342839d0232552c6454923810e020c15a40998aa2026405781e3093e248a04cc551013245ea491d67f250615440a2917b152e5a744914be3abca14025cdd55519492aee2ce8834858750f48d9425fa34e1b8c12f80c084d3483ca2791ff058609a254cd54b188d0f2e03e8885247622241e5802c94a70dcc33f42a799220a9a359c69f0b16167ca5886b2944b1a7c2c5911c93b3195ca1d82b6928b0c9c13a890986ee59e4b6748ff82260e7235bc3d707710e761b6839d13b22f6435b96bf14d51ade1b6839d0d2a1fbc08e947117ed0e761b686850d1e1fe43ab86b713fa26d41ce94d7138d0e761b686b713fa26d4342868f0ff21d5c3f7874111fe266c48489ed2c9225141ce816d15660bb45168b77147d24261b686b70d1a0d8c47f86850d1e1fbc3bd8a53143642a4484823102424bc495f80fd145a482c5124a5386da1adc346836310821a1434787ef0f520c6c854811f043e08bc088924d106e28e2484c68d06da1adc5cd88ff8d0a1a3c3f7811d28e2286a35bc6850d1e1fe43ab836d0d6e242452988fe94bb01249d04a53ad7e0e7452982e114b923fe342868f0fde2f9447f87a292131adc342868f0ff21d5c1b6890917ce2aec5f196c915312aeeb64839d05da2aea5f3d6c914a52f8e346836306da1adc5f14b9b86c62e6a5f2c68d06c642a45f0c21f255d242648488ff24f524261b686850d1e1fbc5f0836d0d0a1a3c3f7868d06c642a4118822f043e0c6c48487a90222493441b8cac97c718249228b9b95663c5a35bc36d0d0a1a3c3f787f90eae2f8c35b811d28e22c9ca6b8b9a8d6f0db45f18be9023a1a1434787ef17ca51c4342868f0fe22f9c68782ed2a3e08048a8848d0d6e33ea5f4d72906da4e045f1957117cf4ce46814be5a8e22c9a5f1c36d0d0a1a3c3f7811d17c351c46454bdfa3b2140a5e6c1cb162d2eee1728fd8975304b45654ba385c22e8a5d3c2e51fb52e4620195a296f70b945bd4b8f83f6294479f4b89924a08bc00f4b87aa962bba5c2c31311492dde296938e919b23340904b718a6a0fca5b3d43b0cb9206608283f9103122de2b188b696c359c420a8de496b304b458ed6391d992c6e34f87de9633132413a9346962f2a2c0e88ab493e7230c4f94965893e25920b8d17d02e122a61bf88a8803b165c00e43bf877e5de21b8c0e9237901f6014958480f701f403d425b86e2096a58ac6a32e252c4e35196d080af015c9844aff86325a2a41ec08310792bb634f92d88483094c1204adb8c0e5142050c0cf01410016162800488273fe47fe8413200d2b1e02591a0953716542cb850e9533552c5524a978aa220140e09512912321a422680bd247e224254aca0f25b50dce33e83732c752a4e1e08a9180960f9a547c6d325b52a2608f9550950718dc4164a7f87b6490a41bc85f106d29ee95c84cb10b929c66e5885c94cb12e4b7b4a4d898a1534b86963a8fa30e441c787d0854f0a9c6414a0f8d46198c336869f2212312a506c1cd2ad10f6e1ed850e94171a8c34f89131aae023c53d4a0989ca281e263850e940b07b429a80fd0349280e25b877683bb02a40ee49f38a9a5bb4356863910c5278601583c50ec5152e8a084c50a9621a41ed844c93a3100426588a30ab2140cac0813d137f00a4226499382c6259cb4f498795920b9c5804939959224e4580498389321284416497f88f658824b9d211100525be34186851809259e07d816292cb1554b9849578636255a4b0cf3d1c52116c79b495d8cfa1c5cbaf40938462024c15b4959887210ec1fd83e691a3182446895ce92af1b8c14d967886930c6c1a449539a3a04b451841e9a40e016c05481e91025253eb6790bc92971644221836a928f1a8c34f8af892870bf432f455b8ab615648bd46678cce1a4249fc91b0d21122e1fb848a8ccf199c90694dc926f59fc1c489359052204a48dc681123524ce0148017024124c60de923e87bb0f741ed8818925f1004496c4c3171524ae2ad84cb02fa527a494c029099a568a493c8651715041633e8104924b0ccc08d8818924707140e0850092430ccc48fd34b2d111a4e1c387470cbe0e9c17e82150d2500ee1ff85648017002c01d436b86260daa48ec1cf2295246e341868518012436296890c923323441584917a15204641b14179abea05e42a6917a86fb372c169407f862601fa1bdc35d06fa0dec48ac1ef1025244e351869f16e1244645d8582921b19e42a696cd2e01242eb5091c30d59241e319844a920b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7260e482531b460a3c6ea41c99ec638ec1478f90805f00bc541800f07be12549fe8bed01fb12148e4402f8c56529c01996e9092a195c9358a8304ce0d7c8c78651187a0e642ee85a703920c6c65c9497197e24cc8c680fd06ea2b94720802f153a2c745c141c9806632fc541835f0c56529c0078c3d00665ba414285dd0b4e12549358267231e0e64499918d07c200be32b8e41286a192c01782f715a6018c6d882e303921ff2569cad32b4e2b22541c62b294e00cc24a83af06660c1432693330cfa19ec8d0801707e217742e68a83080d32b6ae7825b066530f624a862b00665ba41bf958e8c570cc43154b1f8dea003a315c62b20152c76b29954a9623101c61e90b292db003c468c3df27f90b8e03195f11bb637546fc82e31bd518ae019862b123d1d9e32880548c5718ac0198495046218241f885dd0ece25d42d8890490e34ff40074767a1061b1607490b309510156841880a805f18f43259193286a0bdc0178dbb1bb636a46ea8df91bda06ac02a462b892a00cc1f2c331065e4d7c49043799e923c2472c81d31bd1054e223852a812f3304007403386ba00cc8054073a31621c2019c35d00e600ca032cb1d1b9d00ce1ae8495245200cca5383330cfa045c03283af03de082412d95e12b9e025c720813395aa2b2c5f78ac880cb0d7401994a706660c7cb4f8cac806700cc1bf89308067012424a922902a60d741d781ef06f204cc1f291152bc20cbc85e894700662c444b68b1e80670d740a38399252e578431e864b0ecd00be8f782bd00ca00bc0194133865e0434024835d075e07bc8c5822f02661dc42ee862b0b2a31f42e643798416444c16a8379050e2344119415386ba331c0a986c4998f0d74656c3ab02c52c767d584191f652b960de8daa85ef32b46e741338c120c043f9891880cb033c12a82f70266019224ac495198e4c7224ac4950732331c66594a72dd233246fb900b024607f44da8ae516662c740a49452999b012c4824ccbabfe33261f885e0998f0bcc2f0849507321a340914a2d9436550c5164cc5957a344463797431a750f96a3283e499870e640914cc1a04637dc37a84190d7e411a65fc6bf2326165400b8904997710648c9904699730c6ca4b804b052512561b6849499670cb4a884cad9f5610547d64c9f815602ec0fc4c9586ba01ca399c60f0c851c4e8be831b11111b161c2899285e70d748054003819e0af417987330d8a1c4c0014c91a87e0c6460c4c83846600ac10894ac98ff101c9fe484387060c644214073807a42bc03980e3075d31f68e790a72dd52a0e0598a830d5a12149294c7b881a4ff2019c0331cad31e61d68c77acb211ec2bf495192a2379263ac35322fa0792639c9b9166e2ba4639812d1d7d31ce59b83ed169931066f98dfc987f5bac61ec4850af930ee8038de508323fe25f6c32d2dd52d66b1693c496ab4e345aa4a11a4ae4a543564495892a0fc45ac8cd1198a284492587830de630ec1a98b1f287e2fb4096814d2dd20cc4749825304ae3a748a28ea89877331466884b5187630141bc8c4098772844668943f17ea2fb261bc12d166d30d667b812d17f52d661f88c2d06a61784ad38b589867110c59f4b59943e33dc5ac8bfa985b0fc4ace48fb91f63fda600c7b30ef12a766688a9d198a338c5088bed039a515492548b3944e34840e68aac909f28dc0968c16892b12541ae92fb070a3004071811700e519161328b9e892b48a41ae8645200a12546718d072902348224ac84f092a003a322c97f0c89213e1c2837f19de308c6958d1318e212d434583130d3e162cbaa4767a01a378c7ec8fa51ca20b1406792f725d91916bb09401075d0f462e69253222219f4199414baa3a1912091c3d11166052c0b2841f02460fc455e814b02ca1d9c5208d47039a454c6a38d4f0926130c27e853b06fe15bc637962d0f351d9e1c2814b02ca048c1f889850ece213cb9d924510320f6c305822f06651d9e0b2812302960fc43b3838922bd309607484ac8ecf353c6a3849309862af41bf876707fa13f4637939d1a7623840b68f0098330ccc024909293a3100408284ff0666133cb4446e987fa20a20b2c38502c906462e0835082cb048c1f88d11029630840c886e88297048c1f88a411a520e14610812d157a052c6888165130a0e142998c210d16035c0bb8d3b06fe14ec856816d18dd059609183f114822af469483851842052c0b28d10829704b44c2924b21ae1e0c29d86f30296071c0e68d471306160a166c2cd0c751e96b7686fb930620a42c246e9957a0dfc63783871262175c69d855927fe47f4ac0419198422af41bf8c6f071224c42eb89d11a7505965208abd1a8e34a40e6812d02961bac37486f30df61e143d2819129f6441c0b292371a75304e0a582390dd21cdc19c4c0b947230640968d228247302c91481191a220e141bf8c2118de0c4cb168f032d7a1ce469d833d02460eca605d2291a52046468884b5180a0dfc6374c058d464832459c3d117d622ca600c35d03e6264a5f5d22906ba567247dcde3082a3fea459c3d107e229046768b5100c6178498e8df68ddb23ec19946718fca1eb41ea859f0ce24aca1e8c3d1196915ceb7a8f8c87a348ac1e881fb1566329c4fe8cb31e7e0cc458584932cd63d443ce88e50dda4fdc0a888b302950f461e8910b195a43fc3988c8b0ae6) (ReplayFast.packedGroup 6 0x3904569823b0b76095a017c02f02324c74115802f023200cc1a981110282210c1be806718ea461c479938f0a1e011c1dd87430caa0bda479c02f09c6210e017884306fa139400784c70dd9210e0198c7500ce0df4353809785d2025a092c621024a1c7a1bec37d001d207e129800486fb0df48c3802f006631d4503837d0222207c42691db0059207e01784e306f9203e4dc8c3715d10df61be8067005e00cc015831d06be203c26f918f01fb4ff407e8406901f52642ee437d80660d7c0178c750bba04441be406780ce003a362c12d006d019e03391870d890bde7348fef1f1237dc76682912d0e0bda362c06700561b14376d0230dea32ec6fb46c58dda00ca12bce4104ae379c6f684591b45095e8f7806304ae3e044e34067801e00cc198802f00661b1437680672ac213ac1a9824b023204440a0835f079a129c2998c791d06203a033c02f023e00bc0198c75140e044436286ed06a6207c016885f07760b4c27591f5094e138c63c86a900ce0b3cb5582af0c06182a033c4eb094e172c23e96ff1cd2423c0338f56901f31cc407891b0d1d203e3f787a90b3e19ac96d46ed86be1782362c00f006600bc63a8a0700660d7c0179243094e203a1bec11f065a20da115c331006501563fe800e806700bc08c931d006600bc02a94a7066619f433d822b2472082427183f106fa1a762ee809686fb18143108102845700bc02a811f0666529c0198cc912f208ac1be88d11b960b4cbb4437d89c6047c1998607248a0df434e422b80aa42a40198cc9005e4504232809680ab00cc01787672472138c02a407380e64d7a02ac767005e00cc02a80970c421c7c08f8971274101563b3802f00661a6c08f80550bba4e8438f40558232181492280550c4625d2026d56d108500ce02694a7005e00cc46883330d8a0fc411585330d520c74287860b077619ec33e82092016191cb4146c5805e08ac376804d8066527411583852226013401785330232490c33c84c70d36491436294ad012d1b1632385dd231e17345888584809b00cc01786c5009a08cc19784e1213d1b1601786c5045523468be81748d8b490c26386790d360e142f09113295a102c4a8800e8c5744c489e422b806600bc08c822b294e0ccc854943f0cfa0c740ba850f0c5623441de83bb09c621a400786a911e613ac32a86c5075d23ce3238653075e42cc85886ac91a3402c315802f001e046402a92968c5700bc1158333063a00cca5390a902ea143c31583bb07e2003c2539710904b272c5d68b6316ea2ecc5d288bf14bd203e2f087fda04637dc20c9046845700cca4e87fd005e00cc04b811f04551ff601988bd0ffa01341f147fd8d361774019802f02321d9c8a0811f04661ff41d790b3212e4c823fec6530d52137c85040558ca2195ca968055075d1d9e34d959c845745946414033806632b411585db12f25da212dc25b075d1a761f885df0ecd08ae0178033023e32b4199822b0d4e0df212dd5bb04b60aba1bec67d294e0fc427285e11dce0df2115c333063a42a4b0e822b04b60ac2115c11f280d00ce01787fd045600cc2ed869d2ed11ff6117802f02321ff4180860926be06dc64f90b303f21f3c07482b322de19723fec0330bb61d9e04b95610ec7003c25384ea806708c4117802f023200cc3b1918b0c124d7c2648073248a06dc3048c9f216607e43e780e90566197412d92e88ec708c4117802f0ec63b9cb2284c9065e203a3b1c033046208bc01781190ece1a9c1d781b70ffa0444197869b2486178463e83850ec51ff6118822f03f202944794767805e4914315c4a70d36189e2f083e59876003a019c231045e00bc18082a90066491401784a7001e13ac088832f18f900ce180803285e73c9c74e8fad1f623edc775856909da141c68a428f9bce368c22d8dee83fb3a2474b828f1c09078664a931c805f00bc98e8c95005d036e2488d132b663522017c2f303c200bc0fe86230c0a196406d800e85e7078401781fd05e60f94302862a87cb0bcc0f083e52dd200bc0fe8301075a42a41f8960109290bce0fe802f0c46078401781fd07ca5ba4179862706be48e4302865d092a4634817837f2199189e0f0802f03fa0f94b7483a705e718149af83af066642a4326960105e50f961f281e103fa00bc30286270c5706dc02a92b08c4f0c0448f43e583c20f940fe44958e3e1772179c67b0bf90786179835d005e07f491c8605092a529cb7090a90cf60c7c18e81172636209431581ef03e6078431385fb089214e2315c60526be0ebc326960107c11256914876703de07cc024810d0c5617743028621092a1c2a315c605060218aa3b3c35d0c0a4d7c1d78049021a18ae32683f4892b584432e43f5a7420f820feccc903fa3d5c1d48c2c83fb2fac1f88cc9199637dcb7494a703fa50fc7668149135a26ac5f789b887c317f42ff8089046d00ce34d85e0805f00cc98e802e85ef2b045d489a0805f18aca5380332dd249ac017960f07be0b8e953902281b70f7c65f86f4805f18ac01780db075242a206dc02f187a00cc31596e9294e125414282e3075a0bdc11d800f15a6036c72042f78496091c2dd80bb001e1d9c46842e3806618ac61e96e9050a00bca538495192244541718e4124d6578456089a117ea2b2a171cac70cae4a5c007423b85c608ec6e382551ee50b8e7cd83f51ec5)) (q (ReplayFast.packedGroup 6 0x16a026c04d002f00cc001802f0d36005c88985e100ce3e5420f83df2edd019e001802f00661a6c00b80fd0bc20bfc154924507be019a07ec003006603f497d8017005e0cbc20f892081fb005c4688033000600bc19783ab01fa2344413892081fb14cc3dd4067801e30ec255847d1005005e0018333002e019c1d795bb056e01ce303825a80cf00cc001869b0756049400185e107be074cbb7401780060ccc18e867d215200cc017869b11a2005c1d78209126243343959115241613fc033973b0bc23dec1468072802f234400183330cf619f48548033005e0e64a4982cb12620eac18580a9083e209c401855122be24146668503002e4e4c0e980fc824b14cc092435393c6073453942eb86324594882892083f345f4971817480670e1401941918632241460c81908067000c34d8032808f129c9538115203900ce023803283a70ccc7bd831d2289011e02381f90bbe000c08c84a7005e074c18d831d0582003c287892d077630ea0e9c04703a6047c08881f900060ccc1758353045e473c9a04353a83622f420442eb808e07e42ef876283f3000c0e9802f008e129c08f811103f20cbc47a8ee70c4d07e608f94070006129c0178333063a17840fc850f07c6022445541d383a600ce023803284af1aacbb1889483f3100c16941d38232000c0e981f9063a044408c8047094e000c017850f04ae177c49683bb07c9095e2618b9083f3044408f8119008e129c001802f066617840e988f5277a3e540078115208d074e05280af03f20eba0d7c4c32e05011e001869b070a011a09ac85f0b99019e0258dca808f011c026c305005e0c04468805a808f000c017804700ce529cb618319220a04e41c0804d25c655b2033c003075e011c0f7802f00ce4c6c02d4067875e07bc0db802f22fa0c6c1bd90a90e56019c09a8405090e177432f41358a024dcc24485570c4a25d44a74067a32257142804047870a011a026c35104161d7c432933b239e5ab4aeb404780060ebc0db81f9014a00bc39580470096142c2618111171629c409a4047805e000c1d781b7193e1cac85987fb0f9e0eccb9f88aa80070134033804d0006011c1d68535024b31dc2c2409f88f612aa023c00306be00bc026956b05d600ce2f081d280070134033804d023a000c0d7835f0bc218f400185dd009a04741cc88710b6e003c1988046800700bc0268c7516e2129ca9683a9024a000c04f919101be0cc4817802f009a0d7463a83530732043c196915f00660ca46eb95f5239e3b5417495d68067046c087923910ce06741678032813f2c7c001c3a9024a129c1af918f0bba192c328809f0b765b6c06f8331009a04741af835d2a5a0d4c1cc915f0005027e253870b0662013408e835d0732463415b83292232003c04f8257254d0496253804d06ba0d4c017847706fa123c1e1840928621c7c2fc8124891f00bc1a9835d009a129c58f837d88ee3d948c785310896421401495a286f342dc014845085d731d41754033ac1e00ca07ed2a701fa0de2175c30500b50b8e6198b50809b0e9c02642bda6b2094c408422ba1562e2a102c80308fa25ca0d0c59303410136198804c83a7129c0d7c3df00a906869f582eb0059025e2c9931e80e72b345648a451582175c561404d86be025c2f0804d06ba0d4c01781a12dd20f7c03981f50e56003c3fe908f2daa12aa039c3df0bc20e64039409f9bce3f747be82051f91025e04b81a107be0d74b74835307320ea4039d15324d63a0c9538072812f00bc1af85dd25060132039c09700e6010c144809e8343013420f802e822b123c2488b44809b0ea402640fd9e9237a40a48eba81434b6c56a404da2a60d741a98399009a5ba4285926b04760284021809f05124a9c039ceb91bce3eac7ee80731e8d02861ae823b0a16454c1cc92a7012f3ae46f38fab1fba3d1c33480739efa0af40a480a0800708ec2ee92a70b4e3ae46f38fab1fba3d1c33481490005013608f8111005e130c1968c7506be21742ee84c3009a129c007807309d62034272407389c61ff2026c4c322a6013409a84e4809b130c36f86ab09f900ce6fb8ecd1eae39a478a814903a500be019802f02264c72019c3f1009a402c0178033023a046c196919880cf04741ef40659c265bc47184033805e0474019806503da48d47f2847b095617840758df7204645a47f79687254d019601984a700aa01362f08033805e04741ef802f0226019404b807300ce01340d08033005e019404b86a9022a003c61d80fd0c3d06860328b1e80cf00cc0178065012e04743548115294e0ccc007831d0dea03f481192a71ef6019c0d040978066019404b938f117a1bb400741a1a28a197a07ec6bf23221924055895c812f00bc032811d001e0cb437a861f20464a9c03383a70cbd019e947960e80cb0194019938f231e22f407e800e80cb00cc017863d073204741f886a9231e194c323800f008f4ff42ee85a70b7608ec03292a71efa379c8128fdd268a0b1406786e48067011c019802f0a6214dc087811b03424d7c69c4047866200ce0178537294e00cc03383330cfa0824023406780661a9c63a8096808f583c1714033805e00cc00781a1210e0eba019c3f10bba31d40178537022614c4087885b065a00cc00793fd239e47e2019c1a3205e177429b85350a621a9c3258657035e0ca4a3c800f2232) (q (ReplayFast.packedGroup 6 0xc4c1a34da787ae358a6d1c6a10d46309a541ccb119325cac64740db87be003c25380da940322443878868857707ec15d49698e8607ec3698a8317062c744468a0090d7261443588f11162386c4b44d97974a534c5cf4d95921a230c444490f8d421a8c3368a731889241e435884711e2243c4b481cb16250f861f089070c0124aea18892a9b23344ca398d3c95cb2b9498f96e915a5362e33c88030aa217dc40384fc9b130e3c2a780c09aef003c20486f49adf003c253840901a935ae26790d494070f5c34485891405357e6af89dc9acf2fec67b8c4f1102341a6b2cbcb16c6303c7728c209abf27c41898d5e847b121c5fd8cff19ee3434627823d2b2233a618987490ced252e2438b8117ba32c461882a7194632d4344894a847b2fec6888b9f047a313a0bec54d02fa19f46744d638b464a042c48d4a9abf277451e8a27143e1a246adc58922b5355e35f86f4937f07ec5c08a8d137e2f7258ecb83155a2adca118aae94032e945d6942317650aee15d8a00937f3264563808f1c01134e5b18b1d176506ce3519442809f013c02f854d0a5a22ec26984bd0a4626fc0d94d3994de2ab453e8881156d34965c08a8d17ba32646188ca300fe32d215dc9cb133e0aec51b4d23a79e223268fcd4f184634ac5dc8abf1a7a01fc6384931a71e18240d182b6835b53040e9858b0f461f9c49887d30f7a06b49d14d1d83a624c4576860f2745053e65a8c99158e32ac0a78ca29a3356eca1d85849a2b15541cb4931a7f624c2684cd091a1f1a8c34f8c6e9a131f9440487ad03a2351c9b08d0695072a0c65b4cfb976e38d49378bb295072a0c6584cf3970654e2677cd471a0e5354a9e4ced93e2290c4e589dd140259a45204ceb951a28046188ca3191e5d4c6554ce982f258ea673cbb50e622e7a672c4b714e528e693c8a3910113386249903a99bf31c45218cb7184634ac4408d4894e329c46474cdd99621cc46474cdb97022dd44e58b6314be1be45d645ff85a217f42ff85990895336686682d1072e00ac92d4a399472272a07fc0ff005903ee016886501f613f266bc31b2442066c7dd4cd595b6010c7dd4cd3a3521ab2668ce6b1c8e368c7328e5d2d2638ea667cf511e963c9c79996931b75332e1e091f8999342fc49e4cc78da61a4265fd4630d1d32ee21b8b1e997316749f7414387c2021c11b81430059145628a86ac995b54a43564c9f885a139264ad0ef0beb17d428743e5a1460f92648cd252496342a641c7b30fcd296e0e88a5a819343bc0644c798b1216b2094c4b707ae04a263bd6e725dd31ce35186a108fa2db46138a7506ca3162331c6a10d46198c61ed54b188907062ac83b3038245ea048c6a10d4611f45b68a75184e31642498090986f1a4493d8681178930b6262852f023a14a25f7c4c317db0cb4088811f066d2fae351866688cf188c23386ac97630c4c2c4938a97531624b7b42dd8d420b725c8c6310b26200c9f74a5b8396296a5c1c1d103962ada58ecb75139622045d24b1183a2029a408c811158e074455b4aff893e14cc0dc4ae59212086c569d497153b2a74b6740c9846e1d6a002cdbb1e663d647938f4b1e8e032420a8004958f28044088a8c953b02ec1409678950732d4a3a8b808eb31e8c352874f0e921d62539c3d728164be2538c0b7196128e60e58a5e852b023c14a4767989e435c62b44798cf206fc2e68485117611e42c042918ece290a032c06526b20a444454035806a38cc0188da288333d1c7a884191b75036e06d83d32039196694a86bf0cb1271e2508584837306e40fb8584901b047c4064979a6324e0c51c409f813e15fa4b8d1cf214e55224aec9f50e6227ea4a8cd1329a634aa4a7cc0b173209946244931a9c6352a322cd110c8a313a47ac0e5095923ce2ca85c88677365c19d8d94918f598c4b44895856a068c35441e3838a078a449c491203d21c668384931a25219ea2082b090a3592467f816d154d210e68894d31a510ae615c8e8a904f14b4a1b4811839a072c655480d899229fa3fdc58928491d9e611812d1a5512be4168769095d1d7e967924d1a951d0e520899f144e28bc4f8831713951c2e5538c4f173e33fc61a808f02da37fa37fd47d241916961eb85a48dcb20b449881528c4f182c09341538aba054a312ca27143e5cac51e45f5889221a22ebc26d0865155eaa484328a9f18ccabd44ff982e2adc275d7431a65123e2ac93ff110a560422485f510a1121e35086a318c111f635086a318bd1016a148d4e87cb50a4852924d07ae34221e1cd1318462afc69e974318e10e0e689976718450e066898bb11a790df61fd83c1118e17221bdc6a1288d0bae6a687311a25096e1eb8d1283f30ffc2c9927683c32afc6898d3d18e2290cba98d4883a734443988d4a824b2afc6958a43184631c46a488bf1a7903f633d86330d5a1204301404d8666529c40c800383c2000a019c2af056e181cb52402fa39e13fa001c3850005005e449953f10fd000e00b8003005e0134019918b03d10136019802f11a2005c00181e88067000c3b340178066000c01780172d86013497d831901fa2bfc60c84cf09fe06442b640fd95125cea033cc1909864612026c3ab002e00cc001802f07060494b1183192d86529c57f8905183200841a892a90dfe0bac2a7882e802f00cc001802f002e01340fc83af03ea) (ReplayFast.packedGroup 6 0x176466c8a831b7e3afc29286a305da3ad41138f748593247416445818662252c00196e10e16160471684671971358e1138ec51ac538b64a5800307520ec2712c08f155d33a611d82cf1c81339e9198ee4921f564436982271c5a389212ccb2904b22cd2385c94b0bde06242ec83312dc258e49be8ce91cc636ac4878d5f19ce1c2ca3e84db0efe1eb49868ec5a5ba4e8a731c90f25b533a69be85d90006047c29989c719b233a46d5c80f15aa5d9452b4ce9ac1e4f0c17b49c782b6271c8924cd99236366c348494b86c6057408b8119021a017c6748cd906b2252c03f8e631cb533668d786050c463a5c11b8cd90bf933a608c82c98bb20c240c4937d1a6a33a46d58e5b05ce0b246554ec396c62ed471f8bb29ccb2d4c5a38a0d14ad07f6096823903f907661ac8d0f03b2399475a4e3797a22e022d2c5d9277a087c0228d8d150636fc35187e50f5a3afc71b85a51a253afe5958b4d2e562cda6c6c91b1b1a1a42048c91b01221a4275ecb6305c20a62734ce69151938de18482ed1c6e32aa75dc2ed1afd01fe03f8ad497a32f746588c9918620c4c344858917a24b72732c2e11cca073cb21963118d939966348e651a8d3ad652f8b8128862eca759ce971d5b188c28a92389d4f092c167821725853a867508ea5966e2bf45958c05896a3012750c91b1d361a3c3f787f90eae3a84751954b16013a8e0e7839e9d4358b45244e9baa962c9274bcd2323613a4654681d994be0b840ec4e8d982e350c9638c689ba70d644a38dd315a93a265a38b0f14ae2bf4bbf96429d0b2bbc57b972b15e139fe1ac8bdd196232dcaaa8cb49cd70d6468788092c6a4f3a734cb81186232dc17286a3053138de71b8c71036706cc6a44e3785da33845d98c171c6e350a733d61f15ea1a8c3ef46cb8a5a1b2a732c5bf1a85247623383590da6349472d831700fe0b8435281d90eae2472731ce2f0cea162c2d041d994fa29bc0ec8abc8ceb19d4637407f967e2d4452b8b3715d201fc57e46758cea3082730c67518dd397e59f8b2b14ae2ba4ba18afc9c5f121c5578aad14fa2ae45378abd2b22110c3438e2e8ceb34ec33a8d4a9cbb31b45e58c6118de08e4221808f1f32524c71c4e5b97562b526e9cb5115d22bf41328dd29b57121c6518b0f17022f746588c99186212e46d54e59890e39645878b81151a089c14c82e5196d396624386a510121af43a481cf1b66295c53e86cd14dd36ae1138daa9a6b246c622c68f0d221fbc350866b0d461ea497c8c44878734f41e194c91a9132ae3ba8a7c97572d8c5da8b7514be19d45d64505981a2eaca938d34854f121c6518a8d193230c465582a70a0937fe6ff8c6e9caf0b9471bc239011e38da729ccff17f634345958675189d393e9f88d469c9b2abc55e873515590fd69a583f49c970b9496945818a9a14b424f83a90b0123d61c392908bdf25ec30588f50bde5c0247ac52d0a9a0e243934477886210dc23b88f49487290c4dc8a3d13ba28dc71fc60f0b2215ca71dc91b141f1a3c3f88a0f0fbd22fe6a388bf148138d610f8467114938ce59f8c0f1a6e31845d68d3b047209947c94e2f8b220daa716d2f10efe38ae3d6875e9c4b313c5fd8d0d1b5633da711c16d1dd10c5e18b8bb2914b388c4128743062e388445f88a50f4e4b3a452c7371c4a303c69b8c611a360c4c34488a49c4b1ef43c28ee5179653ec62b48bf98de34a46108abd117e34ea18bcd2118d234cc6a38317156d388e369893e830f0e240c34e21967e2cdc5748a57117e2bf270dc23707c138562438d211a6612e460b8d4318d21a241898eb6825f04bcb354e13927e384635086a315e537961b1800f0bba2ff42058de5293a4dea707c3d71a0d38369068aed1a212f7e401855117bd382e5768cb491e7473c4794e0988863cea0ded20b037a2012702c0af16e13806318860702850f162c98631232e17341e284d49bff075455e8f4d1a75345663781d514822af437c8d3a90a321446274a298c6228a497782731a2937f663781d514825c6469444bdadda12f23bbcd1304b60c4c34584b50b161dda6fccd0f17ba32646188ca3196a323c23ac68b08e937deb7385c69beb31bc5208cb51a5230844408d469a3f31dc92f44bd8a9a14b4b8684bc9473343c6928a391a3d37ce35086a313cd37c613c890887070e0c521484f909e34826f7cc35143d37b66278bfb191e2e7c68986452ccd37ae35e86768dff121c37f4d67991e359c50f4cb992665ba465c4de99a1e313c5fd86451ba521464288bfa9bc7257ca69894c9bbf2ae46938d37118a350a6edcddb1bbe3786553924b1559377e6ee8f032496346a6eeccf719fe23146834ddb989e492c62b4ce9890e35346958c711a26308c6ec84b519d1376655f8c7118463d3469e457196c62dd452f8b9f174a2eb4861816d0ae137561ca80c096c31a8c6b68a7713e1104e7fe8ff916c2104a269c4d31701369e65a8abd18de34ec68888cb1481348e88c82d11b89218e45d94591c211926ad4917e8c5f200c2a892070c5e1924ad58862847b08f4a3e84db0efe1eb46d34529849e3fda292cabf1a462ee2226c529089a53c405e923f0a49372e3b48432849f0f4c127490f8cd6243a6e3cc6d1572349c69b8c1d00fe2ed26e2c62319a536fe6368c572e56313a6decd27249634326d9cc6d157234dc7a68c1c9b57)))) (q (q (ReplayFast.packedGroup 6 0x38e59c8af5165e2d0488186a109722ec2048c62300ff0e1c1c4874712e901ae1b1900a806f00dc6038687183900de344868b1a4d002e0ec809102ea04dc33e934300d601fc005803701c60d741ee83870bb23afc17981d70e7a3dea179cd0f043e0f92071cd0f0622357c07181fd044e16020fecb9f16c62ed45d28bb707ae1a2407ec4b51449038e5a38ad5166e2cac52b81cd12ed00de09b831d00fe002c142806b012205d433e9343063e0464b82852f26e20504745860b065a4df444884470dca0e24182881301c2370456a880f006d01fe0ec806b01c601fc07e82c903fa358a164c5bf175903f603581d901c6046417940e380d602440ba81370cfa4d0c18e8665219a176407e80e31d7e0cb41b940e3812204dc18e90cd01fa19942ec806b090e07640ba867d268604642f7882d065e038c16443dd87125c7c48a882c80d704dc04885a5001601ac17bc91b14123214489406b82ea000c1ee9140801707640488175000604dc18f831d0cf619f433290650572176423f8449005a17d4005835d00d6238402584348017050423b800b285e59f4bb691c105ed16965478091026e0c7486680fd0cca17640ba867d2686384c2f78373905a0cbc071cf7b01c6075a0ecc09102ea17bc49b813706e607642d2807f063a0a140488175000619f453f93430bb238cc48785bf973e553c5db45a5812205d40018137063a199486685d901fa0cb4416882909420ebc071917e877b2d343988b2a83b3246c0488175000604dc18e867d14fe0dcc6224091826e179c0488359077a374c0ec85be877b0d641968119077902462f381370cfa4d0c18f867b0cca0c242ec809105720224196862b0bea16940eb8ebe8c570cb42ec8d8c8beb0c742fa40918bce04dc33280911cb238522f3c13706e618ac1ac8d2500fe396c18582e1044e22842f3462b826e0dcc18e8665219a0c242ec862b1cb60cbc9be828c8c5717bc09b86650bb20c241b9867d26860cbc0eb8e128bdf0cb409b45ab968e2bf452b835b89264e7a164ce65137107f63d387af21c21e046ed4137859207f41998049043e04dc9d0823304224b0c71d8d0f06b516060e992cf0f5e1ec43c0872d1bc254fc26dcb9f0c8a512a1adc7ff0fca1e043d6924d1b7904de0fe835b0666012416488bd026e046447a823304224b0c4488e3487eb359491992dc86b70d6c0fe813709b616042df85ab07ea07622dfcb0f1862323c3518e3687eb181431183bd022e0fd419945ab95fa596c595458186b23a5c23f8ea70c46199c5f58d8f1aea361c2d592b71891136e1ad813703fa1694199449b8d1e1a443f786a30cda1dec26d8aee86b704dc0fe811906b60ef2209c1fb14a2203c73d43bd89a607eca1f937d057626fc69c8b83011e38a21adc1fd026e0ef46168413023243bc08f811106b2246c311860506b617d411b92c329220fd42af827b0e8e197416d849b0d221a8c6b88aeb044e2d9224dc91b0d1e1fbc3f687f90f521cdc3ab83a514a2235c96e8b5f14b6073c4c6441382320c242ec841319be134c5d38e8888272f8419943bd826e2474164430b86b230847308abc859307f40c7c5d9201504de0fe81370006063c2a6852d0bde582445c8920831f07f409b8333117a4d2c0ba8003031e0b2484d8876859358244b285531269063e09b817503fa063c49081f3077a4bea0c7c5d903fa04dc19980490466084445e862b222605d400181190a664914a1f89c70c16063c7ca8cd91b55063e3dd8db503ea0c2a09bc0d7026e045c08c849b277a22f49d082330422063c961835908a201fc6928e5b05c238bc72e86750b7e371a0c7c49b043e04dc08c81fd03124df469a818f1cb504de0fe849b117a248492281370c0a4df41ac84511bca336c692807f15fe25941d88d1505c202ac9c282c8826f126c0fe89210a6601241198211004622f42ec8413138e04dc8ba44138bb2126c0fe88bd0092003c20583e30825126e0fe8332877b264c1c3838928365a6214cce53154d063e2438299061239a41708cab1c8a3be40c7880885335dfc56a829914ad0b267eb8e45088638920fec3310b020b2463a80032dc2229c6e488a509360ef49be83312dc258e450096e9050a2e140fe8ba1973e2e94acb8bb683fb089c0fe8f6904ca2e820fecc6d179627c40fe8c5697432af46948c211482023c0968e02970b203c5a88b4715aa2bf452b89b9006e023c13281cd075a389a1dec2c918ea000c24d83312c72246c1de868f0fde1ea45048c0b1227244c3484a09928e199a1dec2c918ea000c452849b0a5e30b4448802b077a28225afc9c5175e2e845af8b8516dd321611392ae89371814642849b094620b24a5c94b1371302e11392dd1d264b3c6054c858c460e9c32e48a588ce2a3c179c82500fe089c45240718476056c0389125084e10b403780ad089e1594642825105e63eca6e4c58105920cc4b7088a72c7217647668bd119b2203a5e8cfb91f12583c12891b51fdd252e7108b468e173c7474a81491b910b26198836302ba057c08c937d05921c2c4a58bd11b872dd43518eb497a338b49be870b1d420b245e88e971d4e11fc2248a91086645d46e182cb0d91370e11385e70d46370c3fd93a29b873dbc7ae82551b85179e6368a7d0bce30c25e8cde91a1e07645e84e2d801e17741ef8cc092973acc1ac470b8612) (q (ReplayFast.packedGroup 6 0x491429782f505820464180858f0c1a08d41d683e5180e30745378c21181e162481b43e5875a22fc0c38dcd0f22377a1d6cc6d1796061c6374235846a2d1a17ac00b026e4e3c2978609248a02d401b80e31a1e0dbc11a830b07ca162c18883ad05ea301ca168c0e875b31b45e58c5718c212e484a423588fe2bf209bc0e3016a343c2ec8137046a0e6408c88a7287e0b0c1d68c1714de308c50689dc875b343c0918a43075a2ae46a18a0d1a990eb62c482391d3e213c148860f0ae50be66368c6f18d238fc63842c396a616ac4dc4235806e08d40c68c1d17961124610418d9a1e06343d187df0e721d3c3da87ab1cfe0b0c3af418d9a1e06346364235968e2ba457e8b37161e220408c89b8826f002c09b82c105f104de2ec80b501c6343c09b823502320eb40ea8c1d0893308c5ee860f05da2d621d6c363287e3ac4148832f06423e9a197c24b277a4c12190c2392c6a32c211acd0f18da2f2c0c6cc6f18e2320caaa413796a22d3457e8b3714ae2d4c2c5860f206e53a459f854b001d02d600580e306b20b0408c82f9114e04dc30496d306025744a1f858f0c1a076405a41878b16450c36040b5830e06345e18bbf14c2273405a8bc0831b063482a87f50fda37343c28c5d18a653ec4f6418d98b231944f48c6308d631420c3caf515e229244d28af3016b073405a41378016038c1ac82c105f217640ec8119287e229c48d81370d4e061c0c68bc7178629845e28bc9064227320c6c119046a112434787f70f4204641978c6b13d6063453c432f898a22d40888e8b11220cb4387423595ea2be457b8a4915f60c844d24187865e08d42248af4826f0d6408c943f114e4dc40c3832f026d0c8630781cd025d0be608c8003248a14cc3048d190712176408f880d138e00ac18e822f06420be4157826f0ed21924b9842f985f20eb4084c7690b09038e005860701c604244bd8477235e188c2c784e90bde16b225fc4bf17f517be35185ef0be70f5c90693fb096a349a2f7cd07154e179ea218c8e8b7f2d3459b8d5b165516b653e8c69189e30c4a38874f1d4513a648d92c509d1163e03f80028a8b55bc56e44e98a8a038c23b8aa512363a9c5778c49047235e434844778b1e11dc01b800b0212038c2748bfb180a301a274c60712f60cfe3518ebf09d20cfa0d8cd4d1a56096c0d844e98fca1f7c3d6877d12aa36f219fc3130d4634346838cf710e2162411c962d100241cc39c84e9067d163e0718dbf08ef07640718aa50016038c23b85459236552a23bc91b0d1e1fd43dc85d915de312411c85890b5a183473a824b1f710d4e6268c4706a659aa1eeceb71a6d0ef637f8c4e81f312dc25a8aa8811b0234068cbfb0e623072063c3dd143d0236189803728f6121c6af83dd077a0c4c1eb9471223a136439c85890b1e1de438880d11572349c69b90e102da435c2f9812d21d647ec07c8545011a031c22043dd806e343467b8b2b186a19dc11c86bd067d042608480e307ba0a6401b947b090e11dc25fc0b7183911de243831307ae44742c491891b650f7608480e3090e31b405b8c4e83e7000c0f9835d25f60e1c1c4882f0ed2154c2c1437396522cd4b958b4a85e71dec6488cfd05e633d2135c67b1b8a09cc9614193aa962ef2084cd3501c7002c30385e3248a09ac33e83112686038c00182c102324dc404885d90212121c01b81250b7e17bc0c9835b180e0dcc60e410984d60c7c00580e30232050433e934300060b043039371012217640849245123604dc962832f92361a3c3fb87a107b904de48d8137046a0cbc224847702da265cb208839155511de7768e730472254a224cc6318a227a411c883881c709ac18e8c9504d60c440058607248a038c243803706de112417a8c07181e307453784b9118a162486c42f588fe00dc23b85e7006e0bd223fc03715d211fc59f4449806e121c6368c6118ae0dce25c8eb686df112463440e381c6002a135c00b0c0e4dc41354321866608bc287426b8016181c92285e306e6121c01b83e500060b0408c8091114e176409285bf0bde0d6c0c98321180d064e1ad831308fe064c5568ab9133e12e42c4878929f5064e189835b02da1f7c3ff87e70f561c043c99135118a377c1b7895b116616249fd8eb7249a15cc0c983cf097e09aa1adcaaf06b628ba2f7cd33168e2adc60b8d43109e05b446945bf98da2bf45e58a7d18ae31a44f881cd025a304a1f2c48707ca11242df8c07181e0c861908a6e8b7f112401b8487062611dc23f85bf0bcf2ab455c84b91bd61b322dfc037089211dc17ac16d0b4a32c417a8c988b4b073c39f4581839e2b1a23fcb4d166e295c17ac58905e911de1898d37155e328c59f8239039e43d2224cd33168e2adc0b68e8c87cb31b457e8bcb14fa30c46348239039e04641b181fb06664ef479043738016181c0718003058204640488372846b08d46044373923649141b9868f0fde1fdc3d0962d07bb08d44f38a75031a317a1b9c91b046a0cbe9628c58826f08d459c40e38c0e4914071891b0d1e1fbc09b86a1127d04deb168bc081c7246c071813703b3246c9624137923604dc34787f90eae076411ac6a125b507666138ea314e904de48d868f0fde1fb43a08737026e08d40ec42f38b12299211ad6490d9a05b455841d98d9a34b209bc19518b1038e07192f515e62bac57882351491) (ReplayFast.packedGroup 6 0x18c4ba485150d51040e54783ad00ee002c2c986070c6217f416781030b9a0ffc11f86ac875b01dc00583ad000610fc461898303e911fe3428c44887f01dc00583d1151d03e607c8a9f09722a821e8c5930c0e18c4977974912f6146c21f43ad94520d621d5c0770016052c1ac8003075601ce039822f21de0f6c8a04073a6e243bc2628a0111220cb403982ff0dc90eae0a58a8e86cb162c532414b8b26181c44d86310bfa39d416781030b9a0fec287408d90e6208c5fa888280ef002c046800302ea01dc99086290ba20714349407780ee052c1b2808d074e343c1cc812308d6365a1d3cd0f16a22ba457e8b3716560e0e2c583132b25075e5a38b3714ae075c59f436580ee052c54a41f58d8e07d434c414b811a000c03b800b0b4e164c31892ef0a760e1c09b81b311520d94b2383d1113e10f428d82090cfe494c92f842702960b0c1c1847f074e0eacb598a1f144e49cc1eb937682970eb423f82db074e0eacb599273029612564b7954b1439052e249814a88ff5784195823a87a35ba413f436580060d7403681ef132506ce318859308fd04de31892ef0b26000cb76854d037e00ac1fd926b0b99023603b800b011a4c843148d23038a5b9c38f839706b20b2c09b86af1ba637a40d985d10dbe197c2e385cb2ebe50c483e86791d064d2c74541b386b2343c338800e826f4c840e283970596348c38f83590a7618a42a68e5f026e06cc18fc5d128d506cea3d800f03660c7c11382e1259e22843d78c57189e1e049ee431f973e0f542b841b3a8fe323a09bccc503a9023603b800b011a04dc0d98dd31bda39ac6188c05193109ee1328fbe83af14f458a41b3811a01dc00581370b2618c463b8d1f0b9a17842108ea503ae31c455f81b3196d075e1848dc305ca075c3518d8107ae313a0ebcdc305ca1f9491887ad10e20f5c98641bf8b2658f4866827b1ce2009c26a413786120d642c9863118ee347c2e681370bc2108c96d86a3037e30bc54b8b72837f360c6cc863f1b3904de96d81370d462bea09bd2db0ee61a8c3ab8ac315d62bd41b28a48816b4b6c3b9875718e5023600580d7061202341ac9119031206c40c68d0f026e343c1729279016906365dc8c71157e353c65b8d3d04ca05b41708eee826f58d45c040b5951a30c465a818d194501de00580b5264218a4ad581c500ee000c1c385d107a101de09b80b500164c840e296e7072e02fc16580770aca5c1408c83632c8e104c0eb8dc10ba24c7203bc11900ed038e2e385d1037d01de05a800b264215340c481c5072e0b2c05f80ab2dce56ac314813706c650fc57f81bf00ee038c6e088bd269621da071cafd14ae2cfc407816d1cdd02d609b80b51a1e038c18f8399023212544a58825024611ae2c5822728490c7e07180b5026e0464184836303f6337c2698ced05720b944088f2e85732d1c5748afd166e220458740e3801614cc07180b5026e04645268a3883f32e0465a82e51f7906c61848ad516a22bf452b977f167e0636132816d1ddd02d600580b5057207e400580b50572164c09b81b103190ae6318933d0b2611aa0d8c6310b2631dc68f83090b9a17841fd842107fe109c8a0963d219a083408c81b0831b2b545a98b4715fa2cdc52b86a30fca1f9c3b790e1118a2cfc262875b063e52a421e82b8826f002c0c68359000605d409b86290ba20e241c383d18e8e197c1d382fd15360ffc1e84137801604dc0c68119092a152c30686ad0a7613a4663868317fe27542588a668a9713a42a592c50d062d74601826515d9152e5e48b55178d13a63428cc6892b182c9b8418d801604dc2c98631267a0634235c0030d5a0e24235856508ff0ffc240906d0b9911ae2fa875a875b0eb4351927b15ce4c0c57043ad95ea292425889a4831b002c0c681f99a461c7a0c6c00b0c62164c63b85cd1a3e04dc18485e107f610841ff8427228258f4866820d023206340d8c3631b81063608c8363171d04de29980b506b2038e00181750f4902d62c9863125de155405a8df7072e02342e882d1092902d6318933d0a665bb437d8002811b4bbc2aa86312e02164c6fb8c77072e17842e682d107f607e2005c00b01c602d40c682c1011a1824180858f0c1a06c46878137075a00dc235847797f6301cacb8c2088d70c4c2358dcd030e1dfc6de446b9a2234a46a584b50472162436e41d9967e2d4435b8b2a83630634005808d016a038c0ec81b0867f55bc5fb41b192360b04180858f0c1a182434787f51b9a0346aa58c4a811b02d423b808d17f6301cb958c1c811b02d423b808d1b7e00dc19f408d88ee00dc0718d0f08d6063416080b500160e240f98cc308fe02342a6852d0e4e10f4068831309d206c41f78d27274605ba274cd0d1a260fbe6b083ef2aa911fe6368bcb18ae313c63895551802492a23bc0e3016a11ac0ec891b2a96312c65f8c4d177a5554624446b816a038c09b80e3128e24fa1f2c4b71ee1063600580e3016a06341f283590bde112662b8c6f2b2e313a1f2c359006e2ddc14c947b05ea54f418542f586b2343c5a88b4d15d22bf452b8b3f0b220c4c0b68672831b038c1ac80371a1e02d409b87a30f6a1f4c73f818d183a308461182ed0e6506361ac818c846b32d46a38d4f1c9e55a209bc0371a1e2d445a68ae915fa2cdc59585910626456a05ac0e3001602d409b938f0c12))) (q (ReplayFast.packedGroup 6 0x2da2092c4b706261a24839404d85f2305a006c00d0006002c0268401024a04a409a816927ce0784006800b02d2121c0928003009a1004094813503de228c494844b054e08540b242a78b2618c48368bd2842b085423a8aae842b08543ef87ab26320f5c249939f143d085667785930c625b1448241ef94fa31a462789f1039a51c43cd966a82d300340268125001605a409ac003080204a4451835d11c24ec429c86a9026a0044012885511a20f9c8b184330cfa5b84154815b22d104d600184012762228c1ae88e1105a01b40f7821508660ebc4b3804b05fe04d4318862682d30494005800d009a4bd4001840102522a9482a87f70f421a14aa583528253154411188550a010496005800d009a0a9c001404d809a05a4175800d00160b0411185d902d20ae4453804d09ce0b6416b81250312059c0948a6f182e2fec17ccc0f2ea627720b3cd37147a343455c97531a8504a618986a30d1208e47768167155e04a455341678d4602dc0b342d9969a2bf459582698d4602da0b4c04d0bb2002c26188ef268606240b48d4d1a7a308c6388abf1c322d4a0b4c00d001623bc0c4804d090e130c9a181190582088c2ec826905ae05a460e8a6f182e303c0b684930b1248c47768251284905a608c85d902d234dc51e8ab91a8607340b68f0507523b7a0b4c5d9092d059e0b4816702da34cc517849307ba4fec0e692e721e20edc26086130f2a151a16bcc6d179629f463489f10472073424982f91f6a3ca42a78c2484d3062457e8a57168e2cfc4dc81cd092605b476f8f13036e202a026c00b001a0b042ec804d057209a4092c12507120ecc8f2813d004e004c24742b98446000c1ae82b90a9e15841a0897f0d5a285421887e908710ae6470882d00da10ecad28a9084d3003400585d9009a198c33342238006200c2a882d907121da42c1872b0dd101364778a8f083e0b042a7822317de000c08c84c311c2047c0888b8b09c610ec02683f9183d088e35486070232130c4268bef2e0601320fac103176d06f622183ee82d7343c5a68ae915fa2d445958b3f05c62b543448591096e0daa092c4cb0ab24ffc16c863b0682120c358400d824a0034005816b03ea32da0b5c125001a002c03983591a1e353c6388abf0b16510c6a48803083e06f43068d13118234f2092c00b001a01cc1118125196a538c1eb83d3191e0a9c64041258446002c00680731a1e09a40b596350d4a1d240e08124854f04644974269900606f430686310da61e8c35287e70fa61d243de8dff289e559c619422985ca2e02111c00d001607d61ac80738b2618c463b8bd2801b002c00680731a9a308c6388abf16a632dc11c8689258e0c4c0b68d3d037a4f3c87a4073801a01cc5ee8cb10d122c3c11c8c310d46002c2c48a712c5a130c3da85af0232066608883eb2b4501ce006800b00e60bb40cc81c106de121ca904199837a01de243907a80e700340058ae914ae2bf43518b4d0fce02dc89a8b2b11de09a2006c00b001a4b6c0e08662801b01cc00584c311de4d0c2ec807725ea00345e04077a4f61a843518d7b0472316a039c00b00e607040cc4073801623bc03986a300ed066623f8ae315ba2b7c091c6a1016d040e172952080ef1f7c3f8927b22062b8a039caf3001b1a8461b400b801601dc00693210c52071401c83972636163a01cc60901560bec1688918801b040c0fa8073024601dc00583ad1a1e0e9c2248843001a308c3bb8d2a801b210c2c587e5284a538c3e180390446483c1eb81991c1e2fec18984b1079e00320ccc3d719ed00363d187d3096a12ec4a48871001a4c0cab48f8d2462150c2a08f6a8297323ca698c9880e701dc005814b0246066403980028333040c03b800b0296343c0fa8199157e3524a218cb683af0ae44dc4199801601dc08181230296343c114819929c505ae57e8a7d18d231c461881cf0741048e0058077020607d409183bd02d6075c2438963108611d422183aa83af181cba492ef09020e242b2416b820607d409183bd28f6121c1e182a72c6a075a092cae904d2295a091c103001601dc0a581f502d60b5c1cc8119024604941ad844307562adc8278aac8757121c0b687e7265a438430694eb0a190d6e1ad8d3285af121c35287e70e92438416b8dd8845308a465a42d7875608a416b8aaf156e2ab429e8e4c85af14540b690612c920b5a28ad635167d08a6b1a8b5082d7040c00580770296121c144816a83eb01dc00583d10452230c25e8699000612840fa4475aa9e2a9a21fcb5115d22cdc5958475167d08a6005807707a208a4081843e89631f7c42187ab0b1641cc34592f919ed10fe68788430fbe1a942c587ab0e924be4428436d9a1e313c95a8c608453002c03b810307a214cc21f828904520db44c48d3d18462afc69588fd02ed0db621f836c87570eac5ee443f898a243452943ab86262a3464c8cb519461a2c2c5816d09721c8a1b6c00b00ee0f441b68c0703aa29bc46d8c0e86db002c03b83d11a1e1f7c3d587e70a660c4c1b680030f4a26144af868b0d650db61898d0f06da1a2c59b963519310db668786a50e921f7c3d587e70a661acc6ff42699e9a2cfa114cd0f02d72bf453e8c5718de23b463084b908861f9ca1494e3296e1ef411483cf02d609a2081c103075610fc1b6833e887f1a145074103801601dc08183ad8c0e) (q (ReplayFast.packedGroup 6 0x4740054149809a000c005893d1dc62dc408e8149070e260cb7693170aaa205409b860b0c5217444a141498016013408e893d1dc62dc429a81ed029205a40f993810bb20e241b981d5a6620ab4155916d1d060e1c12641698016013408e814903f2000c7718b71123614d4104966f093e48e498b853b0d1e1fbc3f687a90ef61e3439b816903c24bc4109936103a9084e18986cd067a28ac0968d1683c31d043d4821303c22d6a109c2131b3e0752109c3130d9a0cf44a7836882d305a4978936116750826005804d023a05240fc8ee316e21a543f7877b1206246c1798bf883f33b8c5b8891b0a6a07e491c80d10d1e1fbc3d482091b3e04a2104caef2a9e2bca0fccc55189a5cac6354149809a002c77181ed000605241c49331012a0e1c25741498c7a1764026800b023a24f497a814883c32e545cc94891751064eaa58ac882933b8c5b8891b03263b8c5b88e8520aa1fbc3bd814916d2492c5b541499dc62dc448d853503da0b94725849d0c1a123498b91492c8e154c2aa81e122da0e1c12680c101ba3e747558f35188208e40a489ea83c307b450295f51da900ee35694ed0b8a071401d41c18926340a0b4cb21164e1cd4591416796d23134a848c46824b1624092416595ae1a145c3404d8016044c0264105aade2c02026c00b009a23fc0b281c1118e041499086af1146158c1cb80ab059607fc0b39167021e062a0b3c62902cd0416026800b11fe05940e08363023a1b4c1978169240e113c10a81e10f461f7c39c877d097e1b340828d0d27464da20f0cb4d15d22cac59f8b510b1604920e0c00b06c6059408e804d11fe4e0449e862f00e6070499086290aaa0e5cb7382cb063e4c74af041c182ca002c9c0804d11fe07840e08023010e0044041885512be211c46c95b5116208cc36241e1809a002c47f836302ca04749c0816b065e00ac45e82852a0e0c440fe967f1ac6089c22787a71ece085439b82651bf90706026800b11fe0d8c0b2811d2702249410f823c837f351c5d9846b168d0596005800d023a013447f836302ca231c06d8169038224945c495fb061236440df8c3103f22c3a0e0c401125106fe6848cec82d3359c6fa947b2a790596005811d009a23fc0b28df9009a002c47f811d02ca01cc0b48989042623c20b4c04d001a5bb4005893d0c1614d408e88ff06c62e242ca81690bc20fec0bb8555102a18e416a85cc82d316544f0867f05a60fec1dd824f1ff101ce369843f15f9013630e804d00e600320b2ce05100901361b1800b009a46bc302862308ce2e241358599013b1c3c2fd404d801604741b1800d0b2618c463b925f267a17342f083fb07fe2e240df403983ae337c1b183091776134a006c5d900d5002e005800d009a02740e08038813b481c98d805b06ba02a448a407986b2179a01cc00d009a027401c8359264214ec00580990232397c3698539271e37a403c816904ae05945ee8b63044e3af20b2d74302c905a660b84eb18d1059eba595f6813b0034005804d013200e41ac86d306de046414c809d0616059c5578a7d157229bc25b85a882cf062412b816717ba303c0e784b702da5c4c29d97471db5059eb1687e70e7244d47a681058d9a34da04ec359169a2ba459f8689096e0bd203cc3591d210136006800b240e013426585592d1a4c8404e83892e6a01e4ac0409d80160704026c00b001a481c02693210c52158c104809d0006016c17e85d12a050276005800d009a4a0c08293210ac60e5c168871f06b21b4c29d8539271e095c6f4816909fd0136006809d2636003404e800b00b60c1400184a303c2041411188a7240e113c29c938f05720b640b581670b120b246b182270f4e1ec43de872d052e01347728abc809b1b4c26d804d096e0c4ca2f42979a76389414b42d9801a0274005805b060a000c25181e1020a1b4c33342b985b211fc55241e18c0a4ac20b4c35906c606246918dd305723a4204ec03906b21b4c1b1800d001606240829207089e02740fd836f0a7207849c78dd302d23a4204ec03900160034903844f06b20d8c08288030aa22014b1b97470152085404e860905f22464327858285f35ba4af4409d86b20624691809d02d60c2c5d582651f863bc471e8fc50a0e389210acc6d15fa2f2c6308c6f0472110c7d1403980720032082c00d001608244778104841302bc058931b072d0416006800b0986041431482090429095e6188a7d288631a210aca9b263e173418e84030a1d0416006800b0312130c9a1821500060b5c1bc81ef04ae04141f58a8f05b20be452b8ab914de2af452f835b8b220daa17cc2f906b630741fa8b6286b70be43698367176e2ed41ad8bac86cf089c1b3858b04ca0dac69b816d1cd90dae34482390c324b721b3c7fb1a950be61718b3f16a20be456a42d998da2bf45e58a7d18c231bc16c8b74820b04146b595a286b708e42218e2285f305b422e425780b6000c261858f0e0a573c40c822f0cfe35ac01683c704ad0b6604784430472089c71c80451ec10b5e0488466857307ec2c08ed71e5605b41b38d3b254a2eb210ac00b083e07ec1b184c3001a062401c83590da60de41b781e102d22abc52b8ab914de1b3439d820083df0864af441e1986229f46308c6f039e38220b4c1fb0b023b5c0b68165a886328a01cc4670072371209ac01100420482094cb6d227e) (ReplayFast.packedGroup 6 0x4de3df877b0c1a01f408e81410b625bbc0928129026e25bc24a814902cb552c67a812d17f1052674e8e9304a609446d491b51d5104de321864105b608ec8b682af04c232cc2f481c0825308bc118832b1111049612c8641092604a2079c091001600dc039811d06b237d4a338d66801b0244005803b006e01cc03e81410a624e3c2ec800d05820474766803301e601fc08182910db630d2019c5310d5a157c2ae8387021620bc41683a9012a0e2c8b4851d006503ce0018531271e58dc07980fd1fde0bfc16691e911b903f67dc825120160cc47c440f38c1a246c34787f50d721fbc12c86411d36402c24686ab07525342048c03700e600ec00588c3012227cc25e89830005024601d88c30a9a002c048814900050246005803b0a6200dc9c785d9127a01cc03e814106c605f41ac9507023a0aa47588fdb19ba0bac176880e80e7002c01d80398c0e4d5201bc03b001600dc01c855925de013201cc0370076002c01c816901ae01cc1b183591ace134c0eb83d7044e3fdc7bc88bd2cf901ce29880030d5205d40ee83870c161d1c31485d12e3e250a01cc00b007614c401b92390b2618c4b80811d00e600e435680910a7617341f5812501e603f409b8c170db6308a09bc0fd026e1b6c695825b0d1613c209bc84f1a42383c7bb40fd8d4607845cf40f396a62cac36d8b4680e700ec01b86312e02002c08e853124724bd403940918c621ab41c3906d0a361c5a039c07302ce55c45524073aade2bba01bc00b007601cc04880f3009a04742248477006e0c4c09b8d4b2746349c07e8d0c826f0c4c0fe8d630f4e1cdc36641039a0e351c6908e0f02dd03ce039800b007614c4354872f113a17640b2811d0c4a366c76685f318690246039800b00762ba457e8b4d06261a243518091009a04742df409180e6002c01d85310d52227408e8ebe80ff290c5204073801600ec039872f009a05a417b4073801600ec29886a90c16227402dc5d919b101366eb8559125500ee0058113009a000c01d807f00b64c6c5f2405b80160134039803b00b6024403f811d01e6040c4a640f3800603cc081c1032a9e33bca3886d51a9d040e09b8d3c81e70e1c67f88711a0e344c688858b08864fe430686ad0a760e2407988a3080222dc4178095020614242598b8a8207162c3c787910f561f0c96795370bd503cea3d879880ff002c026805b00e600ec0488003023a0b04081836d01e601fc0f684b707ae520c26c84731a9501fe180860917f6343468881870c1a01fa079c10306da07b406383d72a9e351c36b8d4e818f2fec6898d0d037a3442048c073009a000c04880d105e206ca048c04d00b601cc005803b0c0e474c00182c1012205ac06383d701e6350ca3886d51a99031e026805b00e6002c01d860723a6000c1608091024a040c2ec848717f621c46838d131a1a0c4c11c85890ae6183473a824b1f4e3ed4063854f095a0cc489940c797f651ec063416b9a7a33fc09bc6db1a6504966388c690db6313a081c48715d22bf45958b3f024a2d3201dc05b0016047408182c90206002c026807302ea047402d8003026e00ec0b5836d037e07b46738d6283db303c69b8cff28e21ce436641bf9a22438c69d4137826e06fc6a7825b044e0e020dfc487037e11ac0fa41d595fa2b541718b5104ca3f3a081c46700160134039811d00b6000c0ea8487020612fa0eac1b301a1040e09b848703aa0c4c08181ed173e280c5da41ed844e550c0f0c87129b6344a0eacc4f18c2438c5ba4165821e050209bc48716564ad459f41039a7a2eb40818d3280e7016c0268003001624f47718b71023a04dc303807302ca0e1cb768983102a155498b4165809a002c49e93810a6a07b42ec838903a904de09b805b16c6303c005811d17f6438c57441378016013400181650aaa154c29d805b1dc62dc408e947b127a121c0f081f3062604dc30286ab05fa0c7c0fe8037018e358c3d387af0e6e1e049788212826f002c49e860b0016016c02680031dc62dc408e81650a7607cc18981e128f6121c09b80c71abe07e411390d7174907e6a3d95431a360d1c69b41f38ece27c20f0cb2b1372435c59b41659dc605264c1931680b70134001800b0292016c0898165263600ee31485d110b600ea0b2c00b00b604740b281b303e6078419f86950fde1fd43fb87a90d721e8498c83d7042907ce0a4800b023a0784ab78bf283c3016c0b284e903670134001840111460a9c494844a82cb0524005804d00b6047400180d10d2a1fd43fb86b90f42059411e8bff03e5059634a87f70f421fb43c287f50d721fbc0b2956f0b1a33d450e94fb19f9059634281f928e233c467c83651a0504a6ab78b2481a34bbc0d9823e80b70134001800b058205a4104816503c2481c02d82d7015602a4068833f0b163f1cab9821f052e55bc5ad40d18016013410482c103c2016c055800305ae02a4903816502d21a1434787ef0f524b440688d9f259e09ac09442978c12097a0f0c00b02d2052448d868f0fde0784b168aa483c3246c089868f0fda1e1439b87ef03c258b461e9471188653ec4f141e183f20c4c0f0416582d2151434292c502c909ae304821f04bd08260b4814908fe1a543fa87f70d721e84104823daade08562c68bf88413304434081f283f31a1454c41f3aa962fca0f0d54b142e33c4af6870882d3))))) (q (q (q (ReplayFast.packedGroup 6 0x245c03590a906c6057402f8137021a045c9be815f063645f4184852501b6011442f823b059e148416785a708220d6409b830902ca16ec0b4404586120d6409b81d30bb23b0c03982cf051900ee035800b063600ec91086070302335411881948077002c18d8143222601140d98605061206f40df805b01b603f42c9863124be17349e883ff084e1f4407681c7007605ea07ec3090bb22a0c07e8ebe80b706cc30281bd0612050c022800b22260c6c02d85930c62497c2e693d10bc20ffc21387d1020a03b202dc1b30c0a016a07ec4251b0a03f20dfc0d700d506f60359705028506ce0358143269601240ca40cd8c46033432e87470bb900ee0ba803a820b071c082817525b5041699b8104832b002c18d917d144208dc0ca414380d6002c18d917d2152245c1b1815f021a045c11b81430c0a0c240d9838f037a1764126805b1d063afa0dec521113d06ce005917d022e043411b831b04fa22220a1c00b22fa42a41b18117021a08dc035831b0286065629086008287002c08b810d063645f413e88852d52050a0c9cb5114ae2c3c5a3869f288505f60e187d082f72d4c52b8b0f168e5dfc67041759b06354c12a8d7882df109465b816b884a08a20b4cce90676365a0b2c28d176e2e0434f80fc826f2d4434f813680e70d64184823b00e501ae035800b0636541c0b2816906b2087c1c88113023a466c1988eaf1f1654fc6f74169845e002c08d831b22fa48840bd802d046e1c3cb5141678b2618c492f90ab0b990596005806b0636541c8be88bd023a007c84d90a08293177480541418bba583a09bcb2b29a62cda092c35903f63f6479f808981122b1a03cc359154e01e468340c5a84e2d42044c2ed080901ce5a88b53169a183c56a8b5314ae2c3c0628b4680d7002c18d917d00d601cc484894504e2042c044938f26420e4406385388113002c18d806b00e62424167917d024a04dc04488f30ee104de0928049043e002c03580730636242413882cf05be0d648be85e1011204343b8885f239e173431b80f30722030435595ea8113002c18d890900e604941508331009201ac16f894502162a4c4828f8501110496005806b00e60b7c1ac831b128a042c549890904e20b3c13094c122fa42a41b1815f021a045c016885f239e17242e685e10c1a18dc219943b0d920adc353826315da08d2085c31b22fa047c088883681e75304a148234813b0e6c967407380d6002c18d890914ba002c18d8909059e45f4854891706c6043408b885f0cfe426c01591cf0da22b4a035c00b063645f40358073022e242408c810d128a09e40168359013a4e3c30485391526042c2ee800f0cb2093c80a80f3203651e4316844e82172424138849f03c6031caf585830182056c1fb8432818f182435584ee813b01ac08c807300160c6c484827906b251eca608261013a031c0e994831a3a096a079d5f307da34dc2218d4a813b2d440ec8b530c1e2d32039c06b00160c6c039890902324df4167809d0a721aa491c80f315a60d64854802b02ba057c2288a91021608ec89195fd0caa194c2b2826d01aa37ec8bf8ce2813b01ac08c800b06362424039809d15a600ac10690a902ba057c54881250bba003c20586f4824b127cbbb858282172cac56a8a5705c6023c1eb8e54813b002c18d890900d6045c086807322fa1814311827d046e027401640f3863648e407990bd041a2a72046d4d7073e297c0e78bb280e701ac005831b061224249be8261059e01cc03e8125011a087c198810a824b2a346588cb717ba395c5c0410b884a35fc35290670e3a2ed48268b62811b002c035831b12120984039807d059e0c2404640c7818e33fa03ecad514ae2cfcbbf86a1052901ce18d8909059e098408c830900e60234198821f12360c24085868f0fde1fc4394807d19422a2c1bd8b7e8217246c34787ef0fea1fc438d810b032a1412085cebb0fbd0236854815f0dcd01ce48d80730bb20c241b98193011a1a4207ec42520f503ce18d890881230c2456a8a572efe023c724408d85ce361203ed4d904022df2039cb0505ba2c22035c06b00160c6c1b1890900fa01cc13c835921520a6c151827105424e3c106943f22fa177465c84e3101a07ec20983910e8e1974306896115662b1c5c188d7030e2772044cff720021164728407d80160d8ca1f831b12120cbc854807304f20a6c2ec835929823f6c7588fa7101e0a4419094ba80e7002c1b190a906362974484404d8472275a006d0a123a9002e0058113001900ee404814a806f0c245a88ad515fa5dfc13d40338c6a18cc060400d8076002c01b8073009a002c01d80370a624e3c04880f3023a003400880250106022405280b303ca0f9c25688aa801b0234048800b007614c401b807300fa04740a0938f0206003476682910db637ba006c091001600ec298803700e601f4079811d011a040c00680330c6e042c687938f089203f40a085b12dde04a40a48def19661dec36a829081fb2ba459b8b2b07062d42046c00b007614c401b807300fa03cc1c386a9028203f40118011014a58540f28247224a19f404695e105520cca07ec03700e60244005803b0a6201f4079811d001a0e1c0a0938f0066183431b810b0d2a1fbc3fa86b9026e3b3409280fd12de059424a40fd8c1a000c321864105b603f424682cf251e4f1c157916d0871) (ReplayFast.packedGroup 6 0x3c06a9671198103561ef85dd01aa003a0afc8630b05053e977851b113d049e18481fb016a05ec3a1814f031a33cc093415da8862c720abc6d302a74b6c435414991aa332a099c1fb047629440998f1b1e5a0a2c79941459f123f4c7f78fb9051609440994143801e1784376413798fe003a098c0e30aca0c1c059883e824f2e045c18cfa824b3ab48d84105a2da0412050ce4104760282085c0750d39041685c82b282071d3c27940e38152532a051c8e527ed0266b5595c081132ff403ed125015a039403e407f94a23d5a03ed549086101e6ada93b30f2e1612020c04102c210aa02bc2250442015a022c3cd0b4500ee97a8e84801b1aac0bb400b801a044c01d800b001a0c6c8be811b22e20dfca838363008a08bc5c48865005d0116005800d063601141bf950706ee06741b1803b29c25c0c33c84cd00f20ca491c854f2c7a063a03cc00b008a45f401d800d06360ddc0ce83f2808b0264006800b22fa00ec08d827510ca0c6c00f91cf021e568a015c4f50865003601d800b063645f4015800d099615641bf804506ee060403c8be709f6473c1a44079863645f41b195f92152140c8e78876808b002c01d800d0ab2132c015831b22fa09d402284fb239e21b2022c31b0cfe45c484c400d80160c6c484802b00fa00ec005831b22fa09d40068117023221b4432804521520a8c093404582ae00ba006c00b005609c413a827900760c6c8be9171008a0e4490386090dc603041bf809306c62194854800d04560ba2006c02f001901160059171005609d413c807d00760dfc1b183592152087c14d804502162744ace404583f617647ed804501123d02015c03b0016028c01584cb17ce5c0c854402b80160c6c48480a30076002c167807f01c60e3c081828100f22f9c015407984364c84314936d0b9900ae005803b01c60e441c78103115a028c1bf8359298201f41408219096601fc0af815702ba00ac48b82cf04c245f4082936d00f204943a38433079a520c9fd8d4a824b002c18d800f0bba5b8c37a410586b21ab4280933f07d61d1c0c981051bf62ecc6a38c1706b6350a082c60d0c9a36c47058aed1c9d038e005838f01460dfc03e803b00fe0b3c07186ab02060d6485d828104364db40c9815f0b9a01ca081c0a30076002c18d917d04fa1d2c43640fd8bbe0312071c00b01460dfc03e830900fe0b3c07183592176064c0af823a81c7002c18d803b0e9609f4051917d01c619e408b8834818b003c06286f481c7002c01d80a3220201fa062d1cd00a9028e005831b01320dfc1bb836321520124484970505250266005807f06fe0d8a03fca5d215101f601d800b063645f42a8839100fa026408b80d700fe05141bb8551100609e413a80a30682473c4b985bd1069028e5f184fa813301f401d800b22fa088c20f831b06c63064854822f04622194149812117be48846b5407d8076002c8be822310060c6c06b807d0132188c572407d801600ec1c88551063601f41bb807fa0b2500c27e407d801600ec1c8831b071e45f4111841f0aa20dd4081807d2bd61da46c487d10b0642f41fe8159215101f601d800b22fa0c6c20f822310064344081950b06ea0b3c13083090aa201fcb7686310fa207c41ac90bd0b0601f407280a280ff00ec005917d083e154440185df267e14040078a9101aa1bd4072916a8077002c1bf803a80db08ec6688a57011e2b52035c493136d00ee005831b22fa01ac01d950702fe0ddc10780491112221491d85f9079501165a8869f018900ee03f800b22fa011401d83590636050c071806d17ca2a4c294406d808a038c9c78143026e041401d800b00d60e4418d917d024a0d2403682fb06064e944ab85f10a2e14640b2908b026101b60228143001645f409280e30c1200ec082821f00fe444c1c8814901fa18342f8806d27ca054cadd8f18824b011403f8105046200ec46640e38016050c01d8359026e041410f807f01c645f4022823100d608bc442831b02d221740c0810d274a04920b4c3592852074a0b2c7470915054e1ac80e302a6366c0ba806d0bb9054e1ac809d108501fe022806b0a5e4e3c09b8105045e00ec1ac800b0286046408581fb0bb23d04408807e82870cc40824137801645f40228105046201ac11788850636153429688270a4600b4223817c820b002c8548363021a045c022806b07220c6c8be81050c12219c13a8375005a22140a986e3056e50ec32e86ab0e1e14aa082c00b071e00ec1ac891700d642a41b1815d00be04dc086811702be011406d8143049a04120a1c31b22fa217c42e8a930e2609d41bb821d23c61ab4b7794e6820b17645e8408d8d3e58d2039c3090dcd011601d835900d6002c022821f00e6041404680e2828341ec0a5408da8524ab465a874f011904161c8831b12f6182c1c788170d95040e1b1892081c72d445958b3724b2492a039c06b2e0a0116035800b063645f48548363022e04340228073264218a442f971f0cfe478c1bb82cf01c501ce453804500760d64005891721520d8c09b815f072245f40a0823b2bfa040c039917e820700ec1ac800b122e42a41b1815d02be01ac02f8137047657f40a0804526fa0c6c32986570d520e3c082802b292e0a0428b8103174207247c141059522175a07ec39122fa1974039c38f0e8d016e32580ed0be1011601d83590016)) (q (ReplayFast.packedGroup 6 0x5ba409280732389049618c874b070a0e542a880d70a9e4334b9c91c508961a9c6c58600820317641848111023e21ec0438083014a0a34892817c818b03145c040d597fa2c7a027c0a5009d01de03b8cea818b2eb45ba8b9f018a272a036c0a50162013e186965e8077002c1c6800b063200ec0278049066201b40908905183200840808351230a15b42da876080db0cc4024839306320444af18041253a082c1ca8a0126421d1485385650a661372027c00b063244a4036800b00760e4c18c804f01aa4c840b485931c0e4e74092800b06320e54b8a835102d24c84a538393028a029405680e30b2624cc54895df0d4e5d2c174931d026e195c0994145860e460409940d580da013c01d80d50c124e3c00594a703f60e4c29c971f2cca04941ca86e30199049630482f9002a219a06ac06d2dd24334027803b00f224cc548800b294e0e4c18c88cd197200f4b8f81332a920c1c075843301a901e60928466809f01b4499803b00160c641ca967f2e2a0d440a58a91029e182401d806d1266002cb3f8319072a5c541a8814b1522053c35394a7009e426c33f83931c0e18a49908079028a0c7c328931d026d054ea1c8b00829f18a499086a9210215d432e85d1236a04da0a5c00b294e00ec0368319072a013cb3f8393197246bc30280cd08ce0c0c06040c59196297a036c00b063244a4005803b00da0c640208a010da6047c088816910be052c0a9406d80160c64894806c80b7193402d406d801600ec18c8041029601b45008189294e03120a5c11f271e182443384df03dd03163698a8f0e860c5c0fd815d04ae2e045468b0f158e328c113816d1da101c60b2867e80db002c18c803b00820e4cb3f92452a92182414180710cf201b40ad83b1263901b6304937d023e002ca53831900da490c1e083e3093e1b62036c6090bba194c328864707623904036823b038e4cdc56240718a66047c00583190cfe131c270818d2b2a17740624041823e04448d78605046e1daa01dc00b0632010401d807100920cc4482819118320d4400485b5126659f421b814280e3002c03880fd868a471207bc593029e19fa038c00b294e01040388a951d4a343c042c14b12a20bb40a04071801601c48e294a7007601042c983d1120a010cb5782db008207ec04281410d462d8461840858d2a1fbc3fb877b0f4232ccb16835280e3002ca53803b00825ba418c830926fa4334038807f829e059a01dc04100160c6401d80490662048460c81010ad901ce0fd85d917a201fa01dc00b00764714a5380412dd224cc18c8073010a57a404891b50146027654885d9087603f2048c2af00862332042c183197101ce00591c5294e24cc18c8607010a5abc15a82c7236a4fdc039830c810b24cc005831922da50ecb658073815a552454885d90876035201dc0412dd2577401d40719c822a545d0403b801600ec0808daf294e0c2402085d9028900ee9be800b294e0104090803d0bb201cc01d80908083002c18c80850e8a01040888071043e0cc411795e30a1e002405280af113604fc1c281f72d6650a4420407180160c6404287450082047c08894a7238a0344422885f0ea6131427082432e365d6413786d308a2063c03882db053a46d4051830d0152038c09f81fb051e027452882bd01ee26748228569246102767a78e3108b23d1a038c00b294e063c18c80850e8a047c088804101a22114262885f0ea6090cbac84512e3609840c491c504ce06548b6931d224a039403d80c301c61ab430681890b4e07ec0ce8a5115662f44038809c833b3b6c7938f1b1e663d547a88dd108d21c520cac23b14a20654161418f80160c640428745023e044402094a701a22114262885f0ea6090cb8d826f09be12cc1ca92452dda5ce4006818d053e030429d847909420672068c087010602940589736810b04440058319031e034400583190082063c33f80850bb2047c0888335294e47140fd81b303de219c353839509ca04fc5448393068a0324003938927ee237a0d9c607046e021c43340d18662578c2b6929d01765c52064d16d236a0aba042c0410bb2047c088800b06320e542999245027e181c1c28393031e5ce468c818d248615b40f7855315120cc48bf93f7055d0106005831901921d140208385036619e426280d122320214121971b06620c92042c0850a1d034623280d10bc106ce064804100160e1408f8111063219fca4c885d0b260a1404240c980160e14020811f02220c642ec80c9031f176408f800b0632131c270807d263a03f203ec07d22e90106020853301ae063c2329504831f002c18c8041031e19e4259811f0a66541400580d706321d141c283952e72154c225818d0a760c2444f906d0c624e849e8819d8b0a071c11d819514ae2cfc58a8afc832b4cdc0c9cda325b5063e299867f0b265412020c11f0a6606340058385072a5ce42a98111027e035c18c95490bb201041df84c7018901069be8040831b271c98e40c5886e0312020c5d90a66002c1c28309023e044418c867f248615b48c28041248a182c6d7859b046e0a34aee817d80e621ba093c28d1d0621ba042d0ef010a049a0bdc023004a1672064d37d0192282c50092db12d1032633f82370192238c96d890682eb008401284d482d318a499085c70b9a174418a4165843a1322044d175007f00fc04440d58bba) (q (ReplayFast.packedGroup 6 0x45c199929d045e0d444b88155152632ec2ee84330f16195c9714073805601cc022c21f255e0112039c00b002e00ac1c9929100f101166878e2b0fc9010637a864b27f900de041823b0081005e005800706aa0e1418c8045002e441409c846100e600dc1a683332dae0024b114073900615442e14017808a002c00383850056005c01b822f0462046408683b51c02021c01280b125ae23ac353844d096601ca03bc01110d900de0058007008a00ac08c838506aa0c6408b916527420d4403f815506122a54af08036809710143e9864302d65dfa00bc02b008a002c003831900ee08bc1188119021a012c00b8009011632ec1e0967c8117149c63e401780160d5418c835124be0554005831906aa0e4c0868119046208bc10f8385152632ec8e78c7d0ee210ec00b93f71f29012e003800b00ee04640158045045e21f418c808b001241b42da867f0966012c369920d151e1f9c5538c4f21c23772025c5b900160d541c2804b0d5a15dc1a781628117001c005811901160c641aa810d008a0d441e2802b043e0e1454780f2811700ac03b822f00160c640038355023204340228351078a05541c985e10462087c1ca83851526022c04880a5061a025eaf080168123043442f886d239e1732045d2e90b6e05d46e540778056001c08c8117230a426c45e802a80e7378c90686910d0624ea02cc0b302ea159404c86ac8097002c18c85b50bc219fc0ba85e4808b001c2ec800b06aa402a01dc087006500ae00596bb000f001c1c6800a800f00ec00583190056001c1c28045069e0d14025938f0c120ccc1188059120a04842da802105d1016698f84c309c617042da916301a90116003800b007600ac025804504620cc40048059120a04840c886e080b3090c18c8461263e107c088850f0b8216d485380a5095a1b6421a80728097001cab68045801603f4003c03b00160c640158461000e012c1178231008a4a0c9908629271e34bc5fe800f06620d4427c813b183200b427180a52b8a4ff2022c00700160c64022833118320d42022c03b0056001c0258231045e087c005831908c24c7c20f858702220cc428790a7010e020c05280b1070a0c348928e17095a0164a5194af0a760294058830d008a57843d787ab10f2212c3d08e6680b3002c18c800f0bc22a243fe404b800e00ec0d7891e800f00ac01d804b000e01649419321271e156429c40598016001c8e294a700965ba4015803b0632015402c8077080257a40648091011600ec2008bd3199a18e49fb843281230abc54996cb01be10ca045c67922a6458a03bc1fb263a17847ab960f14a10166a5380d1238a5ba418c839305f2454c5ef886500860ad415786a700b24fdc47c4007809600ac01d80770c5234bc005803b264218a40338679294e4a0c0fd839306320cd4007931d0a16022c8a9937321561ff4a268006811713e447d40778076002c18c80772c0615648e29153213101de03b8679007600ac02a818900965ba4142800b294e022c36987e50f5a02d40d880c51b3e369a045c00b294e00ac01d831917be201c8e240778016012c4828043007a00ac01d80550da65ba414294a706120282033d5572bb1016e96d80da80ab164c3188bd28097002ca53802b00760c6498f80970b2e012c08f8111106e020cabb80d08097002c01d802b06324c7c2cb809708c2143c95581568083390443740338106049a015c03300565ba4aee4033805600ec0058319263e085caee402b8076002c18c8033072a0e4c903802b06620d4460c931f0986084402082872e0618242ce817b239e1b8ca0282b30d562d9a015c0772dd224cc033800b294e00cc01d88cd0b3a004401e804b0086576402a920703f600ac6bb878b087500ae1ca85dd00b61e2c01586ac80ab00ec0058033072a0e4c903807700ce233400880c1009600f4252808b0c2e0152045c03b100600cc005839500ee019c466801106325ba4499859d2c06010c01e94a700b619340e386d3101208ec0a9858b16150016528800480ef019c019803b0986047c0f780770c12219a03bc00b294e00ec20f81fb00ce00cc26181ef240e23bc18c931f28260e541c991c526fa05ec03b969922a6022c54782bb10220754095870a8117002c8e29153007600cc1ca8393240e019c18c931f02f6030403b80eb2d324df4a53841f03f623bca0986530d52138c54782bb115e022a03bc067001600ec18c931f02f600cc9be91c5294e107c0fd84c303de481c477941322a60244547807681230e541c99207018217743c59373084e03b203bc2bb1022075479a8f2904a23c72033c00b294e00ec0198393072a0c643a591af0c0a188cb46880300ce033416d8077259a064a033c319263e166c28740338076002c18c806700660124198822f06a217641c283930276306498f841f009e167401291cf078201cc2618859086e10c407288b680e74c743b1404f809e08da019c00b00e600cc466803d2dd224cca5380670076049404e88e501460a1c048407380160c6401d84c30066019c0f788ef263e161c08f88670d4e13941e686d325c100ce00594a700ce03448e2807300762fbc303800b072a200c2a88d8b006624149d4809280cf00ec005831902020124198806706a1040601d810100160e1409285d900e6402a092c551040a057a080c00b070a00ec18c874b0202) (ReplayFast.packedGroup 6 0x38c2b28015224a02cc242847b17ca003c8cc93fc8013005c006800b000e044c18c80090022009405280b3023a05d45489125095a19fc0a189590b6610ca004c013002e0034005800702260c641c2801d043e08bc019810f10b60cc4549801f2bc600e476091cf001217848368433008a012c0549518809704fc1f496b2808b50a4516403f812a504201cd1cf06fa0352019c11d000d007600583850026005c006800702260c64199811d021e046c42d885d199611b426a91cf0d7618dc31c86310d9e032465d85e108661b2425680df055d004e00b800d0016001c0898319070a004c298810f2986008400e80330236216c8b2816880670c64199834510b605a2010c0070a6200340058319023629ea00ec0070016044c0878319003a046c1988566803b005c00583850632001c009811d001a043c089853129860c2408d885b076a090cb8d851f064600742f0842704763a94721849a8027002c1c28017001a001c0898013014a02ccada94c30d4e0084314807f0dbd008600980a50166005c2568007023a00840898011224a0034471802515225c7402d40218016001c0898011014a44941c280172b6a02bc0438023063205d402c9185006d004e006800700160c64009846100424c84314885b003e090c033402180160e14006831900261184003885b003e090c02a8bd30c1a41bcb8d821f0da61e8c547804a8027002c1c28017001a001c089802107264c84314839501c604c42b281ff0d4e12148b383230316004c014809b103500860058319000e0474006810f0236216c42e84b308da1354119800b0632473c00683330d76002c1c28309000e047400686310d9e1b4c7318079241a19147df401780160e340058319002e00cc118822f1b2a005c003893d006614d4156800d2dda002c1c9839502260c6440a933100420094052811d02b62a441988039007e2fc400796b7187500fe003893d002e181c019821f001a5bb400583950726205418c81130a6a0ab49988021004a04740ad8a91066200e440182a90b72025a01cc4d52bc619fc2da85c1197500ce003801727020034b76800b07260e54a5380d101ae205200bc00d0016001c49e8033002e22f49a5811d0c164c84941854d09aa5c0a019c3852dda24f429a83190666047408d8a930066182c990862925060d140b4859710b6165404180a52b6a206c8c0831f0af204da019c3930b2618c407b867f10065c04236827e801b002c1c68033008a0032019c00b071a0034003800b00660e4c91c8605235e188c29883950d5a033494982488067001c08d811d0016176418c8a93006600e400688bd230a132c01f4033801601cc019838500d900ce0068073045e001c08d811d021e176411b803280e7002c003800d023a0c6454983310236043c2ec801702260e1445e93a1046645948c2803f00460d442a78e1b072a0e4cafa91bf09ee35bc06c8cbb2c7e3b5201fc00d0016001c08983190112042a019c00d0016001c089831902e60524085807d007e144200bc113063214d449e86072696046c198823322ca008c1f995e2801b002c1c68007001604740068033002e0e4c49891a7271e182444a83030a6257a40f7846d240e375200bc077000e005c29885d9006600340058319023a0ccca538a9300e6577c0cd8091236a028c65d91cf01390246157821b2bd101ce00583190cfe580c268807280ef035c00bc033000e0474547801680670034003800b0632046c08786070066469c3119355046e17ec33f83c9195900ce003800d0072001c0058319021e046c00694a701a208dc2ec860700661d2c0b9827707c10036003811d001a024468787df0efa55f403b8b2a8123001c006808b823a2a5203cc16f2efd005e0d682ea801b001c00692390a62119a006c00d000e002c18c811b021e0474a538113002e14c4a6182370cfe580c26885d907ce01ce005800702260c6408d807d0215005e00594a70612001c08d81130bb2005c003800b0632047408d810f046e19fc259808b090e01cc03c408b800e04747314079a41a2caa00bc0af002d00ce005800702260c6408e811b021e0ccc33f8ccb09aa042c8e78437086203948c0400d800e002c18c811b023a529c0898535072a003491c8033118656d40bd80170cfe33240ba4033800e002c0068393072a1f1c3e0808080572d44a9e8b2a801b002c1ca8007127a046ca5381130612176400b800d0c15005e04380a5016202cc99391250065003629a893d0632046c0878333046e005c1f9800c802f5c0444490711201003618c810f023608dc33f8535023a11b48668445001a180a003c00b071a002c0038355070a0c6400b802b220a04e403c928308c2022c1a683332dae00240b1408ba20a55b4b5d407f8ba257da03cc0070016184401540778fca1eb46b18bb5016e2e7a039d20d0fca34349278b9e8057002c00b8319000e0d54039932100564e3c08681170666087c11780770a260ed433f93110b0e509203bc00b0632001c1ca8017072601cc0158119022e01dc29c938e80ef18249c7862926425bb406390810aea2a4c01280a50ba21f3409b402b802e01cc3148007001600ac45e80772e3e01e42e8840706461c8203cc629003a1c8203bc073000e00ac45e800b06324d2c08c84d5293201dc8c240738016005c1c98319000e0d540398119021a)))) (q (q (ReplayFast.packedGroup 6 0x2c843988b30810756fcaa4808880f700142e9832d003614d404c80d702360d7c053807b0106067c0bb84710a7602ac04d8947018a534c593915d164503165908b332a9e2cb203dc93d021e01ea053c0050ba60cb400d85350132043c1af8179127a229c08d8331014e3b54187823a814f24f4087819f00f701ec051ca930865027e07395491526028c21940998842473ca368090812b02fc472855681132a4c0444091886615f4242954880370d7c00d8051a30201bcb6c4047a8722e4a01ad4391739006e00285d31266242cb74824b2c720cc4196835f082200d45498433091a47b400d823b014d006e0fd893312165ba4125823b14a2006c2ce95e9120a010c1578046803708ec028943b0035014631a86c9047650ecb57804780ca036201fd271059602a41864035800a174c499890b026a5ba4125963906620cb42ea835f01ae426c33f859d152610cc24680b5287647b4b5780cd047601945228acd158a2b0c37c8ac0804703145bd8c96800b000c1b1869700060d8c00290df0046047498e8331065a5b8c01a800f007e16ec9fe84a7263a0474b7193fd059e24f486f805101ee182a01fc00f023a5b8c86f931d007e08ec023407b82f23b540ef837122f500fe98e811d2dc614d403d861f127a437c00196ed08de12ac305803f24aa014203dcc3f27f9014629a82af033e025404f4035804604740018363000a0cb4b7190df263a039cb75800f2cae4ff2011d31d066200140018363006a008c0588247014a021c86f830d006d00d600183630d2e000c1b1800521be0cb401a8111023e217c33f875b140e52cc007805100f6000c86f8111023e217c3ad80c70222047c42f931d0cfe138426393fd0b7616dc20380990d5901460018363000a0cb401a8111023e217c33f875b140e003ca5990df00a201ee484894504fa182a028c111023e217c33f84c709c24c7400180510cfe137c2c2857f08f6000c06d40519176101c05a93fc806b000c1b1800521be4c74198832d2dd224ccb71803503f6003c076919301222944bbd926b047500d60018363000a0cb4198963901ba5b8c49996e9263a003c06b838f07225bb484d8b912d9e114c12380c1080e04dc97480df01d203ac03d823b006a02449538eb91bce404c7ee902503560142079c0f914e6265206ed6e312665ba486f931d000603740fd800f01da464cbba809114a245ecb5a908d2d0208ea076c1fb27fa10642dd840714a208ec073c0bf0fc1037686f96e312664c7400196ed026e036eb2896d909550016198800481233d1c7a584151b750016002811d012103665678acb15822b144408ac281234c7404840d18c9e20c2048c0d1000600141b180dd0122138c467409181a2001406e80910d7e003c8a0804101cd0346002800f065a047caa880d08123037406d800f000a000c04880d90a66463c37a40db80060014048800f27fa03661968a88800b003c06e8005263a0f7c06c80db0d7e010437a918f0a62039e35680e32b89036606e800507be4c74007893d065a034432880d881b728449fe4091a4ae103435f8910800b003c06e8003065a4c7428589332dd2102c12580db01ce07ec37a80d1008202448c7918d04760012073c0dd001e142c499840b263a0cb437a80d10082194484086ac81b724cc205931d065a182437a89d901a102ee5c680bb01b50396570812d165d03762ed80030d2e0d8a06dc0e7061903666ab80d081ab02ac8d640d19e3e4ff2066c23b019326844d3955d136d031ebba917b01c64232062c2ed174502d61b8857b02ed029e52889b1014e269a050cad9025a2c0a04ec9a3134e26944c585a51361026e543809a813312248b04097936e268417389a6812357f432b8c7a811748443564089984a10ca042c6a1113101fe299810880fb26c44d689b300e626a203cc3d7135501de351869f13d901ce1e9841b2eb501b61e994e280a719ac33680532e0e1faa00dcdbb1eb23c9c718801b1e95019e3038ec123e5016e5eb8b5725ba2b6202cc27d121100ce193803280ab1a8c3ac404b8c46200a022c08f119100e631888028067166c381402ba1fe001a010d22b000d00761cc88d6802f1a8c9fd401581ba20f2000c31b023605fc000833680274c2ca9a860d11d10036355851b0bf5002e214857c80131a34003c00b071a005c00580070226004c0048531271e00740048007021e008400a800b0012003418c80070026046c087885d09a22e2442d83b5045e090cbac811d09662f446cd92db005500560058009001a0c6400380130236043c42e84d11712044c298885b076a08bc1219759002a05848b681a5072a4e4498e8411023a4e3c25983850b4e109c19d92db010a00aa00ac00b001a001c0098009021e046c1da82430632047442e822f10b65d6425983850116343c015823b05b60502004c013002e0034005800702260c640048461002a0e4c1c29207264218a4304972905e20e5412f8a91045e57a40828033014a231c0ff833100725accb4890b51a5e003c25493fc807355bc41940338c12481c45b86e32349005600980170016001c0898015003b0e1404394c30d4e0e7200ac009001a001c42d800b00260c64230801f04862f4c3068b8906625d64369971b04c2046c087885d096604745478e0c8013004c00b800d0016001c089831900124c84b9482f1072a) (q (ReplayFast.packedGroup 6 0x318c57a803f04720d7c06e409981b6318c0a386971786175457a8c392eb61e9c00187b32b06026462840eb8f6a1ce400a8bc301d6318c344823918f218345e18c6304720024634954f00ce31641b0833927fe27a40968c5081d7002486f8c6881c7027c065c5cf0c0a18849f4967b0cb5027e003809f24561a6c04c910b00c1027e6148c6705da55d404f80150b3e0f548858c38813f19ac83d403f98ce30a45e18c6300ce0d844f4809f019600fc5b740cb828e02646338c2905da2f0c628812d028e318c11c88a7287e3a6405d8e79023a29da04ccbc315ea130c0658c630d1208e404c90dd01c61ed40cc96848197437c04ccc2918ce2bd4176869714b2521462c403f98ce0bb400a8bc30732318c1eb809900aa087c306860f18ca334c303803f0195038e61c8c630f525d6a06dd22b13d1023e047849107a635f4231866b0eda1eac98940cf937a4de416d974c811b1a949188757091a1bf41d24055ae1e49249c1402980aa44e40838029272613ea02ac5012a2616dc9dd4015800e43fc0508941019e2e5c00a8d050c12001c4248d01019e2e5c02a821f01c500560678b97190e2c941768775188e005410f80e305be023200acc87164a0bb43ba8c47063618f407580e7019e2e5c19980ef236a036c079843b079a00547dd94e31a0503ce16593f681df039c0678b97000e0c6c199805506c234048da80190ba608ac2668cbd2dc65dec9fe9393008f011c35640eb819e2e5c6438b2505da1dd462380eb26f202360468d0281d7321c59282ed0eea311c003821f01d603b42e98cbd063603bc93f83d31fa903be0678b97046208bc65e8b25000e25041b0832b00c2285c0d08063277e340a076c697000d03ae050802b01c7001c0338361190e2fcc59293bd2bda34040678b970462038c0758d0505da3a3c92640eba1ba001a071cb25142e32f403a80631b9d036e31e8cbd094e0f7c1e98892819f033c643838501b503761978fa481b7033c64380db0fbe1a8c1bf8c4681b7033c6438bf30fe241541f88d0681b3437400140cf800e03646828697164a0b840678bf30512173c68095ed044e223ca4540d9a4f218f41cc828906120b9c6bf8b250d4233e433780cf17e603649ff8cf10e9a1d4439d83611b5a285a06cc69f1a06183431881bb1a01033e06780d91a0a1a8c93c40d98d46001c59294572e423402067c38d188d01565928055188e1a8c3f387370d9a00ac5f940cb85a20ac202ac0cb00562fcc0038cd71a062c9464380551a0a033630782ed0489032e2d38aa32152321c003838f2dfa0d841268bf3142e07ecaf681cb1e4d015664396fd17e6019c1b08a170c12032c02a8c4681970324681869f101241ec0e582db12622a8a064ccd719a9031e42488a6818726844d39279136d02f68b386a88093001c30392ef0f8a18c416f92bb0092032c01a87da814f51dc96e40a187e2001a04fc2e5044e1ad204ec88f25b9026e0db81fe80af015c4ce409987ae3a3c9c140238b0643fc01086970d36001401184fb0a02133c890402380464e4c34d8029099a13f40ac81b5068604f204acf4b1b76105c7a840898a6e3552041c06700f70d5c03040678d36001a030c361000901262c98e7500ce5bf402480fe80bf10b4b0d405b828e266400e81cd1949015e58b81cd179a32a2028c9af134a02740b6898a809b0ca4141404789ea1f8a01ac0ab01520e5a011c5b72529006e04a80471379006600285d50ba60d7c208832d066258e400d960500a201848da918122da10bc213842d02b600f405580c3049a0064087808101360ca4000833701c61114011805b013200d437586ef0ef61ae49258b29164a2b24a8b974c806b05440a680e503a20282011c023006a257403d8047298e3e5c0269272808f0bb417089c8806b275451193c11385008e011807b12d6015c92587830de605342768fad04a23dfa011c0231fce3fac22b8e46803300f40ad916d00c224ccb748293120a04841bb85870b3a03bc2fb93790bf2011c02f803514a2006202dc9b100d6032200ccf471e4e3d2c78d80191eb100d601a805b2812020c4ca4047808e03cc04489ab281226b2044c05b2812020e4fa85a11381016e4fb8a13004655d497c4047806a011c02d86eb0de21dec3aa924b149e2ca458081cb1271016e0a8814d014204b40e58a46808f2c841f28a72806b011c01a924b00ae01167ee8a6b1fd500d63bf87830f5a103c3ab86f3029a04b401a874d00b500d65368035008a2f6a02bc05705da0b945bc4057973a0b84646404780463bf40238f331fe23f9c7b98f9b1fc206a4162805680f73e1c7f682511f6d0146196801b2c0a58e419880050baa174c1af88a7071e0e440628083013e014408d8a93011210cc246807b245e033411d809900ca2b44b958ac880f70cc404d819b034601ec4304051818a020c0fd8051047629444d589ad1ada534a028c0c5010607ec208823b14a20142041c769014501ee15286a880a308ec04c9359111636ec7408f27019e04b4120873115b9006e1af8051003658e4198832d000a0d7c03d8083014e26944d58c051359029e2e985d5013e229c11d409585ca0b844ff4089ab7e0222041c5d30baa027c453823b0106027c0628a93012a10cc05e80a6818b473c48540bd81be12b405e8396814f019406c809b856e0abc92a8ed48133) (ReplayFast.packedGroup 6 0xa60058009007e001c009c41f0105002e004803f01ae279c003882b221627ac00589e509721a1c00989e30a6605dc29d9079005227b2009c007001200fc88589eb01ae37cc05b400b800e002401f910b13d6035c6f9841f016e278a004c007001627bc004807713da1f9c3d98013001e442c4f580010ff6555410f96fd1399004e0048077001654ec4f74009800e1a5c00589ef000e004c2e989eb000200246f9952105da00b2004c589001627bc004802b13c621a48a0843d079a1f2c70f859e8057002c4f784932e560f5c4f296fb1301004e007800b13de00244c883d3011e26ec30380130fca37cc029845f13c5002e003800b21ba437c00789eb2e1601cc6f9968d13c9002e4f6800701da1754036800e8013001c00489ed0056188c356853b21ba003c00589eb00e62794b46808913ce43cc4f1402d87e2277a015c02b137627bc00589eb00024b7417287a90fa65d32015c00b13d600244f6860726aa474c4f3812313c5002e00489ed000e4bbc29d90df13de04744f1921900550026004800b13d500ae885800e801300244f7858b000e442c00794e9262618343d786ad0f4214eca4a400b800e002c4f3802b13ca12e429e80732196003c86e89ee8057002c4f380072a9e110c4f1956b01120f3486e80f10c1e27ba005c5a70bc6001c41585310056279447b855928d2022c9c790dd13765c9c0f480010016277a015c11d2b2e278a00dc9f913ae08e41ac8a37146620ec01589c50036033451a401b8472169c45380670b22182400d860d00aa1f5c0c387b50c9a193c3df97731f69006e9c786090d5a071400d8cd324e2025c168865d0baa018a00dc01b271d00ae17082270139006e353838f06361ab40e2801b000a35ac90388b722721b8c049865d005e5754016822f056d006e35385d50e8e53bc330400b814e535a001c4c3010500060508001136a1a7c3ef87ab000604749b089aa8003002c015801b134e000c3ba89a501861a844d7810f000100ae00180490c0e26cc9aa91d3135e01e4b4d400b800e000c005853521ba48e44da858b00725c24007400b807200ac4d99457001500e600186a10d3e26bc39789b480575c2c86e800e8017268c00188231092032c30489b513420ca4b3689a48013437c0034003800e0fc40018a5103f6269c6b688088007000c06b89af0d421f7c3d58009137226ac005800f221625544d9400b81ae26bc35087ff0f020f549ee95a727f626b44da80391365000e00489b90d36002c03d802b001601ec261835700061a5c20f85db14b2014418d822a801700244dc90dd004e442c00589b28057437c4d990dd001e5d6c6aa87ab0a5e08044d7400b8c7a00ac4d6800b136a208c5f7869a801700ac4d680270b12183c00589b100d626049fc83cd08860182005c5330d2e5cec6aa800b079a15241dc89ae805700ac2c4868709ce009c40e85a7136201f40358081135e1a8425c853d27f60214a9087ff25ce509475b805d07b2034c15f8793040e453c07a81a9088102062c488210a5e13148a083cd0b3e26043d7860d0c2618543d086ad0d361a5c133853b0662327c214856f27f635cc6a887d91ab901868a089ae8057009c2d386970bb6035c4d784b9104614cc0bb853b219626d434384e7005314cc0bb85550a761a842d393fb0fca3adc02e83cd0d720c4421e845524861904062867901021834301843305a21da2013c02b161a01844db8029001e009c5a281151621021e35188088053021c0048b5300522b9c01580991619021e013800916a600ac0308b0d168a26dc0e8802915ce50fc59a812d11022bec043839106363a0434b95bf03fe58fc2e9954901d2028a043c02b161a00a45738061136e009c5a28b35025a50fc0e88e81023a07ea030c00924562d4a015c00907e22d4a014c00921fe2d4a013c00701ae2cf444b80a1161a00ac573802100522cd425c868b00c22954043910b169616246728b290a6605dc29d85530aaa436c57d831b071e04243b480c101c202441e683db0b3e009c3d3818521c20ddc39a827d169d021e010802b15ce02845868029000a1a6a014c8030d361a5c2a880990052008a024c89b009100068be8000801b19e40064037810e00da040c03d031900be266802e80c3019c0508897013e2b9c06b8b3d0d42001c5b88b35097203740f3806101b6442c35e80b5169619dc040831301d5037606e809f15ce225c0038b71166a1a2c06b8b3d0972038c885847116961624b7b80eb871e2bea071c09f000e225c5b8806081bb1ce406dc897013e001c5b88b3515ce14d41b08061136e05dcb8c85550aa62bec1c787c90211027e1ab80068133437419a869b22162d2c2c4836101322cf404f8b4517b23394594409fa1ba1a6c04c8b3d0d42442c5a5858919ca2ca408e944314a902662ac91532ed5025e35581c524e2196a031d5d50565004e35c876f0f5a4c4c1e985870025006e00d809680b30c6c8be811d00b2281a01fc007007e0fc4614403f873200ac0048c6915ea00fc86e802118722bd400189e900c6001c06d8bc3013200541ea803f28e203ac38c876518ca10740718605091a318c11c8055290e097201fc09f007d026657a80030132437c04f40db800630a457a8c3906ae036c915811d13d207ec53b8063263a36da06dcc39002a0f541ab83192dc63fda04cc0991786))) (q (ReplayFast.packedGroup 6 0x6c003869b06be0074580811d2282004c5258b0516262baa00ec49300220034003869b003a021c577801f0e0d00a619880c8804b001c34d835f21fe1a5c2ad8018803f0e3c18d887f000e0d7c00186a10d3e2c8c59380c9244208c40948181009d0076249801b001a45040098e110e0d004e003869b0662004418d811f22fa0e3c1c8801b2282047400390ff0d2e002c2e988a70d360d7c0018b19128a139433f850f0d4e0f1c01680ad01ce239a007c38f07220c6c008801b000e43fc34b800b0ba6229c34d835f000602ecb1f81fb2b7e546c3e7823b023610cc392822f018a473c55d400d8db6003400980070d2e007400f801121fe002c2e988a70d360d7c5e785890ae6183430786ad191614ec0e28607005200940e68a8102e24d541cb80bf001d009624980250add00a60fd81ff02e200d2006c0070d360d7c008811d03f6004c34b801d003e43fc00585d3114e162401481cd14c6215c2b9860d0c1e1ab45598607001a2fb2014c6972cd60096249879b0f3e1ea435c924d2e9a087c12882db1b6210bc792401f8022006c00386970016174c34d835f21fe2f5c36d8c89023a450402d8c9d2cd61e6c3ce962d0f0e30aca7d831b19264c7c08f84c306622b6c5c58945250e167200ec49323561d72009c011000e1a5c00585d30d360d7c009821f003e27ec176875d0eea1f4c3ee80090f521d5c064897907ae0e8c50c811d0039007e00390ff0d360d7c00f87dd0eae1f543db873b0fa61ea44aa802505da00a400486a32a4100a617680c90746073c01480cd13a604744c740299336047450d4025939e27d4aaa86cd023a27f466a8008803f124c144875d2e9a3e34b5882db0c1a27f48b986ad019e09cc8d4401389260a2400386970ba61a6c1af90ff0026493419887a70f521cdc3e9875d2d62273c4fe86cd019e0022009c9fb0eba4ab43e94011800e1a6c1988003000e1a6c1af90ff0d2e002c2e988a70612004400d801f023a004c8a0937d03f608ec5288f33004a2b140cb8acc804b0b9c4468a4a803f0094003869b06be000c184801b1fba007c1eb8014803f001c34d835f000643fc34b800b0ba6229c00883090476009c000802509263faca8d842311ca007a012c011000e1a6c1af8003061243fc34b800b0ba6229c11d8027004a1b6c4c3401f891a001c34d835f000643fc4538309047600dc34b91530032140429d88b70ad6037c3cd80650f522b244aa8ad08023001c34d835f230202ac87f806f0d2e002c2e980a5084e00f4056802d0052004445380191252007c0198034805b001c34d832d00361a5c00585d321fe000c8a08111005a24b4aa28059066d00b6003835f072d00a601e96e9124e0062012d4f3159d008e198823a8037001c87f869b22a60cb4198800b0d2e10a4210805f079a174c453841106be000c549811d09c2138c0fd8b8b0cfe1aa42c380230036009401482db1b7236c401680e5199e04ba016cda51cf239dc73e803100d2207c10186c31d0e1c342f6822d0512182a014cf33000e1a6c1af90ff00060c24303859f0f4e1ec43d487b30eae1f4c1d1974d194e2f545cd8b06804b294402d823b0b3e0b6c18487a90c0e1f4c3998ab28037001c34d800b065a2a4c27186a909c219fc2c3869721fe0474198805f079a174c453835f0006000400d859f04761eac184860716362aca00dc0010046001c34d800b065a2a4c27186a909c219fc2c3869721fe0d7c08e81fb0662017c1e685d3114e000c6d8859f05b60c243d486070fa65d3400d4023800e1a6c005832d1526138c35484e10cfe161c34b842121fe2e2c1af811d03f6454c198805f079a174c453800300ae004c16d83090c0e008ca718a3e8047008c99183a28047325c4298bda802707ec01380571b61003e2ff8cd28017002c0038697001e43fc34d8005263a000c19681db0026129c9fe401388c2228c2db80468023001c34d835f21fe0ca41cb400b800e3564001c00701b2019c1b08357002203b42ea85cf000a003c903802303f6002c52880031ea2004c30d961b1c62116c7a34013812a368420c4003800e019c1b080d901da0d5c2ea80050046192c00180d519a5000e003806706ae0d8407685d5000a192c9ff86510046004418d86a900262e2c0018538804717542a888030c96008a005c00701da1754007806706ae036401280290cae002c18d801303b64ff2014c00700ce0d5c07685cf114e00a411d8025800e019c1b080ed0baa4c72008c02d0052001c033835706c2036401c86a9005e14dc0088025014a02bc05880b322fa56d489281a719a600ec32585d5272625b201cc0070d2e1814353802d000e019c1ab836101b217543288647000a4c7408e91d112da1ab41948035002649a404d80bc805f001c34b8067065a001c35485371526046c1ab9153018e24f4016802906c2175400c801300ea003c4949373240e01044b6801f26ca17ec06a804d043900b60148067000e18248e98923065a24c406891b501da1754009896c8057005459c954f168500a619880668037006c5184013800e019c1ab8361000a481c8e790df0811002e32682cb19a50026004803f000e002c4f790dd0052004c4f14029801200fc00390dd001e569c4f690df009627ac17789e48017002c0078009007e035c6f9802913c61f7c3f2877d0d724f7498580b913c9) (q (ReplayFast.packedGroup 5 0x3e00b969b159a2bcc6f88b3a801b2cb4b4d8b308013001c00486968017001c03391ed0d2d0026003806706be0d5c000802101ae000c002800903d61544401917922a65ba44998135213214041a580fb07e633342db83412726421402186a70c76108c30085830fe64554049823b004e01144c3873107ae19a4568400980ce001c1ab802100310016003806706ae000401088a72dde442c40180048003001c9158003000e1a5c34d835f0016174c00d80010012003408e9141002600fc351800f002a00445288808802b28c402d880880234b1c366873b0ea21d3455a816d1a61003e000800d002600fc003801b228204740c4869b06be002487f86970016174c4538b07194a2a1464d823902da3baa006c009000e002c000801b21fe1a5c2e988a70d360d7c0068b07194a2fa437b400d8002005400480070d2e002c2e98003001a00fc00782691681003e35187750a7e0bb46a0400d800e1a5c34d835f0016174c00d8001000600540068011001e1d3c00e8a311a82016c9a7401d800e1a5c34d835f0016174c00d8001002a004400490ff114e0072008c1fb168229441eb89551ad2428a006c0010022001c34d8025001a00a4015400d804a000400a8009000e002c00180110d2e174c00787b5001a0bb46a08d312e1e553c30681711a89003ea388014801b0024000801b000e43fc34b800b0ba6229c001800d003a3502006c7d30012001c00580010022006c87f86970ba6229c321860d02e20f5c7d582391a5a553c69f4009800e002c00180010d2e174c34d835f21fe2b846088c1517aa0bb400480152aea2552004c00721fe000c0008c150d360d7c5ea8ae105da275c08e801314d200fcb1681028003006c00390ff0d2e002c2e988a70d360d7c0018001004e003c0048bdb13b6306c5fc858903a204748a0801303f629b40c4847d181a2f24a12964302da09447694009801e0004003869b06be000c0068a1d13fe04740098057010e0022006c00f0002001c34b800b0ba61a6c1af8003003e00346578d0b0026021c635400d8006001c34d835f0002003c00f80270472003200fc05703a20474646400f80060004013801b000e43fc34b800b0ba6229c34d835f001e2f6c657801d87ae1bda007c0010006135c013801b000e43fc34b800b0ba6229c00781d1275628ec37b89da801f0004001801b000e1a5c00585d321fe003c60d83d70b12364c970400f8002000c013801b000e1a5c00585d3001a08e44be83d7010e3d1c0078c6a801b001c87f86970016174c453869b06be000c79381b7017658fc01140018db60034003869b06be00740008a5103a20474580401d801a) (ReplayFast.packedGroup 3 0x19c1988007000200840338697000a0d7c06b80090a66047400181b92d2a002c11d800d22fa21bc42588871c3a21d2006c00900ce001c000841f00f6008434b835f023a14cc00181b90852490c33c811f065a1264002817700e215543ed4003800e000c00080d700ce0d5c1af8697000a002408e841f00f6174c052880d0a66070c29d84a1015202ac03f80e1063a02441e690890476009c006800f0022557c04640118022292a007c027063a003c525831d001e00465848b0515b21a1c2c484b921b6432c57580331615003e29982e729c6003c56892e51691)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38972 : (runProg 6 (evenMask 217) (s38972,get4 s38972 0) p38972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h46 h50 h52 h54 h64 h74 h84 h90 h94 h95 h102 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38972 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z810,Z4836,Z810,Z810⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R Z2770 u125 125),Z6902,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z4981,Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5596,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z7198 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4442,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1223,(R Z5117 u84 84),Z1223,Z1223⟩,⟨(R (R Z2240 u108 108) u123 123),Z5769,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3456,(R Z7357 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨(R u95 Z1584 95),Z5245,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2504 u128 128),Z6503,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3713,(R (R Z7553 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3979 u84 84),(R (R Z7812 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z865,Z4869,Z865,Z865⟩,⟨Z1847,Z5504,Z1847,Z1847⟩,⟨Z2852,Z6925,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),Z4200,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5013,Z1108,Z1108⟩,⟨Z2074,Z5629,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7227,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u74 Z488 74),Z4484,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 Z1274 121),(R Z5148 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,Z5800,Z2339,Z2339⟩,⟨Z3519,(R Z7413 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u74 Z691 74),(R Z4751 u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5278,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z6716,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,⟨Z3762,(R Z7589 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R (R Z7837 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z941,Z4899,Z941,Z941⟩,⟨(R u38 Z1876 38),Z5530,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6978 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4338,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5058 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2105,Z5668,Z2105,Z2105⟩,⟨Z3351,Z7278,Z3351,Z3351⟩⟩,⟨⟨Z543,Z4564,Z543,Z543⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5173 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2406,Z5844,Z2406,Z2406⟩,⟨Z3591,(R (R Z7451 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4774,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1695 65),Z5423,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z6796 u28 28),Z2655,Z2655⟩,⟨Z3805,(R Z7641 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,⟨Z1023,Z4952,Z1023,Z1023⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z5564,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R Z2930 u128 128),Z7024,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4386,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1193,(R Z5095 u84 84),Z1193,Z1193⟩,⟨(R u74 Z2171 74),Z5690,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3425,Z7306,Z3425,Z3425⟩⟩,⟨⟨Z589,Z4631,Z589,Z589⟩,⟨(R u90 Z1436 90),Z5218,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 Z2444 127),(R Z6255 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3649,Z7495,Z3649,Z3649⟩⟩,⟨⟨Z790,Z4814,Z790,Z790⟩,⟨(R Z1760 u102 102),Z5445,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2718 u84 84) u114 114),Z6838,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,⟨Z3835,(R (R Z7714 u44 44) u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4842,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z6906,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4987,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4456,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1230 u84 84),(R Z5122 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2316 u46 46),Z5779,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3471,(R Z7375 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z650,Z4724,Z650,Z650⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5251,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6551 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3722,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3994,(R Z7817 u52 52),(R u65 Z32 65)⟩,⟨(R u50 Z880 50),Z4876,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1856,Z5514,Z1856,Z1856⟩,⟨(R u127 Z2856 127),(R Z6936 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4218,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨(R Z2078 u102 102),Z5635,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7244 u44 44) u108 108),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z499,Z4500,Z499,Z499⟩,⟨(R u121 Z1280 121),(R Z5154 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u125 125),Z5812,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3528,(R Z7421 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R Z4756 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1638 95),Z5288,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2630,(R (R Z6760 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3776,Z7606,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4050 u84 84),(R (R Z7845 u44 44) u108 108),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z966 u84 84),(R Z4907 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,Z5546,Z1914,Z1914⟩,⟨Z2907,(R Z6990 u52 52),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z337 7),Z4352,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5063 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5673,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7285 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z551,Z4581,Z551,Z551⟩,⟨(R u95 Z1378 95),(R Z5183 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2428,Z5850,Z2428,Z2428⟩,⟨Z3596,(R Z7466 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z759,Z4781,Z759,Z759⟩,⟨(R u65 Z1703 65),Z5428,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u123 123),(R Z6804 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3818,(R (R Z7663 u44 44) u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z164,Z4114,Z164,Z164⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5570,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4406,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,(R Z5100 u84 84),Z1198,Z1198⟩,⟨Z2202,Z5700,Z2202,Z2202⟩,⟨Z3432,Z7326,Z3432,Z3432⟩⟩,⟨⟨Z605,Z4644,Z605,Z605⟩,⟨(R (R Z1469 u30 30) u31 31),Z5225,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2463,Z6319,Z2463,Z2463⟩,⟨Z3663,(R (R Z7508 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z798,Z4819,Z798,Z798⟩,⟨(R (R Z1764 u102 102) u114 114),Z5450,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R Z2741 u54 54),(R Z6861 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3841,(R Z7721 u52 52),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3903 u84 84),Z7798,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4847,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨Z2828,Z6912,Z2828,Z2828⟩⟩,⟨⟨Z268,(R Z4174 u84 84),Z268,Z268⟩,⟨Z1088,Z4993,Z1088,Z1088⟩,⟨(R u38 Z2042 38),Z5617,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7209,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4473,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1235,(R Z5128 u84 84),Z1235,Z1235⟩,⟨Z2321,Z5784,Z2321,Z2321⟩,⟨Z3500,(R (R Z7384 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4737,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5256,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u57 Z2518 57),Z6611,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,(R (R Z7574 u44 44) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,Z7822,(R u1 Z38 1)⟩,⟨(R u90 Z907 90),Z4884,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1865 u108 108),Z5519,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2862 127),(R (R Z6942 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),Z5037,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2082 u102 102),Z5645,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3319,(R (R Z7255 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4505,Z512,Z512⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5160 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u126 Z2384 126),Z5820,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z7437,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z4761 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5294,Z1659,Z1659⟩,⟨Z2640,Z6779,Z2640,Z2640⟩,⟨Z3783,(R (R Z7619 u44 44) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z4914 u84 84),Z971,Z971⟩,⟨(R Z1922 u102 102),Z5552,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2916,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z341 7),Z4356,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5068 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2126 121),Z5678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7293,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4594,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1391 u123 123),(R Z5188 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 Z2433 127),Z6011,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3616,(R (R Z7479 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z777,Z4801,Z777,Z777⟩,⟨(R u38 Z1723 38),Z5434,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2698,(R Z6816 u52 52),Z2698,Z2698⟩,⟨Z3826,(R (R Z7678 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z189,(R Z4130 u84 84),Z189,Z189⟩,⟨Z1051,Z4967,Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z5584,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R (R Z7184 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z5106 u84 84),Z1202,Z1202⟩,⟨(R Z2210 u44 44),Z5754,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3437,(R Z7333 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨(R u95 Z1484 95),Z5231,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6363 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3677,Z7516,Z3677,Z3677⟩⟩,⟨⟨Z802,Z4824,Z802,Z802⟩,⟨Z1782,Z5465,Z1782,Z1782⟩,⟨Z2749,Z6875,Z2749,Z2749⟩,⟨Z3860,(R (R Z7729 u44 44) u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R (R Z7804 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4863,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5499,Z1831,Z1831⟩,⟨Z2838,Z6919,Z2838,Z2838⟩⟩,⟨⟨(R Z295 u102 102),(R Z4182 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4998,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2061,Z5623,Z2061,Z2061⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7216,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4478,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5133 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2330,Z5793,Z2330,Z2330⟩,⟨Z3509,Z7400,Z3509,Z3509⟩⟩,⟨⟨(R u74 Z679 74),Z4746,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1606,Z5272,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R (R Z6675 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3758,Z7582,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4022,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u1 Z45 1)⟩,⟨Z926,Z4894,Z926,Z926⟩,⟨(R Z1869 u108 108),Z5525,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2869 127),Z6965,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4322,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z5663,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R (R Z7268 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z529,Z4554,Z529,Z529⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5165 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2396 u102 102),Z5832,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3574,(R Z7446 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z740 71),(R Z4766 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5310,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6788,Z2646,Z2646⟩,⟨Z3789,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z4925,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1931 38),Z5559,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2925 u128 128),(R Z7014 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5089 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5684,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩,⟨⟨Z578,Z4610,Z578,Z578⟩,⟨Z1427,Z5210,Z1427,Z1427⟩,⟨(R u127 Z2439 127),Z6191,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3620,(R (R Z7485 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z783,Z4809,Z783,Z783⟩,⟨(R u50 (R u38 Z1731 38) 50),Z5439,(R u50 (R u38 Z1731 38) 50),(R u50 (R u38 Z1731 38) 50)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6833,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3830,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,(R Z4140 u84 84),Z194,Z194⟩,⟨Z1058,Z4974,Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z5591,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7189,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z410 u10 10),Z4424,(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1210,(R Z5111 u84 84),Z1210,Z1210⟩,⟨Z2233,Z5761,Z2233,Z2233⟩,⟨Z3451,(R Z7343 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z629,Z4698,Z629,Z629⟩,⟨(R u95 Z1580 95),Z5237,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2489,(R (R Z6435 u44 44) u108 108),Z2489,Z2489⟩,⟨Z3707,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z806,Z4831,Z806,Z806⟩,⟨Z1793,Z5470,Z1793,Z1793⟩,⟨Z2764,(R (R Z6880 u44 44) u108 108),Z2764,Z2764⟩,⟨Z3864,(R (R Z7746 u28 28) u52 52),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R (R Z7757 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4839,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5477,Z1805,Z1805⟩,⟨(R Z2771 u125 125),Z6903,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4156 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z4982,Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z5608,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7199,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4450,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5118 u84 84),Z1224,Z1224⟩,⟨(R Z2241 u123 123),Z5770,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3458,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z646,Z4710,Z646,Z646⟩,⟨(R u95 Z1585 95),Z5248,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6519 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3715,(R (R Z7557 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3980 u84 84),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u65 Z29 65)⟩,⟨(R u50 Z868 50),Z4871,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1850,Z5506,Z1850,Z1850⟩,⟨(R u127 Z2853 127),Z6926,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4202,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,Z5014,Z1109,Z1109⟩,⟨Z2075,Z5630,Z2075,Z2075⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,Z4486,Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5149 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z5807,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3521,Z7417,Z3521,Z3521⟩⟩,⟨⟨(R u74 Z696 74),(R Z4753 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5282,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R Z6727 u44 44) u108 108),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3763,(R Z7591 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4038,(R (R Z7839 u44 44) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨Z958,Z4901,Z958,Z958⟩,⟨(R u38 Z1879 38),Z5542,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6980 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5059 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z5669,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3352,(R (R Z7279 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z544,Z4570,Z544,Z544⟩,⟨Z1370,(R Z5174 u84 84),Z1370,Z1370⟩,⟨Z2408,Z5845,Z2408,Z2408⟩,⟨Z3593,Z7462,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z749 71),Z4775,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6798,Z2658,Z2658⟩,⟨Z3806,(R Z7646 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z161,Z4102,Z161,Z161⟩,⟨Z1027,Z4953,Z1027,Z1027⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5567,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u57 Z2938 57),(R Z7025 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4392,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1194,(R Z5097 u84 84),Z1194,Z1194⟩,⟨(R u74 Z2180 74),Z5691,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3427,Z7308,Z3427,Z3427⟩⟩,⟨⟨(R Z597 u108 108),Z4634,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1445 u84 84),Z5220,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 Z2446 127),Z6299,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3651,(R (R Z7497 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z791,Z4816,Z791,Z791⟩,⟨(R (R Z1761 u102 102) u114 114),Z5446,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2719,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2719,Z2719⟩,⟨Z3837,(R Z7716 u52 52),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4844,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5484,Z1815,Z1815⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z6907 u28 28),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨Z247,(R Z4170 u84 84),Z247,Z247⟩,⟨Z1077,Z4988,Z1077,Z1077⟩,⟨Z2024,Z5613,Z2024,Z2024⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4458,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1231 u84 84),(R Z5123 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2318 u46 46),Z5780,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,Z7377,Z3472,Z3472⟩⟩,⟨⟨Z651,(R Z4733 u84 84),Z651,Z651⟩,⟨(R u95 Z1591 95),Z5253,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3733,(R (R Z7563 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3996,Z7818,(R u65 Z33 65)⟩,⟨(R u50 Z883 50),Z4878,(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1857,Z5516,Z1857,Z1857⟩,⟨Z2857,Z6938,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),Z4226,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5022,Z1118,Z1118⟩,⟨(R Z2079 u102 102),Z5636,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7246 u52 52),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z500,Z4502,Z500,Z500⟩,⟨(R u90 Z1316 90),(R Z5155 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2347 u125 125),Z5814,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,(R Z7424 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R Z4758 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1640 95),Z5289,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2632,(R Z6762 u52 52),Z2632,Z2632⟩,⟨Z3778,(R (R Z7608 u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4052 u84 84),(R (R (R Z7849 u44 44) u52 52) u108 108),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z967 u84 84),(R Z4908 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),Z5547,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2910,(R Z6993 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z338 7),Z4353,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5064 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2121 121),Z5675,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,(R (R Z7287 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4582,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u95 Z1379 95),(R Z5184 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2429,Z5864,Z2429,Z2429⟩,⟨Z3613,(R (R Z7470 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z770,Z4782,Z770,Z770⟩,⟨(R u65 Z1704 65),Z5429,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u123 123),(R Z6808 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3823,(R Z7665 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z182,Z4116,Z182,Z182⟩,⟨Z1046,Z4962,Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5578,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R (R Z7033 u44 44) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4408,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1199,(R Z5102 u84 84),Z1199,Z1199⟩,⟨Z2204,Z5702,Z2204,Z2204⟩,⟨Z3433,(R (R Z7328 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z606,Z4654,Z606,Z606⟩,⟨(R (R Z1470 u30 30) u31 31),Z5226,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6331,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3672,(R Z7510 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z799,Z4821,Z799,Z799⟩,⟨Z1765,Z5451,Z1765,Z1765⟩,⟨(R Z2744 u54 54),(R (R Z6865 u44 44) u108 108),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3854,(R (R Z7723 u44 44) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R (R Z7799 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4859,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5490,Z1819,Z1819⟩,⟨Z2831,(R (R Z6913 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z285,(R Z4176 u84 84),Z285,Z285⟩,⟨(R (R Z1098 u30 30) u54 54),Z4994,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u38 Z2044 38),Z5620,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7211 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4474,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨(R u57 Z1248 57),(R Z5129 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,Z5786,Z2322,Z2322⟩,⟨Z3501,(R Z7390 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4739,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5268,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2544 121),(R (R Z6615 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3739,(R Z7576 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R (R Z7823 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z4885,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1866 u108 108),Z5522,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2865 127),(R (R Z6955 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4314,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),Z5038,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨Z3321,(R Z7256 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z514,Z4506,Z514,Z514⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5161 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z5821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R (R Z7440 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z4763 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6780,Z2642,Z2642⟩,⟨Z3784,(R (R Z7623 u44 44) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z4917 u84 84),Z973,Z973⟩,⟨Z1923,Z5555,Z1923,Z1923⟩,⟨Z2917,(R (R Z6999 u28 28) u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z342 7),Z4358,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5069 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z573 74),Z4602,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u90 Z1421 90),(R Z5190 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 Z2435 127),(R (R Z6015 u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3617,Z7480,Z3617,Z3617⟩⟩,⟨⟨Z779,Z4803,Z779,Z779⟩,⟨(R u50 (R u38 Z1724 38) 50),Z5435,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨Z2700,Z6818,Z2700,Z2700⟩,⟨Z3827,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4132 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1053,Z4969,Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z5588,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7186 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4421,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1203,(R Z5107 u84 84),Z1203,Z1203⟩,⟨(R Z2212 u44 44),Z5757,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3439,Z7336,Z3439,Z3439⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨(R u95 Z1485 95),Z5232,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6383,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3679,(R (R Z7518 u44 44) u108 108),Z3679,Z3679⟩⟩,⟨⟨Z803,Z4826,Z803,Z803⟩,⟨Z1788,Z5466,Z1788,Z1788⟩,⟨Z2755,(R Z6876 u52 52),Z2755,Z2755⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R Z7806 u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4864,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5500,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2848,Z6920,Z2848,Z2848⟩⟩,⟨⟨(R Z296 u102 102),(R Z4184 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨Z2062,Z5625,Z2062,Z2062⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7221,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4481,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5134 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2332,Z5794,Z2332,Z2332⟩,⟨Z3512,(R (R Z7407 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u74 Z683 74),Z4747,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5273,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R u121 Z2551 121),(R (R (R Z6695 u44 44) u52 52) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3759,(R (R Z7584 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R (R Z7829 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z932,Z4895,Z932,Z932⟩,⟨(R Z1870 u108 108),Z5527,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2874,(R (R Z6967 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z330 71),Z4330,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5051,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z5664,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,(R Z7270 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z535,Z4556,Z535,Z535⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5168 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2401,Z5833,Z2401,Z2401⟩,⟨Z3575,(R Z7447 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),Z4770,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5419,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z6789 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3792,(R Z7630 u52 52),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z4930,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1937 38),Z5561,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2926 u128 128),Z7017,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4370,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5090 u84 84),Z1182,Z1182⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z5685,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3390,(R (R Z7303 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u74 Z583 74),Z4613,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1430,Z5212,Z1430,Z1430⟩,⟨Z2440,(R Z6195 u28 28),Z2440,Z2440⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z784,Z4810,Z784,Z784⟩,⟨Z1740,Z5440,Z1740,Z1740⟩,⟨(R (R Z2715 u84 84) u114 114),(R (R Z6835 u44 44) u108 108),(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,⟨Z3831,(R (R Z7695 u28 28) u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,Z4975,Z1062,Z1062⟩,⟨(R u71 Z2012 71),Z5593,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4430,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1212,(R Z5112 u84 84),Z1212,Z1212⟩,⟨(R (R Z2236 u108 108) u123 123),Z5764,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3452,Z7347,Z3452,Z3452⟩⟩,⟨⟨Z631,Z4699,Z631,Z631⟩,⟨(R u95 Z1581 95),Z5238,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2495,(R Z6443 u52 52),Z2495,Z2495⟩,⟨Z3708,(R (R Z7529 u28 28) u52 52),Z3708,Z3708⟩⟩,⟨⟨Z807,Z4833,Z807,Z807⟩,⟨Z1794,Z5471,Z1794,Z1794⟩,⟨(R Z2766 u125 125),(R Z6881 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3866,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4840,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z5478,Z1808,Z1808⟩,⟨(R u126 Z2800 126),Z6904,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z4984,Z1074,Z1074⟩,⟨(R u71 Z2021 71),Z5609,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z7200 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4451,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R Z5119 u84 84),Z1228,Z1228⟩,⟨Z2295,Z5771,Z2295,Z2295⟩,⟨Z3469,(R (R Z7360 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z647,Z4716,Z647,Z647⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5249,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6527 u52 52),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3716,(R Z7559 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3982,(R (R Z7814 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z876,Z4872,Z876,Z876⟩,⟨Z1851,Z5509,Z1851,Z1851⟩,⟨Z2854,Z6927,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z318 71),Z4206,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,Z5017,Z1112,Z1112⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R Z7234 u44 44) u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z496,Z4494,Z496,Z496⟩,⟨(R u121 Z1277 121),(R Z5150 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z5808,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,Z7418,Z3522,Z3522⟩⟩,⟨⟨(R Z702 u94 94),(R Z4754 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5283,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z6749,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,⟨Z3764,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R (R Z7843 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z961,(R Z4904 u84 84),Z961,Z961⟩,⟨Z1897,Z5543,Z1897,Z1897⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6982 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5060 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z5670,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R Z7281 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z545,Z4571,Z545,Z545⟩,⟨(R u95 Z1372 95),(R Z5175 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2414,Z5847,Z2414,Z2414⟩,⟨Z3594,Z7463,Z3594,Z3594⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4777,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1700 65),Z5426,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u123 123),Z6800,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3808,(R Z7649 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z162,Z4103,Z162,Z162⟩,⟨Z1032,Z4954,Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z5568,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R (R Z7027 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4394,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R Z5098 u84 84),Z1195,Z1195⟩,⟨(R (R Z2183 u108 108) u122 122),Z5698,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3428,Z7309,Z3428,Z3428⟩⟩,⟨⟨Z599,Z4638,Z599,Z599⟩,⟨Z1447,Z5222,Z1447,Z1447⟩,⟨Z2449,Z6307,Z2449,Z2449⟩,⟨Z3653,(R Z7499 u52 52),Z3653,Z3653⟩⟩,⟨⟨Z796,Z4817,Z796,Z796⟩,⟨(R Z1762 u114 114),Z5447,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2735,(R (R Z6846 u28 28) u52 52),Z2735,Z2735⟩,⟨Z3839,Z7718,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4845,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5485,Z1816,Z1816⟩,⟨Z2825,Z6909,Z2825,Z2825⟩⟩,⟨⟨(R u38 Z265 38),(R Z4171 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1079,Z4989,Z1079,Z1079⟩,⟨Z2030,Z5614,Z2030,Z2030⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4462,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R Z1233 u84 84),(R Z5124 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2319 u46 46),Z5781,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3489,Z7382,Z3489,Z3489⟩⟩,⟨⟨Z652,Z4734,Z652,Z652⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5254,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R (R Z6563 u28 28) u52 52),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨Z3735,(R Z7564 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3998,(R (R Z7819 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z885 u26 26),Z4879,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1860,Z5517,Z1860,Z1860⟩,⟨(R u127 Z2859 127),Z6940,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4235,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5027,Z1121,Z1121⟩,⟨(R Z2080 u102 102),Z5643,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7251 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z503,Z4503,Z503,Z503⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5157 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u126 Z2377 126),Z5818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,(R (R Z7430 u44 44) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z4759 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5290,Z1649,Z1649⟩,⟨(R Z2635 u52 52),Z6765,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,(R (R Z7614 u44 44) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R Z4909 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u102 102),Z5548,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2911,(R Z6995 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z339 7),Z4354,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5065 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5676,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4584,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1381,(R Z5185 u84 84),Z1381,Z1381⟩,⟨(R u127 Z2430 127),Z5866,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3614,Z7474,Z3614,Z3614⟩⟩,⟨⟨Z771,Z4799,Z771,Z771⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨(R Z2665 u123 123),Z6811,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3824,(R (R Z7669 u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z185,(R Z4122 u84 84),Z185,Z185⟩,⟨Z1049,Z4963,Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z5579,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z7174,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z386,Z4413,Z386,Z386⟩,⟨Z1200,(R Z5103 u84 84),Z1200,Z1200⟩,⟨Z2207,Z5703,Z2207,Z2207⟩,⟨Z3434,(R Z7330 u52 52),Z3434,Z3434⟩⟩,⟨⟨Z609,Z4655,Z609,Z609⟩,⟨(R (R Z1471 u30 30) u31 31),Z5227,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6335 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3674,(R Z7512 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z800,Z4822,Z800,Z800⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨Z2746,(R (R Z6870 u44 44) u108 108),Z2746,Z2746⟩,⟨Z3858,(R (R Z7727 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R Z7801 u52 52),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4860,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5491,Z1822,Z1822⟩,⟨Z2832,(R Z6915 u52 52),Z2832,Z2832⟩⟩,⟨⟨Z287,(R Z4178 u84 84),Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z4995,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,Z5621,Z2047,Z2047⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7213 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z479 74),Z4475,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u57 Z1250 57),(R Z5130 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2323,Z5789,Z2323,Z2323⟩,⟨Z3505,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4741,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5269,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2547 121),(R (R Z6639 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3752,(R Z7578 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4014,Z7824,(R u1 Z41 1)⟩,⟨Z917,Z4886,Z917,Z917⟩,⟨Z1867,Z5523,Z1867,Z1867⟩,⟨(R u127 Z2866 127),(R Z6957 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4316,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),Z5039,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z5648,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨Z515,Z4507,Z515,Z515⟩,⟨Z1341,(R Z5162 u84 84),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z5829,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z7442 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R Z4764 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6782,Z2643,Z2643⟩,⟨Z3786,(R Z7625 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z4918 u84 84),Z976,Z976⟩,⟨(R u38 Z1925 38),Z5556,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2920,Z7010,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z343 7),Z4360,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5071 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2131,Z5682,Z2131,Z2131⟩,⟨Z3385,Z7296,Z3385,Z3385⟩⟩,⟨⟨(R u74 Z574 74),Z4603,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u90 Z1423 90),Z5208,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 Z2437 127),Z6043,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3618,(R (R Z7483 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z780,Z4804,Z780,Z780⟩,⟨(R u50 Z1726 50),Z5436,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2709,(R (R Z6825 u44 44) u108 108),Z2709,Z2709⟩,⟨Z3828,(R Z7689 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4136 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1054,Z4971,Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z5589,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7187,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4422,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1206,(R Z5108 u84 84),Z1206,Z1206⟩,⟨Z2226,Z5758,Z2226,Z2226⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩,⟨⟨Z625,Z4695,Z625,Z625⟩,⟨(R u95 Z1487 95),Z5233,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2482,(R Z6411 u28 28),Z2482,Z2482⟩,⟨Z3689,(R Z7520 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z804,Z4828,Z804,Z804⟩,⟨Z1790,Z5468,Z1790,Z1790⟩,⟨Z2757,(R (R Z6878 u44 44) u108 108),Z2757,Z2757⟩,⟨Z3862,(R Z7743 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3977 u84 84),(R (R Z7808 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z859,Z4865,Z859,Z859⟩,⟨(R (R Z1844 u44 44) u52 52),Z5501,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2850 u63 63),Z6921,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4194,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨Z2064,Z5627,Z2064,Z2064⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z7223 u44 44) u108 108),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4482,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5135 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2334,Z5797,Z2334,Z2334⟩,⟨Z3515,(R Z7409 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u74 Z685 74),Z4748,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5274,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2556 u114 114),(R (R Z6699 u44 44) u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3760,(R Z7586 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4030,Z7834,(R u74 (R u65 Z63 65) 74)⟩,⟨Z938,Z4896,Z938,Z938⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨Z2878,(R Z6972 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z5665,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,(R (R Z7274 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z540,Z4558,Z540,Z540⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5169 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2402,Z5835,Z2402,Z2402⟩,⟨Z3579,(R Z7448 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4771,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1692 65),Z5421,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z6791 u52 52),Z2651,Z2651⟩,⟨Z3801,(R Z7633 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z4933,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z5562,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R Z2928 u128 128),(R (R Z7018 u44 44) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4374,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R Z5092 u84 84),Z1187,Z1187⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z5688,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3401,Z7304,Z3401,Z3401⟩⟩,⟨⟨(R u74 Z584 74),Z4614,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u90 Z1432 90),Z5213,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u127 Z2441 127),Z6215,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3644,Z7493,Z3644,Z3644⟩⟩,⟨⟨Z787,Z4811,Z787,Z787⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R (R Z2716 u84 84) u114 114),Z6836,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3832,(R (R Z7708 u44 44) u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z4977,Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z5594,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7195,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4434,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1217,(R Z5113 u84 84),Z1217,Z1217⟩,⟨(R (R Z2238 u108 108) u123 123),Z5765,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3454,(R (R Z7349 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z632,Z4700,Z632,Z632⟩,⟨(R u95 Z1582 95),Z5239,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6455 u28 28),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3710,(R (R Z7542 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z808,Z4834,Z808,Z808⟩,⟨Z1796,Z5473,Z1796,Z1796⟩,⟨(R Z2767 u125 125),(R Z6883 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3868,(R (R Z7752 u28 28) u52 52),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R (R Z7761 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),Z4841,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1813,Z5479,Z1813,Z1813⟩,⟨(R u126 Z2807 126),Z6905,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z4986,Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z5610,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7201,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4454,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R Z5120 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3470,Z7372,Z3470,Z3470⟩⟩,⟨⟨Z649,Z4722,Z649,Z649⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5250,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2507,(R Z6543 u28 28),Z2507,Z2507⟩,⟨Z3719,(R (R Z7561 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R Z7815 u52 52),(R u65 Z31 65)⟩,⟨(R u50 Z877 50),Z4874,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1854,Z5513,Z1854,Z1854⟩,⟨Z2855,Z6934,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z319 71),Z4208,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨(R Z2077 u102 102),Z5634,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3207 126),(R Z7236 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z497,Z4498,Z497,Z497⟩,⟨(R u121 Z1279 121),(R Z5153 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u125 125),Z5809,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3525,(R (R Z7419 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z705,(R Z4755 u84 84),Z705,Z705⟩,⟨(R u95 Z1637 95),Z5285,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2613,Z6751,Z2613,Z2613⟩,⟨Z3775,(R (R Z7595 u28 28) u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z4906 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1908,Z5544,Z1908,Z1908⟩,⟨Z2905,(R (R Z6988 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5061 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5672,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z7283 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z546,Z4574,Z546,Z546⟩,⟨(R u95 Z1373 95),(R Z5176 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2427 u63 63),Z5848,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3595,(R (R Z7464 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z758,Z4780,Z758,Z758⟩,⟨(R u65 Z1701 65),Z5427,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u123 123),(R (R Z6802 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3809,(R (R Z7650 u28 28) u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,⟨Z1041,Z4957,Z1041,Z1041⟩,⟨(R u7 Z1984 7),Z5569,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R (R Z7031 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4403,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R Z5099 u84 84),Z1197,Z1197⟩,⟨Z2189,Z5699,Z2189,Z2189⟩,⟨Z3430,(R (R Z7316 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z602,Z4642,Z602,Z602⟩,⟨Z1464,Z5223,Z1464,Z1464⟩,⟨Z2454,(R Z6311 u28 28),Z2454,Z2454⟩,⟨Z3658,(R Z7502 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z797,Z4818,Z797,Z797⟩,⟨(R (R Z1763 u102 102) u114 114),Z5449,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2740 u54 54),(R (R Z6859 u44 44) u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3840,(R (R Z7719 u44 44) u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R (R Z7768 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4846,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨Z2826,Z6911,Z2826,Z2826⟩⟩,⟨⟨(R u38 Z267 38),(R Z4172 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1082,Z4992,Z1082,Z1082⟩,⟨(R u38 Z2041 38),Z5615,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7207,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4464,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R Z1234 u84 84),(R Z5125 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2320 u46 46),Z5783,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,Z7383,Z3498,Z3498⟩⟩,⟨⟨Z654,Z4736,Z654,Z654⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5255,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z6567 u28 28),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3737,Z7570,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,Z7820,(R u1 Z36 1)⟩,⟨(R u90 Z895 90),Z4881,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1863,Z5518,Z1863,Z1863⟩,⟨(R u127 Z2860 127),Z6941,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4246,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z5034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2081,Z5644,Z2081,Z2081⟩,⟨Z3318,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z509,Z4504,Z509,Z509⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5158 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u126 Z2380 126),Z5819,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7434 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z4760 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5293,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2637 u52 52),(R (R Z6775 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,Z7618,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,⟨Z969,(R Z4911 u84 84),Z969,Z969⟩,⟨(R Z1921 u102 102),Z5549,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2914,(R Z6996 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),Z4355,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5066 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5677,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,(R Z7292 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4590,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u95 Z1384 95),(R Z5187 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2432,Z5869,Z2432,Z2432⟩,⟨Z3615,(R (R Z7475 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z774,Z4800,Z774,Z774⟩,⟨(R u50 (R u38 Z1718 38) 50),Z5433,(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨Z2697,(R (R Z6814 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3825,(R Z7676 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4124 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1050,Z4964,Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z5582,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R Z7178 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨Z1201,(R Z5105 u84 84),Z1201,Z1201⟩,⟨Z2209,Z5705,Z2209,Z2209⟩,⟨Z3436,Z7332,Z3436,Z3436⟩⟩,⟨⟨Z615,Z4658,Z615,Z615⟩,⟨(R Z1472 u30 30),Z5228,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6347,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3675,Z7514,Z3675,Z3675⟩⟩,⟨⟨Z801,Z4823,Z801,Z801⟩,⟨Z1779,Z5464,Z1779,Z1779⟩,⟨Z2748,(R (R Z6874 u44 44) u108 108),Z2748,Z2748⟩,⟨Z3859,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,Z7803,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4861,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨Z2837,Z6918,Z2837,Z2837⟩⟩,⟨⟨Z294,(R Z4180 u84 84),Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),Z4997,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2055,Z5622,Z2055,Z2055⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7215,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4476,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R u57 Z1251 57),(R Z5131 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2325,Z5791,Z2325,Z2325⟩,⟨Z3506,Z7398,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4744,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u95 Z1600 95),Z5270,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2548 121),(R (R Z6659 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7581,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,(R (R Z7827 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z922,Z4887,Z922,Z922⟩,⟨(R Z1868 u108 108),Z5524,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2868 127),Z6960,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4318,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),Z5040,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z5650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z7267,Z3333,Z3333⟩⟩,⟨⟨Z519,Z4508,Z519,Z519⟩,⟨Z1355,(R Z5163 u84 84),Z1355,Z1355⟩,⟨(R u126 Z2393 126),Z5830,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7445 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4765 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1668 1),Z5308,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2645,(R Z6783 u28 28),Z2645,Z2645⟩,⟨Z3787,(R (R Z7627 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z4919 u84 84),Z982,Z982⟩,⟨(R u38 Z1928 38),Z5557,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2923,(R (R Z7012 u44 44) u108 108),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5088 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5683,Z2136,Z2136⟩,⟨Z3386,(R Z7297 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u74 Z575 74),Z4606,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u90 Z1424 90),Z5209,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2438,(R Z6095 u52 52),Z2438,Z2438⟩,⟨Z3619,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z782,Z4806,Z782,Z782⟩,⟨(R u50 (R u38 Z1729 38) 50),Z5438,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R Z2713 u114 114),(R Z6829 u28 28),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3829,(R Z7691 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4138 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1056,Z4972,Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z5590,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7188,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z405 1),Z4423,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1207,(R Z5110 u84 84),Z1207,Z1207⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨Z3446,(R (R Z7339 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z628,Z4696,Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),Z5235,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2484,Z6419,Z2484,Z2484⟩,⟨Z3699,(R Z7523 u28 28),Z3699,Z3699⟩⟩,⟨⟨Z805,Z4829,Z805,Z805⟩,⟨Z1792,Z5469,Z1792,Z1792⟩,⟨Z2758,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2758,Z2758⟩,⟨Z3863,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u84 84),(R Z7810 u52 52),(R u65 Z27 65)⟩,⟨Z864,Z4866,Z864,Z864⟩,⟨Z1845,Z5503,Z1845,Z1845⟩,⟨(R Z2851 u63 63),(R Z6922 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4196,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1106,Z5012,Z1106,Z1106⟩,⟨Z2073,Z5628,Z2073,Z2073⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7225 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4483,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5136 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,Z5798,Z2336,Z2336⟩,⟨Z3517,Z7412,Z3517,Z3517⟩⟩,⟨⟨(R u74 Z689 74),Z4749,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5275,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z6715,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3761,Z7587,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R Z7835 u52 52),(R u65 Z64 65)⟩,⟨Z940,Z4898,Z940,Z940⟩,⟨(R u38 Z1873 38),Z5529,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4334,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5054,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z5667,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,(R Z7276 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z541,Z4562,Z541,Z541⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2405,Z5843,Z2405,Z2405⟩,⟨Z3589,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),Z4772,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5422,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6795,Z2652,Z2652⟩,⟨Z3803,(R (R Z7639 u44 44) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4090,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z4935,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z5563,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R Z2929 u128 128),(R (R Z7023 u44 44) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4376,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1189,(R Z5094 u84 84),Z1189,Z1189⟩,⟨(R u74 Z2169 74),Z5689,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3422,(R Z7305 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u74 Z586 74),Z4616,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u90 Z1433 90),Z5215,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 Z2443 127),(R (R Z6219 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3645,Z7494,Z3645,Z3645⟩⟩,⟨⟨Z788,Z4813,Z788,Z788⟩,⟨(R (R Z1759 u102 102) u114 114),Z5444,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R Z2717 u84 84),(R Z6837 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3833,(R Z7710 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z4979,Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z5595,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7196,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4438,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1222,(R Z5115 u84 84),Z1222,Z1222⟩,⟨(R (R Z2239 u108 108) u123 123),Z5766,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3455,(R Z7351 u52 52),Z3455,Z3455⟩⟩,⟨⟨Z635,Z4702,Z635,Z635⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5244,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6495 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3712,(R (R Z7548 u44 44) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z809,Z4835,Z809,Z809⟩,⟨Z1797,Z5474,Z1797,Z1797⟩,⟨(R Z2769 u125 125),Z6901,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3873,(R Z7754 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38972 ok38972)
