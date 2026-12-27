import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 55528357404677) (lf 1026919677798563892) (lf 55528357404677) (lf 55528357404677)) (node (lf 1613893) (lf 1103492970520854566) (lf 1613893) (lf 1613893)) (node (lf 53332220182560) (lf 7453340377673756033056) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 221195) (lf 1035933476740448320) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1026926274868330560) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 7305676339897124077576) (lf 5973286981) (lf 5973286981)) (node (lf 16040960171) (lf 8781560002974881234992) (lf 16040960171) (lf 16040960171))) (node (node (lf 1812127763) (lf 1080989264223535204) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 9150593979034708475980) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 828755799320117260) (lf 44535523156041) (lf 44535523156041)) (lf 1859763)) (node (node (lf 17594132414476) (lf 1080983764853276700) (lf 17594132414476) (lf 17594132414476)) (node (lf 855787295844155546) (lf 8855473106447699329120) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510288981) (lf 8191327227616722354196) (lf 6510288981) (lf 6510288981)) (lf 3162383))) (node (node (node (lf 1597573) (lf 98965106622475) (lf 1597573) (lf 1597573)) (node (lf 1324083581831888902) (lf 8855473082258443518004) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125908377182403) (lf 134706147819630) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892579) (lf 7453277329477995986980) (lf 1892579) (lf 1892579))) (node (node (lf 774698310208405636) (lf 1080973870792310856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 918844280918343752) (lf 3288719399) (lf 3288719399)) (node (lf 1663051) (lf 7453376393276635529224) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 999917876880851032) (lf 16175177933) (lf 16175177933))) (node (node (lf 5704687637) (lf 1144050654123114616) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 9371927890719907987540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 675621313334919188) (lf 5839167571) (lf 5839167571)) (lf 2040055)) (node (node (lf 12819112095) (lf 9150422824656682041388) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893935505438) (lf 1103458883646619656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794139) (lf 909828289865531414) (lf 1794139) (lf 1794139)) (lf 3293467))) (node (node (node (lf 4630585349) (lf 1116987273641295879) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 9150503897146556252218) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167501956) (lf 7305541231908302716936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449927751) (lf 972878685722574886) (lf 7449927751) (lf 7449927751))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1035937872303800392) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921869) (lf 6124985642184786214924) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 972888576092667978) (lf 17114718439) (lf 17114718439))) (node (node (lf 86871553228934) (lf 1116994970222805020) (lf 86871553228934) (lf 86871553228934)) (node (lf 16577454231) (lf 1080983764853276758) (lf 16577454231) (lf 16577454231)) (node (lf 119311307530437) (lf 7231844334202947633172) (lf 119311307530437) (lf 119311307530437)) (lf 69826908110942)) (node (node (lf 4362346513) (lf 8486484153190006341676) (lf 4362346513) (lf 4362346513)) (node (lf 35738356162593) (lf 1103500665357533196) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 7305631313796454940698) (lf 69825498701915) (lf 69825498701915)) (lf 3244331))) (node (node (node (lf 1105927) (lf 954865384912748602) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 9372062984415078187066) (lf 12550774955) (lf 12550774955)) (node (lf 1035941177416278150) (lf 6051225685288554807304) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 7453376411968333201450) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731785) (lf 139646433148939) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 8855464086054305038408) (lf 12953460909) (lf 12953460909)) (node (lf 5436465227) (lf 7010456379322219577356) (lf 5436465227) (lf 5436465227)) (lf 16175186096)) (node (node (lf 50031738724379) (lf 1117002666804314140) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 1144050653250650198) (lf 16711688377) (lf 16711688377)) (node (lf 4353854988144777773126) (lf 882806691967041556) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3252619)) (node (node (lf 2886000675) (lf 8412616116499787612212) (lf 2886000675) (lf 2886000675)) (node (lf 869299194036617376) (lf 1103490770423824406) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862815) (lf 7453223284083444187168) (lf 140202833862815) (lf 140202833862815)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1144013269855027252) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 134702523875376) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101313184) (lf 7453376406470775062560) (lf 15101313184) (lf 15101313184))) (node (node (lf 1269899) (lf 1116998268757737483) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 8855419045659984740416) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852041) (lf 891813890416492552) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040681643) (lf 1071961177267748926) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013707411) (lf 1080990361923141643) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 9150666036628746534988) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 909828289194442764) (lf 62128917192783) (lf 62128917192783)) (lf 2007269)) (node (node (lf 2214846491) (lf 1117015860944044060) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 9372026976508780085344) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769417) (lf 828750302432985110) (lf 66526963769417) (lf 66526963769417)) (lf 3293455))) (node (node (node (lf 1597575) (lf 109960223064092) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9372026952319524274228) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1103500669115629636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859747) (lf 999900283352629284) (lf 1859747) (lf 1859747))) (node (node (lf 918828891447050372) (lf 1117002666804314123) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243499) (lf 8855355999663247949896) (lf 4228243499) (lf 4228243499)) (node (lf 12175202411205714526218) (lf 8781541966586139164680) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 7453376422963449479230) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283283) (lf 1026915279751708700) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308723) (lf 9150593983432754987092) (lf 12819308723) (lf 12819308723)) (node (lf 14295916739) (lf 6125012668180596998164) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 14966579355) (lf 7822320301741961707564) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117051) (lf 1103478674856214536) (lf 140200686117051) (lf 140200686117051)) (node (lf 50033282596890) (lf 7453367393773962166294) (lf 50033282596890) (lf 50033282596890)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 864790093561856052) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 1026922976333447226) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47834058006599) (lf 7305577260705321746440) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 7453367402570055188518) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 119856096297046) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 8265123239698251857992) (lf 35737416622125) (lf 35737416622125)) (node (lf 43985633099788) (lf 7010429357724455305228) (lf 43985633099788) (lf 43985633099788)) (lf 17114718383)) (node (node (lf 2214780937) (lf 1026926274868150300) (lf 2214780937) (lf 2214780937)) (node (lf 1107989974287270038) (lf 1035951066443415638) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1098997070630109380) (lf 7969714097152671875092) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140204310388927)) (node (node (lf 123708011454609) (lf 8486529189186280128556) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362469408) (lf 1103473178103300116) (lf 4362469408) (lf 4362469408)) (node (lf 69825498701855) (lf 7453223280784909303834) (lf 69825498701855) (lf 69825498701855)) (lf 3211569))) (node (node (node (lf 581639) (lf 1035930178205564986) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8043681241621995257920) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 828750301493461000) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121098343) (lf 8781559999676346351658) (lf 8121098343) (lf 8121098343))) (node (node (lf 5436088337) (lf 1080983766665396314) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 9150620998433449492552) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302214727) (lf 6125039685380314759180) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 85232590957989897410068490) (lf 1026937269984591900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 9150593986731289870426) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287348821) (lf 972878684514615316) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 11476967587) (lf 9371846808334429126708) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1103512760656707606) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 7453232291282698944544) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 9371927873127721943092) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 1103500667773452336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 8781559994178788212768) (lf 6913040483) (lf 6913040483))) (node (node (lf 42333143932933) (lf 109960223178824) (lf 42333143932933) (lf 42333143932933)) (node (lf 6936768500368374268044) (lf 9371954901322555981888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 999900281473581064) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857723052202) (lf 972886383511928902) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14161207443) (lf 1117019160754192486) (lf 14161207443) (lf 14161207443)) (node (lf 3557179412) (lf 1026937269984608340) (lf 3557179412) (lf 3557179412)) (node (lf 53331750395921) (lf 7453340366678639755276) (lf 53331750395921) (lf 53331750395921)) (lf 8523817079)) (node (node (lf 2080595991) (lf 1117018059967332380) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 9371981942711529554020) (lf 12685058221) (lf 12685058221)) (node (lf 123709622493385) (lf 7969714098252183502870) (lf 123709622493385) (lf 123709622493385)) (lf 3227927))) (node (node (node (lf 1335443) (lf 126450682527755) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 7822320309438543102010) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289221) (lf 1103512763877933126) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 7453250308979743342630) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385055) (lf 1080976070084001868) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 8265096218100487585864) (lf 7449600047) (lf 7449600047)) (node (lf 13758980291) (lf 8781559980984648679432) (lf 13758980291) (lf 13758980291)) (node (lf 13503584177088541343790) (lf 891820483728162884) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 116560313360530) (lf 1026919677798285340) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819308695) (lf 9150611997831264501844) (lf 12819308695) (lf 12819308695)) (node (lf 981901281160872082) (lf 7305604288900155785236) (lf 981901281160872082) (lf 981901281160872082)) (lf 1121531563521802424)) (node (node (lf 8191210140627843104918) (lf 9150503889449974857772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117039) (lf 1103490769484300296) (lf 140200686117039) (lf 140200686117039)) (node (lf 122060489244874) (lf 909809593470238742) (lf 122060489244874) (lf 122060489244874)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 98965106901044) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 8412724206189379584058) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217785703672605851654) (lf 8191020976244990836744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 8191264187117543702566) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 126452897726550) (lf 1695903) (lf 1695903)) (node (lf 62126769446929) (lf 9150566955237920948296) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 666609716033650700) (lf 112713566560397) (lf 112713566560397)) (lf 7584210993)) (node (node (lf 5972959253) (lf 918844280247222300) (lf 5972959253) (lf 5972959253)) (node (lf 12953526453) (lf 1080989262411497558) (lf 12953526453) (lf 12953526453)) (node (lf 1098997070629994644) (lf 828753600833699860) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 140204243271870)) (node (node (lf 1008911880453079184) (lf 9372062976718496792620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389089) (lf 1103489670777962516) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418639) (lf 7453277323980437848090) (lf 69825364418639) (lf 69825364418639)) (lf 3162431))) (node (node (node (lf 1630343) (lf 900825487650652224) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8855337980866691924032) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 7969714090555602108424) (lf 5436416071) (lf 5436416071)) (node (lf 7584129097) (lf 972878686393663536) (lf 7584129097) (lf 7584129097))) (node (node (lf 11879456909) (lf 1035951068926492768) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 9372062992111659581512) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449731143) (lf 7305631306099873546252) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 981871590588432522) (lf 1144030862041055260) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105016045559963) (lf 9371981937213971415130) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348809) (lf 8191210134026410508308) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1103489671583268896) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 792721500716531744) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853827) (lf 134703731900490) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 828753601907441700) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017446539126980612) (lf 1026930675263766600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 9150620994035402981440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514207752328) (lf 7305793433487435923464) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941733) (lf 999910180299456586) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1144030862041071700) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298487312) (lf 8191264172823892541452) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523800663)) (node (node (lf 6375596055) (lf 1117024657037197340) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 9150666050922397696102) (lf 35738356244511) (lf 35738356244511)) (node (lf 123159866671304) (lf 7453232285785140805654) (lf 123159866671304) (lf 123159866671304)) (lf 3162395))) (node (node (node (lf 1089541) (lf 136347495137291) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 8486403096093294919738) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 1103503968992739416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 882806693175001126) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187979) (lf 1026937272601968724) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 9150539933640156676168) (lf 16040468655) (lf 16040468655)) (node (lf 14698504387) (lf 5534689831825006821388) (lf 14698504387) (lf 14698504387)) (node (lf 17114734831) (lf 972886377069412422) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 1144013269854748700) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 9372062998708729348180) (lf 12819259559) (lf 12819259559)) (node (lf 48384216547396) (lf 6125039689778361270292) (lf 48384216547396) (lf 48384216547396)) (lf 1941693)) (node (node (lf 4362346525) (lf 1080958476085805100) (lf 4362346525) (lf 4362346525)) (node (lf 17114325167) (lf 1103463281961631756) (lf 17114325167) (lf 17114325167)) (node (lf 999919527894007962) (lf 6125039693076896153626) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 1080962875944468532) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 9150611983537613340730) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127007486189767) (lf 7453160220494521352200) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 972878685991010346) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1140957193) (lf 136347495612423) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 8855446071655795523656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 129756131049612) (lf 7453160222693544607756) (lf 129756131049612) (lf 129756131049612)) (lf 132507192107185)) (node (node (lf 48379988181000) (lf 1008916274136809500) (lf 48379988181000) (lf 48379988181000)) (node (lf 16711688377) (lf 1117019159478976598) (lf 16711688377) (lf 16711688377)) (node (lf 52232775720983) (lf 828759098391920660) (lf 52232775720983) (lf 52232775720983)) (lf 3162371)) (node (node (lf 2617548835) (lf 8412580087702768582708) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 1103512760522489876) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 7453367395972985421850) (lf 123710025195727) (lf 123710025195727)) (lf 3309887))) (node (node (node (lf 13490004101) (lf 1026926277217255488) (lf 13490004101) (lf 13490004101)) (node (lf 26391299260428) (lf 954868679890862144) (lf 26391299260428) (lf 26391299260428)) (node (lf 4899528713) (lf 828753600028393480) (lf 4899528713) (lf 4899528713)) (node (lf 1621361844068073544) (lf 7453376415266868084784) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 792721505079361672) (lf 1035953267681312868) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557187603) (lf 9150539935839179931724) (lf 3557187603) (lf 3557187603)) (node (lf 16040714443) (lf 828752500785184780) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 18143888236557) (lf 131948912230428) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 8486529217773582450784) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401673) (lf 7969903248337021779988) (lf 5973401673) (lf 5973401673)) (lf 3244301)) (node (node (lf 55528357404707) (lf 9150539922645040398388) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 1103512761327796256) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 909828290536620064) (lf 53332287299617) (lf 53332287299617)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 1035926877187522612) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150531) (lf 134701315129382) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179297) (lf 8191210140623480274976) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 352267) (lf 1080969472745799744) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 1080969471202082880) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166948361) (lf 7453250292487068925960) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906463915) (lf 909831590682116158) (lf 15906463915) (lf 15906463915))) (node (node (lf 5570256915) (lf 1117018061242564708) (lf 5570256915) (lf 5570256915)) (node (lf 1532083) (lf 9150611993433217990732) (lf 1532083) (lf 1532083)) (node (lf 53331750412365) (lf 7453250294686092181516) (lf 53331750412365) (lf 53331750412365)) (lf 1728691)) (node (node (lf 15944663597068) (lf 1117012562409111580) (lf 15944663597068) (lf 15944663597068)) (node (lf 846779546229620890) (lf 9150621011627589025888) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426865737) (lf 6125012669280108625942) (lf 66526426865737) (lf 66526426865737)) (lf 3211535))) (node (node (node (lf 1138823) (lf 9060401163) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 9150620987438333214772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 1103492972131467326) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 909828290805055524) (lf 15504007363) (lf 15504007363))) (node (node (lf 918813498284261508) (lf 1080973871060746312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 8265060189303468556360) (lf 4228259887) (lf 4228259887)) (node (lf 50033081294923) (lf 891787498379329544) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 1071975470918910040) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004465157) (lf 810742494416699420) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 8412724220483030745172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 7969669061156398088212) (lf 6107603027) (lf 6107603027)) (lf 17114783975)) (node (node (lf 14966595743) (lf 7379562415175108132908) (lf 14966595743) (lf 14966595743)) (node (lf 11732696719620923834398) (lf 1103463281693196296) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 52232909840411) (lf 972878684648833046) (lf 52232909840411) (lf 52232909840411)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 1116987274648551468) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8412670162993851039802) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 7453115184498247565320) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 999900283486847014) (lf 7449927719) (lf 7449927719))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1080973869248593992) (lf 16040452263) (lf 16040452263)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 999917870841004112) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214780949) (lf 900825483422728220) (lf 2214780949) (lf 2214780949)) (node (lf 16577257623) (lf 1117012562409111638) (lf 16577257623) (lf 16577257623)) (node (lf 119311307530389) (lf 7305631310497920057364) (lf 119311307530389) (lf 119311307530389)) (lf 69826908110910)) (node (node (lf 6510092321) (lf 9150566939844758159404) (lf 6510092321) (lf 6510092321)) (node (lf 4362584112) (lf 1103464382010146836) (lf 4362584112) (lf 4362584112)) (node (lf 53332690001999) (lf 7453205266386399789082) (lf 53332690001999) (lf 53332690001999)) (lf 3260715))) (node (node (node (lf 73735) (lf 102263641784378) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 7527172407557188288576) (lf 11745452195) (lf 11745452195)) (node (lf 1035941177349128326) (lf 7305604282303086018568) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584145509) (lf 909820588586516522) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288473609) (lf 1008926172627337306) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 9150611991234194735176) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 7305604284502109274124) (lf 5436465223) (lf 5436465223)) (lf 16175169712)) (node (node (lf 85231410240267290920763402) (lf 1144024264971190300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 8412724223781565628506) (lf 1531963) (lf 1531963)) (node (lf 4353854988144777773078) (lf 891813891221798932) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3293443)) (node (node (lf 3422871587) (lf 8486403092794760036404) (lf 3422871587) (lf 3422871587)) (node (lf 869298094524989600) (lf 1103492969447112726) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 140202699612367) (lf 8191093047033168429088) (lf 140202699612367) (lf 140202699612367)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 8265123228703135580212) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 1103490772168654896) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 8191246169420499304480) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 9150566950839874437184) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416009) (lf 909828288926007304) (lf 5436416009) (lf 5436416009)) (node (lf 15235375275) (lf 909834889216999492) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161191059) (lf 1080990363735162982) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 9372062994310682837068) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 101164465651724) (lf 53331750395977) (lf 53331750395977)) (lf 2007253)) (node (node (lf 2214846487) (lf 1144037459110920220) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 9372063005305799114848) (lf 12685107373) (lf 12685107373)) (node (lf 6510288969) (lf 7305631311597431685142) (lf 6510288969) (lf 6510288969)) (lf 3326223))) (node (node (node (lf 1204363) (lf 116557561364508) (lf 1204363) (lf 1204363)) (node (lf 1433767) (lf 9372062981116543303732) (lf 1433767) (lf 1433767)) (node (lf 117111478853765) (lf 134703462613062) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 7453340379872779288612) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 1117002668079775816) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 9150503904843137646664) (lf 7449468971) (lf 7449468971)) (node (lf 12175256455500821782538) (lf 909801896888844296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1957999) (lf 909831583702794302) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1116987273641295900) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416606375) (lf 9371954912317672259668) (lf 12416606375) (lf 12416606375)) (node (lf 14295916691) (lf 6272586620770541846548) (lf 14295916691) (lf 14295916691)) (lf 8121139288)) (node (node (lf 12819095703) (lf 8265042159511796252716) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 134702523547656) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066955) (lf 7453376400973216923670) (lf 122610245066955) (lf 122610245066955)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 900818890849321012) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275492) (lf 1080966172667199546) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630151028807) (lf 7453151213295266594824) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7453376409769309945894) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 123154362794070) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 8412697192288196706376) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336164282380) (lf 7231790286609372577804) (lf 42336164282380) (lf 42336164282380)) (lf 9372026984762097385646)) (node (node (lf 5972959255) (lf 1035933474257109020) (lf 5972959255) (lf 5972959255)) (node (lf 1107986675349635222) (lf 1080987063388209238) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1098997070630109332) (lf 8191075026037589147668) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 140204310257855)) (node (node (lf 105563922088080) (lf 9150611975841031946284) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691421873) (lf 1103478675661520916) (lf 106115691421873) (lf 106115691421873)) (node (lf 52232909938767) (lf 828753601236353050) (lf 52232909938767) (lf 52232909938767)) (lf 3244337))) (node (node (node (lf 1122439) (lf 1080966174479351866) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 8265042170506912530496) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 7305631303900850290696) (lf 4899528773) (lf 4899528773)) (node (lf 7584145481) (lf 855785096081817648) (lf 7584145481) (lf 7584145481))) (node (node (lf 5436219409) (lf 1117012562409111559) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 9371981927318366765128) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 6272613637970259607564) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 120407194820755) (lf 1035944469373550620) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820293658) (lf 9150612001129799385178) (lf 34088820293658) (lf 34088820293658)) (node (lf 48934106603593) (lf 999900282278887444) (lf 48934106603593) (lf 48934106603593)) (lf 3178761)) (node (node (lf 12013838499) (lf 9150503893848021368884) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1103492969715548186) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 8191102054232423186464) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 8412724202890844700724) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 1103512762401538096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 999887084515360800) (lf 6778806307) (lf 6778806307))) (node (node (lf 42334217805837) (lf 109960491614280) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 8486529200181396406336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125705) (lf 7305766411889671651336) (lf 119310502125705) (lf 119310502125705)) (node (lf 129757540335786) (lf 1071965575314260038) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 12013756563) (lf 12013756563)) (node (lf 29140413874196) (lf 1035944469373567060) (lf 29140413874196) (lf 29140413874196)) (node (lf 62128917192777) (lf 855760900383555596) (lf 62128917192777) (lf 62128917192777)) (lf 8121147495)) (node (node (lf 4228112411) (lf 1144039658134208540) (lf 4228112411) (lf 4228112411)) (node (lf 864795044787683500) (lf 9150666049822886068324) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 136904298930389) (lf 8191075027137100775446) (lf 136904298930389) (lf 136904298930389)) (lf 3277079))) (node (node (node (lf 1597587) (lf 126453166161948) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 900822185827434554) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 134703731048522) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 828759099599880230) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 8412670170690432434248) (lf 11879702699) (lf 11879702699)) (node (lf 14698520779) (lf 972852292208951304) (lf 14698520779) (lf 14698520779)) (node (lf 110621361578709332299202606) (lf 7969885260326791331908) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087049461892) (lf 1035926877187244060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416508055) (lf 8855473099850629562452) (lf 12416508055) (lf 12416508055)) (node (lf 1744981) (lf 7453178241490100633620) (lf 1744981) (lf 1744981)) (lf 136905573990584)) (node (node (lf 1318945) (lf 954857684774584364) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 1103492968507588616) (lf 12819325103) (lf 12819325103)) (node (lf 122060489244826) (lf 8191264178321450680342) (lf 122060489244826) (lf 122060489244826)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 1026919680415924276) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 9150593969139103825978) (lf 101166882259080) (lf 101166882259080)) (node (lf 98531217821735768226848774) (lf 5903633718300100444168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 828759099868315690) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 126450683002891) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 9371927884122838220872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886822541) (lf 7969660049559096819724) (lf 130305886822541) (lf 130305886822541)) (lf 62129856716849)) (node (node (lf 5972860937) (lf 954873077803057180) (lf 5972860937) (lf 5972860937)) (node (lf 1515701) (lf 1117018059967332438) (lf 1515701) (lf 1515701)) (node (lf 52232775721043) (lf 7453232284685629177876) (lf 52232775721043) (lf 52232775721043)) (lf 140204243140798)) (node (node (lf 1008911880453079184) (lf 8412553066105004310580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 1103490770289606676) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 909828290133966874) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211583))) (node (node (node (lf 1122313) (lf 954868683179196480) (lf 1122313) (lf 1122313)) (node (lf 26391299309604) (lf 9150485886046581620800) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535120453641) (lf 8191075019440519381000) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121000009) (lf 1071957878195994672) (lf 8121000009) (lf 8121000009))) (node (node (lf 10805715081) (lf 1117015860944044039) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 954875276960628812) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 7453205258689818394636) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 981886983952621706) (lf 119852807929884) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399583387) (lf 9150666044325327929434) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 891794095449096212) (lf 66526963769431) (lf 66526963769431)) (lf 3326217)) (node (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1103490771094913056) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 8781442900588476366880) (lf 1843297) (lf 1843297)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 8855464075059188760628) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 16443179088) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876195) (lf 7453232293481722200100) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017453136398098442) (lf 1026930675532202056) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 9371981922920320254016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972888033719779464) (lf 7453367386077380771848) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941709) (lf 1071967774337515594) (lf 1941709) (lf 1941709))) (node (node (lf 29139004465171) (lf 1117024658312331376) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 8265123246295321624660) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298454544) (lf 8781559983183671934988) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7986798679)) (node (node (lf 6375858207) (lf 1144050653250650140) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 9372026979807314968678) (lf 69823350956091) (lf 69823350956091)) (node (lf 136354476007636) (lf 7453250300183650320406) (lf 136354476007636) (lf 136354476007636)) (lf 3195163))) (node (node (node (lf 872488965) (lf 136348770959388) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 8855337977568157040698) (lf 12416589991) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 1103512765085892696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 891813892429758502) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187975) (lf 1035944469373550603) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 981894675970048072) (lf 11745452199) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 5682263784414951669772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 999907975236288582) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838725143) (lf 900822184887795740) (lf 5838725143) (lf 5838725143)) (node (lf 12819259543) (lf 1008926169741606998) (lf 12819259543) (lf 12819259543)) (node (lf 48384216547348) (lf 6272613642368306118676) (lf 48384216547348) (lf 48384216547348)) (lf 16376496316)) (node (node (lf 6509830173) (lf 1116987273641639980) (lf 6509830173) (lf 6509830173)) (node (lf 17114325151) (lf 1103489670241091596) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 6272613645666841002010) (lf 1826911) (lf 1826911)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 1116991671687872519) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 9371972912422530613306) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 927851487757353094) (lf 675614716265152520) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071983720075411622) (lf 999900283755282474) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 9150593976835685220424) (lf 11879702701) (lf 11879702701)) (node (lf 1062962225558880396) (lf 6125012663782550487052) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175186156)) (node (node (lf 48380659269640) (lf 1026930672914726940) (lf 48380659269640) (lf 48380659269640)) (node (lf 2039993) (lf 1144040757645852758) (lf 2039993) (lf 2039993)) (node (lf 48934106488855) (lf 7453277320681902964756) (lf 48934106488855) (lf 48934106488855)) (lf 3187075)) (node (node (lf 2885984291) (lf 9150449850652492824628) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118384) (lf 1103473178237517846) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202833862875) (lf 7453376403172240179226) (lf 140202833862875) (lf 140202833862875)) (lf 3350935))) (node (node (node (lf 13490069641) (lf 1026926277485690944) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 9150539929242110165056) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 7305658325498614562824) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621361844068057160) (lf 909823887121399856) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 1008918473160179788) (lf 1482931) (lf 1482931)) (node (lf 14966972615) (lf 7453223273088327909388) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 15944730714125) (lf 136347495612444) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 8855464099248444571744) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901719) (lf 8191264177221939052564) (lf 8120901719) (lf 8120901719)) (lf 3260685)) (node (node (lf 55528894275619) (lf 9371900851529957670964) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901328) (lf 101165807829024) (lf 53332622901328) (lf 53332622901328)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 1080962874132316212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 1103512761730449446) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313240) (lf 7305793446681575456800) (lf 15101313240) (lf 15101313240))) (node (node (lf 614411) (lf 1080969473014235200) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 1116998268757917760) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899512329) (lf 7305703361494888349704) (lf 4899512329) (lf 4899512329)) (node (lf 16040878283) (lf 104465953325118) (lf 16040878283) (lf 16040878283))) (node (node (lf 10134659219) (lf 1144039659006836836) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 9150621000632472748108) (lf 1466531) (lf 1466531)) (node (lf 62127843434573) (lf 7010555458514021908492) (lf 62127843434573) (lf 62127843434573)) (lf 1108019663920054450)) (node (node (lf 17594132365324) (lf 1026943867054456860) (lf 17594132365324) (lf 17594132365324)) (node (lf 855786745484361882) (lf 9371981940512506298464) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 7453178242589612261398) (lf 5973385289) (lf 5973385289)) (lf 3244303))) (node (node (node (lf 1204359) (lf 94567328481308) (lf 1204359) (lf 1204359)) (node (lf 1324114368157466630) (lf 9371981916323250487348) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125907840344261) (lf 1103490773510832196) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 101166076264484) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 1117002666804314119) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8412634141893413404744) (lf 7449485359) (lf 7449485359)) (node (lf 50032947060803) (lf 7969885227341442498568) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 1071978769453793374) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 954857684640038940) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 8486511196778003169364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 8191029990041315360788) (lf 6107619411) (lf 6107619411)) (lf 2089207)) (node (node (lf 10671579287) (lf 8043645201829859950636) (lf 10671579287) (lf 10671579287)) (node (lf 11732696719070832476190) (lf 1103464381204840456) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 51683154083914) (lf 999900282413105174) (lf 51683154083914) (lf 51683154083914)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 9150539925943575281722) (lf 12416491657) (lf 12416491657)) (node (lf 43435608825923) (lf 5903624711100845686792) (lf 43435608825923) (lf 43435608825923)) (node (lf 7986798631) (lf 1071957877524906022) (lf 7986798631) (lf 7986798631))) (node (node (lf 1433739) (lf 1144030862645379156) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1117002666804428872) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 6493920523659648335884) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 1543675913) (lf 105558888153116) (lf 1543675913) (lf 1543675913)) (node (lf 855785096216887446) (lf 1144034160575987798) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 117112149942421) (lf 7453205263087864905748) (lf 117112149942421) (lf 117112149942421)) (lf 69826907979838)) (node (node (lf 87046201075363972919820304) (lf 8412724198492798189612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584096) (lf 1103469879568367636) (lf 4362584096) (lf 4362584096)) (node (lf 69825498701911) (lf 7969714100451206758426) (lf 69825498701911) (lf 69825498701911)) (lf 3309867))) (node (node (node (lf 188423) (lf 1026922978950807610) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 7822320312737077985344) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 7453178234893030866952) (lf 1646665) (lf 1646665)) (node (lf 8121016421) (lf 7969903260431649685546) (lf 8121016421) (lf 8121016421))) (node (node (lf 5435957257) (lf 1026940571136852058) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 9371972920119112007752) (lf 16174686381) (lf 16174686381)) (node (lf 6376005711) (lf 7453178237092054122508) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 85232590831888008332066826) (lf 1117004865827602460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 8486511200076538052698) (lf 34638576115739) (lf 34638576115739)) (node (lf 4353854987594686316566) (lf 909828289731313684) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3318163)) (node (node (lf 6644097059) (lf 8855337974269622157364) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 134700241387542) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 828753601639006240) (lf 140202699612319) (lf 140202699612319)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 8855419039062914973748) (lf 15369281699) (lf 15369281699)) (node (lf 46734412128261) (lf 1103492971191943216) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101264032) (lf 909815091028377632) (lf 15101264032) (lf 15101264032))) (node (node (lf 1663115) (lf 1144019867529101376) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 8412724209487914467392) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286921) (lf 101164197216264) (lf 5973286921) (lf 5973286921)) (node (lf 130857723248842) (lf 909835988728627270) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 981901273039814740) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 972878683977744396) (lf 62127843418185) (lf 62127843418185)) (lf 2007221)) (node (node (lf 4228128799) (lf 1035953265466703900) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 8855473108646722584676) (lf 12953559221) (lf 12953559221)) (node (lf 8120967257) (lf 7453205264187376533526) (lf 8120967257) (lf 8120967257)) (lf 3195157))) (node (node (node (lf 1335435) (lf 9328836636) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 7379562422871689527354) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 1103500669249847366) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 909817290051633188) (lf 6778560549) (lf 6778560549))) (node (node (lf 647185) (lf 1144024265575612488) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 954873077937373256) (lf 4228243495) (lf 4228243495)) (node (lf 12175256455500754599946) (lf 7969903241739952013320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574823) (lf 7969903271426765963326) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 98966046916740) (lf 900818886352863260) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416606359) (lf 8486529211176512684116) (lf 12416606359) (lf 12416606359)) (node (lf 14698569923) (lf 828747003763834900) (lf 14698569923) (lf 14698569923)) (lf 136905708437720)) (node (node (lf 14966579351) (lf 9150485875051465343020) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 1103486371437723656) (lf 12953575583) (lf 12953575583)) (node (lf 122610245066907) (lf 891795194960723990) (lf 122610245066907) (lf 122610245066907)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 918833289358835764) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 1116994970223034426) (lf 96768164659336) (lf 96768164659336)) (node (lf 56630687899719) (lf 666607517010395144) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 909818389563260966) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 125353386082390) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 8486484168583169130568) (lf 35737416605713) (lf 35737416605713)) (node (lf 43985633050636) (lf 7305577262904345001996) (lf 43985633050636) (lf 43985633050636)) (lf 1974385)) (node (node (lf 5972877321) (lf 1116998268757737500) (lf 5972877321) (lf 5972877321)) (node (lf 1107989974287171734) (lf 1117015860944044118) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9002984002601856041108) (lf 828752501322055700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140203773386943)) (node (node (lf 123156108132496) (lf 9150620983040286703660) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691421857) (lf 134702523645972) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451415) (lf 7453232287984164061210) (lf 69825364451415) (lf 69825364451415)) (lf 3309873))) (node (node (node (lf 1237127) (lf 1116994971229945914) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 8412616123096857378880) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 7453205256490795139080) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016393) (lf 909828291610361904) (lf 8121016393) (lf 8121016393))) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 9150666034429723279432) (lf 16174817457) (lf 16174817457)) (node (lf 7449731147) (lf 828750301761896460) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 120409073868947) (lf 1080980466318344220) (lf 120409073868947) (lf 120409073868947)) (node (lf 32438948806682) (lf 9371972930014716657754) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426882133) (lf 1071957876316946452) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 15235063971) (lf 954862082821095476) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1103472079396962336) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 7453250305681208459296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293511)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 9150593965840568942644) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 134703329247300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024067) (lf 1071944679627030560) (lf 6913024067) (lf 6913024067))) (node (node (lf 80999653353768227677749252) (lf 981894679258415176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 8855464081656258527296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 7453340364479616499720) (lf 119310502109321) (lf 119310502109321)) (node (lf 130857051963562) (lf 111063023091786) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14161240211) (lf 1144040758518464614) (lf 14161240211) (lf 14161240211)) (node (lf 3557064724) (lf 1080980466318360660) (lf 3557064724) (lf 3557064724)) (node (lf 101553310987325458780586000) (lf 909804095912099852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147479)) (node (node (lf 6375596059) (lf 1117019159478976540) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 9372026978707803340900) (lf 1564735) (lf 1564735)) (node (lf 136903762026697) (lf 7453223278585886048278) (lf 136903762026697) (lf 136903762026697)) (lf 3293463))) (node (node (node (lf 1597603) (lf 131950724382748) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 8043681238323460374586) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182341) (lf 134704670638160) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260036) (lf 7453277330577507614758) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647215) (lf 116557292945492) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8486457146985404858440) (lf 11879702695) (lf 11879702695)) (node (lf 13893198019) (lf 999873890375827464) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 972885277557784644) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954862087049461892) (lf 1080962874132037660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577405095) (lf 9150621005030519259220) (lf 16577405095) (lf 16577405095)) (node (lf 46734814781461) (lf 7969687075554907602964) (lf 46734814781461) (lf 46734814781461)) (lf 2007277)) (node (node (lf 35736342749213) (lf 9150539918246993887276) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 134699301863432) (lf 12819325087) (lf 12819325087)) (node (lf 122060489179290) (lf 8781559988681230073878) (lf 122060489179290) (lf 122060489179290)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 1035926877187244043) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8486529196882861523002) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 828744803935240200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 7453277332776530870314) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581133446) (lf 131950455947350) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 8412724213885960978504) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 129756131049668) (lf 8191020978444014092300) (lf 129756131049668) (lf 129756131049668)) (lf 7583965233)) (node (node (lf 5972959241) (lf 109956934729756) (lf 5972959241) (lf 5972959241)) (node (lf 16711622837) (lf 1144039658134208598) (lf 16711622837) (lf 16711622837)) (node (lf 52232775721031) (lf 828755799856988180) (lf 52232775721031) (lf 52232775721031)) (lf 140203706269886)) (node (node (lf 123158188531856) (lf 9150422829054728552500) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115557171361) (lf 134700107169812) (lf 106115557171361) (lf 106115557171361)) (node (lf 105785658228184424664121374) (lf 972878684917268506) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244351))) (node (node (node (lf 9740205138888510980100) (lf 105562176667712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26391299309580) (lf 9371846814931498893376) (lf 26391299309580) (lf 26391299309580)) (node (lf 5973286983) (lf 6493992579054663139336) (lf 5973286983) (lf 5973286983)) (node (lf 8121098313) (lf 7305766433879904206896) (lf 8121098313) (lf 8121098313))) (node (node (lf 11879456905) (lf 1117015861950873696) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8265096220299510841420) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 7969714092754625363980) (lf 13893198023) (lf 13893198023)) (lf 2007251)) (node (node (lf 8043618172539877081226) (lf 123151745466396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 9372026973210245202010) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288983) (lf 8191246162823429537812) (lf 6510288983) (lf 6510288983)) (lf 3178765)) (node (node (lf 8338730055520019054755) (lf 8486457135990288580660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 134700912476192) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 882806692772347936) (lf 53332690018385) (lf 53332690018385)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 9150611980239078457396) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 134704671424600) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 828755800930730020) (lf 15369789635) (lf 15369789635))) (node (node (lf 112709673787525) (lf 1035937874518523976) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 9150666030031676768320) (lf 1433647) (lf 1433647)) (node (lf 118760746303624) (lf 882780299124572168) (lf 118760746303624) (lf 118760746303624)) (node (lf 1941677) (lf 118759604551760) (lf 1941677) (lf 1941677))) (node (node (lf 3557007381) (lf 1144050653250650119) (lf 3557007381) (lf 3557007381)) (node (lf 103915996881045) (lf 8855419056655101018196) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901350691461164236816) (lf 828744804740546580) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114800375)) (node (node (lf 10805829787) (lf 7822230229749414133804) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956079) (lf 9372063008604333998182) (lf 69823350956079) (lf 69823350956079)) (node (lf 136354006204616) (lf 7453277321781414592534) (lf 136354006204616) (lf 136354006204616)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 864785695515344940) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 9150485882748046737466) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 5460866824533992112136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 909828290939273254) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302673) (lf 1080980468130512980) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1008916274136924232) (lf 12819226795) (lf 12819226795)) (node (lf 1679437) (lf 5903624713299868942348) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1071965570347958342) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777031044682629126) (lf 981886979388424220) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819161239) (lf 1026940568519524438) (lf 12819161239) (lf 12819161239)) (node (lf 46734747664404) (lf 828750302298767380) (lf 46734747664404) (lf 46734747664404)) (lf 2089087)) (node (node (lf 35736342732817) (lf 8265123224305089069100) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588751483038) (lf 1103490769752735756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690034775) (lf 828750302701420570) (lf 53332690034775) (lf 53332690034775)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 1116991672695062580) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 9150620990736868098106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8486430125394151096454) (lf 7969669054559328321544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 7453340383171314171946) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473613) (lf 136348770959446) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 9371954905720602493000) (lf 12953460911) (lf 12953460911)) (node (lf 129756131000460) (lf 6272586616372495335436) (lf 129756131000460) (lf 129756131000460)) (lf 132507124990128)) (node (node (lf 1269787) (lf 1035937872303685660) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1117024657037197398) (lf 12953526453) (lf 12953526453)) (node (lf 47834326425623) (lf 7969786154746709934100) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 3422855203) (lf 7822320306140008218676) (lf 3422855203) (lf 3422855203)) (node (lf 869299194305118368) (lf 134702523662358) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025195679) (lf 909811792493494298) (lf 123710025195679) (lf 123710025195679)) (lf 3178821))) (node (node (node (lf 900799099506311300) (lf 1035933476472012864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 9371900858127027437632) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416069) (lf 7453232278088559411208) (lf 5436416069) (lf 5436416069)) (node (lf 16040960227) (lf 7969903263730184568880) (lf 16040960227) (lf 16040960227))) (node (node (lf 1543675923) (lf 1035953267949748324) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1117004865827684428) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 828753600296828940) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 18143888187405) (lf 1008926169741606940) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 9150612004428334268512) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287332425) (lf 8781559987581718446100) (lf 53332287332425) (lf 53332287332425)) (lf 3293453)) (node (node (lf 29140078338053) (lf 981883680853770292) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 134702523793446) (lf 15235375299) (lf 15235375299)) (node (lf 53332622901280) (lf 972878685319921696) (lf 53332622901280) (lf 53332622901280)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 1116991671688151092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 1103492970789290026) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958062240) (lf 8191237162221244547104) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1155211) (lf 1116998269764829248) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 8486484164185122619456) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973352521) (lf 7453277314084833198088) (lf 5973352521) (lf 5973352521)) (node (lf 16040878251) (lf 972881985465417790) (lf 16040878251) (lf 16040878251))) (node (node (lf 10403094675) (lf 1080990363466727526) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 9371981929517390020684) (lf 1466515) (lf 1466515)) (node (lf 62127843434569) (lf 7453277316283856453644) (lf 62127843434569) (lf 62127843434569)) (lf 2040053)) (node (node (lf 1302559) (lf 1035951066443415580) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 9150666047623862812768) (lf 12953559227) (lf 12953559227)) (node (lf 8120901717) (lf 6125039690877872898070) (lf 8120901717) (lf 8120901717)) (lf 3260687))) (node (node (node (lf 1335431) (lf 98965375057948) (lf 1335431) (lf 1335431)) (node (lf 1324114368627269638) (lf 9150666023434607001652) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713432342661) (lf 134703328395332) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859779) (lf 972878685588357156) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401546) (lf 1117002667811340360) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154468903) (lf 8486421118188385828936) (lf 3154468903) (lf 3154468903)) (node (lf 99739700883462732043010058) (lf 8191246156226359771144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 7453367415764194721854) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840616371454885892) (lf 981879282806915100) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424645268) (lf 8855446078252865290324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698586323) (lf 5903651739295679725588) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 12819095707) (lf 9150449846254446313516) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1103472077786349576) (lf 12953575611) (lf 12953575611)) (node (lf 51683154083866) (lf 7453340372176197894166) (lf 51683154083866) (lf 51683154083866)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 837768495797583924) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 981886979388653626) (lf 12416589961) (lf 12416589961)) (node (lf 56629748359235) (lf 828743704423596040) (lf 56629748359235) (lf 56629748359235)) (node (lf 6912794663) (lf 7453340380972290916390) (lf 6912794663) (lf 6912794663))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1144024264971305032) (lf 1450033) (lf 1450033)) (node (lf 43985633099844) (lf 828743704692031500) (lf 43985633099844) (lf 43985633099844)) (lf 17114718415)) (node (node (lf 5972877333) (lf 981890277923356700) (lf 5972877333) (lf 5972877333)) (node (lf 1107989974287270054) (lf 1026943867054456918) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311307415701) (lf 720657309608706068) (lf 119311307415701) (lf 119311307415701)) (lf 140204310388959)) (node (node (lf 123708011454623) (lf 9150593961442522431532) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738289045536) (lf 1103472078591655956) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690001951) (lf 8191075029336124031002) (lf 53332690001951) (lf 53332690001951)) (lf 3178801))) (node (node (node (lf 319495) (lf 1035930175722176523) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 900825484362317888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453701) (lf 6051252706886319079432) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040457) (lf 8191264189316566958122) (lf 6913040457) (lf 6913040457))) (node (node (lf 3288604689) (lf 1035947767908483083) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8855473093253559795784) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 7969687071156861091852) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 85232590957989897477251082) (lf 981901273039798300) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8855446081551400173658) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 101165002522644) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 11208532131) (lf 9150485879449511854132) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1103500666028621846) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 7305658338692754096160) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 9150566944242804670516) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150469) (lf 134701986218032) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 8191264183819008819232) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 954873081494143048) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 9150593972437638709312) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 972878683709308936) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857723248810) (lf 108863999836230) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12013723795) (lf 1117019159478976523) (lf 12013723795) (lf 12013723795)) (node (lf 3557179428) (lf 1008922871206690900) (lf 3557179428) (lf 3557179428)) (node (lf 62128917192781) (lf 999900281742016524) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 6375612447) (lf 1080989262411497500) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 9150621013826612281444) (lf 12953559213) (lf 12953559213)) (node (lf 8120901705) (lf 720658409120333846) (lf 8120901705) (lf 8120901705)) (lf 3162391))) (node (node (node (lf 1597579) (lf 125353654517788) (lf 1597579) (lf 1597579)) (node (lf 1892519) (lf 9150449853951027707962) (lf 1892519) (lf 1892519)) (node (lf 125908377247941) (lf 1103503967784779846) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531914428452) (lf 828755801064947750) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 385035) (lf 1035940071326973963) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8043735289215570313288) (lf 7449468967) (lf 7449468967)) (node (lf 13893214411) (lf 8191264170624869285896) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143398363182) (lf 8191264200311683235902) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 116558232961156) (lf 981883680853491740) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819308711) (lf 8855464092651374805076) (lf 12819308711) (lf 12819308711)) (node (lf 14698569875) (lf 7010456383720266088468) (lf 14698569875) (lf 14698569875)) (lf 136905708437688)) (node (node (lf 14966841503) (lf 918828887755554860) (lf 14966841503) (lf 14966841503)) (node (lf 17114341567) (lf 1103489669972656136) (lf 17114341567) (lf 17114341567)) (node (lf 122610245001371) (lf 8191246163922941165590) (lf 122610245001371) (lf 122610245001371)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 954862086377865268) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 9150566947541339553850) (lf 101166211170440) (lf 101166211170440)) (node (lf 98530627489893313900199942) (lf 7969660047360073564168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 7969903258232626429990) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 125353654517846) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 8855419050058031251528) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871749) (lf 7453151215494289850380) (lf 130305886871749) (lf 130305886871749)) (lf 7584211025)) (node (node (lf 2214764553) (lf 1144019866924613660) (lf 2214764553) (lf 2214764553)) (node (lf 1107989973884518550) (lf 1035953265466703958) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098995421161226388) (lf 7453223277486374420500) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204243271902)) (node (node (lf 123158188531870) (lf 9150666019036560490540) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691389105) (lf 1103486372243030036) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 7453250302382673575962) (lf 69825364451407) (lf 69825364451407)) (lf 3326257))) (node (node (node (lf 1368199) (lf 1116994971498381370) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 8486403099391829803072) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 720650712538939400) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121098341) (lf 101166881570864) (lf 8121098341) (lf 8121098341))) (node (node (lf 10805715085) (lf 1035951066443415563) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 9372026963314640552008) (lf 16174686353) (lf 16174686353)) (node (lf 6375989319) (lf 7010483400919983849484) (lf 6375989319) (lf 6375989319)) (lf 64877763379250)) (node (node (lf 837756402512576650) (lf 1117009263874179100) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 9150621008329054142554) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973401685) (lf 7453340371076686266388) (lf 5973401685) (lf 5973401685)) (lf 3227913)) (node (node (lf 11476983971) (lf 8043735278220454035508) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 134702523744288) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621381278) (lf 7453277327278972731424) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 9371954894725486215220) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943860034904068) (lf 134703463465030) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913024035) (lf 8191327234213792120864) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 9150611986836148224064) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118760746303684) (lf 8191210127429340741640) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974509) (lf 972888582535184458) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 1117024657037197319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1117009263874195540) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 7969903243938975268876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523800679)) (node (node (lf 4228112407) (lf 1144040757645852700) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 9372063007504822370404) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930377) (lf 828753600967917590) (lf 136904298930377) (lf 136904298930377)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 136348502523932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8412616119798322495546) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172896167502018) (lf 134706147213392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260004) (lf 855785095410728998) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044590002182) (lf 116557561380948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8855392028460266979400) (lf 12819243183) (lf 12819243183)) (node (lf 14698537163) (lf 8191327221019652587528) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 909835981749305414) (lf 16175194343) (lf 16175194343))) (node (node (lf 116560313360516) (lf 1116991671687872540) (lf 116560313360516) (lf 116560313360516)) (node (lf 16577405079) (lf 9150666041026793046100) (lf 16577405079) (lf 16577405079)) (node (lf 48933972254741) (lf 6051252713483388846100) (lf 48933972254741) (lf 48933972254741)) (lf 2007229)) (node (node (lf 53330676293663) (lf 1026915279752052780) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 1103500665089097736) (lf 17114325179) (lf 17114325179)) (node (lf 120410617757850) (lf 8191327228716233981974) (lf 120410617757850) (lf 120410617757850)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 1035926879670681652) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 8855464078357723643962) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007083520195) (lf 7305586267904576503816) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 909828291207708714) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187857) (lf 131950724382806) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 8486511190180933402696) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 112713499443340) (lf 8781316788803793485836) (lf 112713499443340) (lf 112713499443340)) (lf 62129789599792)) (node (node (lf 48380659286036) (lf 981894675969933340) (lf 48380659286036) (lf 48380659286036)) (node (lf 1581241) (lf 1080990361923141718) (lf 1581241) (lf 1581241)) (node (lf 65427317923927) (lf 7453250299084138692628) (lf 65427317923927) (lf 65427317923927)) (lf 1148553160883421374)) (node (node (lf 1335331) (lf 7379562419573154644020) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 1103500665894404116) (lf 106115557105825) (lf 106115557105825)) (node (lf 105785658228184424395685918) (lf 7453340374375221149722) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277119))) (node (node (node (lf 9731907717) (lf 981890281211904064) (lf 9731907717) (lf 9731907717)) (node (lf 24741830492172) (lf 9150503900445091135552) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933166964745) (lf 7453223270889304653832) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445350457416) (lf 7453340386469849055280) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 11879587985) (lf 1117015862219309152) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 8855392030659290234956) (lf 3557187619) (lf 3557187619)) (node (lf 14966972619) (lf 8191075021639542636556) (lf 14966972619) (lf 14966972619)) (lf 2007219)) (node (node (lf 18143888236565) (lf 125351037157404) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 9372063002007264231514) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 909808493958610964) (lf 66526426882121) (lf 66526426882121)) (lf 3195149)) (node (node (lf 1351717) (lf 8855392017465150701620) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1103500666699710496) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 891813892027105312) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9371972909123995729972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 134705074077790) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 7453250307880231714852) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 1035937874786959432) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 9372062987713613070400) (lf 3288719403) (lf 3288719403)) (node (lf 118760746287240) (lf 7969876220142187741192) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175177957) (lf 130854232637520) (lf 16175177957) (lf 16175177957))) (node (node (lf 5704491029) (lf 1144050653854679160) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759972) (lf 9150566961834990714964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 7453160227091591118868) (lf 1728595) (lf 1728595)) (lf 16712130791)) (node (node (lf 10805829783) (lf 9150395803058917769260) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956063) (lf 9372063014101892137072) (lf 69823350956063) (lf 69823350956063)) (node (lf 136354476007624) (lf 891813891356016662) (lf 136354476007624) (lf 136354476007624)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 954857688331354156) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 8855355991966666555450) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172895966150788) (lf 6051162634893771505672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 101166210482214) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 1117009263874179079) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1026930672914841672) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921925) (lf 6051198665889813790732) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 8781650087062056714310) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 1026922976333217820) (lf 10671546515) (lf 10671546515)) (node (lf 16577454247) (lf 1035947767908483158) (lf 16577454247) (lf 16577454247)) (node (lf 48384216432660) (lf 7010483405318030360596) (lf 48384216432660) (lf 48384216432660)) (lf 69826438225983)) (node (node (lf 53330676293661) (lf 8412697176895033917484) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 134699570298892) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 7010483408616565243930) (lf 53332690034767) (lf 53332690034767)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 9150666026733141884986) (lf 11611234467) (lf 11611234467)) (node (lf 1035937878814244998) (lf 8191029983444245594120) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720617126) (lf 7453367404769078444074) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5435957261) (lf 139647037456470) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 8486529204579442917448) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 828747003226963980) (lf 1695823) (lf 1695823)) (lf 132507124990128)) (node (node (lf 50029859676187) (lf 1080973869248479260) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 1144046255204073558) (lf 16711622837) (lf 16711622837)) (node (lf 52232641372183) (lf 855785094202769428) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 6644080675) (lf 900818887292551220) (lf 6644080675) (lf 6644080675)) (node (lf 869299194305052832) (lf 1103489670912180246) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 140202833862863) (lf 8191264180520473935898) (lf 140202833862863) (lf 140202833862863)) (lf 3195205))) (node (node (node (lf 106507) (lf 1035933474257109003) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 981890277923536960) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120437257) (lf 747672310303211528) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960203) (lf 8191264192615101841456) (lf 16040960203) (lf 16040960203))) (node (node (lf 1812111379) (lf 1080989263955099748) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 9150566957436944203852) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 7453232280287582666764) (lf 16040845519) (lf 16040845519)) (lf 1859795)) (node (node (lf 17594132414484) (lf 1026940568519524380) (lf 17594132414484) (lf 17594132414484)) (node (lf 855787295844221082) (lf 9371972933313251541088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769429) (lf 972858889278717972) (lf 66526963769429) (lf 66526963769429)) (lf 3326221)) (node (node (lf 55528894341157) (lf 1008905279020646452) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1103490771497566246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332622835744) (lf 999900283084193824) (lf 53332622835744) (lf 53332622835744)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p33402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e840b181791bd203cc16983bf0396068c728900d1c991da6151902d0f6a395c3b480eb1cc53d4635484d48ed33d443d8881d0f8e03b43b4826905aa1b547314f5180ce09147f58e1e8f6b0a8c81981e10106019c7a887b510361f0412c826b206b37241228dd2a067078404182a306ce09743e0881b0f6a019c1518f50a05b3734816903181d63932816ce3106ce40b2817c2451c7940b607682a30ed21e14134902b8f7e207c3e482d520531b547265027806a00cc10f8f1b0269408604090208f0b020c043825d04b6076c13487851c351e7e080819301c6018c1b3808305461e7c0b485cf1ca205246f480ef029a409472745cf8b963dbc09e85cf0f2a1f641d245cb8b9a172c3eb479f81061e7c40a87c304b605240a282691bd23e4c6a950258346180c0e650238c06073a231c07108c540860b48fa79f4e097280fc603034617ba7e5cf030bdd3e9e7d3879e8fb3201c3ec47d5855a019c0c98fcb0faa3d4280ec2ad03260d9c7a883a50fab1ed440d87d48fef1f6c3fb4799903a1e62111c81b103e1eb43da87c9040a088c80dc66305a94066019843ea02f067c06a4f8b9f16097280ac4650a35404e27d8660a02318b45c6500f80ce088a806c0eb09ca02da3c3c787016d1d860338760a017091c1ee50099eda0262803c2dd01a9401616f80d4a0071b4c28b50018fca1daa7ffc3eb09593ff61538f509ff71f9c3f9c81f0fe53fe604582b301a93fde07880d48f03018c05b8781103a1dac03a80071ea53fd607b81cc9fe70f640e54ff180de0ad406a4fef88fe14527f4c19301023fa27f6c3c112853fae0ec82209fd304047b74fe7807602627f2c4e100c60fac23984509fc7038c27786471fa93f863fc85169fbf13947b3478b8f1602da7eec73f07493f6e05b8781103a1dac03a4fd98bee3b7a7ebc76f0ff93f5623c87e980c61fa23ebc0b70f0e20543eb83a49fa7157c7b74fd18f0202da7e7c36707493d4e7a982229f9b0e541a74ef380b63bca7e5c36707413f263b787ca9f8f0f0416b4fc58bee146a7e1c73f07453f0640a87d69ebf005c05b8f5f0eb93efe40387c49f7b06ac1a34fbb820a3ee603681ad02811f8640d87e08fdf1f6c3f74fb78fb2201c3d04f6d9eda02da7dac783016d3d861b380b71ec2058a76fc0b70a363b7c3c04fb385721b6a7d8c76f0ef1095e1b382569f5f14942de85a69f5b069c7d5c2b707793ea61cd83c29f4f20543e14fa590061f6c3bf4fa38f8a201c3be4fa1810e03c414387849f3f1e2405b4f0985ea0c423dec7bd1e120b4a1b6c2f506d93e761ab83da9f3708d41a34f9984760d3a7cbc7190b8a1d127cac237069d3e4e0778f6a9f2303b43b44f4b817a030c7a54f8f87a203cc0e54f8d84b23e2e05b8f5f0f7d3e2640e87bc9f0f206c3da476f90361dba7b7c065016e3dbc09e4f8585ea0c3a7b8c7bf1ee20b527c1c04f1e011dde40f87769e9b3d3416a478580ae02823b0c0b70f0a1d843da82269eef020c03381e11eee09643d98f81903e1efa7bfc0671eed3db63c0881d0ee91da6043804d01411d963f780b70ed21e2a3adc7b10f721d6c3b2876b0fda3db27bec785016d1fa605b87810f0a1d6c3b0876b0fd23db67b680749ef7206c3f44f798f72201c3f64f7783c2088a7bac0d5005605027b9c09505a61ddc7b8c81f0f911e4640d87909edf1e4440d87848f9b1d943e64f6d801211427b5c0871e951e3e40e878e9ed320543cf4f67816e1e143b087b51ea13d960338f579eae02da7adcf5b0f613d8e40e87b08f37207c3cd47e5903a1f927b0c79b1ebf207c3c14f5d87a60ef27abcf570f1105ce04481728f271e4c40a87b69eb720743b5478d903e1e327acc7190e853d5e1108f558eca1ee27a9c7b9016e1d943c44175811205d27a8c1e1044105d608681749e9f0b4c7a6c0b70f8e20743c04f4b80aa02827a4c7170e853d1e27d85f09e8b1c443a14f4385da1b8a7a0c6bf0ea13cfe38584230a913cf60dd85fc9e7705840bf4f398e221d12796c70d1e593cde16383c29e6b148429d4f338e421cbe38383590e5d3cc62b385fc9e5f1c6c22685609e5b0bec1904f2b8e2e1d12794c7070e5d3c9e77b80369e4b070c1e24f238a4a169a790c1bf07893c7e38e87508e5b1c1c3964f1d857a099a0e0c2d103820f2278dc6a5085e135278cc69b0966135278bc7090a913c5629085389e270074019843884ff07a413f82669e230c5c084812c9db70fd476d4f0f820a04b2786cf0d196611c46524f0d890e11d46514f0b8f623c2640e87c69e0f0e2c1c147d1903a1f42782c38f0e753c0e06080d10399116e038845a9e0301ac079807c9dff1fac77ec8150f253bee1c482fd063d3be606380cd006d3bde0f581ed0e093bd603884f508b53bce18d812c9de303cc0cf81ca9ddf1b6c37182b91ddb13fc06a4d759b0234942ad8d749dd7068c2f44ee98b8217fa773c0f3033e0732772c0f300d6125403e4ee3863604da0eac105025d073e0ea80bd039d1cce2cb87329dc31c1c3994edf903a1fe276ec2b90d953b6e04684f5097517ae38682190c79179e2f580d10bcd3b660f782669daf1bd4354873a9dab1c54769c57b0e553b4608a8170964f3b44593856d16953b462b9857f16293b3e294852b006d3b3639586e7061d3b2e2de8ec98a4a1692763c2cf04e53b1628685131601) (ReplayFast.packedGroup 6 0x49a225c44b00e9308e0bd87bf1aad1e263c480dd0542076413882211ec61f1c16983bf1de102de72e83451b3602040c980b7190600ec06e82a1028a05346ab8e651846089c3b08f551fa61dc403a84650b32151c2428e5e9847037415081930102040405b8c83028a355c01d844903b2387c0a68e650c7e0d5c6114f4b88ca1182611cef3039e20540198fd30b22180c22f8f6f1cce157c730444980ce08843db8f551dfa1dc47cf813d09be01d43b1846508920f947a540b78542091405b8e1e8f7f0414779444584b607841508359088a3394136876984b21f047c38ffc888b0784150878304ba09641b3826d1a210d6612d8e770ed2096c6118dcf1cba320c040819306b237b40a78d570292366c082805501c6301c150808700ce05547328e571f72399c222822103b2387c7f78fc71cc111167aa90371f3d0d6615080e30f7e067c0778e5d0326020460380671d5a355c07f803d088a076470f81531cae39947f382270ec23d547e9877103a601d41ac84650b3d3f9e02b819f01de038c7f38f7d1f3e1e2c3b787cd100601d43358f4d05ae09a41df80a503a612f42f985191cc53f9e0cf8fd306ae074a7e9c603206e399a225c4df0c7e119422584611cc1191629186450ddd1116603819f1d5a355c01e80e30542019c11087b31eaa1dc47cf84df00ea1d7423283e5088a3d2e22d8e609d5b015481e47bf81de39740c98081180e0d146cd8101028a05346ab8e6500aa409481e8e6701a21efc0198307069e1c9c2318e6109de3f4a611c25b05421da4033808303c23f9c7a58c951bae380407181490312053c7fe8da71ade1ecc7aa8f811f3e09641358e2b020a0154611808702aa3ab47dc8eaf09de3aa47418fef820a01b419b832d063604cc2a187051dee0fe401b4fe984ba3e043e94f4b83c20a847fe87b31f02097412c836704d231946e1814f029234cc6c281051e9605027f3c1e1054203bc7f48ffd0f663e0412c826904d63f9c7154fe981de07841508ffd0f663e0412e825906ce09a41358dc91fcf015c0504fe381fe1ec23b4c25b0ed239de73b8dd11caa3de615487a186ce07843cfc25d0f071f041a6cf8704410d161a286fd06991da63c187691cb91e167bc84508f07096c15081e11ffa1ecc7c0825d04b209ac3c1836720691e0e04187a084b737347238e311c6a0d9c154878519fe09b406e825b0f821f0c7c08fbf0ede3f043e4877d208a0efc1e08de90f0631f401d88191c9a0b5428680748f073bc43c147859b9a391c0c98e3105520d9c71a80871fce31f43cf8d9900da1e146f483c10742053c3e98d531f020154082825d04b6075c0ed8269006e386c0548fe3063638f23c2cdcd0f3e36640cf819306ce03bc15481cb0f0a0efc3e18fc107413f9e723902d1c69173e0cd85ce8f7b0a7c3de4fe38042409a7b9c07f1ee53f4603f90089ea7019c7a94fc785423f8a3adc0690eb51ec615487b09f8b019c80e42578106095a7bbc0e51fdd3b8e2728fc4903f0a8c7e3481d810a3ffa40dc2ad1fd1206603f8fe6902f0a9c7bb481580b63b8a399c7070e6501d6031807482c702040b1422180ce088204cc07f01310966041825882cb02040b24169810205a2228c06908a1025603f809489530214254444f80d2113a22ac06908a9114e034845282cf02040b3422580ce0892113c067044d04f6032813c894f021425344ab810a12aa04bc07f012d026e03f809a84bb020c12e44ad810a12b212dc08304b51d7e40d875e9017206c40547ad90361eb2408c81d1fa11d6640e8758901f207440847f1903a1fc23edc7db103120363ed880e90131f6c40448038fb6200a3f1c7db0fc5201e4038816900b201c40647af900e1eba3efc81510091e9e40a87a68ebb207c3ae47ab903e1f7a3b3c81f0f55005e3b380168ec71d8c00b475f8ebe005a3aec75d002d1d663ac8016a08b0d9c0c982a907413ff60338ffc9f1f06847c74f1d81163c72788c05b1e2109fe045827e8977023425d40a9810e02a2052c087014918de384863686471c3419143258e1a0c92133c08b04cd3b660458ed88a971c2c2a5445d80e2117203ec06b00f9028e04380a28143021c05040a7810e029a0a0c06d028118d638486348c7b1c2431e46398e1218e231dc7090c75154638585508a9b1c2c2a645498e1615222a7c70b0a9d0c863868320864f1c34193431f8e1a0c7a398c7070e613b460448ed082e302240b8416f811205ba22fc07108bd11860388460a0871c7c3964efb8e1a3bea77ac3f51de93b960298ee48f7b1ef412c50418d4a1cea3d0c7a101d63aaa3d0c7a11d0540fe31380368f7f02f402a8087025a3d2c051831b06321efa81ec0ef010e028c05081cb207a1aa41c78292a07b03bc04380a301421aa481dc28d0e7540e61228e1ea06f139473147bf8d520a4a111c0670f82088c3df503384da3422806c0fb020a1ec47f5cfeb02f205dc6674feb99e605ec6a24fa7848a33ea3e2cdf902ee35923dcc2590f7e207c3e482d30f6b0efc0e547b18106064c1b38fa702c51e860f082a1048a38ac13582590f7e207c75587c90daa0b523c4ce1f048a395a05bc0dd00ce0764138804504421ee43d88807103a1e243be87c7016e026416a85051cc51e0e1518e311b9a366467f808303260d9c032810101ba09b412d87bf0f8a207c40387830f92)) (q (ReplayFast.packedGroup 6 0x134076806b010e01f412284651c3e1b5468c8269014a12f41a68ded0312398481b8e5f035e399a730c8111fc1397e26f84e701aa0b14734434d83b21b5407582a103420f440e985f3069934660ec82a105aa1f2c3d68f87201e191c73084911cbe012c31682048f7334646e68ddd03c203ac1228dc90daa1ee268cc0730f051e360f0878c99630b14365478d809a40cc073878c8f070a3412d80b70f06346405e80c101da32ac02a80e703120784033829f01063d5c1988c5903c20a7c27284e7195e32c43a68ffd02961ecc6568f8104b217c413585b718ee042c2a1831b0269346605b825b051a1e0c68c80e7031232ac02a808703c2019c14f80831a9f353c7cf8fbf207538b66558d4f89be139427184e7195e32846588d1b835e01c473b4d1980aa01f4122846503c23464073829f0f661eec7b18f8110061f1c12c826904d6029471684bd0daa14740e182d69a33078414f82209a2f13942778db11d6e052c2498ec08f7309ac7b8478383c20a7c3c1825904d61ee462581431c9d1ee61228d4f02863ffa19bc3ed08c50a3612d81e1010602dc1ca833701c60a34814828d066e096c05b87b9017e038c0f0829f1a2e3a54684826d007609647b887c11f7e1dbc3be80750a1a206268bc0e303c20a7c041839507a20cc481381a103c2019c0418d1519b206440a68d17207a0d8c1de8ffd1eaa3e7c27284e71a36346281ec08304ba3e047da84e52046346274cc1e10f111ee6146833704b602dc0d080e303c20a7c3dc8d0903420784033808307a20cc40e98cd90322053468b86031a2a34642728f569a371d3468d47b981c60a7c041826d0f710a3619b825b03c20a7c05b828d1d3235146fc8ffd0f663e0412c826904d63784611c31b184540ee12c903384d2028274cc1451b1a0cc46fc47b58c7e118a147c28f2075111670684e709ca38443a68e0e851b0cdc071825b03c2020c05b81a101de40cc3da80ef0342038c0f08067053e020c6b2814502a6368460c8e971c92388c02b828d2082074c2f986031d2a3a6439d819509ca0a3c2228811014a40f474550418342015c14680ef01060efc3de873b04d202943528ef302813bde77b821ea07b1fe425e8f76a06703bc0d083d1039540b63b780749fff0cc46ca4e4b8ed61e267b18220866f096c0f08083016e0e5419b8e4b19e609b406e87889c97392c07580dd1a29392e0f08083072a392c8138c429c973e3c74a90330f0b078436a8f70866f096c19b8ffe8a33191c3c28f7e866f096c19b80eb195603ac81685188ed3191c746451981d6392c1358e2c866f03bc05b81a104b60cdc5d98ead1896392463b80570ed209a40528c8b097a03bc0d083d103a632ac28c8e4f8662316228cc5f300ce0a7c0418191028e32b43018caf09ca20443fc86d50a311da60f08f710daa32aa19bc0b704b61da41228e4f04d201340778f93048a01f414f9039009a3e4c14682450342306419b503983c2020c74a8d651b4206440a38e9709263a34323903589c63d4a727c1e10f1b1e347b847698496078414f8e4f0ed140c6323902f87ce1142816c2451d2940ae34d86e2a05333cc813c26d0f114076162829589fa0352148c2950e720a42804c42309a91ed67c982690f6a1ef27ffcfff18d93dc614f8f7104b13ffe7ff8e491bc13ffe1228df89c93078414f826b1c913fbe3fc8514851b015c077828d01413f9e3a685ee9ee71a6c39d433786760c8419b8f1b80620502779c031021e0c8410f4e77858a0352727c04d01de09a405284bd04d606840f0829f07a209140e9807d0be6119471686d5069b14741a687fc9c97078414f8e498f0609623c6c6d51d291e0e0f0829f0f05096e12d8de9016e1e3463e8e3d066205246cc4cff87da10f2611c055026e04b405480311e36087a3c6c25b0f19300634e8296902b01140ed879f812a3e8c12c478d9bd2039c71e829f048a386c13581db2056096212dc0b704b633fc1ca878d1c361e7c6a9902f18fa051471e83311b311e7e71e839519fe1e3470d81a107a20cc41228d9918fa072c060814d1c9e39341228c7d19fe3bcc40a81cf0066151c2c886031c92135c22d8e5108fe1314725855f15411e3606e826d0366020c0ed8789878a1ef212dc0b704b638f2322c3f307e21c12222c057051e134c0524359832a204212dc1a118020cc47568d991aa6096c0a28c7c866f03bc0529041043d0cb63d687c084b70a7c1228e1b04d6076c81482591f021f2481882d4816f096c05b8e7683cb0d9c3cf412782f63f8a05bc35904b602dc2228e5d1cae340c6f683c11b9e05e40938e1f01ba301c15081e5190600ec0a4814f1ee6366c6ab815504d20cdc196810500b60c6c73281330a863bdc382861b043d07966818ded0782373c0bc9039024f0a8406e804504e23dca05bc25b088a373c1ac8d03016e39743c48c831cae00ec06e819301020a8403381270f663d543bb87711f3e01d40f28e1f1846025c280c5011cc5079601d80dd1eaa1dc403a8f630f8e1ecc3b3877705420764138820510320b54203850d098d049e0cf819305420884113801303ca078c0ec8e1f1846049c6ab844b820a0502093c03b01ba0204150806708963ed47be87770f1a1e6c3b7809702c6059403a81531f0a049c29184050a71112e01d80dd08961dac3b687990f1a058c0b28f850c8a) (ReplayFast.packedGroup 6 0x366605b82231b32322c05b82231b32374c05b82231b3237a270dc6b90db537a607b8de91cd240f26f4c0f7054e01347c7807d1de240e26cccd991b9b091c6324d9987b21efc07b81e100ce091c63e81ca9aa713947b24c7d830e06840d18c9520ba32ba3dfccab048e3a52111c0b71b9a088c63e80631c9e37a4070814f029238f46a98d99020a0cc47dc8e471ca21efc2728e4c87ef0fe41fb87048f7f37a40c48f8b0026076c7b08e1b1f421efa727c22318fa393c7368e3ca0bf020c1548f8b0f1600543f7844e9cdb39341118c7d016e373403183d901ee39541ec80f71c8e39b40c981db1f1613940e581a31ca13f867f08f92a0bb13947c54f6181060aa47b04f8b81060aa41b38f8aa0b73e0412e4fa785123e9c7c950599eb6403a1ebc3d70e750a261448f90a0af37e40748e94a0ab3f04822503d9d06078481e4fe3992a3f8c6255053989605dc636505181ee3952827c1791bda413607b9046a0970bec18f5049892601f2814c2471cad33ee272881099b301b40d580d48f7f3fac3df8cd902f236323dfccfb0f7e40a46844cfb99f605e46f0503da07a3422823c19f1fe539ee15c8e7aa0831a6c349503d824e359281dc6c70e9d40de62c8331191540d60bc8507048231da819c61b0c6940a60bc8df8a04f1a5c80ec6b90d21406e0c481911b193d9615381e101063d927c6c06b0106021c7c880d504d2137c7c6501787b2374a7ffc2471ba507960f28c949fcf3a0c0f087b101fe35927f0c2891f4f0a2c39d4e8b854e091c7118e8b0c5a012c1964f8f85c23e42776c06d202d3b060c981911b4d3ab60c981891c013a0606781ca9cff18443174e7d877e411273dc2f11cf31a8439d4e6d8482386a0b1c3670326058a734c3d31cab06840e54e4f81ca3932724c3030705088e1118e3c8efb06bc3be432d83b6096419682049c6b04bc09b8109063d38b63658e218c421a4a6f7c5f90a2937461f3844e9b3b1aec06a4223848e02de11180b71cd936560a0803308b502de11180b71cad356e807801508a1111e27f84469a0f0d0419d8704990f13ec23148158542190c36886ae8efb0b14776450589f611821a6c61b0d250a36310865c84b71a5c34940b78446374c12d81e1054202dc13682591f7e1df406e808300ce088c146818902f23e7c04d8e950a0a3dc205bc2231ba6088c684828d044602dc1a68c8b029e05246b28da10f7306ac225479f87da13ec22d478d8f0601ac04180671b4206ac7fe8f551f3e137c06a82c51d36139c74a478383c2020c0a58e9709261da474690351d29111e3a68cb0869b088c12d828d01da1e32111c0b7069a088c71a8e55088e37bc3c187b9190d1e0e6838e35054e37446f7817901b6141c1228e208a0f09bc40a44479caa37440408d0707a23e3c64380d900760cc46ce81910202053473e81a103c20a9c03381cf0396180c0608e7b1cfe3a64272876b1efa3d4c03a875f0c7e119422383e508ba39e2111c34d016e096c283878306623614111814918c9088e0738dcf03c20a84672826d04b209146e4804504451e0e3cf8783066205246cd4c9b85ea0da23c1c2a103c2326c01d878299370cc40a48cd88f3f039c3cf8d03190605e41228c9b008a387a68dc4c5012d326e15082451c3e076413880950ef21df43d68f870f9a081480d900e8f3f062404080e70542019c0f0879f1936346c7274c9b8f3e00e40f081890102039c0d982a100ce050c0a58d5b1886312c656826d02f22054023825918ee326c7c0831b0a8e3ed4099802b01f238b26adc1e10312020407382a100ce346e68d826d02f2011c12c8f811f6a039c13681e1054209647df877d01363dc428284c69a3739247d3479f83c2039c150878318863e9c0f082a104d6088c12c478381ce05e4136879e8a0f096c150834d016e141c6e78ce51b86078413680dd04b21f047df876f0efa3e3c632803b00ea20647b8850d1bb9141e12d82a100ce0d3405b828d1a0637b406e8f8f1906141c0408191029a3994681803b1cc61e0c68cc81118471dac606c48b00e91e0e0d084df1fa6139c2728e691fce399a283c3311b35096e12d8e30869b02dc1a68507190e1e0c6f787b982920cc46ce4783981a0cc43dc8d9d028a356a283c34d016e141c6038c830f06355c1988d9b0f7205246f647b983423ab23c1c331028a366a283c7b901de0d3405b8d1b1d021ee40778d1b04b602dc28387828f0b0fb422d45078312035c0f080671a320cc40a48db10a0e36543c2826918453ade1f684389a370a346e147b9869a02dc3dc8d1b1d03319419881491b09346e3dc825b016e1e0c68d80551a31141e14f808304d600fc12c8f710f823e043b78fb50a0e01d273bc009089d346e198818901ce0784033829f0106021c0a48db109161b547b88269014a12f473084df09c6139c2728dab1b6a346c6d94d19829e05241988d1e8f730d3405b828d17d631946e181a11d5a34cc19881451b090d3605b834d1c6a39ec043806b01da34646e880811caa0a9c0f08067009a01f42328f8f1bde06240748e7704d2029425e8f5310221ee43fc81af0a2a17dc73f4d1989ca34640d78e7e9cef0a9c0f0806704b2205c7c087b91f6a06bc2728e7e9cbf157c09e4d1989be139c06a82c51d011ee632186471d02407473c434d816e1ee47188e6301d6373c04082a100ce))) (q (q (ReplayFast.packedGroup 6 0x3462111c3311cba0ab46e781890102019c731805501e204147dc8e6701c213942fb878b1022200c3b5848b00ea145401f84bd1c3e0a1c05241e59cae40a4641822303ca301c06c8fe11a05079611190291906373c12e8d0300760cb46cd8331209e397415682411c3e076411081e50f663d543bb8771012e140403a432da052320c6e7822304ba340c01d83d901ee02040c88101065a111472a8e5c888b0ab4224432d83b2090470f425d87b203dc0408f931caa0a1c8238e5d1c3e366c76082ad03b200fc0808448844740a46418d57028a054c6cd8e651b9e03dc1ec819f03a6180c73381951cc603947e98d57007a020403383311cba0ab468c41e58102019c15681931ead040e05b82230206079407080e501b2097470643298e161cea12ecd151d2a30cc12e8db1028a3f846bb425d9bba0a9c19887a11d5507960f28103016e415c196824701d232aa0f2c1e504ba374a144c3d30395097608181e5184602dc0f28c8b04ba3e3c77841e584460a9c0f080b71b9a0974198824703c9097608180b704ba03a43df425d816e310c19482890206088c05b8be30156035c12383d918b2040472a902504b90ca614480b71886040c06b8223016e0ca47348c8b01ae308c026807d09261da2194c0ab088a141c07f83290342068c123825d854e078464a8caf06ce097481087c10f861e447e0813d0b9a0e92144c103044602dc14487c518870cb46fc47c58f8a2f8a611ce9501be34225f1cde919151f161238bb31956037c7f08c428f1b156409e4289851211142838147048e32b2283c24718b111161238c4a865b091c636432981ae3fca144ce971aca051c6d0410384460a2428381031b8637746e9814f1a6605246c283311bae06340828fb91aa6377a081c5070512088c08180b6863306ac0a041b1851a1b2a093c629207d040e15381e100ce020c08182b7024e02f40c381ab035e06c40a48db11b420cb46d983cf1f3e20447df87f904b209a417886cd09163b8a0d8c0831c1a33cc6fc8f7d0ede09046f0803f1819049e09381b10896406c18c8149065a3d9218cccf31ec906c60938fbb0206049c15381e120363d9415b84df036205246d08db117c6308c1e784e30e9a0ef46d58329070617c468883190b6e149c09841b189be406c15b8d8d088a04046fc83cf077a17c41b1878c8207049c153806701063ab408181b1035a3de47558fdf1d5d06c6093810301a23ab415381e100ce1f140d883671f1616ec12e87c10ede3e1c63e81491b62138c6d58f7f1a2e18fc020846307da36a268bc2a71efe01d431f8f4a9a2300cc084810b08c6339632686510e0931f60f082a706ce09743e18fc10f821e447068d8d09c604040a69021027a0e9438c85cf8a4a1582081c44b1d5a0a9c0f0806701061f141b38f8b02060cb408081492042173c707410383c20a9c3e2836704ba1f0c7b48ead00ce3e2c2dd87d518fa06e43d881670206169263ec1e1054e0d9c12e87c31f82137c6c6810120420e942d0873d0be11f1670081491b4d1e362d09020824f019c0f082a719ca1f1419887c51d5a31f47c58127035a1e340a78cf39c1a1394707412789be1f140368d11029e049c7068cf309ce021c0788e1105720352688c4df0f8a01b46bb878d09ce35f47dc82b900563fdc8064ce59aca053c6fc478d8f1a35da63ecd6f029e38023e2c7c51b1a053c68f47c5828a05246a24507844602dc2838ddd202e1f148288dd68f8b405c63281a31bbe13943e2819f1b091f1615380670106065c7b34507816e088c144850701ee39a43e248178db20bc23e2c8170f8a0a9c0f08067010631940c381a31ef23aac75784e51f3e3efc12c82691f263444120826f1c55319607b81ca984736c42738db4902f0a9c0f083d9102e3a0a283c0f71cd2141c3e2cf791d05141e07b83d90a0e06840e982a706621f146d88d1f007a3a6461147c5832205140a68d771af2180c7b2878d89ca35ea283c0f71ef235bc0a290471b4d0cb66d884e51b650a2611181e1016e0cb41448c6518da1e346328c8b19561f1464a82a70a0e03c463e4c7788c61262283c2a70a0e062463b8c7da06a310a63bc2a703c2019c04180871a9d141e02a805b1886141c63b47c5831207840338f8b09ca32bc3e28fbb18b11f160f082a706ce09743e18fc102021ec40dc90448f1b31b46259053028640dc7f14769854e07843b48e830f073dfc1b3905b0f650a2605b82471ba602dc111824704861f1405b822301ea1e0c12380870512013c03e82a71bf206243c642898f060a2407a804f00fa091c1218ead19ca03d40f080671d063a5460c8c7d1f1612442738e8b1d3609a473d80a499cb0a248054c7d9d063a5474684e31f151f161538d091bf2388c283c1790a0d1e0e7ff824301ea0a9c12387c5056e1e0c7f58e348f071f1415381e100ce020c0268f9100fa09a412c8f811bf206243c18f8d1f6a06ac0d78d171b651f163e28fe697d71c943a7432d816e03dc11182a703c2019c6cc832d18ca32ac63e81cb07a6325440bc3671fd239f2196c223054e02dc1218f831c8e2fac6e48fa719ca0114137832d102e18b43238dd90922376a723c0b71bd2088a71acd090a0e388a6f4cf83048603dc6f48f791cd20a9c6888e2b008a09bc19688170c5a191c75384911d5137a6123804f04860a2471a870b1f4d) (ReplayFast.packedGroup 6 0x34f40a28d888f27403c3c9813ca123316c0a18c4ca11f05246ff508d819202ec0e64c5180da01ac62f8c7302863142845c35b106134860a4814f1a414226038806f0d7e197a843c06f00da0edc181834e9b3f01c4036806b1b3e32240a48df6a10b01bc03682fb0695420e038806f2103186432e507f8e3623ba83ec06f00da0ebc1a2507b85423d4a3adc75b201d41e6181907787160dfa83ac1a5028141ce1f38469089d41c60ec82af201d41be28a906da05a1ff2835c04d01da01f2834c4fd08b9419e3108694a0cb034406081d2a0c71b0c830c6210cad4176268905b87de12ea82cc7250ea1415e2d181689fbb066c1588fdca0a701940cc8f9e87fb0ff438250518b5e3b6a827c7db0d5d411e21a805b0c7540fe0e48608a07b1c4c38a870f16ae40f45a085db207d40f6389871516ae1b9c372903d072a0edc52590470b761d3431083690b4a09542508694a08f1c3c81fc6c10e9d40f638a870f0e2640dc5ab503982ee0f2281bc6c10ea136d61c38db4a06b40d408e812112d140d6498811f13e53dd60368f74a053024c0c250218e3a1cb280ec3870e75406e35f90198e461d3a80bc725075e1d4a806c1a11bd914d637485350c5d402e25984da9fff186431a4ff7883610b401b4ff3803a40627f5c05901513886046808b1c413fa663c8e3908da38ea7f3d05900e93f8e08f8eaa9e831c8c7a04fe1871a0c7a680c2711a013f7e38e8f289fa70fac7af4fa78a1e17ea677c69719dd3e860ff8f849f1b1a4c34a86970d953dc635587429ecf34f46968179198d3d5e2bf872a9e971a847564ee38b221522760ced5119d34ae1c7808701160ba46954eaf8d66201c7cf44a5894612947af4ead811a021c26c4ceb811a02242ed85b499bb022c66e8ceb02f205ec69d4ceb99ba021c0458cc302ee33aa6ddc57f1a0520ae04680891b75209e413811f023a213a413c827024220aa755c5210ade14ea74ac1210a7536ee29385b69a571a8c14b4cdd810e022c0448cdd1b7605f46954dbf80761f0e27487c299df0234045901c99c3338474a8d3f02f633ba670cce11b7d3aa604380891b7a337c0be8d2c9b331c346cc4ea785ea0daa74dc5c10b4d22ee1c788ba9d33148c29d4d2f8d721b7a670cd2f02fa338274ac17702f2332267ac17b19e93a360f881f30e093a2e041829f1f3d3a0e32584529cfb021427588109cf70ab40cd8f7c8baf17d42eb4e7581e209f40524e6d81ee39a60d080d49ccf03dc732c1a301a9398e27e84609cbb0acc13d8e5783d2099a728c3d907a239d2727c05100f93936339866f15cd391e334866d0cca2b8271ac6ad15d938c629185a69c57130425f8cca9c470b3c1e14e1f99a6053465c4e118d2a1a6c25d4e0f81de33423dfc4e308e61efc2294e0d8b46129a700c05b02651dee7b4877b012d37e67eb85169bdb022c15e80d49bd31a6c3474de181fa040465d4ddf80be00da6eec6231bb71c9c3824dd9853e076c13582589baf13c432084509ba71b4c16b48e789ea239a6e7c3791e3937361aa87309b93024c2664dc381e202926dac3a706060df2487c5210ad214ea477c6110ddd22ee17083e290ab084418f48318e423ca209bc10702dd04c609b801d0261060e418808100fe06040d981831b6a1834477418380fe20c40408181030621540dd88ee90ab20c442a890f0b26047c45d4db59062020403f81bb030136ce390872c9b631bfc31a4dab8a4e3cfa6bdc5270a91347e34b873a91cf0fd422e44418d3e1b8a21bc4370042110242acd7b10aa22ec68f856711ce152a489c5c10bf9234e293854a90ab2154489871111a61caa6d4c2fd0705369e293854e9b430bb436e4d9b88521542645c7111915234e2b688d29b330e3439d4d8d85f60c8a6c2c42f0c7535ee08c8d7a9afb09847834d7b810201fc0c188309af3159c3024d6f8ada14ea6abc61b0d19354e2c6872a9a9f0bcc1884d338c3e00da68fc8551a2e244a68cc7390db5239e04080850a3e149c4734d178e221caa68ac2ed07c5342615e83bc9a0714ec372872a99e7187c30e8036995f149c2d848e78b52239a656c7250ea532ae38a872a9917159c3954c5983661822457c2cf04e9215642a88ef115e239c2ed808100fe20c430481b30301242625985b091f716442148548915f020404285a90a4a234a43fc3950789219e130868e90ab215462c887e90ab22bc040808311f6219c484873b071a2152484c08101061c3442ac36d10a923ee4578c8b070e0ea439d87510e0e1c2435c890f11f619bc4844c9584c20df2457c8af0d2e2422457cc950d3622ba64ac08500fe31b2645c8d30e3a243c2b98c838e1e1caa63ec2e107b531b628784c898b3020403f8831189706fc0c04c438a4616a2619c0670fda3dec7aa8f7d001e403a611c08509da2042603c08701de03525f1c73909a91f161f6848f08b51f0e1f584790f8311443dfd00100e91e860ce84488f230104071848500e91da6310868c87430a8c1e08f9f0fb20e822d6c04d0145141e0d2810d02dd140635484da889316b476844458d9e1904357434d82260bf40b7432d820e09760ce816e84471a641a641e582de05cc08a85b0820709ac0ed8f70816f02dc0818e312052320c0f28ded029e052472b8d571b360cc472e82ad01c2373c0c4808100ce088c681803b1cc604147dc8e6709ca)) (q (ReplayFast.packedGroup 6 0x345a8c1c5c50bf939260b88e48a3033c1c1be81a702e145fe0478c4aa2fb0ba4371517b825a152a896c38f225945e62e685a4a2ef06fc8a351758cde19cc4f251738e3217343a25171837618028b1c08d22c600da8b7c5c51679458e1f79162a2db0d5c1a2516b8b8a0e6c7015169820e04b2303c1cb0c110cb61968606a2cf009c4534871804e21c28b2c42322c704b42a75161834e0ef28afc1191e11457608c8310a2b7161c395515983660f128abc2c7079145562b48b52a2a71bb4187436d82c20db28a8c1251e1119863918660a25707cc895514f8afe160c56c514d884a3ffa8a5c349229306940868170a28f16f42fe5145884a443a8a1c1bf030945061c5873aa27f094413d824e961b17042e28b0ca27b0e5483b513b8b9a2d2289cc1bf0bf944de0758e609adf14846b751358ae632aa899c39b14b144c638a8a08a25f0e6c7cb512d85c20a6a6ddc1251b7544ae0f48636a25315b46555127884e1372892c1250a75448e219821d0c7544866af8d6d0e7e35aa88fc59d0c0944764cc8125166d446e3568f48a233067406a511783ee0c5288ac1250621444e0928314a2231c4c395510f842a18f2886c9610cde257a2bec57d0afe2b8a885c2150c6d20a60138828a21306fc0bf51078e3a1d4a09ac107026944160df8a9ca20715f42bf8569158944060ce81d0a1ff0b9437150fd8a7643ee3768310a1f306fc300506f81ca41ba7b0c1931ec13e2e0c98f8a9de7041477947bd81061ef26e9c0eb1ba539ee0338e7a8baf13942eb47bf81ca1efa7e7c2a91f9d111627884449a2313f46884ce78d3a339a864c045219142ce23c90b2a0af065482b478d83321e32741c4f11d0539363328e4c9a37037c68d4e6d856e39b212bc2a904ad207e073881ea1ef13a440e508d89c2423287ac1a906dd1a0e0218682a1e7067c0a05075821a41d240cc0d91031437617e90dc9aaf1a646ab427f857a09fa878c1a908913b6615d8ed8a1df192c3ad50ed89fe0afc06a50eb89f61f12874c5910c09439e0ff8276a1cb0c0c1a34eab82423aaa871c7190e81438638f872ea14b1c7c85250df875e416286ec38906f91f063e08224a1b71c0432e50d98c361a6431b4e119c221a3a86bc0e30eb53716381834a99eb0bf41c4837e8eb71f043ad4a558cde19a452a4817902e33d46e250d58e361c5438c8b9ca1a71c9c22f4f0d8ce219ac33a8b8e9ae73c3423c8d72a1a32cd42058b04a19f198c338866f15d1391e5718e4715bd43360ec82ad044116b607685aca18b013c0ea50bf8a4e16ca85cc1a9026d428e3128036a11b0fa425f84a69fbb067c07781ca9dbf012c23e862d082539465f583bc9b5b1a6c31384b10d19339e1308292996b356462382431a9932a615180eb0daa3b7a652c059014131fe2b785750af62ca2146cf050395009e036806b051a009c8518c5a98af1de43d68204804f11e40134c498a4614e2146cc57217e009c624806b194a05141468c6f00de01ac63f8647211a180c468855f19690a36038806f0e4e0a32652c143189131ee3d9822098af11c4013436f8b5e05c213fc36f04fd205e0be817719cd1ebe3d78204804f312440b802698830b3c1e44897890a42e2411c2410c6d205e038806d091605146d640fd890a3092013c07100d63124644802701fa31ac035807100da050c62b468382fa036c04b40fd80e201ac3418ca500da315c07e806f00e201ac63d806d18ae032405d90250396329c1ec8199190a328c15080eb09ca208c7b7468380d601c4036814718ad009e03580711946009c2438ca4804f01ac0388ca3112e31240368c5701fa32245d88465005200640a1813b18d6180c65390c50e76009c35486a708764332013c4e500de01c40358c7b019602ec620802705420ab41578c851ca2205c6544027a19e01bc038806b18f6032c03080270f0e3df47b48fc11f0e3ff4640826706c61a0c3408ca11952415c7ee8c6306f2324a867c07100d6020c0428c810d063282620c0cb017601c4035801901be03ac6208c85014a1a841ec82f0a18b032405d83d5039542b637f854e912f01ac0388465112e42b46524c49a18a3124866c07100d64334865d0cb1931433603590b2a19711f465150b388e242ca862c485218943261388098a18b11e462480712173122c7584c4d8d3e3ffa624d0bf21724314624847900d63132862c471189301c403590c51891431e0ec8220a18b42e485fd0c508f242fa862c07100d63c32861c1ff06293dfe1538f7ea18324641678886a17f01c46b947c98ece1f2285ec2711e9942ee1c7829aa173151c84a50878e4a421a85bcca5090a3aca85ac6e7062135ce245848d1d713126624848b1ae542ce2358c9c8cbf186431b465b8cbe1be432d4dc1819202ec0e94cf1831636e2671cce31b8205ec6784ce382fa05dc67150b18e221d02857c4b30d1942b6845859ea157076483d50898e464222854c3eb094d429e06480bb03a6425a3e0c015000e1f02852c35b1e51428e038806d00d611c462b50a18d3e18d284bc06d00d6425a84fc7190e8932de7e482d4912f225c465858b1121225e2ba8579112d317e038806d00d632dc62f855b194d427638b86ad0e81426e647814b18a9425e8499097188e01b403590998286315284bc06d212601ac6345095804a00640975093a12605240a78d1ca127) (q (ReplayFast.packedGroup 6 0x387298bce591ce209b46864c71811a31c298ac1af06fd4c4e37d92409b230acc1334d1b808e346a691c2fd064131c61f78036989f31746a48c4f0292348a62ecc7118ba053c6c84c718286051463843fb87f612ea18cc34b06320d1a95fd219168617145b44fb7817a4afa38bd0d50e2d058e07f81631f6e3f3a988c39b07894c3e1cd8a40a61b1c9c985d2fd0e094c2652985c5149943062c690c0a60f29ec1cd8a44a60b0d2c981c1110e094c0605f80bd07794bfe238848b19110c0634986bd04cd0bfe17f8301006d4bf618292fca5d301bc06592e8a5fb0c1c01b52dd8dca14e258dc50b0c012c365868b1a94f329e496e52fb8e060d1a58dcb0f0b9a2c6a97cc05d087204cc17d8644a5ef06b41a252f58212042c38252f3860e0d1a978c1a107794bbe30d910b8d3a442a976c1e11f154bae1cd911aa5d301b406483bd06894b9e3898b5aa5cb1c24971c69d1e094b7696e8a7a94f3161c53c52e189f6127253cc57b14f14b6696c85850ade2b1296fcb370ade2d7296ec56f150926ce2c3857b13654b6e532857714f14b6658b85791571373638e8dcca5af26d42b789baa5ab19943378a208e2f1c5c5ac52d3939a07fc51152d1944e19c44f352cf84a2393c12552cd8cce2e622b1c7190ac534561ae8d149ee31c447b852cba5660c7a964c7110e2a2d7a95ec40b25794b1e4e781ff144d4b162dd8604a5871fcc3fd52c18e3e1cb295fc0c10be14af62048aaaa3eb148c8fa52bb8af62d1a8e0cd17143d428e36a8f4c8c47188c85150098d4240227e6c7192381158e29285cd0ac61d1409c8fcca57310742a752b786ae473a95ac1ff25270c5418781190dd64a4c2a752b38416085c01b52b18e4e08bc31184570cb94abe5919129168d3e967d28514a55b1fc43ba52ab81d61b4c1528f4ca5530edc7a052a78d7e1b6a952c40b08122aa2551c40b08122a8a951c39522e54a862ca9020a53f15a48c4528f8b7a4a3a1aac72106aa3ca294ec5752537143c30052998b02048487e5297872a388a94ac1210629498e1679262a527100431752918942135a947c5750bf94a362e085c51681454e8a985a6a5174a2c2fe429580e20a52945c5bb10fe441a944c35f1fbd4a1e371824309314a161fb8462941328242db52838e461d42940c6ab24f949fe25084d4a1cb1c9c117835321c949f616786d6a4f716ec1ca91068b33166481052799fee18d293bc3f70cb949d62dd9106a4e704841885271a38e3b1a937c0c10bdd49b62c391e6a4d716ec8c752698b761d4a933c69f0cbd2bee2b68afaa4cb1a7c31e4af38ae62bca931c1c30791498600f80350871497e029824c9bb71c2430c8dda9d37148c74d51c5843618f2881c30906f915ae2b591030b1a31fc58b456ba4be47142b5525f961e2ca42bb8ab08ad72b6c2b58b4c942305041a24a0989ee17ba4fec9fd142216f450449fd8b8a17044fe525d9daa281292dc67513c549661bf838101160c2292bc57513754956044808b070143062bd858f15790c26184830b006d210e8608842a4a70e543a9525186fa493e3438704a49b0ea43a9524b8ae217f2871c5c521c549262b98d16a48f163468b52458e4e08bc30c8658a477147c376923aa487173487152418cba196491fc4fd08b54536352914ca47b17343a0523ba2ba153a8bcc52522f148e6352842f1ffd474616791d0a46f0c0c1db837ea46b0c0c1db837ca4670e547cb5231859e484a917c5c50bf548b62878093099148ae2b49182a453171479e522784e20c528ecc7170d5a4762912c42f24471a9431a52218d46450290fc6a1085e18d28b7c5c122dd487639386258c4a1c1290dc05501e2028290cc5cd0b822d32898c72b0e2244c290bc7110e2a2d1290ac1192169484e0df83c8a423121c24084751d61483e380837ca41b13747c88498a4030344900520b8802153a904c61f041a18da85ad0b50e55481e30f820f0c6d48160498c4aa4071c9c117834ea2c7153c02a84dc805300a40109162a40303043034d4f8232353a8ffc52700be47f602d854ea3f71a7c36d51f78e0e0c0c3908704964b47dc59251f986060e128fbc573162547d62928b16a3e71a8436d51f18a4614845a151ef80be10f28f6c1b30c1547ae2e68b46a34708bc8d151e983fe3b328f3c1211a0547962de8b54a3c7102c29e51e181de02828efc6f10de6195a8eec8050fd9476e17686e0a3b317143a051d78df61d4a8eac5672041474e17786e2a3a30f248e882789a6718f431b84331a653cde1ca8f36a3a305f418a51cf85da0f6a8e6c57313d93ece7d986e2a3970c0c8e4c7270695471e0fb8636a38b15b42c18abca3871c9c8ce51c1872a1d128dfc2ed205546f617786e0a37707fc88951b989ba023c0c251b782ba0e128dac15d072a0e128d9c31506221bb4316853ca00b0bbc80251b18ada27fa8d7c71d0e5b165c39651ad80ae02a28d5c6ab058e1b828d4c7131ead469e2b38f3487fb0fec1fe4f719ee21b6a8d2c38706060e9c1bf51a38e4e43928d0c09304ed467e04984caa32f465c189519d845e19728cdc1bf07163c1c1be815d072a312c1e3808f058e0a5a8ccc1252319465e376853ca32b171479c519384a616b414d51918a5e05b42d94f9d874e3e728c7c3b71959463687d853ca2ab45545be518b824a340a8c4c521230f102c29c51858afe) (ReplayFast.packedGroup 6 0xc409653ad805e10ea9d5ce8d04cd4ea60d3837903c9328665385a319414e9e27b905aa74b09b414f82d2a7470fcc21d53a19d1a3c727e4cfc905a54e5e00e9396a73f06a40b7539d80be00dc210937aa7370cf419983e0a73318c49bd5397806610ea7bcccc9197633047bc8cc2a72b050c6634f4f81060a7c1358f4ea7270a7c16b49878fc61dfa4a5c9870386252a9c8c04f1e1d4e3e0278132a71b03cc0e9538b96f22cb42bf8b8ea71313d41fa8462a0e3190c83887bb101a19da9c3cc3308a22a4600880151ea525162e281c3037625124a7d387152206ec4a75387838606e44c54def88de37ba6bac6991ae91ad627986b4a70b41ac12453838e721b8a9c0c5db0b6532de0718cb700e926be4d89381195626ba9c0c9af211615ec4d8537f89c2145a9bdc05f043d4de61c48324a6e713dc25d52d793664b5a6eec70d1bb94dc607981cca6cb08bc39392698c4219622e8c5d10f0d494e12a8c9aa4671aec3475215875a0f82839c38d20e5457e1c6821920e5435e25c85b0a10f0d44796507386a2412a816c0eb09ca3d3a801c05f18e13f6e15090d69f8f03ac8014f5d83423d72798c0631fb53a9625f8ede9cbf138c2ad90729c0b022c15d80d49bcf13a41f5844e9b8303fc0c4816483e7099c0f9868c9b6f0f3439d4da58332397a6c9c3e708d214dc2084d758c361a3a62fcf370dbd317628785fe90c71ae4347406180c2422c46d885106c23704037806d10c6317c1d7834f05e60c440908c5d1169317e46580612116236c2c6921510a1218e030908b10a20d846e0908710c6457c43a88cb038602ec06481d311b61634036806b189e166c43f8c5d80de01b41a793650e0623449bc854e98a701bc035824e90930e549344821843e0932398c0e300e9018606480610b76422c46583610e6202ec0e98821108e44d4443484783863cc2410c06d00d615d462e9087104244d442e48219daa317a398c36106ae41f2030c361202e232c1b087311aea02ec06481d300c2208443888470b2a3aac43948479daa221a410c8cb1e4a0d846e0925280c3171c038806d00d6208442490870386211c6c980611b16314c7e383c880c3070c41085c30b8e009c038806b00c2009400c855f18d605146a183c5079204cc2a3839701c638147be80412059364e038806f00da361c2af8de69aeb405c4658575019202ec036806b004a00640e9812d189d21b61cb83c28e63422c1b087311922405c8438db722be21b2398c8cb0aea422c655885c86c31cc464883609a4b1f842094c91a26a232a628c1f7049d23d6310886686c30d843988c8b11bd1cc69c093731d4a033406485ef1b82232c036908b11ea36dc3988c5106ae3692628c06b028a0d5c648473198a201bc036873107a235d41a74c5180da31446c98d4b029234926c9c145029e364a6dbc8cb019202ec03681d3110e31440e18d4b028a364a6bac30318bf3c244364731923e01bc036923306890d866e088cb00da01ac752836118be1cc42ba93428e631cc446d4c5f80da01ac2c6934286c30d8462f8d1726f6317e4658c5f0aea4e0262fc3611d4a033406485ef2702232c038806d0b8a317c6db81451ae90d8675288df1196032405d806d00d615d462781d306c232ac48f4ea5804a00640964dc1a11637049bd8dc111b615d44654dc18e4a4dc47528c8326fe033406485ef26fa232c0388dc10386382a6e0cea51b814dc67528c8326fe033406485ef26fa232c05d806f26e2074c0e18deaa6e3320c9bf908b26e2247a9c0d08b11b54dfe64188cb0e421c9447a537da116221a847cda5211e32429bdc58d11954dd60b08fae9d4b232c9ba8ea4a6f3009c448842926ef199446653758b1a320a9b9d08b10b94dc638787410c961c9c4864ea5a1160d5c46580cd019603249b889190e4a17bc48f88f50e4e243436586ad1d494dc6037806b05da09429b7c429214123d648f85c511b5232e47a88caa6db1c9c1a99084a6d71c049b4c6f906954d9e2b38caa91eb422c47a857b0e2a422c39588f4a6cb01c4037806d0e4e4b9c380834e992b0e2c64a53638e4e4212433c69d10cd4d8634f84291ffd374e1528dd29f9f064c7e74e538d2e394a68ac38d1a29448e35491229b0b1a946c24ce78716339a864c0dd2191402e34d900aa40f1a9c9034d238712348a9afc10521e5129604284a4a0bf064c82f43a1831a0e82913d22707914d7602e8f13025d4d6e10a865e90ab0e4442a5359845a19629abc63524123fda9aac3910e754d4e02e8438a6a30b3c1e3534f85ea4d3608e8310a697148c9a4c11f0a754d1e15c8e66a68b176c30453439ad2323c0a28da2a683021c04684daa67f022404685b6a67b12cc2db4f959f2a0d2299dc241264d4ce611c834aa66f1bec37e8116a66b1a7c21991c4a6671a7c7a153318c324cbe393822f24814cb607680a4a657187421086349b7f03646df532983ee3e12993c345046a18dc992c7010df20d22991c22903e9224e2bd858f11254c8606185ee8e2f1c4438b531f8e121cea75bc69f0cbe186411792e704363ada985c1af07794b9e393865ca5b73b3c985522f80ba04ca86ad0d525cd4266285922e9bbb0bec6ee4583a5b615b42c18a66a127424c6349099188d4c762268b60a63710bc26e5319884214a42a74e538d6e1a3a70ec08901160e0a680ce531a02))))) (q (q (q (ReplayFast.packedGroup 6 0x31406180b9011a021c04580891c42213c39c869d0d361aac32986c120c2211417888b3016e24841de886f059e0e6c68284c124f9208601180c727e9008e4108355004620841a98c931222222c8af838d1206198c48d91cf072a0ebc49091db0d563d22011c8211926318c06280c3011a022c1df83551222008c1de94171206198c813891a804720841aa8c81282e324c488802300e6240c33186671236509c4554c8190420efc1aa88f718c621bc17d8353018e030c05c802b03a6070c46e814106921c9449085ef22d5318601d90012765213e046808b20cd20860118073018e0314845884f11160d5c6308c810e4e08bc4108c850cb60bb41d781b09903008c8458c61109e222c1ab8073003600b464082ed04a6505c10f4c81a116244486d891a98c3008c845884f11160d5c039808705c234ac85d82511236240c11786631221213e845885f010e022c640884f1a520b94852886e909f0efc845885f018602e4015801b005a3184393822f2102213c10f883b025a072c69b4c61a11624448458c81011a022c0448cef0d2e248434886ab18c221bc9ff91f8901b00ec33d93b3101a1dca640c3bf0046422c03980c50172246c64082f11042244486dc663282e240a410c01b005a1c9c117908110413206845891b282e240c3318911045e1c9c71280c7018a030c05c90db072a320286dd08b1a5221bc42f808701160f0c7c282c703ee0a42852d329052138b67168690912f11e444b4d378372047469b4fd389d23f4a830c3031c39008ea0b80229a53022c04483031e0d33a60bd8ce899c7338c6944f8d847e1972712c6fd21b536a640687ba99f309ac66241d1997e18b46654023a116240c011891b0cc6324c488402380460744046808b0d2e36f434889110d5636a40468087011602247a586e31166090c11e82e5048e02dc4278cf9098238926d4cda91b32222a6d4cc6310de31844904c6785ca0a420e8cc3f211621bc39280c7018a030c05c81d1122208bc973870118ce31d67ba834a98cf021c0458247048a0d4c148885f109e3e1261fc08b01120edc8fc40238046324c6d4908b03a3240c3318cef1235008e6498da903a2008c00d802d0c8230fc331908b1242246c63382ed06ae34ac129821f071a4ffc8e74c67924221bc4458c6187363d220e8cc93011602246318db506063c1c6d481d1187f422c48141d1803600b410f80c30172021c0448667211620ec63a884f1156318461f942702f207446334da9a1162442650c0c7018a02340458f8c99271c9c310919c9913031c9904381811602241c04c7d871e31f2642c22f0cba1c041a34c819eea0d3a63ac88b1236031405c801b005a0bc4422821f109e0b3c63a4381870e0e02631c08b01120e246d446578e46188432b4023a8464294644808918c6022c6408bb1018a02e465092590e4641843a686bf1926008c48d83670e7221bc80e914111160bc442282cf190949666509259267e031c06185f0a4b31bec37f87030cba0cbc0448c63011632046498385284932860448c63011a3282011c08918c6022c6408023005e006c6499259284b0d9c4375423a846422c48186670cc622ac48d942719de5092a13c02f00363d2c24e93c30931509649080c7018623dc2f78ca70b8a2372650c5b5194223b2a11c91106b63222699c6a51a65508639c90fea83f167c6bd541d85ca1a8c37150ad885e42b46c246258e4618929cfc5b7273e16c2a0dc03702da4962a0cc61b00660984185886704463c1c27c816d0975505e045808d04455056130838b19ce0a6407880a2a8270be408d8310a82309f47c8540f858a1a3a658c4f919615036383870b0e1a4474513540b81e6393aa04c7070e161672a03c7350dc54b5696a8a190cd2286aa02c5af1dd5303e07280e3181d500e0ec8224a8031bac18753ff872a3d229fec2e520554fee3f287dca7f34e2426a44d189a210fa9fbc1e920054fd60178462a7e7130483753f1824a25829f7c989024a2ca29f6c05319fd4fae384870b19fd4fa638487070e162cca9f3c96f024224da9f2c70b0e1a209a599cb31166e198c59a4b2d8e121c2c59986690cde2cb2599c7090e162cbc3328b32a7c72654331899885bf0b7c1158250961f163458753e1a68e1b6a6c9c0491b254f7e393834ea7bb1a74310868ea1e306747fa437b86f643c492853db877605029ecd2f5006d4f5e2d585e8a7ab08bc9e7c6c10c424f3a9e9c70b27a30d1c1a581ab260a05029e7c7230cb14f361c783af18f94f2e2db90b90b61195e3608656a793015405453c78d82437a85dc2150d4e42ea9e2c42f0a914d1e27f9346a62b06a498a53c3887e164421d53bb85ee0c42996c5f703890136026932ca6b701742a450f58d4e4d6a729c69d04c20e041be8701022643d43494dbd8c42394a66fd3bb1b7a337a9e0c6a50c794efe083810b0b65412e1a9904aa77b1adc3b453bb82fa337a66dc17d02ee336a9dcc70d0e092d665ac856f16694ede1568226a5f71bec97d53b585424e1e3239386a1df13c487753b381b201d29cdc357045e092a694cd29199933b66768cc09a6b08f49cd4d3199a634d40bc8d489a53350c0bc8d3099db34a40bc8d3899bf33b40bb8cde9b7b05ec6de484f920621140ff885e907f213c41f81ff1171315e022827118ae432284dd09b02aa4ec60a48da2a75f) (ReplayFast.packedGroup 6 0x330415080230d8a035466880f3187a122c3268ccf084e3bd2326c08509c21e02213c0f3187a194c660863f0f3e33242138ccb276e3d6c3c8445788ae008c326863f00e24edc7b1876b00ea00e40a0811126191e7e07984fb0e9a407c213849e8b8f1384267cef5199d109e329864d0ca22ee421390510d1219fc2e38f78884f01c40119347198a19343288bb9097a133c66886d5084e171e0d182c50e9a36dc1de83030e0a16ac7a34427811a01c487581a309ee2ee42e38cbb20a2109c3628e1f01aa03cc61e45c7999243ac1f784f7177205742e384270d6e1a2466191f906ce28fa2e3ce1f187a124422d44278f3e193403883ef011a109c211930d022216ac29844458e7a17ba0dbc91b1ba6190423882a509c606dc22887ed100e11120dbc6d3054a03ac320847109c601a400881b708a61fb47bd8805100e1ff47be86790d66146c1cf85c91e7106de00886d3054a03ac320847109c601a40db87fd10263df428d86b30b8e1c641cf8744836f004436982a501d6190423884e300d2202c33c84450fb6203c3c587f90a3606dc2e385730bf9246e15287c7101e11123dfccc5054a03ac23990ef19821efc11b8cc68f7f331432084730da6138c0758cbf007e01d43df87710ee620144018679226a146a48ac4e319a1242e39283b7120b1ae43a8446d88da327c2398eb488db119c2368cb292030c7c796805b025d23f62c3858d164523de66f8f6691e344cc54b48e99bfa31a40a68d8886fb0e2c1be48d794f6253409289da919f233c49281211245233e08e811f133922f667088bd19be34f245ec3c119be356245cc8b91aee130c66848b9898a12fc66748b781ca41b444048b387ce375a458d0d1171d225627185f908de146a449c05f087d134602c87090e161342442c7fb0fe612a2268c3ef09a1220625f937e90f721ec3218647186121ee602864117fd21ae02c93ea8d6311c42458bb085570aac35848698d6e49a21becf07034e0df2432c96b024224ca430c121023e24e242cc5230b49215e089816e90a73664098483581ea014c03e483388fa3ae2417c1bf1e7520b61178250904f02340458089070a1c0c2db4023a82e008a412c219209517b635288948047209401180c7018a030c05c882d0bda318c435882711d220bc337883502c220cc08c884b110a0d7417d8727045e31d2425c1b902fd20ce412882711d217b4631886b004620bc337883502c2212c1a98ea8905f3b040114827904a17b4631886b1096008c41589211066237448d88530cde209c4174853904e20d22f6c8250bda008c42c866f10a520ce01188bd0cde22e2416c023105a240433488fc905b242c011482783720efc4908cdd06c624844158729018a030c04380890b0e047c40b8d2706ce33841de8ceb0b3520964259417104a318c011808d0116409c34b8dbd0d2222dc35587111a2a1d0c01188270cca21941cd887a904f21a41cd8880904b505c2f680230116214c3328dbd10ad205e40b8d308bdb209408e80230bda209c00d802b061a04b485a884b004616342bd882d0046022c44988cf0cca36f4478482d8ace1832412c023104a15ec41648258bda008c4128ecd222207dc9338832904b20942f6483f8b221832412c023010e022c41791e91d9a20940fb8c66904f0c34a0b8827004622c4459831105ea46cc43083151a5220fa45bc023122a199448248b180460c3441390b48bdb505c2f6488f823a42d22f6c5ed0046223c33790b5023a20ba2f6c023116217b2459c587117122c6011888f0cde0c34015801b025a224c2bd88ce9127159c6cd8892912b10bc9a0488f804638746e390b50045212e69b884b00463b5446b484b91ee34dc458884b116e008c04680870cde19d4334888f1136225445c842309ad22569368022911f22cc44f88950c32488c200842f1902223a425c02310b219bc33a866910a6212c8a68856916334dc47b802311622164337941710a522c606180b91162072a474c02311d219bc4724e1d8af6235a458d4171161371e08e88349163006c01588f7025a34dc04680871b8e22c441a811d06ae359466384c11acd371e45b81b3004619bc41788e5023a0c4479d82f3104221926a4c70b1a3d34de06180b9190a072a682c5910a95321634b8f429903161c62448f7818602e447b81ca9237008c43d866f110921ae01188650cde21aa485c6650cde242a47bc38d210e04646318d9922be22dc0d98697004623dc33788e510ca3cec41748f790d623a479d8834916f030c05c802b003620ac0e5812f116e23761c69086916f030c05c81cb06ae02e4044808d0b6a00ac4158827204a006c09780231ad217b62bd8587116d008e06180b90046422c47b85ed11da23740e6882b11861604490891b037620ea490c82b0056006c097491b9a92047c41d48dd9056166a2f6d08b0bda20ea427c5bb202d17b62d0908b004623dc06380c30172021c015801b011206ec0e6884f124217b42e08cf71b8e05ec0b08d4b10de318c09645fb8b7a17ea459c08d010e109426b484fa116505c67789031236198c48886c1109d02de0e1922a8047008c063802f016e116c960846290430e1c70e40b7816e022c6de8820816f02dc4108023018e031406180b911660e5442786531eea45b2459c0b710424f1c4108921109e1aac7ac88dc816f2084011888b1236)) (q (ReplayFast.packedGroup 6 0x9ac65e87df0922124c6658cd30bf2114c666938919a2333c45c83e9110a14523efc453199a034423045d58c7e114c666818701a233e43ef845d11ce0fb46678ccb010a175267ccf59198232061568f7919911f7e31f8cf908a633340c3848f1996010479880851eb517560208f3088a73d646608c81197206ac66482ad19a2067c65e80e908a630f423984e30eb6192c66b8cd1190232e40cf8cbd01d2138c0d28cbb0102061c7ac8cc100ce06ac66482ad10221fe40d68cd50bee114c61e84730a2a12f471086cd0f0e1f7c06880cf0c7e1b2c39e85d50b42168c6678f3120b6010466544539eb233040338cd1190232e40cf8cbd01d2138c0d28cbb0102061c0d58cc9055a3df47c384532001175e2338dd088a733442718c811972069465d8081030e3d646608067033e32f407481ab19920ab43c387df1efa3dec0d68cd501a2033c2328e210d9a40c466985550bae114c741873d0c7e1b2c66b4c8199a2138c7ac8cc100ce061c8068cd3209e32f40748c810abe33540d781a9199232ec15680811efa3dec7c38149187a4004818c465092a40c466550019eb2330405e8e4f20013206668904f197a03a42718f591982019c0c390511992069c65d808120c232047be8f7b08e2114a640cf5919820a84662904f197a052464050619eb2191c660505199a2413c65e84e301d23d6466082ad0c8e1e4a827ccd109c63d646608013033a068c0d08c3d1976335466480e50abe206a806ccd109c63d64660855b029632f4009819d034230f465d8cc901ca206a640cc81187940068668cbe9ef306840d58f789fcf052465c4fd9835a068c7bcccb91ecf052465e4f5ba712333a7acc1871eb232f4135819d0346068461e8cbb19aa33240408cc7047608dc6628cbf01c60a8c01f8cd11bc3122c6f04f59947e05246bb4f5381ce038c79cccbd04d630f240ac2a510293c063e28ccc9ddb24e46644ded891603946f0c4e51e6133e66698e1f02aa067c65e4c67829228fe0e88c3c92d708ec66348158da20b5a409ccd30f8a332a3f5c071004603546f682c1056e330c66088151989172615784df09f613d43598cd519a2333c24580e50c9a172428d47c981ca3cc23e0c4fd08c51e3623c86470f811d9e07b8eec8a3313841f484a888a308f40db8cc484d7004c0e8c23f198d004e0798cc112d609ac6698ee500263334249878d1e02393c6618021007232fc0e881e10ecd004e1358cd30a3233547728ccb12d6330401180f30c8e11ac1f384ef08a21fb47bd8f550ffa3dfc66182bf002632e477684f919a2333c6408cc501d6089636a888080273304323826b19a63b94665846b07ce146466a84ef08a21fb47aa87eb1dfa08940098da484d733446f0896b1982008c079806b18ce333427e878d198609ac06a81a1033a3de2135c96b19820ae466280eb0daa204c0f082a7199632fc0e8804b04d628fc3e482048ecf41a431f8f7f0f661d9c6638205048e33e24b5c96b1bc33b94669805301e601f42488cd118ce33324b5ccc119ae332c79c896b19a612044098de092d7335c79c8ccb198225ac6f0847d19a13d26394859e92d703cc727849319a225ac6664f398da233726f0ccbf03a241c26efd1dd0cf11e56232848508ba0fb4665478d89fa03cc035808b201a0afc66480d51dda0ab40d1819d197233546f0878d0f2a3d548638dde8f1b1e3466984931e02008491f4793832e01943c98f7d1ede3e1c009900e8f27003400787929e171b4c89b4ec19d8232e2783c10f26053b0619e8cc89d733d6c03a4ea9999e4e246664e2189ca3f6270ec1af0e9a1a242db85f09bbf204c65f4dc780d603d406a4dbd831a0a8c408442781060aa47be40ad815a02cc27184e109ca139c6668ccf19aa335c0469389268e109c6624db79eb6089a6cdc6451bbd35de66383331971146603580f31dca068c3018ccb271a35dc6668cd107ce138c233802312d613fc06a829d057e0b0c6618519198135de249850521c2167a69bc10d028134c632384509a2b03cc7078c3d17fe338601f8cdf81ca01d233bc67708a125ae6338cd31dca332c1f38cd7036e1b3c662824312d5319e01180f317fe01ac271806919be004400a83eb199e338463384f91a2a191c66082c301aa061c0d181a119aa33242fa8ca919b934560798bff00d6138c229855b0aaa32e466a819f20ea3dd49a3877d19760b0c6628cc903263304075907a99bf337c670ccd7036e337266fc0f317fe138c6338451089e191c2ad8555198232e466a82c3033e13fc7ba4c67804603cc5ff806b09c61fb47bd8f550ffa337c6408cc518ce31d266fcf7b0ffa2ffc27184ff19aa17d463a8cdd998a32061238cc698eb03ac36a851a98cf17d466a81a301aa0a7415f82c3198633040f08647201d2ffe239846f08ce30f46698ee5199528fe13582d4933b0ccc663496b8c82332c0e8846b1bae19de8ee867692730cbc663493380ce1e2c7a987f7002a12b2492cf0b044d248e07582af08e643ba40ac6431efe1eec3ed88151243139c668491b8da2190c150891b001e403c82787ba92370a840338f9f100e1aba409c245198d20161988cc688af334431f82a10f3e008c03982c717721e0427184e709ca333466b8cd500e2109c65e80f90efa33240a48cb9035a115c77a479f8006003c7f344278c7e068c27d80710ca6) (q (ReplayFast.packedGroup 6 0x156c6618cd519a6195406a8689199e0fac25685a11f6e17a439e860307460f0465e41699ea61fac66b87e91982019c65c81910566333417380fb0026034c16282bf1992330c1b3879d074205a427785a119aa1b242f847eb8566333427887e91982192c0338cb90322020417386b50ec11fa635a87db00ce32e40c880810566333417387e919ae331c11f8c3d0c823f523f4c08100ce32e40c882e700ca05743ed87871dfa3e7c3ec93370566333407d8013060e3dbc6d281170ab633542978cd309fe04f42f4873d0e9a180c6648349197a0e8c11d83c119891f6e15987e88d671d347db43a1856633340338cb90102064407d82e71ede156c669855f19aa01947cf87d906ce41141d083bf204632f20e8c1d119810ace0338cb900ca0b9c07d80330566137c27d84f509fa33546678cd119ae066404287df0f163dbc401855919a61acc22f8465091e332c36788808d670acc27d8cd500ce32e426f819919a21f7c07d82e709ea333c0428f6f00ca1e2c4018f9f100e13f466b80c1003a18fc22c807d187a122c367851b0b8a1aca159c0330566116a057c26b015d1e4e39884ab800e0882159c46500ce32e40198013177222e46648793015602cc0cc818b0322335465e8cbb022604542558cc108c60acc6728e0f088b1fac66b42b385663314173803300262ee4231863f19ca089c66b87bb0da6200c3ed851b0d6617cc222479391723324232806719720b9c01980250f26118c61e863f029232f46638cd10fbe02b43da832f198122e6232806719720b9c0198025032e118c31f8793187a052465e8cd1015a1f7c3da822f19811ed63cf87608f2709ac249879319790ace0338cb900ca0b9c01988b9056a0adc1598cc11992330c0cb80830f6a1ad47be48b980ce32e4012802b00261e8606a8dc701ee3d9c61e44ab80ce32e40198bb90332062c0c88cd5197a32ec3d08113095522164b58cc0903b03dc7b344ab8956118a3dacf870f6a3dfa3cec79d1f0e07841104813999e18fc9c4480597fe43bc61e47839ffa330a033c067100a332232ac4df09fa13fc27c8ccd19aa204c6674067933a3304033810d1976020417381930caa1ad43c184df09fa13fc27c878b199a335466787f71027168c40e47838caa1ad40868cbb0326267466080810222043c17380131772204c31f8ce5199a1e0c66188850d12335466784ef0b4624ca3c1c2e703c21e0a442c6870d121c142db8c809027195435a810d197626746608033102622146338cce910b00cc32a88850f82333435a810d197602041738193133a3304033810f0222204c3c587f707d6019c0098bb9095a168464087050d0e22e2640c7470be1221632a86b5021a32ec04082e70326267466080670066204c3c587f719aa320466785a3095a0fac4424c819976319e033868911734bb466148858f823332409c7c10fd3245466647b389ca334232ac6550d6b1f7c668465599ae19540868cbb01020b9c0c9899d1982019c3d98f9f100e1fa466a86430e7e0b9c35a47e98f6600cc6438ccd133a3304325810d1976020417381930ec11ece27884ed1d5119563938111021e2ee431087048c9f13c42288c3d08e619043f444ab8c9e1954382413d8026369409e8cd50ab617bc669860318ce32f2173c2e712d633141518eec879f04f477f8de685cf33041538cc3055a33241738379079e0abc66b8013095633543a68e1d0a5e17c2255ccc1054e330c1578cd70d12333c1568cc905ce0de465d836305423314009802b053a0f3c6e38c3d004a39b465e8cd1016a03ec2d190570f461fdc25684ab07d638ac66687c502aa334a173ccc105423314009802b053a0f3c6e38c3d055a33240128e6d197a03541538cc3055e335c0188bb91e3a0b9c68483070e9204447f343cf99820a9c66182a1198a0ab466482af19ae0a740098bb90f66204c7ae83bd060e32f41e78687260a0d049ca8cb890270abc66b84f9199e13f466683eb09fe335466882a719860ab466480b501f60d8c1bc8cbb20ae1e747bd84711a611ece15786c719ad1d263a4924e8f0306640ca8cb9197604342eac013028117260c78e20899f190c157900f0f76200c3ed85c888a70a841358cbd01ce13f40c580670926114c31f845d11ce14141f283ed199e33546658e7d1c561f7476f44538542039c0ec900f0f663d543d5845319aa13948298085099d114e27e8ef521d6116c6678ccb07ca3a92009c5d5187a004c2328453117233322eac01319a2114c66680d1091211fc409401399a2004c2728cd50baa3f6461e45d599a2004c2708ccf08a633342ea8cd309263bd22eaccd10026139466a81ad1972068c057c14b1979004e66887df0baa004c65e8781187a221466481ab015e32e245cc0d1017a22e2057c0af19a21f7c2298ccd1eb233040c380bd02964e5466984931c9e091c65f90ab1989221666887df0baa1e044428c3c9173116c010807c910b3d646608cd10fbe02bc0c382ad0ec11e4e0a58cd2815f33443ef8453199a3d6466080d1010a02040578ccf19760fd40d281a7035232e46648cd50f26156422d849319a51e060098cbd0f02020465d81a51fcd1e0666887df0baa3d64660818719021e02009ccd10fbe17547ac8cc1030e004c0ce81a1187a32ec6648081055a1e023efc0e501d23ce22eac63f08a6333466885d5187a) (ReplayFast.packedGroup 6 0xe466084e108fe333c155938882770044009813b02d1040e66881e10072330415080af187a3d4c23984e30c8e1d6a033c0631efa3cc47c384aa8073078416380af187a040c1618cd719a200e43df8ccc807300e408181e119a20aec6618f53015e30f424583a3045a32fc47380668073040c1618cd703c2334436984e70576330c04182c119920a74062806f1ea602bc61e8465074632fc0f381b7199a00e466a8233056900e60578c3d00c600440cd8de1102200e43fc81d0874700fc03a876b1f123762033c1e703c202bc61e810305760b0c14e80d3018a01bc0088ccf00ce1e44665805f006e0fcc34a410399a201bc0f082c7015e30f40098023091603540818ccd036e335c27f84f919aa333c1d18d770abe0f3c6f380050fde1dcc14a42e7808211fc45b41e183c2331214ac47319bd078644281e10046004c321864719ae333415c829483c307840578c3d00e2333423c806f19821ad41578cbf0482331a157d403007e3ae20f0c2e719ae008c0578c3d00260ec41e08cc10cb60abc0f08ff901aa330c35a82b701063dfc6648f8708a204f465c819712421ed2228c0af187a12142468ccb19a643ac4908e7b19a90f0611783b1910a0b9c66b80af187a004c15781e11ff2330c35a8f7f1ec61dac1e08ccd09e20ec21e0c0af187a1e540578c3d00ea010409e8ccb1c3e0fb4247845c83c30abc0578c3d09be1ad41d88ccd09f613d46688cd5199e1b3c245864d099e06540cd81e11976332466183791cba076465f43b188f21d6a173c023015e30f400982b919a203543ef84df09fa13e46668ccf1fca1fb47aa87c3007e32fc11a8cc1015e1e3461e41d1806e0fb41fa8ccb199e11f444040af99ba33440e88011002602bc0b4426b8542138c238864718ea1ff47bd8f871ab502be1508f5304d632f40c580af199a138c2389386815f09ac65e818b1ea602bc66984930b8e331c48d824519ae114c65f41ef89c6119c8174103998a1b547a982e703ce07bc65f810319850b9e27a8ccf09f6335427e8cd71ea600441d18a3f09160b9a1d1c19903363b02173c063010a0a9426f8f0b1e6238ac01c83ed1df10ad64b584fb198a118c1f68ccb00820fd466782e719a6122415a42e7a1d6122c66593890082333c4b58cc5056b1b5445b42b385421dbc7c3879285570a847a9863f0c9a115c6674169828232e209ec0110ba9019e009806f1c0a330c3b887cd0ed6203c031802301aa3fc416182c1198a335c6648f530da213b46118815073e0aaa008c2b3199a245466886b502d204f466082b3199a019c65c82e7002232f40c5865480230acc666813d19822ffc0158025056a335c0088cd5268e33141358c3d0c8e3f6a15accd10566333409e8cc10c961ad40b4806719720b9c22a818b197a09ac40241698d6a0acc66680671972156c669813d1982004466a81691976009401582b50316065c65e8cc904d6180c3cb8c3d19ae0e8c6688923198a399c1e990648747180c05f80d3203e0ec488042b58566333409e8cc1056a335c3d0864705ce04f43b08cc0856b0ad409e8cc105663334173864b0ec20acc666813d1982192c355801119aa05a465d80250056004c04180850306330c66784f70b5e03547db868b0cc10ad609e8cc1002233540b48cbb0566333400980d3056a020c0428cc3199e0afc2d78cd70be21a2c325866103050ad609e8cc100ce32e403282e71efa3e1c15a8cd7057e1e0a15ac2b3199a0b9c3258226827b004466a813d0576330c04182e7056a33147a98067197201941608cc9032e1e2c3fb864f1f3e1f64069801308a232f41e081970be21cf41d1464f82d232ec1598ccd0b4216bc87b8cce88a309ac61e813d00ce02fc0088cd5204a387a09ec01119aa05a465d806719720b9c07d80250056004c35a813d08a2335c3d084ff01aa3dbc0c58197197a33243a68fb70bde05b40e483bc88a333442288c3d056633344b587be827b33440088cd50d6a05a465d82b3199a019c65c82e70ab6334c09d813d19ae114461e8149197a180c08a8ccf010a193a09ec067197204ec0088cd50d6a05a465d81130566333403282e701f6009401580130f4213fc408878701aa1dac77e813d0e9a1c947ca8349197e08ec11f8d1501f11146159845119991e5e27f874d203d045627b940480231e74660801100ce32e40cc82b3199a157c0b48cbb022a044c17380fb17721ad47b78083010a330c667868b067e1c12008c6b5199200441598ccd01f6019c65c81990abe05a465d811305ce3dbc3d08cd706921c9439f88e080230acc66680fb00ce32e46d287970fde1e7466081990abe0b9c11d87db198a113c7a980111edd1f6e11f847918791e7635a879c8f43020c0428cc30d12333a3cec067197206641598ccd0abe0b9c32ac64708ab30cc548845482d30acc666891501021fa466080671972064432a8cc51ea605a431f82e70ec119563f58cd700ce32e4012802b00260ae435a87a10fd6335c0338cb9032202041598ccd00ca0b9c26f84f909fe1e2c6678cd519a21fbc1f5855f08e2113a0b4c2b3199a2454662816919923d4c3f58cd700ce32e40c880810566333417380fb1ede157c66a844707431a5c371416982d23d4c3f58cd70fd233040338cb9032202041598ccd00ca0b9c012802b00261f6c7da8f9f10360e843f987d90abe)))) (q (q (ReplayFast.packedGroup 6 0x120c236847708de11a464e4483a16e1224241847b19451226758848919310dc61b88fac9523163479e436b8dda0daa51fd27f0b4927de2ca8db293eb0d5c43249ef8d7e437a4d8c49f066e12724cec1a31f95261e392923706060edc8a5496d82c2169a4b5c22f22d9259e1cd9172929f1aa48a04939834e05ca49aceb7189924ce08f8d6e925f047c81441d9871e0762491c437087a016426c4921812609e248dc6c10ed21a5434e8ed8922b1c941a393db069523a625993cb0a5e04bc02e805520152386349868d057e1b2a464c58f0af6161c55648c7a7c21b8a45cc35302610c4e17a8312916f37946cb814918f122161d7845290cb1eec3a9481d87521eec926481b8d3218f2222c3950889205627185169027011c2088987012d1ad603486b484b7049c12d480f8ce219bc5784805a54a2adc2038af68fef0bac1f147ed80b6093a0d8c72703611fae68b857b11211fa668f84468fbf1c0418383051fee42823edc01f025917ee2b885fa8fb3149c25993cb0a9d1efe21293c08f770f741ed93470ea11ed6047826d1a011ece1fb845a8f43007c018812e8f3f02fc740479d806200d49308d3308790c6e18d8e008f2f219408f811d13e91e5607780a68f274b7439547918d72437a3c7c4eb1c191e360428fd28f130e2c130941923011e0e1af88548f031a8c1944171820e05c23bdc107033a05c2051c0ef00aa028a3b2c94f039e37f214cc693053213e482e475ba57e2e2a007c00f1e1a1d6c339866d17191d6e786875b17251d8634d90ae8eb718ac78692cc8d7b00d413382bf1b591ade25990268d6b22cc27887648cc3011c06d81790ef6059232ac69d04c20e2c14c464f8a524cba326d357241233cc7fb91c48c971adc47a45d58d4645f22e3c6bd1b390c9631c863d0e021ce419244ed8862153a267c38d20e6016c84344ab87721c5459d444584aa0da21f9c1b907890ee690b84450e2a1c4c59f9245167a1c3c3a8874f0bc2232446385df077203548de866f07e5111638a8711088a2d1222bd30119b111561c882112095114e1c682fb20e60d447cd83da88a317841dd8752888b1c5438986c1167d0fce81e8b66879f00cc010812c87830f0408f812112690f064b6811d13ed0ec61d88967023a27ba1d8c11f024224ba1d1c9cf138e143c4d842bb98fe0aec2c38b0e866b161c592432b811a13dc73242e99332047451342c18e720f6a15dcc7f169a31fc2c08b16856b16f45af42ab967e17145b2429d96ce4a345ba422d870e0f72110c19d26e1079e9a181e71a3a054c62a41e7829a051c62341e18df61c0c1a441d985d20f6a0e8c07f053e09b47a641838d2e355c9d1868c82d3426c474413d8e1a4d5209dc4230aa104562b6918882071a741308692816712cc82040af8e021be41a340ad858a39a2033c131212500e60279048802703a467d40118d521372007ce471c9a433c57640078d9613e43494003827a32e40578c3d1ece004c07b8cc500060a8c66482a112723302001c13d1972004c0578c3d103a000c6688013017602bc05680f88007001c66089390005003617e9378800f001c65f81d91c96001c65f80af187a00fc09e8cb90026030470f8149197a383c0db82951e02332a003c13d1972004c05d80af187a00440a48cbd1c1e00343b581b71996001c3dd8f871eaa1fbc0078083010a330c9fb8cce801f02bc61e8013027a32e40a48cbd1c1e06dc6658e1f01ae018c7be9053027633548758ccd08e639dc14a4007802604f465c80af187a052465e8e0f001a1dac0db8ccb00be08840578c3d036e332c00980bb017200440eb8007006e0a541f68ccc801b000c0578c3d027a32e400980d700c62ee47b1800d102206441108ffd1976075c6618dcf04fe0a0c39d400d801e0882001c13d1972332400980af187a00e466080670166332c0818085199e004c0408cbb001a000c09e8cb9018202bc61e896b01f2387c0b4876b0f1e1f146668da519aa180c08a4169815e30f400980d7181902ce09e8cb9002602bc61e80b3103a3312059c13d1972004c0578c3d0166040e7078f6681670b1c00980d7015e30f423f80f901661dc43b987cd10061b5463a82d70be60efc0e740b3815e06dc61e4067827a32e40cb801301ae02bc61e806310221dac6688067036e332a033c13d1972065c0578c3d0026035c05d80b900222ee4663832b066a019c65f803f09163cc2033c1e71b3500e609e8cb91992065c00980d7018202bc61e8e1f029232f470780f7198a00e466587c5199a11cc0338003001e392c3984039808206dc23f8f310ed6003c3c440138206333401c801309f61e0466a40138206333401c813d1972065c6648013032232ec0448071033233543be8444807333440598103199a078401c8cc1054202bc61e8f5302d2332c020847f1e621e7c042881282d308b4661808b0166040c666807103c200e466082a1015e30f47a9806300260fb40b48f7d010a333c27a80d5057e335c0c1863f0f3e119477a418380723304321818282d3040c66681d108b607440818ccd09ea333c042845f0c7e05a2116c0b303c200e46608f531ec907460578c3d03c200e46608465056506de020847f19bd05a605981e1007233041508f530ec102ce0578c3d027a387c05987b319a902ce0818ccd21d6332c66880af187a02cc0818ccd03c2) (ReplayFast.packedGroup 6 0x236c2af908f068a42143a585ee90eb01b403581690ace320c84248298db220a40dc887090e71c0c190487180de01b441ec87f06891c462cb80608db31b64441887110fa1c4406580bb00de01ac41e825105e20854331887890e31c44038806f00da38948e446d98db221f49b688710db221f441e806f00e21c44035825105ca12640f692e6907b1c44629472d8d4604f236cc6d926fa1c44037806b0cca093c128887903ee0b1c172883d04e609546ba46d98e2201bc03686d9072a0d1236cc71126fa01bc03582510db21ae47b8888c8e233bf464888830e222234438908910fa21cc465872d0b2a221c030866510f21a7c21485ea90e732444418711111a422443e88750ace21c4038806b1ab61264443866510e621e2396c711111a21c439685f30e52166a780c42918793246388888d10e23244396c8870e3a0d7c3968060992319a443e8711111a1c8c038806f0cde420443c4873880210a478a88728e2332446ad88870e2221d42bd8d5b0e56221a648d08b110e324443a4d5b90e201ac2cb8d5a9dff0e2473c4efd80d6356a779c57b1a2d3bb62938ed0903b0e1c1d4925510393b063468693057e4eaa75cc4252445262e260881892eb25f44ba85cd13153ade7a88f90942f297c3388a3c9417022488c49fd93fa285c505445b87da1244060845a906711ac4194eb1898a011c23383e703de4fec2094eaf8b5613dc1fd4ea98186318c1de4ea58b221542744cecf0a9d1f4e0c98fcf06ce1f4c3cd81669d0b1c14741c52f0a5a00da740c4e70da6146a73dc0f707a60bc273bc60d03461812700ce01245e18ea6c3ca5f153a334c5cf4b27964e2e1c5ae8569166d360e538895f037e2b62678ccf1031206446c34cf199e2360a112c0eb08fa0892735c08b21d90d66040835886ef069c1bb8856942f285c2e689fe9cd347ac5bf4ac78b8216f45634e6580d6013c9ec4e53939e274488d89cc9c9b189c25c86949bc312dc6f047bd84da1ef2725c4e71e152e765ce8b9f0cc62e5a723c9cd139e38ae33189ca9c2b031c25b85b50b6e1df437f86949bc317642da4dcf8ea24d1c3a94dc781060a7c7be4ca5a18215d456d483799463fec6f347bba02e0ebc1a887ba8aa71b8c26c80f106d111168608ac50b162d321c8c6fd0e0219621b4c4d9194a135212fc25f12de25ec1c88eab126d097e12f94211331097e12f8553072224dc1c5894105ea0da44b0859122ba15421b4c3690ce226421b4cdc704bf25ec70a8525072224dc1c5894105ea097c30786210dde1c6c4ca425f871e154c6f08e150b4238ac4bd8525072224dc1c5894105ea20dc41d894d0e721a4c12a825f06d20e6c4cd8725088a2654723871b1b9d391e39b8421086a4b6a715d3a72402416a70fc4f920b538562a9838b12820e3c4a689831c3e0e442a98983126e0e2c4a08e1512f5388612f86292645387e1ca839b1336387639285db0ea538562938ea702ba4e0485f899b0b76427a6f0c73921fe37844cc4e058c424bd26f0cde11322154c1c887390ce225842c8842309ba38142a44e0f8a5604b2702c551013f14ac04f4de1885e371e39c910e8aaf4f1437f8d848aa7154c2ab8c810aae43d44ca8553131225ec4b08de1130614942de8dc68aaf154c2ab93fd1331155e2ab89909be308a412745578aa637c44c48391126e0e2c4a082f512f638142ab907f1329381649b8e050a262584211923a8aaf25ec1c7894d071625044c48391126e44bc4cd82f50889154e6f8838f129a26241c889370716250417a897b12ca4bbc4c8912f133650844cc850f253617fc2dd85530aae23bc4ca8e0d8d824062702c6010aa617fa6f9c25f0c5207d26f8c38f19f733ec4a64de1885e507a6e7c8ef1321371e2b88f2e905f04744174dc58b024d2a6e0c425187936ce2508da58d821da26cec01b275935de08e89428f53070c6bb8f24888b1b0482c844527b908163ac87a9040935de42485fc9a2b037c68a497185ca1102430c86112e204744fd4d6fa40e49e26adc071093a21c2699c209042600da698cf13245d345626084e11fa1342629191249a034f9c08f811d13f133ee0e1898899f345d49684ce1823a43ec9a44cdd85ea49ca66bccd71be21b4470a4cd78daa1b3c6f94cd59d0a39ac3698e8899a706e4988409f813e04b2668c2ad055238ba667cb87220a2662666c94303862562665c177262133264c78a1b165e462c5c94cc7837e4c42662c39b1d4d274e4e98a4314a224fc6dd8a58998742e412e860a998314942e68560997f4afc5bb491b8c42246a39fc19b0e7d22560748894997b03749d24cbb8716394a65cc4e71f8d2ee637f8bb8994713a4854437187960dc264cc48b19c1320635491448baf138c2eb43b98be60ee263fc357279907b60f69398965b2cb49f44c6780764eca62ac1771b81218e34b88628e2f1cf438b4b5f8e522d7a61ec6992065069634b93bc82eb06940ba4c339e264be2611c06920bd3036183930486031a5c1804bff89ce4aaa38fc71f0cb1058e0c98162977314b49894b75803a3bca5afc71121a9232646492d8968b0c1490e4b3f813a449a59ecabb15a617145644b3b9dea1362592c05b1e4d2c3e096813100ba35ea57bc4eb097e17dc84692c31eed22ce06e90bc8e7f0ac47e1448987961cea241c46b116511de37d8dc488db066c39f8eae88d3)) (q (ReplayFast.packedGroup 6 0x235663f868191821a045578a3115662ae44a9836b0cca2ad21b5c16120363d042dd839506d6169a462c5fd0b762266332901b15691a06460813d0d0223542b5889915962b445348ac911b6255a44cc899118a2b522bec57d15a9236e0df85fd0b76199480d8acc9133148c46d8a7312c22b6c0b08c49080216a444c8c4a91b7236c4a181611c62237e2dd901b0cca29ba46dc5231892100433286a111b605844b685a90b76128480d84d722fe2b5a46dc95d0d7e317c7a048c592b605844628e3091ab230409e85e180323d2c35086b90dbe23442f085df2009234635c8bea87730ee439548cd8d420b946974681946a148c51a88c1027a1ae434048cb8b0e4d22462c5bd157d23068458748916b1a6c6d248ad80320ebc4fa465b8d36196a453ca370cde28ea1b6c8ab06d922869ba8ac48adb15b456148858e4a221244ec66f157122660479290912316ec4b6465795c6195c3ddccab157d1d269ea800e8e3f29c43378a728d0336b4392869b0e9e16ec2d284a1124613521fdc2bd03e60fec9d04511a04e1444431436d871a0db209ec6250279195e2c38ae28c4b1a5c70d436d80321c943dd413d827a1bfc31283fb06da1b0448d871e86db22441b68ab7113a2aca1b6c62506da195c1b6862511322b3a32bc8990e910db61b68625801e195c9e78edb12350fee37d83fb1d5e40ea1b6c625159504f6845813d1db6195c007413d827a07c41b6868111232aa4553866315491a060f8889103e21a0444c8ab7113b198c55a4899881647546244681956618962919289204227842b38e9486db04f400781f18c421b0434a413d84aa07c412d88990e0e1c7478f91071d1a1b2434086870b76099c382813d05e62244312889d06da148c450896d14752286331896d147122764aa895312ba148483f46258c4a256a44cc1f1001e096e391903683e309541ca825b03e21c1c38e93a10d3a04f46d2889d15962264567489d913a18921b6ca3106da277244ec89914760db44f248998cc628e464d89e28c4b28dc1b689e083e30af444c826703e2003c31287351b49226634e8da5001d22465658acf0e93198c566425b857a096c39a869d0e4a4eaa12dc2bd04b6099c0f981f10d821d24446c707001d096e1ca8255027a24ec64d892c813b006499e816d121212cc34b837904b61a443be809d09b1221e130920f0205220e21a90470a9d02a60548feb00ae206a43ec87906f24cf243cc69b096602cc3488621088d21d648486ff10bb12cc05993a90b69214e55c92bd15c5214600c8e8321ae00da421c5db0dfe1be42d886850e950c2e18582fd0259049e00c8126907b176c3024829a7e22ae23f5c6c111e91d2e2ed874e8e23006496546d98032082c95986271d09196e36086571dea1da2288c62726e51116652844484af1a5c69741b18e72214a064c69d0e7501be20e854880db028c096813102163cfa035c37902e5009e022826f03b602547d18256804b3c1c0a04019a11601ac013806f00da009400c80c9025a06c428845ef8af6223a288d09707a60d12064c02706ba01ac037806d22da41cc0649363072a1444035802705da246448f911b1219165e1f384108a23086401382ed0b2e14442f785978cca19bc4834511804e0bb410c88fe80d701bc03581b104a1127634d8d9886c30d5c128435f8d420ca20d8c357004d032e2888f5e8193009c1a8907c817715bc78a407183ee4362030c1010b420592006c2110019009e038802700c203242b387ea80e303240658027804e032405d81b10176214403888c102420d4c42e4071804e032405d8071118203248d388da83630d4c1b040cd8e06153a013c061004e2274064908b004e229c065c567222101860658061105101c61af871080c302ec066806106be0184465806f00e2032c32d86ab0db201ac46d81c321c60f2448f82c7211209341088842819b032c06485670b2e164446d88c10a424db44608e9510b9032e06680c90ace032c8448d1711bd032e06587232106233433788d4819b4d9c064c0c9004e01c4035874b01961c8c84180cd093a22843378898819b01c43a580c901964084013806b1079032e03780710cb6033406581b090e3086486c474b8e96009c43840c98e96009c038806b0192422424e889c8fd732ac46840c98e96009c038806b10ea032424e88ac8193009c06487eb22cd21d6013904310e3032444e474b8e9621461ad80ba8e971d2c0358071004e20f624e88a69053422c8b3474b81921c4c0138ed3112117be33488f8819301c4035849c817720c4038806d00d6009400c85ef017614cc09981e72126429c30180c910ba236c0908d1d1ac6157c6b540c980da01ac00c80250a6604cc0f3856723ce20f205dc0c901763b5445a40bb819202ec2f7882906c201b403581e702321d2c41eced510a11d2e037802506220bcc48a40c98bde20a441888c101920d862c8806081931b64037806d00d6426c41e40bb8bde20a441886d900da01ac05d88c10192426c43840bb8bde20a4036806b0e9602ec0b480c98b220d8205dc0c9017601b441481d30b2201bc23b92e90a92472c2148b5f0e5615ec9bb88d08e9701b40358025003204cc4628c8b03cd17be3a585ef212a425a3a5c0c90176072a2f7c0c90176072c41488310db20334064806f00da01ac0b48d9f0b22232c0e18d8910ea) (q (ReplayFast.packedGroup 6 0x454006870b0e4a0db21b5c8a9027a003476a866514662b041b587230d7e1d2c55d43fb8b3e37f21b6c6b90d2e1a042f089050e9e07061fd8510801b003479981c085c705740b082e315a107060e0832d95da3b5456141c1827a003438f81c10cde279c08e831518fe247a0e0c1c106da00320e0c66f027900360e0902115920704810832d001a17bc46d8aed15b216343eb45efa21a1d22006c00d0e3e236c57689e50bde2b0a46dc32d0e3e2fac09e471fa21a256a006c71f065a04f4454866f03720f146208395135a33d4006815d023205fa454c9611daa2552196c32d145a22a44eb8d771e1122a60e08dcd15920cb60e09021065922862b6854a865b070408a832d115228f45768adb12c2484c16789ad08aa279c17a83110232234c4508ad0915322a40e0832d159922a60e0832d0e932b845718ad50b1a1d22196c115065a236c51d895f158622a456748db822a0cb446d910d0cde28f456288a915a1236e08a832d146e256c55f8acb11531494962896c900b2b8c2c68ad48e93256c55b8ad48e3f2ab4576432d8a4e234c9c085db065915ae9df8b0e838304542b381c114da29c44a1871f0b26299c53581bb0bfa4a6c2dd85bd14c6441c43a8a68838304543a481c10b26159c2b58b2515ae06e41e283951882441c65d89aa8ad704540e0859312b10706402856b0e92159c46d81c10faf2b645768f21111e0e544f290e5001d070639e83630cde22a44528adb037243e479e8f2103820f24284819b05461f5a46dc56711b620142b5874917d70454385866f037231044d687bb8d3a45022b5c95b0f7604542c98ad50372159c2b54ab7837e43e436a83c88f772b8c2b387ba8e932adc7ef8748964b360c2b58ad895af06fc94549598ace2564666928a959b19bc55348db91b62bb2402c567221a201255bc35b156d2b2638f8a6c956f229c1a98ab519f20bd49a6910c956b256c9a789e085c7149c9c042db85b60b8c06a47558eaa068472847c381ca1f0a41bc5a3106d27d61e989f495670a7c7174ab18b7a17fa557c5bd1f4d2ab681e8ed315852aa683a9202954f2b6489a8ac2916b12cc45a4aa59e12279a48fc91f13cd2a8e1278aa1049520d6127883504952a8607a807c914f229c51e464f8dfe193a48fc1ff135904f65718ed5157d045609e811507030ea41c0838711591666175891e8afb0724306456b8bfa49ec7904115a11604f42be811515662ae433292a91569045608a85990ad529be0ae82f32279006600c8e8894cb00647354a0b8032282a51fc0191d0928e600c8e82903b006440e4a3180322c924fac0191b9d27be00c8d3293c7006470a49df803235ba432c01910c9231e00c88c69353006480247df80321f7a195c01906551e7600c879c8c47006431145c78032171a4aec0191b35255e00c9002815b0064056495180324c3249dc0192835248e00c8cf2923f0064803491b80324e7248cc0192205241e00c93468c9b006432648cb803231c217fc01905fd227600c92fc90530064959430980320c223c9c0191ccd1df600c8e6c8dcb0064603465780321df22c1c0191ddd035600c80d4806f006401b456d80323b3a2b5c1150b0615ac562856d157915ae2b58cab15b6279c414890e8b07160c2be87830279160e2c181150ad615f409e86570dca2b1232bc521230e1b94555458391aa0456845857d027a195c5368a73128604543c189d70b06463c2ed8d0914d11e0e3868efe8dcb44a433292a91581195e32b86e512c2279c4648ce08dcb49b4496893313bd195e2be813d07121c3473c86570dca214c4b0811f037214f40bf851f0a4605749c08ad08dcb161c3c9872b08161b9446589508afb15f455b8ab314ca04f444e8953156e1e0c4ee8953023a06e41f9831102fe0e54179815d188241dc4d44783956e0bf40dc8c410f0626a22bed08b0af923361c588cc91eb06e41e448cd84c248d2427d1590c1115f609e86570afa213c46691291d56279a466c70d129e44a45768a7312c226b4462c1b9188122662ed89088afb195c2be884f958a19bc561457d8cae23242be46b79c4626b22bec521230e32ac555413da11604f22b6c9551b76277a09ec13d0afa15b446686a10d7212cc35b876103e61be415e89048afb15b409e857d1566226442788c18bb6405a44ccab914ca254c44c8ab1037e15ac46248998bb62262427cab1157244d455648058f762b8a08ac11514c515f6427857d0ad6201429c86e50e5623d22becae30afa1eea427c84f0279045608a8a66900b214c2058aa3226a2a822dac7250e9515b6845856c83cb07942da456d827a20142b68ab91182405c2ed8906921b1aa478248c195722304483c56b158a23fe78a84011e3123e60df89609183176c53987250ea60e548ac93448adb23042b68715158515b64608ab70ada3d5c56c456d8ada236e81e872a915b1c9445648c18cde2302402c8c1100a227455b48059182236c47c8aed100a453c3c948f98cde23d65558adb253e2b1246dc8c111b62aa457681151585236e460866f027a2aac41e856723122b1246acad515c644d455f48c18cae2aca340c7250d01213e2ed911e8d031ae43a5413da11604f4460868111aa213c5188ab313521a846cc8fa113b9213e46486811182213c5658ad10cca27bc566484f827a230434085230d423124200884f147d) (ReplayFast.packedGroup 6 0x21a45bc88490ae62d3a424c58d10d2345c5c8458d90d219944248b850b1a274e5af872a9093199443492471a2e15ec5a443c78bfa21241e349c5870e0e9c95b49b985da4e0a4dbcae50cda2e424d5ce6916c5268e85f84f7131d264e9af834483e707cc348498f8a4e4f2a4aac95506952636917938f093d26161d683dc92f302f493742338e4e0d1c1a48233027e3dd24bbc70b0a4e1c124b4c70b0ada25424afc7390db90ece1d983b501a9255617d83310282041419049498d42154a453c12b114d250e9ad854a927f1814463860c926728c42a7493180be497a48fc11d111f06e435f41af835e1822434c391101f1c9c11788688bdf149c2f7439187221994337880f1daa2d5a2bec57d01a9203e39383910cde203c48f8673045e223c4998ac3140a24c48ad8b1492630bec1a98347069606ac0a0810502223412494c347069606ac3108024911f24c41c8866f111e2354499934f1495223e498830d045e1c9c40783910cde19cc4998ac3150604740dc888f0b0e2c544948b411e76292c35f8949137124ce2bd83910cde203c395891fa07a4b22407c3910cca19bc4078b57226a2e0243fd01709fe437a407c3910cde19cc55383910cde203c76a8b4a901f4ac411783910cde24c439380231266203c33781bb045e247c3938a83111e281417d835310fe0d1a499c3910cde247c655480f86ae23544078a4b269e2812498c3910cde3b544bc491f8b1a15ec5a548df9daa2c52402cfab04a10e461c8880489370fdc24d48a7825200da1c8c6690722247a340c1c908af0d5c17583e087234f543938675004625541c88977157e08bc1ab88d52562292440788de845b0e9c116439192aa1c9c33a84570e52008c117835711aa0e44340895b114e4d3c4f082fb101e24c44a18aca92632ee46ee439191aa0d5c117872700464ac4407893107223bcc50f934f14b50e46393899312fe17344a190b10d560e42498c02306ae1c9c11792b1101e23544949035126224fc49989f2927f15ec46a8d031e12290a498c9691262337449f49598a4a17344b649558e4e3b544bb8a8116aa08bc0dc9311149231044db894990fe0c0c1a7907520ed250e2e68fcd068d24a6385859111a63814587491f9daa2d3a46dc62112a1201676a8b508c4712542a745ef8e1647fc77b445788ae17bc5bd866916f2188c40248d5874e0d5c8d1480594264aec44789848fdb1fb409645ef900a263c22b85ef171a22a63898d528bdf17bc50d862386a6188a36cc7250db2261a402c80508ae19a445483530c46250a454c4570cd222a41d383572346250a454c8a90bde2762454c58d156d188e77d821708aa0e24386830300461c9c117834b16ea1c443119276901f0bec46e86c30fef04141a544578e52115c007822f0e4e188432c86ab0fee203c33a8681123e2afa407c7270c4208bc32c86ab27aa2e5448f8b508fef2b5433a8b7a88af203c22b88a911aa25543fb8805a26a25da3fbc8050e4e18843fb822f0cb21aac46d891f11be292248fc5c52161237e9a78a0091b744d45aa47f780461fda46ac8db1151201646a8805127e264c4a4891f1251235652b8a95172a331c4c748a9901e2dfc7798b468d8720a4839445788ae1c2c01188a908aa237c33488d50d86263246ac66911aa28649a78a5491ab1c2c01186c38e4e188411792b10d8522a63eb880f100a24fc4c98949073646544bb4805900a44d45244805a26a2d546638a808faf3b545a346c385c20d5c9cd8c0d13dd115e407802308ae4abc36188050fee22a446a89310fae24fa46ac57f1b7647023fbd0730fee2372402c6690e522e449c58d168fef1c34393862125624bd441446c3972a46145974457901e008c402895911aa1c9c310822f0cb21b0c36287f705f60d4c1a58457068d25665468b7b138a29445bf891f859e3ea23fbc7f71151203e407891f21be1b0446d89558cd2250a48fc80f123e4f5446d86691526263491889c8923f203c48f866927aa250e89a8b4e923f115446fca57131e4d3c50d48dba26a2d4246ac8d50e5219a4549898d27162ada46acb2f23522e32402c805164622a689a8b10901f2dec33493d516f1201622a87f78e52274c3fb898522a2284a3fbc7290afe33243eb89d9156e24c23ebc2f5225244544bb474b83921fda3a4c107025d1cb659e85c10b9a2af238fc2e1270a44b2340c00d15ca203c57743fb8d861b1406a437b8d86418c27a8768801b422c006436da72e00620e0c6b90d2e070448242e387520e1c392901721be0dec6da41158a4e4ad2006c00d0f2222a408a81cf05c60fec5398adb03720db44f3811d0d0226b435fd22703091a0608e83f3221229bc188436d837211141b643fb85c622a408a83fb14d606ec2c68511a4d617f21fdc8a9001a144408a88d485c722a408a82e315b629cc0dc800d088a17f42dd88d085c722a408a800d07f60b8c28889d714d617be08e858d21690fee1fd88a9022a00342f78a6b0376163446f85fc8bdf00341fd851111510fee4548115039e29b440281b906db0d4c1fd42e3956a28da08ac11511520034385813d06da0b8c91085ef123e0dac4f345ef8a22268c4eb81ff06d7047418a42e386da22a408a836b14e6279c51e81b9023a0b8c0bf436d822a0034385872d06da17861c48d1e8a2306e41e283951daa19947a08ac086db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197e07489b28c0f1bf432f45458a8a181a035c1a700d5221e1c5888693d30adc73d437b8c3a0dea4f2c52925710a6614c868e8f1b01a43c641d181ba0742480c2fb120127861528e4a8f6b0b1c3da479d803e1e7249dc0e71b79004e0c78012904f209c49d49df8d3a50524ecc9d916b126de2718dee9367063c9964919a4aa246232fc7030cbe4e02322c645132f017421f493f8d423d2c49f498f8e0614ac2948829064525d646f8ee2916701fc45949638846167a4a5c0c51d5124d610b805d064d24ce2b3860d0575248e7c684988e230d741c687030a5614a438848df88561064453856d1a0919965ca866517350a1e1438dc28af715ec2c38b148aff1a944db4415882a237c4f844158afe473200bc0170fc6105246fc57f2361225e7718e0f1d49212621184dc902f04b401b841900311f7e6768cdb19d236e2155c2ab0b8244ea3ebc6a108461f5c8044335866a199447e476586ee069c09b83208bbb17744d44715838e1f7a236c4f308d90fc604983f08e27263c469465f8bb6197a336cfb70c11197e1bb87528c9f225c85990ca8c634bfc64684791d1d10d68f28b6c87e3047c00143918262000a056c02307221c24056872507e2186c34c8c3d265610d444e8705241215b22b9c7090c62205a1f8c0ad0e4a0e4438480230c361a649ea90d9187a442c904821904360fc401983070e0a28fc0888f95076e3c746ba82230d8e12ec21285730c9d0fc634c861b0e120fc2327c7290ec918e605780248ae71c54389857288431f04643874e86f7107c911432fa5ea04ba192c0cf004908c630c908107da49020d7c253065e0932056c39106f63c040d7837b015a0e4411883250c9e4cc42108f170ace18e433a8d1713d118e668b8a2884630d4c10c8d8d0462197c2a38556864b0c94334925a864b27943368a208463086419241af86f60e4478081af0cea19a41bd83910462108499889e0846306bc33a866913c20e441bd864f1bb6353c2a741af861a0dec056839100461a6486c8c3d265648240fb8429035e18e43368ac30af608c231ccae70b1e3b322bbc5911dc615dc29483bd8a5618f21bdc39106f6436410c83bd13f63bcc4f643bd8b0e0e4486c821922620dee1c8830d109219a486c81f706f62764118437b8722436410d81f70d32482430d910b187a212438480230e4e08bc922837b21021f141f68639113a4cbc4a88d11181a28fc8a683bd02220d5c1208edb27be088c1ca82551246237c6278d1703660f1453e49238242161c6bf86d51ab9237e39489b31d8e29e2424d26d015a237a32fc9230e72412a1f8c63d12ae25741f883031d8118f610d820d006d18e6011865f2412086c01b461f87560d12303c10b245d15de31c86ff0a910c960118639064a154e30e861f114d0ece35389de84631cac68b8848835f186421a8968815b0e4434f823107661b8c17786db0046193486c86bb0b8e090411a813f068a02b40d743b387221a7c87f8577072208c434f86e30db64ccc17785530c0e248c1d9460781a213fc30343b38d3e18f49958023241200dc37182ef26663ecc38480d521b204fc68f83b3267521a61eb86088fbf1774304463d803a10d43ef863c87670ecc1c947dfa6561c2401186350dfe1be4499457787221ca42bb8b5f0ecb232439545538d3e4824384802323e640ac2a9933505da0bbc27c886921b2347c2e3821904820e4c09f83b3264d15de3938c4d0c3208bc49a841f248108c62bb823107221a7c011864d003a48242b684290fbe17ac3b2854d0ace4d844e948a98f8212623efc57704620e4401187df26c210a4454894a8aef15dc39482bb13a5252e932849f048a1a7c31a9265093e1be499c49458afe2bea454c56713a515de11883910d3e008c39487df1ffe499c20081f70432376c28f82bb0a7215da424c6e70e260c3c51245779a2e3b344fd43bd892208e48404231872208c41de93332182345c2bb884915d622a456e4923a412008c1a982fb043217ac31b83230c3a229c9a948cf8372252a424c66d132e2e1458381bf1635205e2a087048ecb0414096805b0c7b008c31e8637086a248a1dec23107221a7c7a490c1136e482499a9333039e21a4019845f077a22e43b28c4f20ea1b8c17782e50142205c6b98d1712c51d9612290d8877b0e4434f9209266a21a47a49333039e430401183bd20ea04144f9821513ae41ac12188170dc21aac3b28dfd216221244a28974877b0e4434f9209266a21a41838f49136e4ccc0e790c113e6086410a8131212641ac7278243047202fc05e834508ee0ef408b83791ad24c5c4674869804621a24f9d0d90721275e6478d69029e37f24dbc42f1b624f12434c0371246107c8504577953619b453a423187221a7c0118727189a499c30c805f0aee4cac920823112d115de1c889350722313430c841f265d15ce589926d14050e462b986250721114639284508ae7275c2b983910aee43a40118a008aef21a44f989b70e5215dc336813c8aef2b7c5a785771a2d27ce2b989d7072221a401189f321d2280641f8697118d27ce332867313c32bac7798ac093af21a44eb8b5f0e5615ec2c38b1093b3161c2bd8b1293af19944348b5f13ae3b4c58949d796be456a2b9c3910c4a15ca3ebd3892419163616393828ae716343eb88a90ae5212651c8909096625e41b445738b1a) (ReplayFast.packedGroup 6 0x10d40458690925f086440d45358a7e14d429c49018c4e12c23e1c03f0f85237647080d3062d19f605f80c10d9510d609386870cfa031421a42f18c4e0c0215cc2b905e120ce9088832910b2cac58c8ecb164120ce4198eb508e23aca202c885080a2cc2204ca5917262a5c5cb92eb171d0afe34d9041057e1a32202c40508122c0a442c40708122be21ffcec507fd0d461a88b9c8ecb1a6c26e474b837606e454747118ada25d2334c6ff194215b222ec45d20d2239c06981f286031a5c180868c8307232c18081828ccb00cc27ac4b9273d08464428210899f47c429d449d8cc62732229c92f139d0d4633286690cde2e42155c2ab05390c5e13380068423321446e907304160d4418b8210871b10043b2435d966e26649a58b72862f318c38884ce84230d4424e9073062e08641c6835d0e960c9c108845312020c7c0158ff312ba0eb41d580d5092e13ec302445386a241cc10580230e210846839821904220d4424e83271e660c5c105838d06ba1d2c2b3859112020c7c229802b020e3fcc4ae8395075a0eac78e80d51bc213d41f181b313a6394c46f8a57125f2c2459b892f133113d611a82430696126437c84fd09ea1a524aec3db046a0d1249ac9d91355237e5858b39125e266a3b2c53f162e2ce44b78b1f12b22912388c32711be1c44771435191ba32141a846c38576166c35ec5e714cd111e726844710a1126e4c983e0886b189c3488ef90d950d468398351071a0d7418b831f1202041c0858435075a0e5479982bb08a608645048a74886b0d7422984cf20e608449928a7c86a310d41d38c63025241cc10b820b06ba290c11a8350886b0c9c21a812906ba114c83982170416126c37d86f90a921064650803689370d742299073062e0c9c49a83ad02820d2c11c849b018e26c224dc20b064e1c34361895d093512c635e84b1208110d619385950a86151c094835d08a641cc10c8211071a10d43878a81072a0eb43b28a09015a2e743ad874495031be444d8a7d868a08d476c822b0582001a44dd35f07b910d6839835d08a60c5c10c838d064e1c3449a8395075a1d940a08a090696179c11c8a7d015a2e7421a889a94fb3c0c9428498926b24d49af834894eb02b451d8a57173929c65c38b7d0cc62e0a537c49504a1282650485b294cf1d6c7504a5194a227421a8c3e106a22674428435186a20f82531cb350b022e0a52bd11b14ab265459a934b16dd29464cd8a2920522c2a21ad11b086928ce2058b3693572dbc74c8b34886b2dbc5198b82855726ac155866322de10d2155c2ab16e216f45ad49ab94a2198c4d54a5185562e1251dc999166e2dcc6e28b868eb74afc3ad8cbf0b7a2d82519c5c1211d26164e58671139d25562588222926b0d1c11a83e0890f25845558ab907e226b2222c445091a12042438c9c914726445b5934b1661194e82d88e0896b00cc21e4445946611f42428cb287ff2bb4555850f15b50c9e1ae832686a31dec67a4327864e0e341a88a3b05d603cc1f14351864e0e346a4907306a208641ff849d1b390ffe1c6832706a2082c1ff8251126a1534019838d0e1a0bec222895c87ff08d410c8a6286a341cc193838d0e1a085c105835104a212d446e82fb07fe04a404681270e221c14222c33f07b50ffe1288c3d07fe00bc22f864f08890ffe46e812905f60e3438687110a9a049c1ff87050ca60cfc160868c896b20b41a8c8a3071a0c9c1058217011a153425a82eb1e6608d416e80d508a612e401988dd075a0d141a8935f1f721822451c2350416085c193838d11ba22144aa812914863974451935f130a0502451c2fb069611dc37c8ca111460ffc2a64a43a34a0e9c51bd075068912a626084a891473bd452b489fa46612ea44dca43211d21ce52a8c78888b226c4518663113d0d46193838d0b3e0d4409482b5110a111423080d11e0605040b444458bce11a452842b5856a11122a6c2ff146d0ad686082b486a321cc2a64327871a1c341ae835114ce3f8419386fd0e02013c1974a6786a20d741c6824328160f8a1a8c38d0e1a347c533835d04a63ccc1a88219001d0536720814d1b2d29b634e912c86a318841a84a6794ce41ca535c7c91e6203646854a6994d2190c3238e9294d338ec3208e4494cf08d410c82ed06ba298e7998955001d296e6878e2904de396a52bce630d29295671d84731c7d001e003868e94a31cb475042bf857e099a348c68f0d2202340934a339d6a122c64f46538ca6398a1a8c3511465133e46e84cf0e924692525c033004204ba524c0bf019e07324aac38d05f61c9c1a383ad05f61c9c4aa4a33871a1c34519472d8e5a2cf45638adc94872d745b985cd173d28ee727807d02560c9a15ac58b0af22d3214ec2b5053928de453832094672374480872725e9114e1c682fb0e4e114c1d6822f12a928b6354828c94532e2c0dd899a944b2d340dd897a9443142c584429d96962e242e6829c856b4a3415a829c863f0c7c190805b03a9287e28991709437183473b8c648aef10a42bb4a19a1d2125c73b8f4692c7234c4b18da6942733146658f08880716ec8f640cb8806032a502c5730a95280e5798af4940303044d849fb83ee046485649f3854640b24f8c11f024224b24f6c2190f7d17b621793c08aa736142f68553215926de0758e808f3b1c64660402d805a1e724d9c0e9136d)) (q (ReplayFast.packedGroup 6 0xd4c22a88711e5a363410582170306229c54080ad06a611546c6908b019a21c48d681f71192121c45184050a6a17aa0c1c0cd06a6115443882111b1a422c8d680ad119d03361a981a708aa084417d80ad0e1a060c0668119279204a40958aa7024e193c387872106da1d6c2f381cf14a22aec0e18cf712ea1d14583839b01262902066c18306a6069c22a887105f602b41088f2d1b1a1ce41058217211603343348ad5083234143ad85e7039e18a416f8d1907421aec11a82ef09760c0437c80af0696252c66c4629880207dc46e86910c1e424c09f87df067a18a431788988fbf20140574691862e034c329418386a6069c10882fb0e1a0bc4094812b154e049c3ef86970c9e2b5c0c1464fa7a61c14114866883070d4c0d380ad08aa1f7c845869711ce0bc4095821102522a9c09386fb0e1e13d40c185490b3e218c76c86910d5622a41d0823d0c9d22a65788ac5247a2b4244cc8f1172d218e1278f8314cd1f7e0d382f1025608441a98129154e049c43882fb0e1a1f7c10586690e0a1c8400747df88aa412c39c8aa30dd308a4115831685e30d4c22a88711e5a363439c820b042e033417889aa8c2328ec588866314c517ae3338b348bc72d4c598890f16f914f65198b08887f18bc37486110a7a2cd221dca9714ee2a14547929f14f50f1e349868d0d92395a1b6ca0100f62af2190c8250e721c3461985ea834f0bec1a98fdf0642069c438836d0bc608440568b0306a62154229800f1496265c3928ac115de0b3c21d8a7103860f1a21dc8990b6a013c454436da5120844056835310aa0c8c8d6832107e2085c0d388991582073c2cd81c31bf900be10b8ff3087e00bc1624321834e0d4c386882b064204a409588d0864321c40d3835306421ce470d85271b4e234c33283530646085c21d84951fbe4f0c10881cf1056424c283836c834f0d4c42a870d034e046447687a110c621c47ef835310aa084405687df126b2c0c2298663126923b60d3811906a602b4108870d025204ac4688fdf038320ec437888b132623b20d3c21106a62154056870d064608648d687250382069c7ef88cf87e2114c45ec7df0cc6276452a47df96a6228c347c56f1661069e1a98fdf06a61c940d3870d10aa0704011836d84220d4c42a83230416086410b91ad06421ce41b68725015a1c3452b8a3f131e1a3c9cb88bd153a1f7c4cc48bd95f62b9c3efc1cf0fbe08d419e88bc8fbf073c2478ce30ace29bc3ef82c70c8e2e0c46783c686db1c94011870d06da28fa4c7c3210e720c8c10b820b10aa1c344c78117147d2c465b58b3115e63a62587cd2121212c1e0e1897b13124a3c4c149759376270c4e39257228d0db62b6897506d9280655e859114012c0e5738a9c88a726640dc845295f72654331899087e3269c4a68a7707e229ea57acccf20512bce8aa8b3095772aec4d34aef9c562732575c60118820e8a55ace23156a0f12573ca970cc62a6255dc94d14ee2aec81441a782e6069c0d4875292c7258c302479f80ba16743d08317017e033c3cf807d15b12b9601f829495c726a48154ae1931e152a56fc23527052b764a58a39158d2b2655384b0927311dc08b893906890dc610b820b0d2e0bec79693831a322b2417782350962171c09f8477068a0dc408b4a37946e0dfa56cc44b02d12b5e18e832895ab19a44e98acf892a152a1fcc69707f21b6a178c43b272e232c1784a118f824e2417848a79fe610fc4ab82f089eb08a4551426385f60d2c7de84f483eb3634094812b024e0bec77d82110a4e1994453822903ea098c5638a11068a06b428390be959b1bfc56393250a0e3ee42d94acb893208f41d04ac9811a02e41b444b1824e12c401b4a759db23c746c88a7506892b1e8b0930b0b65218e34b86b903821b7c37c8d9110c5178e67785e2888f0de42234aa78186252c650814126491a3e17d870d11a215b4094854a89eb0bec1a382111b1a3bec7d58aa6858b082c51c84f510510af616282bd0d1d2b062b3883d05752a9e1a58a75a18a092251fc127006e0ff434686930d92099a4c9c1b91e75258e7db8a74922b412c39c8d8d025612c445382291546108c4c9824a883b3634094904b0e4a0bec386841d114e08a448a441d883a0ff45f148d18e4a049c38293d3045215b243cc2fb0e1a23a4259832304160afc37f86f9267a2424283887926491b6677d838918c60bec38686d890f34e8443c48998e4a0bec38684510bb616d4675884303ca28fc344820b2645178e46885e50bc62b02389c7d90966258c2a3871283831ae40e0874e90bb176c421889910ba475a391c7230d822a9a561c5db23222142560c9a904ad2a561c48a948387070c0dc89888e971d2c67d4abf89fe181255ec59114e92aee3a5894c8a6b14d46248b6a94c7298c52a4ab780ba01543b24ab5837224aa556c09304e92a9e3108de91db2196254dc2cf25bd15ee2bd92de91bf266c4e88a9f0372237a54ac69b065111162ce84449527398c36d48e791ce117401a82f0951b05ac08b4a83a682295a540c7391a320fe694393890f8200d41fc830094fb014c8e9807c91bb255c21a88dc94eb39dc0e5860c8c5335c4701814f192d0336066854f0416085c33444358c5210d2533c66d00f90336066832294af263c2a749d38cd2153a4d5c43b272e232c31388dc9327486c26e4435824e) (ReplayFast.packedGroup 6 0x4bcc7dc834485fb179c7508e911d3a323c239872c85e306b485f4265870e0e9c6da8265104d0b7e1d7872510c90b1635c8d7485330e2c130829880b3277c02c8654850f12cc3b0867d06d1098e25082178d56355a108c5752451082e250919e83eb35d46ab826701a6416a0e1c725077604fc1a741c18d921b1c06a405780ae0a1a095cb0102562be20b4c2550942088a093c12721d104be4dd809315f904ae2b48afc8253041418c402f805e1c9c17d8353045e1c34494402f86aa04ac0178783025104ae094812b015a0e2441284552096085c0fb83531e5a0bf40178211152a0464097874902160e0c1bf933d04aa0e54729816904e62a6c53c412b8712412c10b835305fa1c941db92370db204341a441298252070c0e0812b042211541a9802f015a23a436181190d4240ac90d8a1b09ba159c1c6412b805e070c0e0835308aa0dc46c64129838211540e1802f0fae0d4c10881f5025204ac564820b09e907d601781c303820bec1a984551b1a082c10b866904c612cc99e830103ea141c9b4426383820d4c6c6820b042e00bc22a81c30d42084417d8ac900561b6c35d81f5127204fc5714219a63a2bc20fac2352055070e01781c1015a070c10c826311d207d2131c1c103860864017869b06a6115410889ed125e186c3cf4219805e1a6c1a98455042204a40958aa7086a2b24105891483870d4c22a802f038621e40e180ad06a6363410c81f483870d4c6c6802f0386086415e41c1838200bc3508e1a838311541a9802f015a070410c826303820d4c0178219057a070c386831d1ee50af6211800e83873cb439c8a8283830d4c01780ad03860704131c87903eb22f496f835c838302b41a98d8d023200bc108841d105607020e1c3530e4a00bc10c85530e1a24bc30d9417083e10cc19783230d4a1c0417f84330c75069e53e824c8307162c50f4169899e2cca093d2e1136102ee32090e2805f02ec38685e1005d02ee0938353017600bc77d8217043207dc17e88551a460e24056821110621d241c1837f04aa0e540c14127805e0e243868d1f02d20d4c0178efb042e318c1058a390712153425c85b71a4604a442882fd262a02b442a8127042202ec08c844721ba28dc11a81a7039e25e455d81f50386299466b41a7805e0d4c77d820b042e348c631812704321c4400740bb86a63f7c017890b005e05a41a98efb042e082c6318ac30176069a0fac99916122bd44e741a7842202b41a9802f1df6086421d82fd10aa0aec2298a7103862baa0b4d08b02d1049e63181290ada049c8fb41839606394c763845282d31c3401783531df60bf442a8d230712347c0b48217043202b4108874916060dfc2298395156905a60b480ad06a600bc17e88551df608441c48d230416046410b8c630e22073c4c385e70eb62aec0e18dfe82d30d4c386802f1df60e2410c80cd9a3e003a05dc02f06a63bec10b8d2302521b62017d08b005e04640d380ad019a08441a9870d10e207d415e870d005e0d4c0d382fb08aa21c406681f5017619140b482112096098c39c822b1db20b141a482df0dfe1a4c9c4818285bf041417d870d159a1c12162c4551db208ac114821126022b1c8b08add0a5a278c0278c7681770d4c0d38871019a00bc0fa80ad0232084438680bb057b07dc18e8d1f063d02ee0178353034e03340fa845510e21bec9e584b9132e4e2437c81690422412c39c80bb05be060e56586e881771be437d82bd158d00be1a981a7019a05a41788d8d042e0864105802f01760b1411c81830dfe328451c41838306141c17d93b90b66189c6438498858b0d4c0d380cd0176060c2838d8d02d20bc40568455042e082c10882fb058a0d1c2d983950b76237c13fc7170e89060e6c6821704160bec108834b069208ac56e40bb86a6069c6c68219019a05a417880ad08aa46b410b820b1e5a084437d86f90e1e09fc19085070b660fc446f85bb0e8a22641cd93070306293420580ba86431ce41a28adf0dd109fe39c8add04fe503a178cd8d0422149c4158ae10a9e341424a8419039e20a48498507027e28220b4d08b02d10b7e12790c506890b1651c894b25f505a605682c51192167416f843702d20bc408c8a4b08be3acc29f8b17166a113455c42f1858a0d4c22a80ad05be10dc7968d8d0e7246b400784870b3a239c41942df858a0d4c17d8219104a0c8c39c935d05bd0b160668353034e0bc40fac129025620ac16281f485e3069c17842df8c761be41904183a61e29da0b4c40510a503368458169042202b40d3845510e203340c1811905be07dc18f82170416229c1fc431f881210fc45886630a790b7e16f8353034e412c39c80cd08aa21c40b481830f42292c53a899707421be41318d1914222b2a16fc1a7042202b422a8871019a060c08c8935081105a61a98831030605a40668353034e1154438800f0d2e239c34b80ad08aa0c74105843704220bec525831f0b3a237c16f8ed904720e842349325158a4a8c56842df8d2e0d2c1a286f91e3a0e820b4c1a708aa060c08c80cd10e202b4108904b02d20084027908b0e72117421b859d11be1c5c16f8d190d5611a44544169a1160d4c0d380cd03060db4825873908aa08442ce87a1149604bc53a810507421be49928263260208ac03e92f102d10e8644f830086db21c400742df8b3a258c3084183819a))) (q (q (ReplayFast.packedGroup 6 0xbf61f18f42852b167c15a8c8f1e06267423086e51d22343474e82fd00760d7414a81310ee235a43e68d0110c2374c7a242d79ce20efc74383e105463c0c4ce82d708c23a843e387cd1d22066c3e88e7d09de1cfc74b8e8b1d461a2472c469186ae1c9c11788d50a9a162c3488e59227e3c72348c58b075a0d5c1178e41191e0efc7fe8f870f961a446fe814f15b235a2348cff5039a03bc7388cbd1a19162e1ab822f1c821c9c2a688d50c7e0efc743896b0b164edc83a82e11b221edc6ea90551cb119361fc8b968c3f16f470543f996fa2d4c1088990865f15dc118820d0c361a6419786e9062e0fe405f92ce8be316448748e7706d217c22c1c65725ee160a2b5c961132a19ac4cc43138aee0c4a231ceab166d0c4e7998c3d21b210040fb8313234a0e9c1c3907512b90c4e6808313232e15aa216c7090d32407220dc401077707dc40d42658dd2187c18b40cf8e1230f486c861b0d3210b420d8425041a193413280cf0e4e08bc60642658b360aec13285e708c5033e3748691062e28e406783ab0e2a0d12162c7090e4a1ae448282c50e9e355c1dd83b7274213dc9eb46698c36001a231cd010262118a2abc57121310fc630d9224877b0b7c39c83bd0e4a20741f843bd90fe405c1d786691dd606b4993921486f718641bd932e84631c9c1178231187901be0378557077a4f121f8c5270d32186c4bb83f1110622723cfc21f26f647f23c1c8cb09b1140614085008ec3224c24c41298e4e04a23a4c89b06891cb60ae838b246d171e34b85c70db51c7e130919a8e272cd409289948d9726d4092892a8ca7108c7a846278e060c1c4a1917a8c47047449545e58e1626e468f446988d2270a2b5c9371fc6281a24ec49d139d11a649589d1134225644dd431393f20c4c5224457a1be0ebc2f284570381118e80b875b1b0110c61e789e487bb188c2a542bda37e0af41d683dd0d3602bc63f8725202e24040d681e1069210c444e40af88d20eb406880cf0c561b2c3ad8dad08c6003c057842305c248540d9819f03c215242b384f58bfa2e2c5c3909d170502be23483ad0d3600bc27a80af0dd24c940cf8d35093102be06780af25f60d1418b854f027e1f6a234c3ad0d3600bc393822f25f64bcc23484318862458a15ec69b1e860af2258c9c7037624aa15ec3dd057a0e541d784b109db1d6c3a444b18e161a6c2448727045e188460693d30e060c1425886210e4e08bc9e987030e16303434d802f0ad611a459f83fa896312c4276804f00b6094a15ec3dd0cd21c7c34d862b0c4e0b841f08a491e061b9415e84dc8c4f1c7c1ee869b09ea1d6c3b044f58c560af21eec4f50e2500a61d680d1019e00bc36580290d3a0b8490a819f03c24c94346865309760f3c2a7402981a2033c36583ad005e189c39c83dd033e07841a2932504523b6470880290d29189e36581f3097600d4313831687c71ce41f1460f8e161cb4334875b0c1e0e543a4c27f1716266c5b085751e79183e3348c850c1d19a643f85e9202d183e315870b0e5a003c01787490d3a0b8410483e114923c0c3728a6d03ee084c40b8669006612ec470860f264a18bc225920a8e931d6c385872d005e1e7c3a487828ec300bc3b086e925f60d14225854e8f3f00bc39c87838ec21ba497d83450282112c01886910a9d1d8631586ff0c1e4c94225854f080218bc1a892c7213a4b4a396c727101e1884012896b075e1cb41fd807b05d620b21aac99d06a917962f290168e930b041ee8f030b31082618282088e5b179c3ad83ff056a167c761471f8e161c9c310802512d51c5e10f824a8e2b41d45044711839219b21b4c69b018212bc1b4470f8b221b6609d8ab70a7d1b2637f870327a10bc683a82f10c891b0e41f88c721d10c661178727003a01e42158319049e1c0c8fe46b5944e198c511467d86063252330ca150b0227e21fdc62107f50ffe1ff8b8714422bb2104c2091c411956484876101664cf44bc81a914c9193e57e8b01148225949ba8afe8c8b149c5044409875e21fc228868108120352314c8d31b4e167c2158419092a37c401b4611928a280a2f5c05b043d0fee393822f07f61962201c69b09aa1d94250808f0b4a100c0c24129825247222f0c835049e2a8c027854e8b93071c90a458b845e1c9c1f0896b25e643ca2b5c6a9045e1c7c2cf8ead00de1c9c2a6822f042627bc2b6889d25e6152c8e483ad0895154e49282d28a9b00c41828229063114fe79f8e0f0275027e2118f3f0276027c008453d81ee282a29ace5d049d14a67d88c6689eb1c2c1c38f72899f0b1c815448785e607dc21f446d8a3e152a234d1650b3e45ea22ec38f1dae3b8a22ac7f11fdd02762598103110e1bfc04e434b8b220d2a229c4a1088f0954349443f992a3cdc673443b83fe09ca21ac38f05c21a748c9443383fe248220ec70b05da1b8487486e327061fa416044098d92437a202c357045e25ac9798fb887f30bac16e871501a900a6019802887e3149c33241c3860e070a037c52900dd08ce183823287bf0ac4236438d88d61ad21c1c0e90b910b8e17191a480db0154036409d813a21f443a4371820e330a1b6c1890cc10d762b588d286ab067485f43538e164b8a1a5cd7b14310cbe2ec84b7195d0c8e0a28d8a86430e1c1d391a507be071c776854b128645a218fd2f51c010c760cf83448603) (ReplayFast.packedGroup 6 0x39464c906f0ee612f440180a70a36000c36784c11ada13e46b2408380c60d5c6af8bcd18fa1a0411585f308ca172416083e11ab2035480e86031ace137c76c8d6b1aaa066c0418ca8815f0d5c01480770e161644057812701c6250c0968031020a0d1441f83d304960d4c2f5412786ae01dc014859108123ccc115822f083a049c03c823d047214fc2e48321086a15f48748abf0b7613dc0f982c1072a09fc1a84127805201dc1178591024d02be6828ea50df614ac215854d102d00a60148131015d04de05686bc815f0d5c799822d005301dc057807906ae00a439283af0a9a205c0d88307020a0d22014c077015e01e41ab8029256208bc44e8129036100a603b80af1e660d5c0d88029047a290c9c88345075a0e5409b402980520d5c03b80af1e6606c424d83ad072a290c09bc1370c8a02b4276402986ae01dc05781b10e1601e4114822b047215b40148339067e1c1403d83ad01aa0e9c799870b06ae3c0c09b83e30c8a07241c7829323261a2c32941c99f224e84137402986ae0f849af82c100f208a42b68f33079e26749b882210b6646940e481d9005107268d28357264a08a476c81c9237e0e820e4d1a506ae4c9413241b18e1601e4066822901c60f72066c56d159e0062057c0771e660d5c057872505be0ebc80b8405019a0aec2cd81b11ad21e5c8888d00819b0d5c39283af202e0b7c39b87390a9a207443f8c7f1e6603344fa859908ae06b40f0932506923b041838627102e159c0109373015a405c2dd83570e4a207415e8b7d1e7a2642066c3570e4a0ebc80b8c7f10fe0f8477585ef04a502be03b8f3306ae02bc393822f105a1534170824f0bd6087c18c8294815f3ccc1ab80cd05c202bc0e482bb0b36323c14a82ab075a0f4c22593b11bf90aae0d88748852b0aec2cd8c8f14860efc6b4829507a6275a14ace41068a3a1c83a8dd50faa053c72c8dfd1b22067c78d41c986ae02bc52180cd0e16038c0e482ab075a1664225936b05ae397414a84b70b6213fc34a429587a63ccc1ab829485af02bc1ab824e85570d5c1a2810506ae1fb20e4c2e106ae07241d683cb07a6093c16b909283930bb41708f3306ae0d1417880290282153c018937b049d02be06682ed05c23ccc1ab8235015e04640e482bb0b36389c05685e3093a07fc35a41c9819a0aac1ab81c8855702bc066823505c23b641708f3305da0aac01480ad0a4e0d441fc849d256a1ad2155c2eb05c23dac79983570b3204dc4d1826f815a179c3ad8a5b08d102be7998357015e08b615d859b1ad2079e0568d00815f03341ab80af03934694878822c815f03341ab80af07a6079a057c0cd046a0bb47998357039200a417886290a4e0c1c5464029815a0d5c0578028839301dc06682e11db20724175835704de0bc4849426f84523ccc1ab909302e6050400e89d30142108c47b80ad0c1e26420e4c2dd05da0d5c7fa8f030ece0d5476e932506ae37a401440cd86ae033412840e38df61b22066c0cd1e660d5c19e81c906ae038c13780cd074e0cf41d68f33026e191414ac0ad0bce1d6c847426f819a0d5c07181e7867a424a071c0cd067e0ce4114807706ae0f343858f03250a0324129937b093103361ab825106ae01dc79980cd01c607262cd813103cd02be1ab80af0c99038e03b80e3071e0d5c160832881c70d5c06681e104521e7c12940cd86ae0f84799846520ea4d7c0cf8141022228242f380cd0576166c7508e871ce2323c6ea8d69033627f407182a3010200f40908f31161a13ac44240cd86ae41d41f0819f02820444504801d26be08a4799854b0ace094c10f81d9036602b415584f480ef0d5c03b8725075e405c43f800d0602101423080cd047a18c2066c35700ee1c941d79017080a21fc230800d08120f840d193710c6101de1ab8295075a033411782fd00ee0bac03e801d004205049b5932e80ef0bf414a8357019a0e9c13781c9045e0eb41ae91c908ee0d5c96780770e22199444e435d86ae22ec393854d0282007410f939a85fb0a541ab80cd0e4e09bc0e4822f075a0bf42cc835d26d6182427f901286bb0d5c06681c9117608bc14a83ad05fa0f2c0a0801d16ea2a8a17ec35710590726066822f052a09bc1ab81c907a64b3a066c26f1e660334306859d0bca003a066c26f052a0eb41d581c901aa3ccc1e980cd001e2afc37040cd852a0f34799940901990a5613782950c1a09bc1ab81c705fa1c9c117896b25e6050217ec26f038e0a543408f3306ae0bf403e801d02820d14115823d01aa0b0455f8da1001d0bf613781c7052a3ccc17e835718fa1a04160835d068a092612481410aa700c400e821e86bb08ac06a8abf0db6003a14ac26f1e660a541ae8727080a1822277ce3b09de390a1aec35705fa0f8214acf330b3a1c2c1378357038e0a54393822f0c7225aa14acf33052a0bf6176800e85af2dd40a0429586ae3ccc1ed9383001d09be79982b50b3e0d5c1df829520d6343416b83ab075a0e9c9b88dfd01b60bf431f8727045e1534720826f04d20b8473882a10aa509be1ab83bf04ce39647bf8f870f9632f473882431c4e09bc05684b085fb4dc400782ed05f90b5e1ab82b50b3e41ac686858b001e1b341768e7107c2037477382d700ca368a14acf33056a167c1ab83bf191e018c348800f0d9a0bb473880e305ae0e541d583ad052a)) (q (ReplayFast.packedGroup 6 0x3b407880ef1c6631d463c80631c7e139406b87f906b222dc1aed0751b9506c61a88c751c7d002e71f8e4309ca0d4406b80c100fe002c6cb8065033220443c587f91012145425e84c5098238e471e8edb0b42174c2ac87c51c81002e71f8e4309ca0d4406b80c1017e02e40058de501e61d9c63c8e33007601d40d8877286ab31e401d8e3f09ca0d449f9400b80fe38fc72184e506aa1fc4009800b06ba12a471e435d80c631e403d8ef486ab0d4471f80d701821fe428a84c5098238e471e87c51dea3904248815518f10d4671f80c108ca0d44720847b08de38e43c28e3a86a735441a08e3c86a338fc060835108fa1f1471c43519c7e11c471d43439b9641d46cb434182f2372c083836e867f1a24717432f916e053c7dd8d50865b31e46f28313916e053c1894319916e0c4e2258d50860f1a0c6a842fd80664e5c6d384ba80230bf418c8713002226541968b348023265418c8b3506260c1c54c8b8f005e288c389918d08024344008808f065d0cf61ca833982ba41e218cc70b063229743dd8312865b463420d911286270c1c54c89cd065a0b3c5cc82c7205627340178a23060e2a641898995160a024c197c1b903090cb61838a9911ea2652190c69924e10c664ca802f269e288a18bc0711f090c4e08e8994860f00bc488801885fb00bc51142f185e224b408f89dc85e327c408e895285d7086c36e42df8b5e4dca16ec17b008603fc040806909e20a943c38fb51ed21ddc0b280970b4212f425d42d787d2130c3c792ad012d0b4e2a3922e85831ad450e42bd8b7632b200fc01f275d0ad63678516855716842f3426fa82e09ba153c02f0046006214ac6cb133d09fe181882104df00bc00c409d8c36448c384838b013a0984433810312aa24641848cb11afa0df476888da8167422c19640598d4e186c130881b053202cc02c42658b021ea212ece3515d1093e1ad91a2849302b48458ac484630edc3a8422d95e229cc1cd8a3c84530e2c1308e4884371be43808f99264907ce184838483db023434f84410db63ecc27c8685214218dc82d805f03da16bc29e860883db17742d9820d147107a634f8e1a810b01a404284e91ef9078602f84290391076625889c7228e270a0e4c1e9005e087a0cdd1c704e504ee2c8813a826f0b3c13c40cf819e4b0c84640dd81ba371a067c4e1097e3dda053c467102902860758f4d1cc209a425e804c81070fdc21040778c0609742d9406f803a12d2033cd4718de05146c74029879e04b444e87f6803300a400c806700de02b41ab831280df0d5c0508f0126660d5c79980ad25de033a033c0ad00524ccc1ab80290e12006407180a100ce3ccc03b92e500de290c2f08e4f28160cbc33640778b3a2324098808280cf3ccc2cf82b526663ccc1ab807700cd028639283af0602405a03bc6bd0c361952037c35700521c2400c80e314863ccc037840925ca094412782ed05d60b7410d8231014215ac0538076815f191c6df40778e12038c2a7863300ed029e30d8699062e220c9d7407789120f5c1a2907511ed006601480190472436200cc029003201dc780813080ef006409880ad005201dc01480a70d3e4e0c19440a780de4b942168ed9081208bc11586990cd101be79983570b3e0ad4037933300cf0ffc74e40198052006403380ad06ae0c4c79983570576166c041cd011ad1019e0148f0100333ccc1ab80190b3a23246b480ad1e66340200cc357005208a403b806706720cfc129821b0ada281400c4077846a4362033c3570052019c972842d045e4c6420482290582094c10d856d003222742a5857303da0d0c220826480cf3ccc1ab859f056a234c09b8357077900a60578131014e01dc0148357015e020c03383ab075a01ec06a819b07a63ccc05682c700f603540398d01196a0fec6a881c91ad2182c4ec865709f629a20e4c495092635846b1862d0c8e2e3a0cdc4df06ae290c2f98f3308ca02b41ab83bf1a0235446ac8d67054203ac0cd826905a61f3c0d8c80318e9066e1ab8d591ace03ac1d583bf1f22000c125819b1cae075c3de8d54814f019c1ab8083148602bc014840900ee3ccc1df8c7d014e0bb40f3834520ea4bec5e681c91b2200c45a281411f720d440688edd2241029e03c835718fa0d142e4814100621c5a033c077005202bc04180a7075a06c42cc83cb07a60b841d5835714863ccc05684df08ca34045e68d51188e359c69e80e300ce2f3483a834102822dd469693ab1a9a02040c48d55007e0a9c3e441b181060d82053c3571e660efc1a29075014e06c40f381c99aa2357c69687d51aa906c61ab8a430a69029e1ab8c7d068a17241244083815e00a403b8131045608a41ab85f31e6611941df808300f608f42e480d509be029c1d381e7033735646b380eb0daa31d440087cd05b24e4c1348f1d1aa9029e1ab8083047a08e47998c7d05820f6c0568f910dc60e1c68080031db235646b387b50daa273a041c08306ae3ccc056833d014e0f4c84940a79a02359c6428d011ab21b54513846316b9020e04180ad06ae08bc1158f331a0235a44ec80a705da4b7c33181278d1e2d4a053c3571ad23ccc2e482c11ab215f43718d67157e4b7c3698d6c810702b41ab8c7d0d0208bc2048f331a02311c04182ed046a35341a880a701a2071c76e8067035a4482053c03f0be611942cc8d6709be) (q (ReplayFast.packedGroup 6 0x31e40028145004a365a053c0610012390c3bd8dcb032a001405381eb017a02fc06086e519fa01fc0798c79007603dc7198e3f0012390c272835118ce29ac3b682a3054a0a7c3bb8e371c8a38bc1ba82670d1209a44c58e3c814f02f405f80c10dca33f403f80f318f200ec07b8e331c7e002472184e506a238646338a6b04e21db4152829f0eee3914717898b0d1238f2030c009000a1c0c2d98005017a044c181816e804b043c879400b898a3e9468d4009814e002c6f28005017a03b467e800902f205f46e58d5110ae013c1854009801238e471f80ed19fa131407a8e33000a002c6f280fb06a2346c3ba877f0f32200c65c8e45004a0cec1bb86b31b2e01846e54025800a1bf418040098016379406e8c7900a603b467e80251c82042424a80f5000a0d44086833b0012365a086ce331bca38dc1f08fec8213001405e817902fa372c6a8834d0a8e04d207dc18d031638dc19d8d96804b002c6f280050e021bf405e8bfd029600946cb40dd80e6029e196800b800a1c0437e80c1017a2ff40798c79001638e40128d97029a051480f86031aa2151c7ef859a801702f405f80c10dca33f40798c7901721e4c71980050e021bf45fe80251b2e05146a8800b04e23c4470c400b9c7e131406e4009800a0024079800b1bc900260028c79028a0022005c14300133544017810905a500160048c79000a39040a681531aa202f42254009800a390400583511c7e035c05e80ed01e633f46f285f9001238e426280a702fa05e46a88dcb068205c471e85a109c2115484640a781da33f471f80091c7213140028e4101e637942fc80f51c660d4406b8d1b0efe200c36a851c8013002422d8e3a801303b467e807f01e6379407a8e33000a39040058e3f01ae029c71c8009097a130471e83ef274e0b7c2d08dcb02f20624086816501f604047dc8d96821b138c03485f90f463da43cc88030f0e1e9444a82cb0389002671f84e301e637940768cfd000a39040058351017a26cc3fe87fb1ef61fcc3bb86831aa20434004844f0ab6112c6cb410d81da33f40798de50d06354406b80bd012e06c40bc85a101e305c46e540a781e637940768cfd06a238fc262804713661ff47bd87e11cbe165c6c98d970a6643146a84005801638fc06b80f11c7601a4271817519fa043407a80f31c6637940028e39098a011c12b8e370daa029c3fe87fb1ef61fcc3bb81ef036229a42d086b284af03cc6f280f51c6601fc1a88e3f01ae0a8c0c686d51cc1001608680f31bca03d4719817519fa01fc71f80f11c76138c034800b01ae03040298495000a12f42608e3d07de4e9c16f84390b42372c2a381891aa2315416e8f691c8a1e1c3448ab2800b043407a8e3302ea33f471f80f11c76138c1a880d7000a3864864877f10061b5428b4005821a125407a8e3302ea33f40788e3b00160d4471f8005001a18cc36a86e3016500160798de51c7e138c1a880d7017a25e47db85f30b4214543fd879b0fe61ddc0d88ca30d06001471e8d510b5e0d047dd8dcb19e20592086c17519fa38fc0788e3b09c6002c06080bf017231e412c8de50f2638cc086817518f233f41a88361001605d467e8e3f098a38e405c80c1017e09646f287931c660d443fe82b50a1e407c12b8a6f01650ad671f80f11c76138c1a88c7484b306cc07c41b181ae02f4341809719460d4a0bac00b01da03bc07ccde5065e31e2078c0f901e233f207ccbfd0182002c8758e3906a238fc06b84c501f238cc07b80f518f206c40eb8e4502ea4e249428e3d0e8e22043668edc83af139c15a41759c7238fc262808f00160d4406b8bfd19ca19440ba8e3d09c214542f989790e9a0d1a0d8cde50ff61ddc18c830682eb1d9475740f9801643ac71c8e3f098a023c5fe80c106a20b1c36a8175092631e407c810d0c063bac17384e71c7a39149c485ab19c905d628287b301661944370410d86a238fc06b8c670daa37e2005c00b1c7e390c2fb8de501e603dc12840dd86a214a440c400b9c86002c71d80f119fa05d46f280f301ba0d5471e40dd81e631e401d833f1c7e13941a8906f01ee38cc0798c7900fe01a471f84e506a2035c05e84c50d1238e4717829f01ba3e047df8fb520a606546cb8d371b950376136829f00d209646ec81d71c32255c1b080dd032a06646e5810d1b2d05d603f80691c7e0d440ba8383062631e407a86d51c6505d619f8e3f09ca0d441898c7901ea38cc151829f1c6e38bc0d887fd0ff63dec3f986891c7a0fac2608de70f1e129c2af8dcb0b42365c1bc8174862701cc0d980bd06250cfe722833f1c6603d407b832c8687168482d432d817a0cb219fc07f00d238fc272835101ae0a944db87f910220d640cc834281e303c4076825080d731e45728e188017390c005806b1c7a0dbc67e80f1067d0dbe721800b00d638f41b78c7901ea0cfe71982a5053e0cfc722436f9c7e13941b78e3301ee379418c814f1aa10dbe1a881b10ffa0d863b78c66863301cc05e836e80d738fc27280bd06c21ff43fd876f0fe61ddc0358e3301e203dc07a8cfd1bca1304341831886df112c45b406b86a238fc151829f1c6e38bc1b78cfd00d638e4633845b18f101ae84685a10b4601ac6e5436f81da03bc63c8de5029e22dc3dc8d5086c30d4471f80d70a2a130467e80f118ea38ca005ce3f1c8613941a8800b19fa) (ReplayFast.packedGroup 6 0x2c9a009c4290e6611042bd400b800a37940cf80091c72094400092cf092238ec2718e330daa092c029800b19fa037c0e681cb0be60efc63a88010f9a4e4c16c8e2f04d20722005c00108ca4b3a004c47d19fa131402384010012002c0098015011a38f426b83e9082200bc299802b0036213409981211aa100561638c7900c6131402380df000a379400b81b720de1db43b9876f0be61ddc40188190a2e09a43668ff513d2061c71b842718a209ca009c00918f233f43f180128017002463c8e3319fa0d8426287790fea1ff440c8cb904da391471786890a3238f2004ccfd098a011c004801b003a01440278e191aa218b4013800b1c66432462b8779002a3492005c4c5008e00146f28017001600e471d87e10926105c29b8e40804f18b42628047000a379400092cf002e00e43d687e11dbe009c20b4039898a037c0028de50ef21ff468d851502f617cc1108dca8017131402380051bca110c1f38eb1082629a43ee89070fca390c2eb855f21e6365a004c00100fa33f4262804701be00241218e190c5a002c72286cf03ae1ff47bd87e11016120c20b867b1c76161c2498e40801700146f28023000201f4004801719fa090c70c800b1b9618b40178073098a011c5fe89071c8600e43d687e11dbe105c00a83e70a66081c71d812109263544688898c8073131406f87790ffa346c28a817b0bea056a00bc4e709ca39144838e428017008c0028de50002067400584df09ce0b6c4d4859905723912005c0051bca067431684c5008e037c00b800b0be63fd2013c0150242081a00bc0051bca06740178401000207342f988970a2a04d43fe8d510fc2047c20b4009805e33f426280470802037c0028de5000238cc12586d50012372c0ce80170a2e1fec3bb809904d209b40e68e2f112e072409a84410782354200bc4e709c613842728e451c7638f472183f505be19fc26e40098daa131406f80051bca000400482250a3a145c71e85f309ca390c524832a8013131402380df0ffa1fec3f087771a3602640bd826904da35447178131039214cc3158416800b00040028c790012365c0a581431c82354401c8027009e38ec71c8e3f07ce119c271802f01d245a46e58101002e33f40bc84c50016346c01d836d009617dc3bf88591c66200c11240178012365c0a18d51000a31e40278001029639040138e391c7e00e471d83e708ce00bc8b48dcb02020204271818b00ca005c02580451f21012e0048d97028635440028c79009e00040a58e41004e38e471f80391c760f9c01791691b9604040408065048638640258edf0fba1f943ac85d703de07740ef871b0aba1bba00bc001097a02941348045048639d400b8e191c5e102c20681db04090116719824b0daa02841408ab2802f090c73a8e191c5e012c31681db002d00ee2628812801341d40028c790002372c0048d5102ee03fc0a88e41004e38e401d802b003a01f423284931c7e38ec07483e7008a38ec03484e3000206b4056805d0cae299471b8f611c5d017671d8e4514d2375c3678dde808b000401d801d00fa124c71d80691c7e138c07484650222009c71c8dcb1aa203fc0bb818901022ff472185f7001633f40228e371a0e017471986d501420a7c1528e2f0d0e391202ec001003a01f401780271c7235441218e190c5a16b42a787bf206901160408044807700040138e391b96354407f8177031202047dc8e43007611942498e3f1c7613bc07485f700d2002c67e8141035638dc022cca91ec238cca088e2e80773ee47218d510002009c71c80491b9605dc727906b19fa036c16b8e3d1c3238e43168ef51c7611ac40d895a804f12540298aa304864b3a004c1051f722ff40028c790002013c03e802f020a4e3c0048e3b0366390c01384951c7e390430585f70aaa27dc014c0ad1699009e082800518f200bc9c7811902721ee497d85490ace0562004c4930922038c2a44005836601cc0a788b71aa2041407c8e43000a00240a09075025203446e58337271238e471e85a315ee38fa004c07303660554720814f1aa222dc08280e11c7600246e580270a66151c71c8fe907ce00bc096805519fa05e440984c51c7d009e0178130801301cc0d99075116d001603981b302aa390407c8e43029e354445b810501c22ff438186fd0e02002467e803b06760c0c18282fb1c6e0b4c71c8045004e38ec277832506ba00ec721818f01c205e416b8e3d011a057471b803b1c86018c014805d1c5e3344002405d80fe099c34482691c8a02541588f6c804f04145fe814120ea030c6e5817905ae38f41fa93891462196470c8689004e38ba022c10505a638e423f8e3e8053372c72180291c7201742a3813305fe0f941f7844f1c7a1f9c2d187f3095900a61f38c61089d004e3b98c66801301cc0d9814f1aa222dc02a810505f604b2002c3670102172c1b3808102ce1f4c7b485d0800302e400286fd014e37940008cfd01da31e40a78d5105f6015401440018012390c0538de51c7e17dc272835101ae01fc05f85150ff61fe43ff87770f4e018432f80970002011401d80131c3231e41218e330592026a030c0c11aa2029c6f28061017a05e407840bf9c7e131405f8e38818338fc0048e43014e37942fb84e506a2035c021817d001638e405f8fa5012d02fe0308e3f018212f4260905b1c79029e0538d5101e6))))) (q (q (q (ReplayFast.packedGroup 6 0x114446081cb03ca03dc07980ef01061a2433f8c010e761bd438480770062007410f81ae8107176c8c7845103ca181c01785b50e4a20f44608ceb0e6e0e4c04183fd0d120a44421885d12ee1c142ce852f07661d82052c0ad0021026e2ca80a50b222da404d81bb1305026e2ca80a5013616442b380a6815f07dc0ff87bf16d5029e0178a0f13862da44c1811d030a00bc50785fd244e16ec80b8a8a8137165404d80a516e600bc50785910ace029c21186a9130604748dc40aba69a260a053cb6925362bfa052c0a7014a165401785910ace02ac2fe85bd015e281a055c595014e029401785910ace02bc50a40a7814a026c2ca85910ace029c0558b87138e310454740ab8bfa16f45ae89bb18822a12053c5670b2a164401780a5017a1c2c055811d1e760b8c05340a58b2a00bc2c880a5142a06ec49b40a5814a06ec04d85950b22159c4cc8a250e9620ec29285bd155e16944b284a108462f8c45640b1805e240c00c8a96814b16542c8870b0e96262408e8f0905c6294a04dc595005e16442b380a501622da4392809b0f522a2a058c5950b220294058802f0ace02e405eca15228e281a05cc5950b2202940588567015d02c6351917d0e9502be055811d1e7605fc39680a6815726248a3897a814f29348a38a52814b16542c8802f0ace1e443a580a701560e4c2fe835f0c9e029405785bd150a281c526882f12f502be5078983023a40a2055c5950b2200bc3c8874b014e159c28840a7942a2a3c4c489c7023a1afa052c1d91375028e08e8988813734ac00c40998c364dba04bc61b243d011680585271b4e011499e4095829e0c8a043cb1f0b0a2b4203ec02f13cd01ae12a91b680bf187431d405788820b9403580f700ae1a7c38483d70c363dcca0b802f21424cd48fd841f0b8e25241c981a1033a017a035c61b00ae1c247b994170c12110401782e521424cd48fd82ed05de107c2e38657035225241c9805f8d1207ca02bc44103da505c6ab86bb135206946ab86bb0d3e186c31a833721b21a4c13d94170486015c11a8e5d03ee1ae4163802f1046017c39986c31362159c098800100d6340468b886080d7000c65a8d65015e358a02fc6bb0d3e186c31a83370c6202f434f941700be160c302405fa1b207dc34f861b0c6a18ac366805f0e52164c69882f10006203465a405fa1b21a7c30d863500be44aca0b859d26560ca42a0854712360c241b9813f022d018e4d089d10736269a030ca9f171606fc4cd405d9a020e42028c5911b5617c2025c21500b1011e30d8103041e0874a0c84b9006d011602a9168807725ec2268960806b00d4010821e80734b54160402ba11602b45944027903e24ec3e340259c3e07d200dd35f0c19005e20a8660802b13fc06a400b9d6e135a004c76d0f56165a002c131025a042c2a440019c7e00240028de500022ff400b801b18f2009400080051bca005c0e58015015602c41df8bfd0012006c0058e3b04d20a34147828b1c663f240354017800a37940d0831c802b005c00480051bca00045fe81c7003631e400a80259f2647846a8801d028a05046cb401597fa00040028de50012005c0e3801b18f203941df800b1c76138c034828f051a3864142828b0029006e2d68a2d1f21005e0058e3b00d200240028de5000207340e78187033a068c0d083bf1b96390c71b8081002e3e447c7826913e638ca00bc0051bca00040e6819f1b2e073c0048bfd18f205146a880a3121a3e4a00ace331e9e38ba009c0ad0cf1002e00480051bca002c8358493005e01b46a88e41028e365c017808700323bc2005c009000a379463c800b0026354400b8ef50029005e00480051bca004c6a88f9300aa028c63c800b0002005c0cf8fdd03aa11740e64017801200146f280131aa2028c7c986a904d231e40058e3900820394031800117fa365c0a690251c8613940cc828d033a06846e58e370102005c71982a32145005e13e8cd11bd900567c98f510145004e63c800b1c7211fc07280051bca05146cb90f320ea00cc6e58013190e4e243e08e431c7a39142d184bf211a4b0c0eb4013800a379463c81451b2e067c0058e39004a43cc01980130012021c000845904661df41284013a0ea372c5fe80e308fe3bd46ca845f049238f427d8ddb1c8616e400685a315a61714067400b801200146f2800117fa0fb40058d51028a054c6cb8e41091e43ac83a80e31dea434c7218dcb0b7238f42d180ad09163ca4568400b81463e4c269828d01a2067c3e2814c8013002471c8013002a03440158c79029a1f1467e80051bca00540ce8dcb0346390c71d802b10e6004c6cb855f004e38f40d08e370016030c00b806501be01fc00d8e371b961a246118e2e805700146f280150346390c0ce8dcb01a2004c6cb80091c7233f40008ee500a601f4720802f08ca12440a385591c7635440988423217e416c71e8027898220da00ac013002a002a00dce4514d21b3c1ef4015800a379400082890689004e0028de5033e05040158001005e00640e5400b9c66002471c8cfd01be01fc0028de500022ff401782511dca014c72092cf04961b542488e3b00d2138c0058d97028e35442a2812d026200c408384291b961e7c0c8826903a23d3471782a3050638dc0d0828c8017002471c825100024b3c71986d5000a37947728e41001610a40098ee10882) (ReplayFast.packedGroup 6 0x904123813103ce2f1c5e48bc5174600fc070814900ea03043b583311ec643345e740e5816e03945d58bef0e6e1c2c39a870d029e061a072c7070de61bc411e800101ca305c323865d01490396383870b092624cc60e40b78de61bc407b80f1025202dc072863f08b2305c32e91df046a08f427c8bfb1756306c3e18c1881cb03dc0788707025202b405b84df08ca00440b38001046a08f45fd8bab03220bb40e98c1b0be632640728fd70229064638487370e0e1c2c39a870d020a061e098811e82cf191c3218c1709fa308205bc0d51fe202da094c6f10dee06840cf834881e308ec07841158e0e0044384870d0a361b343318039165a3aac5a940f187b203dc37886f7209a39541a740d18fde059a060c7070e161c340f38bc2816f1bc437b82b7068d01f62458c2680b30e6c078400da11602b403e8961269e28f400689ad119a28f405b80d1001a26b4181805914e622ac0948209087e2ae40fb82130ada4a4a05bc30d030d02ce1db918f08a21c94060400d80b229cc00680b3017e034486c805914e6003405980bf061a07dc05b800d00b202cc539923115b60b3c1248077231e2b442dd8525062a40e42d3405980b226b419389e704fe28f413781b680b3045402c8a3c822b0c9c4f38961023a2a92006c1b1138a00bc4f3819100ae034400689ad03fe0dac4b0400d822a2b440c881b107161e0455c8523005e279c4b0800d0b7635e4892400d8322015c0068af10362192c33e8011072a3caa0c8ca7303620c0c56d896103221a8c38f4191838a064400641c5935a29cc56d8961022a2b4401789e7114a2bc42e080b7037706fc0ff8f210bfe0c54187839f073a048c08d86eb0dce0bdc1e4862f0e82032c0ba41b1836250744d641b1805e28f413481b113ce06de7d080d0836318ac0d8411580fa0454315830d283a06c60c880b6822b2584a0e89ad01a246ec08a8ab8835703ac0a24153a52e096a04ec6170c2a1ebc0a94047813a011a095c6110255028e05180c28137026c2cd40db81b60c520d4cca71b5e0524705419d83ee17b20cdd08b0149055607584e502a90656056908b14f5064602b82c4831f1a9498d418985e60e120c3c62b016d05b6384831e80ff05b463d402780fe009a050c07f0141032e03f80ca82fb01fc1c6417580fe27820b8c07f17fd05be03f8e6082db01fc3ae416780fe1e2a0b2c07f0f0d056603f881082ab01fc7cf415380fe1d8a0a8c07f0ebd051603f8f4c827f26ec5ae813f16a6054434c814482a3186c1678eb921b22bf40fb892112f505160a280330492186c335932f00210516167861b187a43640fb820d12ae111c139413f96ba26ec05f897a819f143c93e90d90d5607dc0674025826a0094056813f16e602cc8d7871d0e5e2d9c38e8a892542099458e413f8c4a04d2077cb6924262a2a012c0ad004902ae055827f149d02ae84580ab027d009609a908b004a04fc4668a4f01570bd40554025826a422c0a280ad15a22a2c01280ef13860b3c0a6cd7504aa43640fb827281df2a2c077861b044630f475c8e1e81df1a1c4e1825506410096845802516d603bc33186c100210096845814d015a00945b5866327aa0042012c02521b1053609f814d1469051609f908b0289053618b800c804b083434c861b004a30f20a2c26f028900961e384250049051609a814516d6239480b85bb12fe10245488b62828b0d5c392881d0cde270c7d08a4e827f00bc845813d815a283a09ad08b015a2dda099c13309e6139475e41339d76139c75f40dd86361c2c51840cd964e0cd406e86630021013e027859f00f20332097c12f1ce61b5474f412f8d9e1b447374129a22a121c889410b8d564d92040c9eb126e024c4cf407f815a01fa023c0470f1101fe84582a7111220e4040807f03720602063c3a9250503165ea8bcb0da62f62046c10b0185022e045808d018a031c71640b7816e279a090c96514ee06fc5804067961e019a060c0c10ea1047e5e6873a822f188c4cf404f8aa2014c450401583460052002c551009e0012088c0ad19260042087c0ad04bd043601780ec82173c2405e4109823a2642083cf8514bd04160178039023a02b4081d3e313210406337801081f7500431740f98242463207acea702ee3c22002c0050aa10276466809c81e30f0c7c282c703ee494c1494047a82e011a077c725046103b692e8a268197140c06540df9b0e266206ec8fd15e5036e1389142819f35d412a8ec6816f034484580db016e015c05680cf00ae505c04e8af101ba1a6430d824906f6490c1438ad0819f2bc406e80b3187a037c4d680cf0491037e34c94170c360854023829881bb1aac922825c819f09fc53982cf0e321a6430d8743072a066c3a082550b9a4364904822323f22b440b68956816f036c13f908b016e092476a824915b62bc453985c507e22aac06783ff11f217fa067c6990c364364850910b12c207dc20080cf135902de13f8249015a2b6c5788a73016e2ae206dd08b015a036c13780b314e608b497786b681b71a7c4b8830d26660e4c98f40d1a11604f2067d1a108a6467a061c9ff1daa422c50a40c1876e0c0c9288449246d02fe0ff91d080b30b841c78f9c808f011c02c40bd815a422c52940778bb6383403b9344817304bc4bd40a780720484041c0ad166501de845802f107a38742da85db231e)) (q (ReplayFast.packedGroup 6 0x1b442328be700ca0a94003818b00a612446148c3509ce05d426280a11781014e0008c3b0e0e013661691df016d00fe01e8001000e008439a803f0dba477c0268465092a014c2f98603016a0304368806d00ea2fc2060c0210e0e302c05bc0ad0c820042036c0b5000e01b45ee8be117ca08fc1358bda80db1c1c3848105015a01b40088641184902d600080070042304c61b8be918422fe461880eb09c6062c11f93b5180901d60038bf517e62fbc27183e70c82091403a867680db0a94385870d01ce062c0be813117a5013600091df00d900fe00387070e16124c2ce403d807a00fc0269408814f0004036c0210e6a1b7c384888c809b0004010800708ca12542498c25181630c45f08c2f185604cc36882a500ca0664075816f098a02845de403f807a000401087350dbe1bc43a786f5187630445f38605187230d461682a509e601940cc81550da6201c14e85b1271218fc357403d8002110c8ef803d187619040cd403d800e502424a803d088600048ef8007047e21ec0cd403d800200846108bdd183e306c60a8c09054a0664075817c8003001c0008245016a00fc0538007000208fc01e80ad0de61bc43838bd709261254491804d002100fe385870d02621cd4010873700da0a6c383870b007e4b5a036c707015a1c2438580b700da029c5e3862d024d01b60038567007a1c2c3868bd100da43145f8814b17bd02de0038001047e159c01e80ad00421c2437986f10e0e1c2c39a870d09221b8c32e80cd00221834036804c807f00845e38bcb04e2000a01ec00d015a000400380210e121cdc383870b0e6a1c34122906b05363404053805d178e2f2c138823f007a069c4c2403d8e6a008439b829b0e121c1c5e38bcb17a2000c316827113950056082815a80031c1c38580010b363074383870b0575000600387090e16306c000800d08fa11c460a93ed182d00060108c09183600b42f980070e121c1c36a80150926125460b8c1504d6000411c8bfb0c5a02da00ac023000e1bc437b860d0c0a03cc32b801505860d1a01ac0ad162d001e003802d8042501a003c70b0e1a00d401f80070e121c1c0824007800e00d460180e1018203c431f80a717aa00f4016403581e21b5401a40dd815a2a7201ac021000e093400380350e161c34056940d02622f2201ac02101c2303c06080f1054200d416a82b30f9500d607882a101ee1c1c38680ed01821c24378870b0dea09a401a8553004602b459b80dd281a2f5494c826b17a6040433c8da9044d040631f86430f822f6207bc021000e0942070c0e1014e2e8a070c0e1015a5032070c0f10daa2ed2060c0070042093423287090e1603840608baf176a47bc1f684711761030606080e1891603dc0708c2681ef122c23280f70e121c2c0038021126233fa037c70b0e1210dc39a806e81e3029c0108bcb016b1c1c385870d03cd029e385870d026101be4358b3a800f08bc3848707000e1c2c38680a7007f04c45ea4007845e001c01f826900421c24383870b0e1a02b4053806f02622f2a037c7090e0e1c2c38686d517264b1c0988bc6807f03c4003806f045e1c24383870b0e1a00e459680a7016a00fc45c8bc6816b008438588b9179500fe64c8773100600fc24586d5196e02d494c8c7481fb02b472340f1800e00841294007845e008411b8c09015a1b5400387070e122e4c596870d007207dc7c28a5f04c2273c8dd8102800f1b5438380ad0e1a1c2401c822b03ee1bcc39a80070e0e1cdc91a810680df01bc11b8baa80df08bc05687070e1200845d48bb50daa2e4c48b870d007203ac39b873504a62e9c03792c703fe0a6c2688bb3035e0ccc2708bad174a0a8c0cb814481cb198c08040b7815a2e4a03ac62d17d901be5d3862d175d014e383870b0b3501365e98647179100b61508db70e61008603a87070e1602dc010800d005a014c27e878501fa2eba010c05300ea00b491f8021154100b607280b700ea1c2437986f10e0e197400782e500de2ec46158243009a00b2037c075016e0034238806f1769039605b80e480a702dc02980e5847a08ec5d5405381ca01d438487070e6a014c549800e80a703940298075001a1c24383800f10f60b940088673139103968ef87350de601d477a868c816f02dc03a87351dea03c40728b3a81e31c243858075086e03c205bc70b00ea0034383848d08f21674616405380ea003438486f30de21c2c386826900a600d412191ef046a490422f80b681fb12042ce8bb681e301d400687070e1623242ce8485185102de05b80fd176102de2358479175d014e078805300df091c60d405381e201bc0298075001a02dc5da80f788f230aa078c06f00a609a403a800d009a1ac405bc075001a1c1c385886b0889013603a8735009a02dc77a80e590d6135205bc247182e01d403ec4710019014e03a800d0e121c2c39a8bbf00fa2eec21b8b3b09b22ef41f78473087a014c5d0407d80ea11f4006406f811e01d400687090e161cd4037802d167610dc05b80e100fa2eba070c485018311f45da40b78e121c2c03a8735011e01bc0168b3b086e00343838247182a120423e859d186900b600687090e161cd4615847d091630940168bb080df01d40068479011e01d400687090e161cd42358471184e2ed4016c43700de00b4029878280eb008c23287070e161c3405b80e50476) (q (ReplayFast.packedGroup 6 0x143ad809b007d002601e80470846002424f89f70136179a004c5e7005e108c03c800b047e04b425781c30bd10016017842300120014249823f1c16191c6f540098846381c29984bd08ca31cc020800900aa3c3c02681a90b2e1f8c3b98cdf1c2500267038041097a136c67b938918ce0024705401d800200bc01e801f0862108c34d9341003227dc232863f0c421c9c9ea822f12d2399400e85e70eb6016c02a874b039e31cc6f58de319ee0364157403d805e108c34d9341003227dc2a8813b0ace073c3a58049009a4f542f3875b007a352a024c9f70d36011c02784230a9e14ac37f802f2682006409d874b039e001c8e1804918d6350c04a80a300a205040d6861e809f108c2a7870302764d04122823f009e21246f98f90809327dc00884230aa2153c29586fb0a3e00bc34d9341003204ec3a58047039e159c003853308ca0124051914700a101266a08049097a311402085970fc61dcc66f80668093001c1988333028241d40d680491a9634e46938d3f0b461d6c90c8d450eae3f143448d3a80930f9c03480a3009201442de871b1e46380c6f580ff055a01fc32481e30ddd0146503811d12f5011e0008007005e108c34d9341003227dc29984bd08ca011c09d854f0e96073c37d852b01c637d469e854d045e028c024804f009a424c6fb8141035a165c6ff87dd0b7e16f43f28dd0808f00044fb802f08461a6c9a08019086214cc25e8465023200fc2b385910a861d2c0e78df51092015446d804d1bee011c039815a809b108c9fc404798d201042cb87e30ee6337c6fd403f805e1b6201ec5fd014500ce1e79318805b19ac006402583fe03ea011c401080e0d2c00640218a1a003200ec0510b22027a003c0ad21160084012802f000e260c5458a0f037204749888a4f003a06e41e2833d109500760168b6b004600bc50789830042009439e800d003a270c02891bb163d00b6011802f141e260c01080250e7a003400e802d138601440579113163d00b6010802319020032011c02f141e008401280071516260c08e81b92622293c1f9803d02fe0e5419c89c280430004845802300420474019802d16d600fc02392211e12293a023c67116e500fe8458033005a2dac0118021023a430c4e1403da0522bfa016c0230042047488b8001000e422c0198023151606e4010811d005a17b457f8f09149e061404989c30d4e4502019c58f07720072010c02f003a17cc8458021141d00b6845802f027a00bc1d8908b08ca02b404390fd163d008e00e85f32116260c010c4ab0b1e1caa00ed08b000e00740568a8a803b00740568b68803b007401080ad130600bc507800712e2270c077811d01b500860568b6b0042293c00e802313861a5c4c183030e3d008e00e80ad11d600bc50789830c4a04d440780110eb6199c0dd4021805e04f47c2801d015a260c0108b6b03fe270c50986a3026a009495386670021008600e802103d204d2010d12f1685007600e908b015a2dca00ec02d003a008400380250306251a010c007003a00b44a3821114fd007600e802d004224f4011912f12e5008e00e802d004200948458675130500860df8033026a009428980210046475430040238a2606fc0118600806706fc8459311149e4924523402d803a00bc061897d023a0232011c5711685008628985890c010076056801d2116260a00ec0010046008409a8007015a0c0c016803f151621dc4d2803d072a0ed46be82291da2007401988db22362a1a01fc0ad004600b4181804716d226f4390803f0002008c02380ad004200b44de88e3026a0c0c1ca83b51afa08a4768801d0066236c88d8b64808f02b4011802d060601340298d29008d00f6181907722921c8401e4053a116270a026c1bf009a270c4df83c5072a093c33189c0809b0c0c130869d233500fe83b9149007b0d6c1a4402d800e422c545923116d1008e0038a8916ce26040df80ad16e6008414e8b410046492c0064023805e28344c0811d000e073c5448b67037e0a742f38b411a9615d409885951c2d0086056802121162dca010c0ad0042422c5b44021815a008439e80250a260edc011802d037e260c49392811e3d00b639e80250a2631042ff92751385008e39e80250a260edc1c58987004606fc30085ff0ae216ec8838b4280470d6c4c14021800e422c54540158002253a003cf33015a02aa001c16d00050006385870d0262001c011800100421c1c38587350dbe00542bd80c527ca159c15d86051cee01ec0168709092e13ec06a8065020900b60038023000212448ef80210e6a1b7400a87070e1615ec4ec887b047e04ba011c0230002001c37986f1014e08fc32c4023801a00540118475182d008e006801500de120460a40158002008439a86dd002a000400387090de61bc4383870b004600b48628c1d17ae08fc32c8104805b001c01e8245005900f600080070926477c38487370e0e1c2c39a8105218a047a016c001000e124c8ef849500421c24383870b020a08fc862887b018a2f1c8088bd080471c1c385859d0002001c38486f30de21c1c01140158002001c38486f30de21c1c01f8015005a008e0078659047e307200ac00100421cd436e803f000230ec383804d007a00fc0298bf70346001c0798707004601cc38484fb01aa0054032c0010de61bc49ac4053800200fc61d80211822) (ReplayFast.packedGroup 6 0x1540d087250d4a0d8c480861b0476128415f80410062087211dc5a500a908e6053836303da015400281550a4a1c6c11282270ac108de03284011879007e09380a1001216ec00f4169a1b207dc9168169234108d62de801e8467068444841e983d2030a118cc4302d209ca116c149188203ca00bc0b50186055400b918284574ad407641e983d203b20ccc19900b5084e8d583c8840b00bc09341cd805e05520e3c1f7033f4364032419b840a084c10c4199827e05520b9c1491d96016a0b0c0ef0a1e036a06ac27f0189021e0768021028101b60a0811d0261017602e84c703a9017607d8141014e3724050404da69e038a024c0790a95011e052808700c901160cf80db0b7a0382021c009024e001c0218609038e40fc0cd8c8501da011480b80b50d360da4024804701aa0f5488d8cd50d8a0292022c3cd0091010e0a08081008643a43048795008a008464280ec808b344c1e88d0a80870204021879500b9010e08a860b0ace079c79a8154803301e40394009814206e4004801901d9002600380090102028431280b5008606041e2815d072a0e6c08f830306fe16341e4404383720282004c009008603b430481b3099e0f22021c007014e002462c8c408033001c62080a68013028406181bf0012006488481191896023c021810d0c4a02d402285c112263a6c2d3856708da0452022c6a1042a1362021c0c30142001c91880a6803302840618007014e48140a0400982ba001c05380a1018606fc004811f003231040764019814206fc1818f2107920e54163938306fd002605080c3037e001c0538009262202d2004c363018606fc31281ed01da05049a882cf155a0d9c9024007809a049c00880a1000e32b41ca83f2800f004431280ed000e05040508019023e013409385bb003e030c02a81611e460552003c04500da0284061812702aa001c2dd9139002e00141104007808601b40508009000e147c03c8115002e4d22004c019001101b60088019023e028402a8045024e0554292896d0b7632b41ca884e808712f40088019008a010c061805508a205ca021c019023e004431280ed014205741348199024e44240df8c4b00860734909806d07320b447e885090bfe170c0aa422988ca113a009c46500250036235800c844f15e40064225889a0032110c5710019087e338800c843b168429841738b4205ca003c5b3000d08662db8006842b12cc00342138972001a0b5c16b000d083e2ec8006840b14b400341eb8a5e001a065c6250695012e20780ca803f06fc62e401980221fac02580a50c4a07ac0764011840a03b400f820501da175409380b5023e0e6c00c86ab0d4600441e182c712bd08360508fe302a90816106810b0033007408f869d016a0064102420da5de081e0728064840b049c1cd87430e3205520f9d24302a907be30c872700ed07b60f980ed03de001c0f68155002e23fc08a41ef81da030c10281ef001908166e0803883eb370403241f384d21c8a0f7c5130bf605520f6c8b50fb2029421781eb8cc601920f4c50f0281008e3128022818f1b04063401d8d3a00720f2c02f0141078e01780b483bf1da405241dd80b202c20ecc129037e040a0ebceab015507560a081ff135d074e285800c83a30c3c05a41cd878a049a056c0ad27dd01960568064801302b400441cb815a28a2028c0ad00a1028e05680a2810302b404041c9815a4c2208bc0ad022d04fe056813e824302b409040b9815a02e20e2c0ad0e950176056805c80c702b403141c3815a0a5201dc0ad007501860568060837702b496341b7815a44720d8c0ad0431037e05680de835f02b450b41ad815a333a0d4c0ad0745069e05682e8834702b446b41a1815a47d20cfc0ad2431066e056885e833302b442d4197815a20ea0c8c0ad1081062e05688f2830f02b446c4183815a230a0bac0ad122d05be056888a82db02b448e4167815a2d720adc0ad149905560568a06829702b45174149815a2a3a0a2c0ad15f1050605689ea827b02b457e413b815a29da09ac0ad161104ce0568b00826302b44b2412f815a2622096c0ad133104a6056892a824f02b44ed411f815a275208ac0ad13f1042605689b4820f02b44e74105815a271a081c0ad134d040605689d081ef02b442240f3815a2e1a078c0ad153d03be0568b9e81cf02b458540e3815a2982070c0ad16c1036e0568b8a81b302b459c40cd815a2902064c0ad134103160568a5e818302b452240b7815a21ba05ac0ad145502ce056894c816302b44a040af815a266a055c0ad1375029e056899e814302b449b409f815a25ea04dc0ad12dd025605688be810f199c006405f8d4a107c02f407f95520e1203dc56300f3149c00340778606002a03acda7000d01ce2d8800680df42fc003406d859621b2032c0650161019e2ab800c80cb26440dc806500ce264408483c5072a05fc0c2815d244e41e44e5406794b22644017934f143901960178a1c80b7422c0568a8480ab01dc0034001800202ca029c00111b5013e00080c8809b0004971404980023dca023c00110d10116000890c80830004760403f8002347a01ec00112a1007e0009220803b00048a0401980023c12008c0010e75002e00087048013030c49b89d526ea281a002c0ad005e108c3878045001227dc34d8047007a0074008802f08464d0400c874b039e)))) (q (q (ReplayFast.packedGroup 6 0x740058015024a44548a8918d0dda033420091e304390056003800b024a1a7488a90fd231a005437685670802100c1154015803a0c3494c80148007000c003400b805607dc00580070136007408480bf033d00ae003836b0135002e003809b061a030401c80d900560b3c084820900021a6c784812302363e1417a8183012a005c9ea8035014a1c6c02781a100aa002c041404f8dde23bc04e402b8786484c1ca802b195a08cc02a400783ca08140178007118a029a020c2d1037a0f2201cc1950136284c08a403784823e12018c02f007200c403240178c4a00bc02f80370082030c05081bf002d010602f80370082189407c80d90056026c01a81bf0e3217141098740806f017c0178625009e036408a806b0212007401b80c080d7013c017811500ae01940208024809f00bc027820c80bf00bc0938195009f03e4020c02f0082049c0ca8eab00b50106a0e804100be1004017804f2532028400481bf0b7616042fe405f8082015c032840b283a00bc0f3805f00ae019487e83150ace24fc0ea405f8282028481581b922ad013e01780c3025e04148dd911300ca07dc9324041a83a00bc084809b123e045201bca130135007e12180bc8017186c8918215003e355c3498041006e07ac089816b00e6002c532872512f1010620f850100bd007e0cd821903d600da00ac0ad0119000e153802f03ce000c000801f002a027c02d888f0155007e01781e70006007c78480c0803f33740ad4003854e00bc0f38003003e3cd404d8195123e042200fc001002a3c241234003919215bc00080031e12030400a8109062a07fc0fa4003805e079a000c0030be6007c02082bb00010106001801f008200bc0278141022a160400380a10a4214ec94f81c302d20192000c01f00da026c0018041000217cc027806b0e4a3e9c94d85bb0ea60e5407a406d800617cc00f804f00d615a42908539253e08da035c145025607b479a404f800200bc00f803502aa454404f401f80061894017804f02aa04f40b3809f003e02e40558c6d094205a403290e70cc609540f880a4803f31fc00f405182ba128410c404f800617cc312802f0aea013c0f491710141013e027802f0002000c2ba85f306c618940288119034e143c5578fa72536012403a85bb029e050c2cf849500de141c62d40519e12000200fc003009e17cc000801f00a23c22027c02f028200040368f08803f007c001c00300831894017800101da069c78440398c4a00bc0204003800600bc00380030002013c9a7810e80070a9c0178003018600041b1802f0c4a010403286990c36015486c8c3d078e0d0c06985df0d8e1d54304400380060c5c000400384760192000c249070200bc11e800100aa000c0618105025e0524051888e8007000402a81c50c4a08f40178199000615d400f929b0085000e0008055047a189409a89af026609340984001800200bc0508003000208f41248129026200e41c080a50cc601940cb873d01660b3c711839500d604bc12290d90aee07dc04d8ec7062a058c118406b819e081a01cc0c702a602ca001c0010c4a04b2000c23d0492189412583b7000205d4083813502ce03742928cad0b76000c16682c90b4e057c2d284a302c9000e12483b70c4a000465685bb047a059c2928107026a0c0c2d3806b155900061248c3f076e0c0c125823d0c4a02a4000845120b232b439c86ab0b7600e408189af032202ac29285a50b4e0704251815d02be035c1c293d50d0e02940b282cb0dae0f2407e802d02ee436431a81e10982000a0b2c73d02ca3f041d283f2807305e4125802f024e050401c815482f309241db8cad0b760c0c125818b027a04ec791815d070a310412a8179115d062e12483b7195a16ec181824b0126062c02d8f2302ba0e1412a824104ed062e16780bf038e2482054c1ad04920edc125802f047a18940998149020a030c0c5802901260b3c29282750786248412a81db055207f4a0991f9045a05740da80a8835b092c11e86250be606b400f824f044608d4167813b00b605a45588faf00ca05dc8614235820626bc11a80aa844717cc11181a8849f08f431280428447143c167813a835b092c2f9823d0c4a06b4111850f049a06a2111c23d049617cc0d6822301722ac40bc8fae835b189406e81ad0791088e125823d003e1b5c3558223135e0936918813a844700bc31284c9094206646ab8ab100ca10cc0ec401f8c4a00bc076801f028100e6292802f0c4a03b41678009155a16ec12a85a50942088c0f88038815306f425285a880071c94017861b0d3202a4001424b84fe092611e8625018a03340648249017a092c058816900ca4f1c072424b847a189412480c5019202f4931814a849300bc08f80cd047a032431280c5054e052c71183951882056c0d98245107e091e75580c0848b008493e86ab005a4a0c0524243837e02c2120c1f703fe067a11fc15d0b7601ba028c625005e07140d38051253a028a11ed2ef00ca233431280c50477198c9ea80a4847300bc008422b842a135210ec81b00c907b60a2812502610356017822a8087010c09a830d020e04b40d68093034e0612021c26f01aa041c7d08064808318ac9ea80388063029c1b181ed006216ec3928753072a010a018c031014a48e4053836303da00c405286a500aa06846d9823a8063029c1b181ed0472) (ReplayFast.packedGroup 6 0x2bc00180e1008e0104080801d01c64dd403c804900ea152408c8847047e4422024c003001e0a9c0208101003a038c057803f01b6038401d80e726ea01e40239213058e01841e2839707321a8c0b68007001a1004026808f012201440bf811900924e0c3708567091e0a5c30081cf0d1234547044051808e00ec00780e7015e00fc06d82a70082040400e80e3000603849ba80790802013403083c502f60d9418881e2809b312c02884ca808309a4044800f054e00fc03080db015e019401d80e702da011c1e2809d240a372428180ac807f003c057803b01ce001c0238003008220fc06581b3007e038c1e2804d0202022404991a106ce0602026d41d0083003c05780410202007401780e3269e02d2020c269004d00fe00780af0076039c00e8101012602240328047080204dc077803f071203ec05a40399e4a011a008c0410185001e0358007003a0044013c04700ca009c04180948023019410f8106800f00bc0038cf900c9001e008803900ca001c10f8064807306bc0324011801e00440078047007201340238065142606ba023c2a7008e00740a5802f00aa049a023c02f054e040c093806503fe000c15380b3007604ec8d08255256a0a9c00780f10006016c381807922e6173402391b51e450166070839b02b5010600192b5020900ee007806d00760074001800500ca087c020404f801e007402380390096038c8b9815a808f003c153805b016603c44ac814a80830a9c06f403b805e003c020803b0201010601d80ab00760a9c081812919a603240018005044e011c18180030c421c9c03b822f00f500ee01d8003000a01940ff8041101e0c5410f81a68083000c002804680770a9c00180050142049c053806b0035004e38c87450b761734037400d801a5074007800d003a00ec009802f002200e49a780e3018a056c38c80410e86446c039404180ca0104a098003072a0e741cf80e5045e06e408e821106220c549dd808d02fe0bcc101878d02ba4f7c8bc806f00f2083c7dc8fbb1a0a0bf410c404b81ea0f1201cc01d015e043c058869d00b1004e153800f003a02cc0a5934f0471003601d800f00ca0a9c001809b001a004c013805b016603c406e813b005e049c0ff803912421b449214027805e003c1ca8065003602bc09680a107360b3c058843b01ca0c0c12a807e803706e4620891f01d9004e153800f001a026c1ca80650006040c03180ab0202041c094839d073e0c0c020802f014e504c072822f27be045c09c81b904220c549dd8157020a080c3c68567003645e4024400d813600ec153806501520034081839d073e00bc1538129135e040c3668069014e504c00981fb004e23d44d780690096133402e84e91165012e03484e30355009e15380030046005c08281d9009617fa009c2a7000602ac07d8039004645e408284bf03b22ac2006c0a9013600ec0328003001a027c098802f014207fc01c830f004a45e42e682f905ee130c8a987b121cd003601d806500260034017804e801b00ec054809b054e04ec1cf839d0006009c0d98121107e0032013c065054e000c09e813b07920b34017814103aa05f49218038802702a404d82a700d20194001809300261004011807d0992138c0138181030a064c08c807522f205cc2eb839d07920b34068407d80ca0a9c05480030026008c2008093013612fc0138181030a064c08c80751dd20524014839d07920b340be9242804f0a9c0e2401381521b3404d8069010a06346e4919f09c603a41f58027155a0aa421381591ef6202c3fc84e300fa08a400980bb2029021604d8065012601a41538dc9233e138c1f58181030a064c07f80ad040207e40ff8151010a0f241024085854603ac04240ad9b924684490862f01d6184c7c540a9813600ec007806501ce02bc08080890152027600780af0202039c0498089054e03c41ca80650006008c06d91a104aa312c0ae8367005e038c0c481d0813700ec153800f00ca000c04e809b01e2039c0578101011202b40118f2101b50226007810101120192056c065015302a473f80a48153082c0d2409b813a00ec00cc09b054e019400180a300b602cc09d871922e63e5c0498745029216ec01180190942132a051c06500060fcc04f9173005e01e495a80a081370a9c04d409d854e019404a80830137040c1f981288107000c04d816722e6020a04dc2a70006388c02d917300f24ad41024095854e003c07880ef1c460402044c1ff03c5020e03c80d480e7042c052403b8076000c0028065043e0034036802f021a06ec07d406d80060014035c80f008d01569a780b28077110c088800f003a000c00281b1044a00ec0ad81cd054e284c02d400f80aa18940018001000a003a02fc59f009101560018001000a196a018c0010c4a00bc018811e807b01e401e8089191201ba027c14103aa03ea01cc079252500d611285ce8057038407381cb01b605842ba8600802f04142e280aa802b1aac35681de801702f428780cc800f06ec7c24003854e005c001810d000e005c00181b71e1200740624007802e000c096810d020e247c06e40038006002c0818007016606548cc91bb222610041dd80648017001c186800303463c2400e814a8007000c00392950015000e005800703ee000c038806503fe075a001c003000e007434e8015015e043c0ee4015800e)) (q (ReplayFast.packedGroup 5 0x3c04016400b800e000c00286a5085e08aa004c00307e2001a002c007000a0004005800d00ae0aac0048017001e004a00bc91f013d003e000800700ae0114921800f1d910036002800b001a0b3c00c8015002e07ca00cc0050016000400d80ae802f0014005800d059e0054921813e802b001c355814c801b00040038167001a03ba009c0030002001c02b80db015e45dc04c8220801f128410b80068017000400380ab001a0402002c007000648e40058013001e000c0558007000a029438d82250afe159c01a879d0b76463c0804013800e025c001400f801e004600d812c801f001c001842f07760b3c003800304f2023c0c7400b8016003c08080c9014e0044000400f8016003c00980370169004e00080310016003c008c2f5000e000c18889fb1f09003e071815b0c4a00040628e23072a003c25082bd1d91003e1678007000610bc35284db011e067413c400b800e002c0ad800d8e3214942e6874104c61692005c39b12ce0554025809e800f00bc00780470056002c00385cd0e32003429285650272169c0ae8ec90942490c355801107360e5400980c906060dfc39c80150d1a0bac0834013800e0194015800f0b9a011c00585250b4e1c64006856502ba490c355879d00220e6c1ca80270026047c1818d1906fd004e0a390c2801f011c0158011073a0e7c0058065000e00ec0078003030e04f4055809f004e00bc0aa81ff28260094490830f081e008c16686ed05ee011425285a48023002c0038047005645cc05180aa8017003c11c8007009e003c00e802b008e001c00683950736016438c85250b9a490c76485650d56128409c869d0d1a005410d86df0189001e005941d0016000c03c80470056001c01d8065002216446828ee3107e250c08c8419003206cc1ca839b07920b1c00992b5002e06140f24017805e0202009c007000643a42dd883f036600ac05580f70252032438c817f06121d040ae86ab12be0dfa008c2a70056011c005803b00320e7c0088105032202ac00b81d921c617fc0b883c8802301940018079256a00bc001807900560194050801104220552005c00b0026009c015803b054e04140d4801703b217fa009c00b00ca000c03c80070b223b8c4a18419004e03dc00f8106801700e4005804700560e6c009802901e61c6497580730e85004e001800700f23b8c20c85911286341401580470736003c00e80650d3a022c1b88013003e059a01cc00b00ca00740018079000e02dc05e80c50b223b8c4a18419003f198c02980a480170074023802b007617cc01c80c50392002c00f85fe8073011c015839b007100ae01d800f007e00ac007803f01b6) (q (ReplayFast.packedGroup 3 0x153c08c83bb062900160038003000a01e4006805711f6004c00580210022041a005c00b000e003402b8003000a01e447d8013010e04d4098934f002e0332009c013000e003402b8129025a0b3c00a927c8027001c00680570006001403c88fb0026029c083934f0192005e0f7802d0149004e003800d00ae006a006c00b00020034007801301ce038406d80af0442074c87c401380160034007801302aa050403380c280270014006800f0006017c003811900e20c52007c0030132001a006c00b0006001403c8001000e003405286190d324cac441803c801b002c000800d02aa03b406191d90169003600380030086) (ReplayFast.packedGroup 2 0x108b00024bbc0034001805e00141538001001204ea000c2a7000a016c00384bd000203c400180570292003c0334003800a0a9c08180b3054e0374093816f0016000c0a4400b82d2001a001c007000600cc2bb80211b921004005852b0c7a206a005c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33402 : (runProg 6 (evenMask 217) (s33402,get4 s33402 0) p33402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h54 h58 h61 h64 h76 h78 h84 h91 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R Z5384 u107 107),Z883,Z883⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7455,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4452,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5619 u107 107),Z1108,Z1108⟩,⟨(R u52 Z1832 52),Z6822,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u117 Z2749 117),Z7722,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4684,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5736,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2031,(R Z6972 u28 28),Z2031,Z2031⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5033 u78 78),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u125 125),Z5844,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u12 Z2255 12),Z7167,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5409,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1746,(R Z6566 u28 28),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7516,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4502,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5654 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1871,Z6863,Z1871,Z1871⟩,⟨(R u126 Z2812 126),(R Z7763 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4732,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1337,Z5767,Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R Z7048 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z739 71),Z5233,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1574 u27 27),Z5954,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2295,(R Z7251 u28 28),Z2295,Z2295⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4245,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z5540,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1764,Z6724,Z1764,Z1764⟩,⟨(R u52 Z2619 52),(R Z7593 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5675 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1928,Z6888,Z1928,Z1928⟩,⟨(R u117 Z2862 117),(R Z7833 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4977 u78 78),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1386 91),(R Z5793 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2164,Z7074,Z2164,Z2164⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u12 Z775 12),Z5287,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1614,Z6086,Z1614,Z1614⟩,⟨Z2404,Z7300,Z2404,Z2404⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z4384,Z88,Z88⟩,⟨(R u117 Z1058 117),Z5586,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1816 u107 107),Z6765,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z7667,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z339 7),(R Z4619 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z5695,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1981 7),Z6923,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨Z609,(R Z5000 u78 78),Z609,Z609⟩,⟨(R u84 Z1438 84),(R Z5816 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2210 u171 171),(R Z7129 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3322⟩,⟨⟨(R u1 Z823 1),Z5357,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1657 u128 128),Z6206,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2437,Z7405,Z2437,Z2437⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z5389 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R Z6494 u28 28),Z1726,Z1726⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7468,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4463,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,Z5629,Z1116,Z1116⟩,⟨Z1836,(R Z6841 u28 28),Z1836,Z1836⟩,⟨(R u117 Z2761 117),(R Z7740 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4699,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5750,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,(R Z6995 u28 28),Z2038,Z2038⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z707 7),(R Z5040 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),Z5851,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2259,(R Z7192 u28 28),Z2259,Z2259⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4074 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5416,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1752,Z6614,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7528 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4507,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1143 7),Z5660,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1894 u53 53),Z6868,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2818 126),Z7776,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z476,(R Z4931 u78 78),Z476,Z476⟩,⟨(R u91 Z1368 91),Z5772,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2117 121),Z7055,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨(R u71 Z746 71),Z5248,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1583,Z5986,Z1583,Z1583⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7266,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4262,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),(R Z5553 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1770,Z6741,Z1770,Z1770⟩,⟨Z2629,Z7606,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),(R Z4592 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,Z5680,Z1184,Z1184⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6892,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u12 Z551 12),(R Z4985 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1390 91),(R Z5797 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2183 u110 110),Z7078,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3255⟩,⟨⟨Z804,Z5298,Z804,Z804⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6118,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2411,Z7314,Z2411,Z2411⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4404,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5590,Z1076,Z1076⟩,⟨Z1820,(R Z6783 u28 28),Z1820,Z1820⟩,⟨(R u52 Z2671 52),Z7677,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4640,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5700,Z1223,Z1223⟩,⟨(R u7 Z1990 7),Z6933,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z625,(R Z5015 u78 78),Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5821,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2243,(R Z7133 u28 28),Z2243,Z2243⟩,Z3328⟩,⟨⟨(R u65 Z843 65),Z5362,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6230,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),Z7417,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),Z5396,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1734,Z6518,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z7478,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z265,(R Z4478 u107 107),Z265,Z265⟩,⟨Z1123,Z5637,Z1123,Z1123⟩,⟨Z1848,(R Z6845 u28 28),Z1848,Z1848⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7750 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5755 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2045,Z7003,Z2045,Z2045⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z716 7),(R Z5045 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z5856,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2279,Z7198,Z2279,Z2279⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4103 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),Z5522,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1756,Z6650,Z1756,Z1756⟩,⟨Z2596,Z7572,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z314 7),Z4544,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5665,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1903 117),Z6873,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2849 u53 53),(R Z7798 u104 104),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4946 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u91 Z1373 91),Z5777,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2131 u107 107),Z7061,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3120 u128 128)⟩,⟨⟨Z754,Z5266,Z754,Z754⟩,⟨Z1588,Z6002,Z1588,Z1588⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7278 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4278 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5566,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1788,Z6745,Z1788,Z1788⟩,⟨Z2656,Z7620,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),(R Z4602 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,Z5685,Z1202,Z1202⟩,⟨Z1957,(R Z6896 u104 104),Z1957,Z1957⟩,(R u52 Z2885 52)⟩,⟨⟨(R u12 Z559 12),(R Z4991 u78 78),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1421 91),(R Z5804 u107 107),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2188 u110 110),(R Z7097 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z808 u78 78),Z5312,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1638,Z6138,Z1638,Z1638⟩,⟨Z2418,Z7347,Z2418,Z2418⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5595,Z1088,Z1088⟩,⟨(R u52 Z1824 52),Z6789,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2678 52),(R Z7693 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4656,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5707,Z1232,Z1232⟩,⟨(R u7 Z1996 7),Z6939,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z647 u78 78),(R Z5020 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1476,Z5831,Z1476,Z1476⟩,⟨Z2247,Z7142,Z2247,Z2247⟩,Z3357⟩,⟨⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z6318,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u107 107),(R Z7439 u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1740,(R Z6546 u28 28),Z1740,Z1740⟩,⟨(R u121 Z2535 121),(R Z7491 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z270,Z4490,Z270,Z270⟩,⟨Z1127,Z5645,Z1127,Z1127⟩,⟨(R (R Z1867 u104 104) u116 116),Z6856,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7756 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨Z1326,(R Z5760 u107 107),Z1326,Z1326⟩,⟨Z2054,Z7024,Z2054,Z2054⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z723 7),(R Z5054 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z5866,Z1556,Z1556⟩,⟨(R (R Z2290 u76 76) u107 107),Z7221,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3441⟩⟩,⟨⟨⟨Z35,(R Z4115 u78 78),Z35,Z35⟩,⟨(R u84 Z999 84),Z5527,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1760,Z6690,Z1760,Z1760⟩,⟨(R Z2610 u116 116),(R Z7589 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4568,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5670,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u117 Z1914 117),Z6884,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2853 117),(R Z7823 u104 104),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z493,(R Z4951 u78 78),Z493,Z493⟩,⟨(R u91 Z1378 91),Z5788,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7069,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u12 Z770 12),(R Z5282 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u91 Z1597 91),Z6030,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2347 u125 125),Z7294,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4304,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),Z5575,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1797,Z6758,Z1797,Z1797⟩,⟨(R Z2661 u116 116),(R Z7648 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4613 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),Z5690,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6911,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z2908⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),(R Z4995 u78 78),(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨(R u91 Z1427 91),(R Z5809 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2196,(R Z7118 u28 28),Z2196,Z2196⟩,Z3317⟩,⟨⟨(R u1 Z814 1),Z5346,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,Z6166,Z1649,Z1649⟩,⟨Z2429,Z7371,Z2429,Z2429⟩,Z3611⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4446,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5608 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u52 Z1828 52),(R Z6808 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7712,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R Z386 u104 104),Z4674,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1245 57),Z5715,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2019 71),(R Z6949 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z654,(R (R Z5026 u78 78) u107 107),Z654,Z654⟩,⟨Z1487,Z5838,Z1487,Z1487⟩,⟨(R u12 Z2251 12),Z7159,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3375⟩,⟨⟨Z871,Z5380,Z871,Z871⟩,⟨(R u65 Z1701 65),Z6346,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,(R Z7447 u28 28),Z2472,Z2472⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R Z5385 u107 107),Z884,Z884⟩,⟨Z1718,(R Z6430 u104 104),Z1718,Z1718⟩,⟨Z2487,Z7458,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4458,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5622 u107 107),Z1109,Z1109⟩,⟨Z1833,Z6823,Z1833,Z1833⟩,⟨(R u117 Z2755 117),(R Z7735 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4688,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5741,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2032,Z6976,Z2032,Z2032⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5034 u78 78),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u125 125),Z5845,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2256,Z7175,Z2256,Z2256⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3939 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z5410,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1749,Z6578,Z1749,Z1749⟩,⟨(R u121 Z2547 121),(R Z7525 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4504,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),Z5656,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1873,(R Z6864 u104 104),Z1873,Z1873⟩,⟨(R u126 Z2813 126),(R Z7765 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z457,(R Z4921 u78 78),Z457,Z457⟩,⟨Z1338,Z5768,Z1338,Z1338⟩,⟨(R u57 Z2089 57),Z7049,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z740 71),Z5235,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1578 u27 27),Z5958,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2310,(R Z7253 u28 28),Z2310,Z2310⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5545,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨(R u52 Z2620 52),(R Z7594 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4584,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5677 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,⟨(R u117 Z2863 117),(R Z7843 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4979 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1387 91),(R Z5794 u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2166,Z7075,Z2166,Z2166⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u12 Z777 12),Z5290,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6102,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2406,Z7301,Z2406,Z2406⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1062 117),Z5587,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1817 u107 107),Z6772,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 Z2667 52),(R Z7673 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4624,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z5696,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1984 7),Z6925,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨Z620,(R Z5001 u78 78),Z620,Z620⟩,⟨Z1447,Z5817,Z1447,Z1447⟩,⟨(R Z2212 u171 171),(R Z7130 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3325⟩,⟨⟨(R u1 Z825 1),Z5358,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1658 u128 128),Z6210,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2441,Z7408,Z2441,Z2441⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z5390,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z6506,Z1729,Z1729⟩,⟨(R (R Z2505 u104 104) u128 128),Z7471,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5630,Z1118,Z1118⟩,⟨(R u52 Z1837 52),(R Z6842 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u117 Z2764 117),(R Z7742 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4700,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2041,(R (R Z6996 u28 28) u104 104),Z2041,Z2041⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z710 7),(R Z5041 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),Z5852,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u12 Z2260 12),Z7195,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4084 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5417,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1753,(R Z6634 u104 104),Z1753,Z1753⟩,⟨Z2560,Z7533,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z4508,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5661,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1895 u53 53),(R Z6869 u104 104),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2825,(R Z7782 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z486,(R Z4935 u78 78),Z486,Z486⟩,⟨(R u91 Z1369 91),Z5773,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2119 121),Z7056,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z748 71),Z5251,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1584 91),(R Z5990 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2332,Z7272,Z2332,Z2332⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4268,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5556 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1771,Z6742,Z1771,Z1771⟩,⟨Z2632,Z7612,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,Z5681,Z1191,Z1191⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6893,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2876⟩,⟨⟨(R u12 Z553 12),(R Z4986 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1391 91),(R Z5799 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2185 u110 110),Z7079,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3256⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5301,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1634,Z6126,Z1634,Z1634⟩,⟨Z2412,(R Z7322 u28 28),Z2412,Z2412⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z5591,Z1077,Z1077⟩,⟨(R u52 Z1821 52),Z6786,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2672 52),(R Z7688 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4641,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5701,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),Z6934,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z638,(R Z5016 u78 78),Z638,Z638⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5826,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2244,(R Z7134 u28 28),Z2244,Z2244⟩,Z3351⟩,⟨⟨(R u65 Z845 65),Z5371,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z6270,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u107 107),Z7420,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z5397,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1735,Z6530,Z1735,Z1735⟩,⟨(R u57 Z2516 57),(R Z7480 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z267,(R Z4480 u107 107),Z267,Z267⟩,⟨Z1124,Z5638,Z1124,Z1124⟩,⟨Z1853,Z6849,Z1853,Z1853⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7753 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5756 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2047,(R Z7004 u104 104),Z2047,Z2047⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z719 7),(R Z5046 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u78 78),Z5860,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2280,Z7199,Z2280,Z2280⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4104 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R Z5523 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1757,(R Z6654 u104 104),Z1757,Z1757⟩,⟨Z2605,(R Z7578 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5666,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1905 117),(R Z6874 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2850,Z7799,Z2850,Z2850⟩⟩,⟨⟨(R Z490 u76 76),(R Z4947 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1375 91),Z5780,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2136,Z7062,Z2136,Z2136⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z758,(R Z5268 u107 107),Z758,Z758⟩,⟨(R u91 Z1590 91),Z6006,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7280,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4292,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5570,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1790,Z6749,Z1790,Z1790⟩,⟨Z2658,(R Z7633 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),(R Z4603 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z5686,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1969,Z6897,Z1969,Z1969⟩,Z2888⟩,⟨⟨(R u12 Z561 12),(R Z4992 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5805 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2190,Z7101,Z2190,Z2190⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z809 u76 76),Z5334,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1640,Z6142,Z1640,Z1640⟩,⟨Z2423,(R Z7356 u28 28),Z2423,Z2423⟩,Z3608⟩⟩,⟨⟨⟨Z141,Z4430,Z141,Z141⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5596,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1825,Z6790,Z1825,Z1825⟩,⟨(R u52 Z2680 52),(R Z7696 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4665,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5708 u107 107),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z6940,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z649 u78 78),(R (R Z5021 u78 78) u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1481,Z5835,Z1481,Z1481⟩,⟨Z2248,(R Z7153 u104 104),Z2248,Z2248⟩,Z3359⟩,⟨⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z6322,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z7443,Z2454,Z2454⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z5405,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,(R (R Z6550 u28 28) u104 104),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7495,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z271,Z4492,Z271,Z271⟩,⟨Z1128,Z5646,Z1128,Z1128⟩,⟨(R Z1868 u116 116),Z6857,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7758 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z446,Z4724,Z446,Z446⟩,⟨Z1328,Z5761,Z1328,Z1328⟩,⟨Z2055,Z7026,Z2055,Z2055⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z725 7),(R Z5056 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,Z5867,Z1557,Z1557⟩,⟨(R (R Z2291 u76 76) u107 107),Z7232,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4116 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5529,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1761,Z6698,Z1761,Z1761⟩,⟨Z2611,(R Z7590 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z319 71),Z4571,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5672 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1919,Z6885,Z1919,Z1919⟩,⟨(R u117 Z2854 117),(R Z7824 u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4967 u78 78),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1379 91),(R Z5789 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7070,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z771 12),(R Z5283 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u91 Z1598 91),Z6070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2401,Z7295,Z2401,Z2401⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4305,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),Z5576,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1813 u107 107),(R Z6759 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2662 u116 116),(R Z7649 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z5691,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1975 u110 110),Z6919,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z4996 u78 78),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5810 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2198,Z7122,Z2198,Z2198⟩,Z3318⟩,⟨⟨(R u1 Z817 1),Z5350,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u128 128),Z6182,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2430,Z7377,Z2430,Z2430⟩,Z3613⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4448,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1103,Z5615,Z1103,Z1103⟩,⟨Z1829,Z6811,Z1829,Z1829⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7718 u104 104),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5718 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u71 Z2021 71),Z6953,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z657,(R (R Z5027 u78 78) u107 107),Z657,Z657⟩,⟨Z1490,Z5840,Z1490,Z1490⟩,⟨(R u12 Z2252 12),Z7160,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3376⟩,⟨⟨Z873,Z5381,Z873,Z873⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7448 u28 28) u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z5387 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,Z6446,Z1723,Z1723⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7461,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4460,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5623 u107 107),Z1112,Z1112⟩,⟨(R u52 Z1834 52),Z6832,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u117 Z2757 117),(R (R Z7736 u28 28) u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4692,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5745,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2033,Z6983,Z2033,Z2033⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5036 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),Z5846,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2257 12),Z7182,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4056 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5411,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1750,Z6602,Z1750,Z1750⟩,⟨(R u121 Z2548 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z4505,Z296,Z296⟩,⟨(R u7 Z1139 7),Z5657,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1876,Z6865,Z1876,Z1876⟩,⟨(R u126 Z2815 126),(R Z7767 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,(R Z4927 u78 78),Z459,Z459⟩,⟨Z1339,Z5769,Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z7050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z742 71),Z5239,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1579 u27 27),Z5962,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7254 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),Z5549,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1766,Z6733,Z1766,Z1766⟩,⟨(R u52 Z2622 52),(R Z7596 u28 28),(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4586,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5678 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1937,Z6890,Z1937,Z1937⟩,(R u117 Z2864 117)⟩,⟨⟨(R u12 Z548 12),(R (R Z4982 u78 78) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1388 91),(R Z5795 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2171,Z7076,Z2171,Z2171⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z782,Z5292,Z782,Z782⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6110,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2407,Z7303,Z2407,Z2407⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4400,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1067 117),Z5588,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,Z6773,Z1818,Z1818⟩,⟨(R u52 Z2668 52),Z7674,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4628,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5697,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1986 7),Z6926,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z621,(R Z5010 u78 78),Z621,Z621⟩,⟨Z1459,Z5818,Z1459,Z1459⟩,⟨(R Z2215 u171 171),(R Z7131 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3326⟩,⟨⟨(R u1 Z827 1),Z5360,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,(R Z6214 u104 104),Z1659,Z1659⟩,⟨Z2443,(R Z7413 u28 28),Z2443,Z2443⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z5394,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1730,Z6510,Z1730,Z1730⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7474 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4466,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z5632,Z1119,Z1119⟩,⟨(R u52 Z1838 52),(R (R Z6843 u28 28) u104 104),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7748 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5753 u107 107),Z1288,Z1288⟩,⟨Z2042,(R Z6997 u28 28),Z2042,Z2042⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z713 7),(R Z5042 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),Z5854,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u12 Z2261 12),Z7196,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4088 u78 78) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),Z5509,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1754,Z6638,Z1754,Z1754⟩,⟨(R u52 Z2576 52),(R Z7552 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4510,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5663 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1897 u53 53),Z6870,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2830,Z7783,Z2830,Z2830⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4940 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u91 Z1370 91),Z5774,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2126 121),(R Z7058 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 Z749 71),Z5256,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1585 91),Z5994,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2334,(R Z7273 u104 104),Z2334,Z2334⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4272,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5557 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1773,(R Z6743 u104 104),Z1773,Z1773⟩,⟨Z2651,(R Z7618 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),(R Z4598 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,Z5682,Z1196,Z1196⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6894,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2878⟩,⟨⟨(R u12 Z555 12),(R Z4989 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1392 91),(R Z5800 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2186,(R Z7085 u28 28),Z2186,Z2186⟩,Z3257⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5305,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1635,(R Z6130 u28 28),Z1635,Z1635⟩,⟨Z2413,Z7326,Z2413,Z2413⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4414,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5592,Z1079,Z1079⟩,⟨Z1822,Z6787,Z1822,Z1822⟩,⟨(R u52 Z2674 52),(R Z7691 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4644,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5705,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1993 7),(R Z6936 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z644,(R Z5018 u78 78),Z644,Z644⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5827,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2245,(R Z7136 u28 28),Z2245,Z2245⟩,Z3352⟩,⟨⟨(R u65 Z847 65),(R Z5373 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z6294,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z7428,Z2451,Z2451⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5401,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1736,(R Z6538 u28 28),Z1736,Z1736⟩,⟨(R u57 Z2521 57),(R Z7482 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z268,Z4484,Z268,Z268⟩,⟨Z1125,Z5640,Z1125,Z1125⟩,⟨Z1859,Z6850,Z1859,Z1859⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7754 u28 28) u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4708,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5758 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2052,(R Z7022 u104 104),Z2052,Z2052⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z720 7),(R Z5049 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5861,Z1553,Z1553⟩,⟨Z2282,Z7209,Z2282,Z2282⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4112 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5524,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1758,(R Z6674 u104 104),Z1758,Z1758⟩,⟨(R Z2607 u116 116),Z7582,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4554 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5667,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1909 117),(R Z6875 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2851 u53 53),(R Z7808 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4949 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u91 Z1376 91),Z5781,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2145,Z7064,Z2145,Z2145⟩,(R u126 Z3204 126)⟩,⟨⟨Z761,Z5275,Z761,Z761⟩,⟨(R u91 Z1591 91),(R Z6010 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7282,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4295,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5572,Z1023,Z1023⟩,⟨Z1791,(R Z6754 u28 28),Z1791,Z1791⟩,⟨Z2659,Z7637,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z333 71),(R Z4610 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),Z5687,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6898,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u12 Z564 12),(R (R Z4993 u78 78) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 Z1424 91),(R Z5806 u107 107),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2194,(R Z7108 u28 28),Z2194,Z2194⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5338,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1644,(R Z6150 u104 104),Z1644,Z1644⟩,⟨Z2425,(R Z7358 u28 28),Z2425,Z2425⟩,Z3609⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4434 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5597,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u52 Z1826 52),Z6795,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2683 52),Z7698,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5710,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),Z6942,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z651,(R (R Z5022 u78 78) u107 107),Z651,Z651⟩,⟨Z1484,Z5836,Z1484,Z1484⟩,⟨(R u12 Z2249 12),Z7155,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3372⟩,⟨⟨Z859,Z5377,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z6330 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R Z7445 u28 28),Z2459,Z2459⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5406,Z909,Z909⟩,⟨Z1743,(R Z6554 u28 28),Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z7502 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z286,Z4494,Z286,Z286⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6858 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7759 u28 28) u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4729,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1331,Z5765,Z1331,Z1331⟩,⟨Z2056,(R Z7043 u28 28),Z2056,Z2056⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z733 71),Z5198,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1562,Z5868,Z1562,Z1562⟩,⟨(R (R Z2292 u76 76) u107 107),Z7242,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4202,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z5530,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1762,Z6713,Z1762,Z1762⟩,⟨(R Z2612 u116 116),(R Z7591 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4580,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5673 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1924,Z6886,Z1924,Z1924⟩,⟨(R u117 Z2855 117),(R Z7826 u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4971 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1384 91),(R Z5790 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3211⟩,⟨⟨Z772,Z5285,Z772,Z772⟩,⟨Z1603,Z6074,Z1603,Z1603⟩,⟨Z2402,(R Z7297 u28 28),Z2402,Z2402⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4306,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),Z5579,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1814,Z6760,Z1814,Z1814⟩,⟨(R Z2663 u116 116),Z7654,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4616 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5692,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6920,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z599,(R Z4997 u78 78),Z599,Z599⟩,⟨(R u84 Z1431 84),(R Z5814 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2204,Z7124,Z2204,Z2204⟩,Z3319⟩,⟨⟨(R u1 Z819 1),Z5353,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1655 u128 128),(R Z6194 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2431,(R Z7383 u104 104),Z2431,Z2431⟩,Z3632⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4450,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,Z5616,Z1105,Z1105⟩,⟨(R u52 Z1830 52),Z6812,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u117 Z2746 117),Z7719,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4676,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5723 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),(R Z6961 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z663,(R Z5029 u78 78),Z663,Z663⟩,⟨(R Z1495 u125 125),Z5841,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2253,Z7162,Z2253,Z2253⟩,Z3378⟩,⟨⟨Z881,(R Z5382 u107 107),Z881,Z881⟩,⟨(R u65 Z1704 65),(R Z6410 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7449 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R Z5388 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,Z6470,Z1724,Z1724⟩,⟨(R (R Z2503 u110 110) u128 128),Z7465,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4462,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5627,Z1114,Z1114⟩,⟨(R u52 Z1835 52),Z6833,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u117 Z2758 117),(R Z7737 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4698,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5746,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2036,Z6986,Z2036,Z2036⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z705,(R Z5037 u78 78),Z705,Z705⟩,⟨(R u126 Z1530 126),Z5850,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u12 Z2258 12),Z7189,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4060 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5415,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1751,(R Z6610 u104 104),Z1751,Z1751⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7527 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4506,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1141 7),Z5658,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1893,Z6866,Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z7770,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z465,(R Z4929 u78 78),Z465,Z465⟩,⟨Z1340,Z5771,Z1340,Z1340⟩,⟨(R u121 Z2115 121),Z7053,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z745 71),Z5245,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u91 Z1580 91),Z5974,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7259,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4258,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R Z5551 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1768,(R Z6738 u28 28),Z1768,Z1768⟩,⟨(R u52 Z2623 52),Z7599,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5679 u107 107),Z1182,Z1182⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6891 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u12 Z550 12),(R Z4983 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1389 91),(R Z5796 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2177,(R Z7077 u104 104),Z2177,Z2177⟩,Z3254⟩,⟨⟨Z794,Z5296,Z794,Z794⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6114,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2408,Z7304,Z2408,Z2408⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4403,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R Z5589 u107 107),Z1070,Z1070⟩,⟨Z1819,Z6779,Z1819,Z1819⟩,⟨(R u52 Z2669 52),Z7675,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4631,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5699,Z1222,Z1222⟩,⟨(R u7 Z1987 7),Z6928,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z623,(R Z5013 u78 78),Z623,Z623⟩,⟨Z1461,Z5820,Z1461,Z1461⟩,⟨Z2242,(R (R Z7132 u28 28) u104 104),Z2242,Z2242⟩,Z3327⟩,⟨⟨(R u65 Z840 65),Z5361,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6218,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),Z7416,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5395,Z897,Z897⟩,⟨Z1731,(R Z6514 u104 104),Z1731,Z1731⟩,⟨Z2507,Z7476,Z2507,Z2507⟩⟩,⟨⟨Z247,Z4476,Z247,Z247⟩,⟨Z1121,Z5636,Z1121,Z1121⟩,⟨Z1846,(R Z6844 u28 28),Z1846,Z1846⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7749 u28 28) u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4703,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5754 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2044,(R Z6998 u28 28),Z2044,Z2044⟩,Z3018⟩,⟨⟨(R u7 Z714 7),(R Z5044 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),Z5855,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u12 Z2262 12),(R Z7197 u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4100 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5519,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1755,Z6642,Z1755,Z1755⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7568 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z309 7),Z4535,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5664,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 Z1900 117),Z6871,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2848 u53 53),Z7784,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4944 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u91 Z1372 91),Z5776,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2128 121),Z7059,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z751 71),(R Z5259 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1586 91),Z5998,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2336,Z7275,Z2336,Z2336⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5564,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1787,Z6744,Z1787,Z1787⟩,⟨Z2655,Z7619,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),(R Z4600 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z5684,Z1197,Z1197⟩,⟨Z1956,Z6895,Z1956,Z1956⟩,(R u52 Z2884 52)⟩,⟨⟨(R u12 Z557 12),(R Z4990 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1393 91),(R Z5802 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2187 u110 110),Z7089,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5310,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1637,Z6134,Z1637,Z1637⟩,⟨Z2415,Z7337,Z2415,Z2415⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4416,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5593,Z1082,Z1082⟩,⟨Z1823,(R Z6788 u104 104),Z1823,Z1823⟩,⟨(R u52 Z2677 52),(R (R Z7692 u28 28) u104 104),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4655,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),Z5706,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1995 7),Z6937,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R Z646 u78 78),(R Z5019 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1475,Z5830,Z1475,Z1475⟩,⟨(R u12 Z2246 12),Z7139,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3353⟩,⟨⟨(R u65 Z849 65),Z5374,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z6310 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u107 107),Z7438,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5402,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1738,(R Z6542 u28 28),Z1738,Z1738⟩,⟨(R u57 Z2522 57),Z7483,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z269,Z4486,Z269,Z269⟩,⟨Z1126,Z5641,Z1126,Z1126⟩,⟨(R (R Z1865 u104 104) u116 116),Z6853,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7755 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z436,Z4721,Z436,Z436⟩,⟨Z1322,(R Z5759 u107 107),Z1322,Z1322⟩,⟨Z2053,Z7023,Z2053,Z2053⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z722 7),(R Z5050 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,Z5862,Z1555,Z1555⟩,⟨Z2285,(R Z7217 u28 28),Z2285,Z2285⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4114 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5526,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1759,(R Z6686 u104 104),Z1759,Z1759⟩,⟨(R Z2608 u116 116),(R Z7588 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4556 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5669,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1911 117),Z6878,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2852 117),(R Z7818 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4950 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u91 Z1377 91),Z5786,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2151,Z7068,Z2151,Z2151⟩,(R u126 Z3206 126)⟩,⟨⟨Z768,(R Z5279 u107 107),Z768,Z768⟩,⟨(R u91 Z1592 91),Z6014,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7287,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4296,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5574,Z1044,Z1044⟩,⟨Z1794,Z6757,Z1794,Z1794⟩,⟨(R Z2660 u116 116),(R Z7646 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z334,(R Z4612 u107 107),Z334,Z334⟩,⟨(R Z1207 u20 20),Z5688,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6900,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z4994 u78 78),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5808 u107 107),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2195,Z7112,Z2195,Z2195⟩,(R Z3263 u125 125)⟩,⟨⟨Z811,Z5340,Z811,Z811⟩,⟨Z1646,Z6154,Z1646,Z1646⟩,⟨Z2426,Z7364,Z2426,Z2426⟩,Z3610⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4440,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5606,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1827,Z6800,Z1827,Z1827⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7699,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4668,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5714,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2018 71),Z6943,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z653,(R (R Z5023 u78 78) u107 107),Z653,Z653⟩,⟨Z1485,Z5837,Z1485,Z1485⟩,⟨Z2250,(R Z7158 u104 104),Z2250,Z2250⟩,Z3373⟩,⟨⟨Z864,Z5379,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6334,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z7446 u28 28),Z2463,Z2463⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,Z5407,Z915,Z915⟩,⟨Z1744,(R Z6558 u28 28),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z7506,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z4496,Z292,Z292⟩,⟨(R u7 Z1132 7),Z5652,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6859,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z2809 126),(R (R Z7762 u28 28) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4730,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1336,Z5766,Z1336,Z1336⟩,⟨Z2083,Z7047,Z2083,Z2083⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z736 71),Z5206,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1563,Z5872,Z1563,Z1563⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7250 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5539,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1763,Z6717,Z1763,Z1763⟩,⟨Z2613,(R (R Z7592 u28 28) u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z4581,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5674 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1925,Z6887,Z1925,Z1925⟩,⟨Z2856,Z7831,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z531 91),(R Z4973 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1385 91),(R Z5791 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7073,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3231⟩,⟨⟨Z774,Z5286,Z774,Z774⟩,⟨Z1606,(R Z6082 u104 104),Z1606,Z1606⟩,⟨Z2403,Z7298,Z2403,Z2403⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),Z5584,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1815 u107 107),Z6761,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2664 u116 116),Z7661,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4618 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z5693,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1977,(R Z6922 u28 28),Z1977,Z1977⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨Z603,(R Z4999 u78 78),Z603,Z603⟩,⟨(R u84 Z1435 84),(R Z5815 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2207,(R Z7128 u28 28),Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u1 Z821 1),(R Z5354 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1656 u128 128),Z6202,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2435,Z7385,Z2435,Z2435⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4451,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R Z5617 u107 107),Z1107,Z1107⟩,⟨Z1831,(R Z6813 u104 104),Z1831,Z1831⟩,⟨(R u117 Z2748 117),Z7720,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4682,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5730,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z6965,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5030 u78 78),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u125 125),Z5842,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2254,(R Z7163 u104 104),Z2254,Z2254⟩,Z3380⟩,⟨⟨Z882,(R Z5383 u107 107),Z882,Z882⟩,⟨Z1706,Z6422,Z1706,Z1706⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7450 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33402 ok33402)
