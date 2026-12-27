import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s26375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053958870366240852) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 134702925594632) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276495052932) (lf 891813892429758502) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175161519)) (node (node (lf 1400971) (lf 1116978477548355612) (lf 1400971) (lf 1400971)) (node (lf 12550791339) (lf 1103475378334548006) (lf 12550791339) (lf 12550791339)) (lf 16174948559) (lf 1941725)) (node (node (lf 14161240211) (lf 954868679756480566) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 720660604922314760) (lf 3959857203) (lf 3959857203)) (lf 51683154018330) (lf 3309873)) (node (node (lf 8043492070650799079562) (lf 1117015860944044108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 6272613637970259607564) (lf 12953559197) (lf 12953559197)) (lf 15504023779) (lf 1116991671687872523))) (node (node (node (lf 1138823) (lf 1117012563415990362) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 1103475377126588436) (lf 15235063971) (lf 15235063971)) (node (lf 14497218756) (lf 936857586492899398) (lf 14497218756) (lf 14497218756)) (lf 7583957040)) (node (node (lf 647215) (lf 8855473069064303984668) (lf 647215) (lf 647215)) (node (lf 846773498378748044) (lf 1103490772168654896) (lf 846773498378748044) (lf 846773498378748044)) (lf 1744981) (lf 3318163)) (node (node (lf 14295474325) (lf 1026940568519524406) (lf 14295474325) (lf 14295474325)) (node (lf 3557064724) (lf 101166210138120) (lf 3557064724) (lf 3557064724)) (lf 15101305051) (lf 3178833)) (node (node (lf 121506840682645) (lf 8486529211176512684116) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575583) (lf 7453340366678639755276) (lf 12953575583) (lf 12953575583)) (lf 55531914428452) (lf 136348770959414))) (node (node (node (lf 1409392645) (lf 1117015862219309152) (lf 1409392645) (lf 1409392645)) (node (lf 1876133) (lf 1103489670912180246) (lf 1876133) (lf 1876133)) (lf 44535388921925) (lf 2023651)) (node (node (lf 7600842271574581133446) (lf 1080962874132234292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450159) (lf 1103500668712976446) (lf 1450159) (lf 1450159)) (lf 5973368903) (lf 3326223)) (node (node (lf 14563860629) (lf 1117021358502264886) (lf 14563860629) (lf 14563860629)) (node (lf 531454995955236886) (lf 122058139484168) (lf 531454995955236886) (lf 531454995955236886)) (lf 15101321375) (lf 126452897726475)) (node (node (lf 2080595991) (lf 8855473103149164445786) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 855785094336987158) (lf 869299194305052832) (lf 869299194305052832)) (lf 16577781959) (lf 1026926277485690944))) (node (node (node (lf 581639) (lf 1080992560946429963) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 1103478676466827296) (lf 11879637157) (lf 11879637157)) (lf 14027448519) (lf 7986798647)) (node (node (lf 14027071633) (lf 9150593965840568942644) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 1103503968992739416) (lf 16174686383) (lf 16174686383)) (lf 8120967257) (lf 3244321)) (node (node (lf 50031738724379) (lf 8265096213702441074752) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 6493920523659648335884) (lf 105016045559979) (lf 105016045559979)) (lf 123710025179297) (lf 864790093830291508)) (node (node (lf 1318945) (lf 9150639028225121796196) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7010510433512864399392) (lf 1613893) (lf 1613893)) (lf 7181254698) (lf 136347495530503)))) (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 134704133701640) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 999900283486847014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1925351)) (node (node (lf 81000833945388945089052676) (lf 8265096193911231774748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772115115) (lf 1103489671985922086) (lf 15772115115) (lf 15772115115)) (lf 132506252353681) (lf 2023647)) (node (node (lf 46732801122323) (lf 1080969471201902646) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 792718200033984520) (lf 3691405347) (lf 3691405347)) (lf 122610379350171) (lf 3277119)) (node (node (lf 1286173) (lf 1080990361923141708) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7969714092754625363980) (lf 1564735) (lf 1564735)) (lf 15772475619) (lf 116557561364534))) (node (node (node (lf 1204363) (lf 1026943869671735392) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1103490770289606676) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 999917876880851032) (lf 50032947060803) (lf 50032947060803)) (lf 132506990543024)) (node (node (lf 1302673) (lf 837768490630168628) (lf 1302673) (lf 1302673)) (node (lf 1062952877562298508) (lf 1103503966308384816) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 48384216547396) (lf 3260681)) (node (node (lf 99516339626117) (lf 1026943867054456886) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 972868784883023880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101304989) (lf 3277145)) (node (node (lf 121506572181645) (lf 8634112170965712289876) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 7969687075554907602964) (lf 1581121) (lf 1581121)) (lf 1099004218327990436) (lf 1026922978950807610))) (node (node (node (lf 4630683653) (lf 1080989264223535204) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 1103503964563554326) (lf 12148056197) (lf 12148056197)) (lf 43985633099844) (lf 1859763)) (node (node (lf 3288473613) (lf 8486457135990288580660) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1103500669115629636) (lf 12819226791) (lf 12819226791)) (lf 6376071191) (lf 3162391)) (node (node (lf 12416458901) (lf 8265096210403906191418) (lf 12416458901) (lf 12416458901)) (node (lf 16711622837) (lf 999903577189629960) (lf 16711622837) (lf 16711622837)) (lf 1843297) (lf 954848892238331932)) (node (node (lf 6375596055) (lf 8486529217773582450784) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 999900282413105174) (lf 4765294659) (lf 4765294659)) (lf 1108012517094375590) (lf 1080969472745799744))) (node (node (node (lf 1188959098322862084) (lf 1117021358502264843) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 1103490771094913056) (lf 101166882275492) (lf 101166882275492)) (lf 14966972619) (lf 2023655)) (node (node (lf 1543675923) (lf 9150611980239078457396) (lf 1543675923) (lf 1543675923)) (node (lf 1581233) (lf 693631310173929480) (lf 1581233) (lf 1581233)) (lf 15101272277) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 9150566950839874437184) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 7305577262904345001996) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976714764496) (lf 981883680853491723)) (node (node (lf 10625612834976808796176) (lf 9150666050922397696102) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 7305766425083811184672) (lf 55531042086981) (lf 55531042086981)) (lf 15772442827) (lf 1008922871206674439)))) (node (node (node (node (lf 286739) (lf 1008926172627337306) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1103463281961631756) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 7453340380972290916390) (lf 14027382981) (lf 14027382981)) (lf 1925295)) (node (node (lf 702640716170477700) (lf 8412724189696705167388) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879669901) (lf 1103503965637296166) (lf 11879669901) (lf 11879669901)) (lf 6107603027) (lf 16510599358)) (node (node (lf 10182981046450943836164) (lf 126450682921014) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 747685501624123400) (lf 12550824099) (lf 12550824099)) (lf 122610245066907) (lf 3162439)) (node (node (lf 18143888187405) (lf 8412697198885266473044) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 7010510422517748121612) (lf 35738356211743) (lf 35738356211743)) (lf 15772442787) (lf 125353386082358))) (node (node (node (lf 1597587) (lf 1053965467167572064) (lf 1597587) (lf 1597587)) (node (lf 1315106069256880132) (lf 134700107366420) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 99739700883462732043010058) (lf 811091)) (node (node (lf 1433739) (lf 1080962874132054068) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 134703463465030) (lf 3288719399) (lf 3288719399)) (lf 117112149942421) (lf 3195149)) (node (node (lf 7822230220957683957892) (lf 1035953265466703926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 999892582073188360) (lf 34638307680279) (lf 34638307680279)) (lf 6510338139) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 9150639019429028773972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362469408) (lf 7969714097152671875092) (lf 4362469408) (lf 4362469408)) (lf 57731273482279) (lf 1116994971229945914))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 134702523695130) (lf 56628540137507) (lf 56628540137507)) (lf 1695823) (lf 2007269)) (node (node (lf 5435957257) (lf 8412697181293080428596) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 1103500669249847366) (lf 62126769446959) (lf 62126769446959)) (lf 7986733127) (lf 3162395)) (node (node (lf 101165808402580) (lf 9150566947541339553850) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711688377) (lf 999907975236206600) (lf 16711688377) (lf 16711688377)) (lf 53332287299617) (lf 1035913685531148316)) (node (node (lf 12819112095) (lf 8855473106447699329120) (lf 12819112095) (lf 12819112095)) (node (lf 5570650179) (lf 7969714100451206758426) (lf 5570650179) (lf 5570650179)) (lf 66528037642341) (lf 1116998270033264704))) (node (node (node (lf 145136608681990) (lf 8412526031313100505116) (lf 145136608681990) (lf 145136608681990)) (node (lf 12349472934) (lf 134700912672800) (lf 12349472934) (lf 12349472934)) (lf 1827023) (lf 8121139304)) (node (node (lf 10134659219) (lf 8855491096656953032756) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 855760899175186440) (lf 16174817457) (lf 16174817457)) (lf 1843417) (lf 3309863)) (node (node (lf 120407194837147) (lf 9150639008433912496192) (lf 120407194837147) (lf 120407194837147)) (node (lf 846779546229620890) (lf 8191020978444014092300) (lf 846779546229620890) (lf 846779546229620890)) (lf 1013430876934635680) (lf 1026919680415924276)) (node (node (lf 10805829789) (lf 134700240912392) (lf 10805829789) (lf 10805829789)) (node (lf 11953940565910645915652) (lf 7305766427282834440228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726117) (lf 1026937269984591879)))) (node (node (node (node (lf 1138821) (lf 1053962166686400523) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 1103500665357533196) (lf 6644097059) (lf 6644097059)) (node (lf 118761216065732) (lf 891817192172601406) (lf 118761216065732) (lf 118761216065732)) (lf 1974385)) (node (node (lf 385035) (lf 8634103132980131954716) (lf 385035) (lf 385035)) (node (lf 11879620749) (lf 1103503965905731626) (lf 11879620749) (lf 11879620749)) (lf 14295916739) (lf 3227907)) (node (node (lf 14295408787) (lf 1035944469373550646) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 909815090625380360) (lf 29140480991253) (lf 29140480991253)) (lf 999920078253867162) (lf 3342663)) (node (node (lf 17594132365324) (lf 8486511196778003169364) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405487) (lf 909828289194442764) (lf 106115691405487) (lf 106115691405487)) (lf 57731139264549) (lf 131950455947318))) (node (node (node (lf 872488965) (lf 1080987065200279648) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 1103475377260806166) (lf 12148056227) (lf 12148056227)) (lf 981897982089117834) (lf 2023669)) (node (node (lf 1695879) (lf 8412580087702768582708) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 134705074077790) (lf 4228243495) (lf 4228243495)) (lf 9002984002601856041108) (lf 3211535)) (node (node (lf 10671546515) (lf 1053968763756265526) (lf 10671546515) (lf 10671546515)) (node (lf 65425170161687) (lf 999895880608120840) (lf 65425170161687) (lf 65425170161687)) (lf 6376087631) (lf 3285391)) (node (node (lf 2214846491) (lf 9150593986731289870426) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 828753600967917590) (lf 106115691323553) (lf 106115691323553)) (lf 531481387455791142) (lf 954868683179196480))) (node (node (node (lf 1105927) (lf 1117019159478976519) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 1103503964831989786) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5302214727) (lf 8121147495)) (node (node (lf 10805715085) (lf 8412724202890844700724) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1103500669518282826) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 531473140044840982) (lf 3293467)) (node (node (lf 118759605141654) (lf 9150620990736868098106) (lf 118759605141654) (lf 118759605141654)) (node (lf 34088820293674) (lf 5903624713299868942348) (lf 34088820293674) (lf 34088820293674)) (lf 53332220182560) (lf 1116978477548142603)) (node (node (lf 14966579355) (lf 9150666047623862812768) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 855785094605422618) (lf 13624729795) (lf 13624729795)) (lf 1925227) (lf 126450682920971))) (node (node (node (lf 352267) (lf 1026906483658768412) (lf 352267) (lf 352267)) (node (lf 58827831861283) (lf 1103486373316771876) (lf 58827831861283) (lf 58827831861283)) (lf 12396644407632502292496) (lf 1121531563521802424)) (node (node (lf 10403111059) (lf 1008908577555300406) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 747680004065902600) (lf 16174686353) (lf 16174686353)) (lf 52232909840411) (lf 3309867)) (node (node (lf 102815008776339) (lf 1117009263874179148) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548475) (lf 6272586616372495335436) (lf 1548475) (lf 1548475)) (lf 7181492323) (lf 1080962875676033076)) (node (node (lf 10805813393) (lf 134701314785288) (lf 10805813393) (lf 10805813393)) (node (lf 15369674949) (lf 7231916401692590342182) (lf 15369674949) (lf 15369674949)) (lf 1941733) (lf 1035944471588290644))))) (node (node (node (node (node (lf 90117) (lf 1080980467862077524) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 134703328296968) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 909828290939273254) (lf 1630279) (lf 1630279)) (lf 1974503)) (node (node (lf 1663115) (lf 9150422815860589019164) (lf 1663115) (lf 1663115)) (node (lf 15772016811) (lf 1103478676869480486) (lf 15772016811) (lf 15772016811)) (lf 16175079633) (lf 1941693)) (node (node (lf 7748434236364146507923) (lf 1008911876090232886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 738675003700232200) (lf 3557187619) (lf 3557187619)) (lf 50033282596890) (lf 3326257)) (node (node (lf 8043618172539944263818) (lf 1035953265466703948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548469) (lf 6493974566855176880140) (lf 1548469) (lf 1548469)) (lf 15772459235) (lf 1116991672963498036))) (node (node (node (lf 1204359) (lf 1117012562409111563) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 1103478675661520916) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 972886383511928902) (lf 1663051) (lf 1663051)) (lf 62129386946608)) (node (node (lf 81605370723245044590002182) (lf 9150620974244193681436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062952877965000868) (lf 1103492971191943216) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 48933972369477) (lf 3178761)) (node (node (lf 12147925125) (lf 1053962166686400566) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 855775192826560520) (lf 99517816152213) (lf 99517816152213)) (lf 14832853205) (lf 3211601)) (node (node (lf 103914654638221) (lf 8634103163766457532500) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 5903633724897170210836) (lf 12819325103) (lf 12819325103)) (lf 57181383196708) (lf 954865384912748602))) (node (node (node (lf 2483134469) (lf 1035953265466703883) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 1103490770423824406) (lf 12148056197) (lf 12148056197)) (lf 44535388921869) (lf 2023635)) (node (node (lf 1187857) (lf 1116991671688069172) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1103503967247908926) (lf 11745452199) (lf 11745452199)) (lf 5973368855) (lf 3178773)) (node (node (lf 12416458903) (lf 1117024657037197366) (lf 12416458903) (lf 12416458903)) (node (lf 12953526453) (lf 882809985133166600) (lf 12953526453) (lf 12953526453)) (lf 14967070927) (lf 136348502523915)) (node (node (lf 4228112411) (lf 9150621008329054142554) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 891813891356016662) (lf 869299194036617376) (lf 869299194036617376)) (lf 16577781927) (lf 1035933476472012864))) (node (node (node (lf 1237127) (lf 1080992562758418538) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 134702523744288) (lf 12416508069) (lf 12416508069)) (lf 14966989007) (lf 974903)) (node (node (lf 14027202705) (lf 8486529193584326639668) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 134704670769240) (lf 12953460911) (lf 12953460911)) (lf 66526963769429) (lf 3277089)) (node (node (lf 50031738740763) (lf 8412670166292385923136) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 828743704692031500) (lf 105015911276715) (lf 105015911276715)) (lf 123710025113761) (lf 98965375254580)) (node (node (lf 53330676293663) (lf 9150666049822886068324) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412128323) (lf 7674593220167616217120) (lf 46734412128323) (lf 46734412128323)) (lf 58830449360938) (lf 136348502523980)))) (node (node (node (node (lf 155659) (lf 1117009263874179083) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 134704670638088) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503777987) (lf 101166210678822) (lf 15503777987) (lf 15503777987)) (lf 15772475599)) (node (node (lf 9887797105876965343236) (lf 8412670146501176623132) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167055019) (lf 1103490771497566246) (lf 129205167055019) (lf 129205167055019)) (lf 1080987069898670224) (lf 2023615)) (node (node (lf 29139004465157) (lf 1116998268757737526) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 101165404733448) (lf 12550840499) (lf 12550840499)) (lf 121510733439179) (lf 3350935)) (node (node (lf 18143888236565) (lf 1117019159478976588) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 7010501415318493364236) (lf 35738356244535) (lf 35738356244535)) (lf 15504007363) (lf 119856096297014))) (node (node (node (lf 1335435) (lf 1035951068658057312) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 1103492969312894996) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829040083011) (lf 7969885257028256448574) (lf 58829040083011) (lf 58829040083011)) (lf 974947)) (node (node (lf 1433745) (lf 1026919677798301748) (lf 1433745) (lf 1433745)) (node (lf 1062952877964951692) (lf 134701986414640) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 48384216547348) (lf 3293449)) (node (node (lf 117108525670533) (lf 1035951066443415606) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 999890383049900040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832803997) (lf 3162463)) (node (node (lf 6936696433977169445004) (lf 8855473099850629562452) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356162593) (lf 6272613642368306118676) (lf 35738356162593) (lf 35738356162593)) (lf 9003074083391570215076) (lf 1035930175722176523))) (node (node (node (lf 4630814725) (lf 1117018059967332359) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 134700241584150) (lf 15369412773) (lf 15369412773)) (lf 43985633099788) (lf 1728691)) (node (node (lf 5435957261) (lf 8634031088580233429044) (lf 5435957261) (lf 5435957261)) (node (lf 1433767) (lf 1103503967650562116) (lf 1433767) (lf 1433767)) (lf 7986683975) (lf 3227927)) (node (node (lf 14563942549) (lf 8412670162993851039802) (lf 14563942549) (lf 14563942549)) (node (lf 16711622837) (lf 891820483057057800) (lf 16711622837) (lf 16711622837)) (lf 53332690018385) (lf 981870490002604060)) (node (node (lf 6375858207) (lf 8634103170363527299168) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 972859989864153110) (lf 5033730115) (lf 5033730115)) (lf 62129454243941) (lf 1080969473014235200))) (node (node (node (lf 1188959098322862084) (lf 1117021359777448042) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 1103492970118201376) (lf 101166882275492) (lf 101166882275492)) (lf 1695947) (lf 2039929)) (node (node (lf 1812111379) (lf 8634112153373526245428) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 720652908340805640) (lf 1450129) (lf 1450129)) (lf 16711885013) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 9150593972437638709312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221098) (lf 7453151215494289850380) (lf 855787295844221098) (lf 855787295844221098)) (lf 1013431976714764448) (lf 981883684142137396)) (node (node (lf 10625756950164884652048) (lf 9150666053121420951658) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128261) (lf 7453340377673756033056) (lf 46734412128261) (lf 46734412128261)) (lf 15772442795) (lf 1008922873824018516)))) (node (node (node (node (lf 548899) (lf 1026940571136852058) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 1103466580496564236) (lf 6644080675) (lf 6644080675)) (node (lf 14564253893) (lf 7969885243834116915238) (lf 14564253893) (lf 14564253893)) (lf 1892559)) (node (node (lf 253969) (lf 8486511165991677591580) (lf 253969) (lf 253969)) (node (lf 11476967565) (lf 134701315325990) (lf 11476967565) (lf 11476967565)) (lf 745555) (lf 3162371)) (node (node (lf 10182981059645083369476) (lf 136347495530550) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 792721498568917000) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3211591)) (node (node (lf 17594132414484) (lf 8855419056655101018196) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576148527) (lf 7453250294686092181516) (lf 34638576148527) (lf 34638576148527)) (lf 8634112179769926238370) (lf 125353654517814))) (node (node (node (lf 1597603) (lf 1053965465221333003) (lf 1597603) (lf 1597603)) (node (lf 1351843) (lf 1103469879702585366) (lf 1351843) (lf 1351843)) (lf 99740291233317385788735498) (lf 811059)) (node (node (lf 1695883) (lf 1116991671687888948) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 134703731900490) (lf 4228259887) (lf 4228259887)) (lf 121510330671253) (lf 3244301)) (node (node (lf 1237015) (lf 1053967664244621366) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 855780690384781320) (lf 30239992635415) (lf 30239992635415)) (lf 53332690034719) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 9150666041026793046100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 828753600833699860) (lf 106115691421857) (lf 106115691421857)) (lf 57731273252903) (lf 1116994970222805003))) (node (node (node (lf 11074183301) (lf 1053968763756265483) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 1103486372645683226) (lf 56628540203047) (lf 56628540203047)) (lf 5436465227) (lf 2007253)) (node (node (lf 3288604689) (lf 8486484157588052852788) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 1103503967784779846) (lf 62126769446929) (lf 62126769446929)) (lf 6375923735) (lf 3195163)) (node (node (lf 118757994446996) (lf 8412724206189379584058) (lf 118757994446996) (lf 118757994446996)) (node (lf 2039993) (lf 936859778536783880) (lf 2039993) (lf 2039993)) (lf 53332622901328) (lf 1080949681804935196)) (node (node (lf 14966595743) (lf 9150621011627589025888) (lf 14966595743) (lf 14966595743)) (node (lf 6644392003) (lf 828753601236353050) (lf 6644392003) (lf 6644392003)) (lf 1621357445551800420) (lf 116557561364556))) (node (node (node (lf 1138699) (lf 9150395794262824747036) (lf 1138699) (lf 1138699)) (node (lf 12349472932) (lf 1103473179177041956) (lf 12349472932) (lf 12349472932)) (lf 1712209) (lf 8121139288)) (node (node (lf 10403094675) (lf 9150639001836842729524) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 891789696731021320) (lf 16174686353) (lf 16174686353)) (lf 16711950553) (lf 3162411)) (node (node (lf 102814874558611) (lf 9150666030031676768320) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 666609717644263436) (lf 855786745484361882) (lf 855786745484361882)) (lf 1859683) (lf 1035926879670681652)) (node (node (lf 106113677910173) (lf 134700509380616) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295802051) (lf 7453340379872779288612) (lf 14295802051) (lf 14295802051)) (lf 1941739) (lf 1026937272333533268)))) (node (node (node (node (lf 1204357) (lf 1053962168901124186) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 134699570495500) (lf 11208532131) (lf 11208532131)) (node (lf 13960265924) (lf 936853188446388286) (lf 13960265924) (lf 13960265924)) (lf 62129454063665)) (node (node (lf 385031) (lf 8855464061865049227292) (lf 385031) (lf 385031)) (node (lf 12685025421) (lf 134702523875376) (lf 12685025421) (lf 12685025421)) (lf 14295916691) (lf 3252619)) (node (node (lf 99516339626131) (lf 1053958868151468086) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557179428) (lf 999889283538255880) (lf 3557179428) (lf 3557179428)) (lf 999920078253801626) (lf 3162443)) (node (node (lf 88521223397517) (lf 8634085149367948017748) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 936849886958714892) (lf 106115691405471) (lf 106115691405471)) (lf 57731139018789) (lf 131948911968267))) (node (node (node (lf 1409359877) (lf 1117015860944044039) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 1103478675795738646) (lf 15369281699) (lf 15369281699)) (lf 1053955576127045770) (lf 2007267)) (node (node (lf 1433759) (lf 9150449850652492824628) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 16443179112) (lf 11879702699) (lf 11879702699)) (lf 9003002017000365523092) (lf 3244303)) (node (node (lf 86871553228934) (lf 1080990361923141686) (lf 86871553228934) (lf 86871553228934)) (node (lf 65424633159703) (lf 108863999754248) (lf 65424633159703) (lf 65424633159703)) (lf 12913153249393756454942) (lf 3252619)) (node (node (lf 2214846487) (lf 8486529214475047567450) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 7969741119849947774998) (lf 106115557105825) (lf 106115557105825)) (lf 15504007367) (lf 954868683447631936))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 134700510019610) (lf 15503515811) (lf 15503515811)) (lf 6375989323) (lf 991351)) (node (node (lf 11879456909) (lf 8486511179185817124916) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 134703731245130) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1777753) (lf 3326235)) (node (node (lf 118759605141652) (lf 9150639005135377612858) (lf 118759605141652) (lf 118759605141652)) (node (lf 34088820293658) (lf 6051198665889813790732) (lf 34088820293658) (lf 34088820293658)) (lf 123710025212113) (lf 1116978478823964700)) (node (node (lf 12819095703) (lf 8634112179761805312100) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 909828290133966874) (lf 14161633475) (lf 14161633475)) (lf 58830516477995) (lf 126453166161996))) (node (node (node (lf 614411) (lf 1035913683047727132) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 1103496268921569316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12396716465226540220432) (lf 2007277)) (node (node (lf 12013723795) (lf 1026922976333217846) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 792716001010696200) (lf 132504104607889) (lf 132504104607889)) (lf 50033349713947) (lf 3178801)) (node (node (lf 120409073901723) (lf 1117012562409111628) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 7453178237092054122508) (lf 12685107357) (lf 12685107357)) (lf 6913024035) (lf 1080962875944468532)) (node (node (lf 12953329821) (lf 134701583253512) (lf 12953329821) (lf 12953329821)) (node (lf 14295801989) (lf 7453277330577507614758) (lf 14295801989) (lf 14295801989)) (lf 16175161575) (lf 1035944469373550603))))) (node (node (node (node (node (lf 155653) (lf 1080980468130512980) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 134703462531080) (lf 12953329809) (lf 12953329809)) (node (lf 6912794691) (lf 936849888703545382) (lf 6912794691) (lf 6912794691)) (lf 1974479)) (node (node (lf 1155085) (lf 9150449837458353291292) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 134702523793446) (lf 12550758563) (lf 12550758563)) (lf 15101206673) (lf 1810621)) (node (node (lf 1220629) (lf 1026926274868150326) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 747682203089190920) (lf 3557187603) (lf 3557187603)) (lf 423388398255423514) (lf 3162431)) (node (node (lf 8043618171440365453450) (lf 1080989262411497548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 7010483400919983849484) (lf 12685058205) (lf 12685058205)) (lf 15369789635) (lf 105562176487478))) (node (node (node (lf 1335431) (lf 1117012563684425818) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 1103486372243030036) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 999907981276201030) (lf 50033081294923) (lf 50033081294923)) (lf 16175177937)) (node (node (lf 1187979) (lf 9150638988642703196188) (lf 1187979) (lf 1187979)) (node (lf 1062946280492531852) (lf 1103496269726875696) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 46734814781461) (lf 3211529)) (node (node (lf 14295408773) (lf 1080983764853276726) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 909818389160312840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832853149) (lf 3244369)) (node (node (lf 121506840682637) (lf 8855464092651374805076) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 6272586620770541846548) (lf 12819325087) (lf 12819325087)) (lf 1099008066820260036) (lf 981886979388424203))) (node (node (node (lf 4630618117) (lf 1053967664244621323) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 1103496267982045206) (lf 15369412773) (lf 15369412773)) (lf 42336231399437) (lf 2023603)) (node (node (lf 1140957193) (lf 8265096207105371308084) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 134702925938750) (lf 12819226795) (lf 12819226795)) (lf 6376071239) (lf 3195157)) (node (node (lf 14563942551) (lf 9150449853951027707962) (lf 14563942551) (lf 14563942551)) (node (lf 12953526453) (lf 891817184522125320) (lf 12953526453) (lf 12953526453)) (lf 14967070879) (lf 810733704162213916)) (node (node (lf 6375596059) (lf 9150639022727563657306) (lf 6375596059) (lf 6375596059)) (node (lf 869298094524989600) (lf 936849887629803542) (lf 869298094524989600) (lf 869298094524989600)) (lf 15503777959) (lf 1035933476740448320))) (node (node (node (lf 1368199) (lf 1117021358502264839) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 1103486373048336416) (lf 12416589991) (lf 12416589991)) (lf 1712335) (lf 2040055)) (node (node (lf 936845490254913676) (lf 8634103146174271488052) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16174686383) (lf 134705073422430) (lf 16174686383) (lf 16174686383)) (lf 1549304248956297300) (lf 3195173)) (node (node (lf 50031738707987) (lf 8855392024062220468288) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 7010429357724455305228) (lf 105015911276699) (lf 105015911276699)) (lf 123709890896033) (lf 954862086109429812)) (node (node (lf 53330676293661) (lf 8855491124144743727206) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 891813892027105312) (lf 55530505150531) (lf 55530505150531)) (lf 15906726091) (lf 136348770959436)))) (node (node (node (node (lf 286731) (lf 1117009265149542484) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 134705073340424) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 7231979452087373643814) (lf 15503843527) (lf 15503843527)) (lf 15772475567)) (node (node (lf 10537279629) (lf 9150539909450900865052) (lf 10537279629) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 1103496269055787046) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728595) (lf 16577716415)) (node (node (lf 46732801187861) (lf 123151745384502) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 855768595756695560) (lf 12148170915) (lf 12148170915)) (lf 121510733373595) (lf 3195205)) (node (node (lf 18143888236557) (lf 1117021358502264908) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 6494001588452941152268) (lf 35738356244527) (lf 35738356244527)) (lf 15504007331) (lf 123154362794038))) (node (node (node (lf 1597579) (lf 1035951066443415563) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 1103496267847827476) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 8191291228506517274698) (lf 58829979623499) (lf 58829979623499)) (lf 974931)) (node (node (lf 1695889) (lf 1035926877187260468) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 134702926594110) (lf 1433647) (lf 1433647)) (lf 46734747664404) (lf 3326217)) (node (node (lf 117110136348821) (lf 1080987063388209206) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 855777391849848840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1008927827197329564) (lf 3244383)) (node (node (lf 8117288054694580748428) (lf 9150621005030519259220) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362584112) (lf 7305631310497920057364) (lf 4362584112) (lf 4362584112)) (lf 1099008066820014244) (lf 1035930178205564986))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1103469879971020826) (lf 15369281669) (lf 15369281669)) (lf 42336164282380) (lf 1108019663920054450)) (node (node (lf 2214731785) (lf 8855392017465150701620) (lf 2214731785) (lf 2214731785)) (node (lf 1564847) (lf 134703328591940) (lf 1564847) (lf 1564847)) (lf 5973270551) (lf 3277079)) (node (node (lf 14564139157) (lf 8855392020763685584954) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 909834881834975240) (lf 1581241) (lf 1581241)) (lf 53332690018337) (lf 1026906486276390940)) (node (node (lf 10805829787) (lf 8855464099248444571744) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 6272613645666841002010) (lf 5570601027) (lf 5570601027)) (lf 66527500755045) (lf 1116998269764829248))) (node (node (node (lf 1188959098322862084) (lf 1117024658043895920) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11812520100) (lf 1103500666699710496) (lf 11812520100) (lf 11812520100)) (lf 14966972615) (lf 66528440295513)) (node (node (lf 5570207763) (lf 8855473082258443518004) (lf 5570207763) (lf 5570207763)) (node (lf 1974449) (lf 747674506507681800) (lf 1974449) (lf 1974449)) (lf 1777877) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 9150611986836148224064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 7674512144379207122956) (lf 855787295844221082) (lf 855787295844221082)) (lf 1013431976714698912) (lf 1008905281906409524)) (node (node (lf 87046201075363972919820304) (lf 134699569741832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953868503918561476612) (lf 7969885240535582031904) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15772246187) (lf 1008922871206674443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947767908483083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1103469879031496716) (lf 2886000675) (lf 2886000675)) (node (lf 14564335815) (lf 7231979457584931782704) (lf 14564335815) (lf 14564335815)) (lf 1892527)) (node (node (lf 385041) (lf 9150593952646429409308) (lf 385041) (lf 385041)) (node (lf 15906201765) (lf 1103486373719425066) (lf 15906201765) (lf 15906201765)) (lf 680003) (lf 3187075)) (node (node (lf 10537312403) (lf 1008922871206674486) (lf 10537312403) (lf 10537312403)) (node (lf 837768498751226002) (lf 855771894291628040) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410684874907) (lf 3227975)) (node (node (lf 17594132414476) (lf 9150566961834990714964) (lf 17594132414476) (lf 17594132414476)) (node (lf 11732417495893935505438) (lf 7010555458514021908492) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1876069) (lf 128651921014838))) (node (node (node (lf 7158066364012550996100) (lf 1053965467436007520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 1103472078725873686) (lf 12148056227) (lf 12148056227)) (lf 120410416439491) (lf 679987)) (node (node (lf 1302663) (lf 9150422829054728552500) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 134704134553680) (lf 3154468903) (lf 3154468903)) (lf 9003002018649834406084) (lf 3326221)) (node (node (lf 3691175955) (lf 1080989262411497526) (lf 3691175955) (lf 3691175955)) (node (lf 34638307581975) (lf 882802288551657480) (lf 34638307581975) (lf 34638307581975)) (lf 6510338127) (lf 3309929)) (node (node (lf 8117414157133615890572) (lf 8412724223781565628506) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 972878684514615316) (lf 106115691389105) (lf 106115691389105)) (lf 56631493189671) (lf 1116994971498381370))) (node (node (node (lf 13221666949) (lf 1053968765970890854) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1103490770692259866) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5436465223) (lf 2007221)) (node (node (lf 5436088337) (lf 8855419039062914973748) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430800) (lf 134703462809670) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 531476438982475846) (lf 3244315)) (node (node (lf 972878685320429716) (lf 9150593969139103825978) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1531963) (lf 5534689831825006821388) (lf 1531963) (lf 1531963)) (lf 53332622901280) (lf 1116978477548142599)) (node (node (lf 10671579287) (lf 8855491120846208843872) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 7010510430214329516058) (lf 13356277955) (lf 13356277955)) (lf 1621361843598311524) (lf 123154631229516))) (node (node (node (lf 106507) (lf 837755296490635292) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1103478676735262756) (lf 1400875) (lf 1400875)) (lf 62128917192783) (lf 136905708437720)) (node (node (lf 12013707411) (lf 9150666023434607001652) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 999876089398525960) (lf 12953460881) (lf 12953460881)) (lf 2040025) (lf 3195179)) (node (node (lf 120407060603027) (lf 1008922871206674508) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 5903633720499123699724) (lf 12953559227) (lf 12953559227)) (lf 6913040483) (lf 1053941277911760948)) (node (node (lf 123705863954589) (lf 134700912082952) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543875) (lf 828755801064947750) (lf 15369543875) (lf 15369543875)) (lf 16175177957) (lf 1026937269984591883)))) (node (node (node (node (lf 1335429) (lf 1080983766665396314) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1103464382010146836) (lf 11476967587) (lf 11476967587)) (node (lf 14497136836) (lf 909834889216999492) (lf 14497136836) (lf 14497136836)) (lf 7584153680)) (node (node (lf 385055) (lf 9150611967044938924060) (lf 385055) (lf 385055)) (node (lf 15906250893) (lf 1103486374122078256) (lf 15906250893) (lf 15906250893)) (lf 14698569923) (lf 3260675)) (node (node (lf 10537312389) (lf 1080980466318344246) (lf 10537312389) (lf 10537312389)) (node (lf 3557179412) (lf 765703198936973320) (lf 3557179412) (lf 3557179412)) (lf 990912328639266970) (lf 3244363)) (node (node (lf 86322065875085) (lf 8855446078252865290324) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 972878683977744396) (lf 12953575611) (lf 12953575611)) (lf 57181383442500) (lf 131950724382774))) (node (node (node (lf 2483101701) (lf 1117015861950873696) (lf 2483101701) (lf 2483101701)) (node (lf 1482917) (lf 134702523662358) (lf 1482917) (lf 1482917)) (lf 1053962173398212746) (lf 2007251)) (node (node (lf 1695903) (lf 1026919677798481972) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1103489673596534846) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834291348) (lf 3260687)) (node (node (lf 10805764245) (lf 1117019159478976566) (lf 10805764245) (lf 10805764245)) (node (lf 531458844581576742) (lf 111063023042568) (lf 531458844581576742) (lf 531458844581576742)) (lf 15101321435) (lf 3187075)) (node (node (lf 4228128799) (lf 8855464095949909688410) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 7231916392896497319958) (lf 869299194305118384) (lf 869299194305118384)) (lf 15504007335) (lf 1008911876090232843))) (node (node (node (lf 188423) (lf 1117019159478976523) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 1103472079396962336) (lf 15503581351) (lf 15503581351)) (lf 6375989319) (lf 8121147447)) (node (node (lf 14026940557) (lf 8634085131775761973300) (lf 14026940557) (lf 14026940557)) (node (lf 1450159) (lf 1103500669920936016) (lf 1450159) (lf 1450159)) (lf 6510288981) (lf 3178785)) (node (node (lf 1269787) (lf 9150666026733141884986) (lf 1269787) (lf 1269787)) (node (lf 34088820228122) (lf 6124985642184786214924) (lf 34088820228122) (lf 34088820228122)) (lf 123710025212065) (lf 98965106638900)) (node (node (lf 14966579351) (lf 9150621013826612281444) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 972878684917268506) (lf 15235375299) (lf 15235375299)) (lf 7181451338) (lf 128649974611979))) (node (node (node (lf 1155211) (lf 1053928081825644572) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1103503965503078436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 12396716473473078771728) (lf 2007261)) (node (node (lf 14161207443) (lf 1080966172666970166) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 101165136265224) (lf 1466419) (lf 1466419)) (lf 51683154083914) (lf 3211569)) (node (node (lf 120409073868947) (lf 1026943867054456908) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559221) (lf 7969687071156861091852) (lf 12953559221) (lf 12953559221)) (lf 7181459523) (lf 1116991671687872519)) (node (node (lf 15100813469) (lf 134701985955848) (lf 15100813469) (lf 15100813469)) (node (lf 15369543813) (lf 855785095410728998) (lf 15369543813) (lf 15369543813)) (lf 1974507) (lf 1035944471856726100))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179079) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 134703730999304) (lf 15100813457) (lf 15100813457)) (node (lf 6912860231) (lf 972878685722574886) (lf 6912860231) (lf 6912860231)) (lf 1974447)) (node (node (lf 9887580933094851559428) (lf 1116978477548535836) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15771984035) (lf 1103486373450989606) (lf 15771984035) (lf 15771984035)) (lf 16174948497) (lf 134156258083004)) (node (node (lf 29139004465171) (lf 1053947873035026486) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 765696601867108360) (lf 3959873587) (lf 3959873587)) (lf 122610379350219) (lf 3244351)) (node (node (lf 8043618172539877081226) (lf 1117018059967332428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548445) (lf 7453205258689818394636) (lf 1548445) (lf 1548445)) (lf 15369789603) (lf 116557292929078))) (node (node (node (lf 1597575) (lf 1026943869403299936) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1103489670777962516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 936859785516154954) (lf 58829174317131) (lf 58829174317131)) (lf 16174948529)) (node (node (lf 1187975) (lf 9150666010240467468316) (lf 1187975) (lf 1187975)) (node (lf 1062952877965000844) (lf 1103500667773452336) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 48933972254741) (lf 3227913)) (node (node (lf 14295670933) (lf 1117012562409111606) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 936839987327189000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101305045) (lf 3342673)) (node (node (lf 103914386137229) (lf 9150611997831264501844) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299262110) (lf 7453178241490100633620) (lf 864796144299262110) (lf 864796144299262110)) (lf 1099008066820260004) (lf 1008908580441292858))) (node (node (node (lf 2483200005) (lf 1080989262411497483) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 1103500666028621846) (lf 15369281669) (lf 15369281669)) (lf 44535388872717) (lf 1859795)) (node (node (lf 2214731789) (lf 8412670159695316156468) (lf 2214731789) (lf 2214731789)) (node (lf 1433771) (lf 1103490773510832196) (lf 1433771) (lf 1433771)) (lf 7986733145) (lf 3227925)) (node (node (lf 14564139159) (lf 1116994970222952506) (lf 14564139159) (lf 14564139159)) (node (lf 1515701) (lf 909831583300042760) (lf 1515701) (lf 1515701)) (lf 1008928926708908190) (lf 85770967105564)) (node (node (lf 4228112407) (lf 9150666044325327929434) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 972878684648833046) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 1053947875249963072))) (node (node (node (lf 1630343) (lf 1117021359509012586) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 1103489671583268896) (lf 12416589989) (lf 12416589989)) (lf 13893198023) (lf 16712130791)) (node (node (lf 1204243) (lf 8855464075059188760628) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 666609712007053320) (lf 132504104607919) (lf 132504104607919)) (lf 15101272277) (lf 3309861)) (node (node (lf 85231410240267290920763402) (lf 9150539929242110165056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 7231790286609372577804) (lf 105015911211163) (lf 105015911211163)) (lf 123709622460577) (lf 954862086377865268)) (node (node (lf 53330676293649) (lf 9150639029324633423974) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021443) (lf 7231979448788838760480) (lf 55531042021443) (lf 55531042021443)) (lf 15906726059) (lf 981901276328181844)))) (node (node (node (node (lf 548875) (lf 1008926169741606923) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 16442523656) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7305766428382346068006) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1925327)) (node (node (lf 10537246853) (lf 9150566931048665137180) (lf 10537246853) (lf 10537246853)) (node (lf 11879669925) (lf 1103500667102363686) (lf 11879669925) (lf 11879669925)) (lf 696403) (lf 1827007)) (node (node (lf 46732801122309) (lf 125351037075510) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 891797393312530440) (lf 12148170899) (lf 12148170899)) (lf 122610245066955) (lf 3227973)) (node (node (lf 15944730714125) (lf 1117024657037197388) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 828753600296828940) (lf 35738356211759) (lf 35738356211759)) (lf 15772442819) (lf 123151745204235))) (node (node (node (lf 1335443) (lf 1035951068926492768) (lf 1335443) (lf 1335443)) (node (lf 1315079680977813508) (lf 1103503964429336596) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 58829174300739) (lf 974899)) (node (node (lf 1302667) (lf 1053941275965177908) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 134703329247300) (lf 3288719403) (lf 3288719403)) (lf 48384216432660) (lf 3178765)) (node (node (lf 117110136283269) (lf 1117015860944044086) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 891806189405683720) (lf 34638307680295) (lf 34638307680295)) (lf 1826911) (lf 3277151)) (node (node (lf 8117414157133615939732) (lf 8855491114249139077204) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362584096) (lf 7453205263087864905748) (lf 4362584096) (lf 4362584096)) (lf 1892455) (lf 1080966174479351866))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1103473178505953306) (lf 1368103) (lf 1368103)) (lf 43985633050636) (lf 2040053)) (node (node (lf 3288473609) (lf 9150539922645040398388) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1103496271203270726) (lf 1450033) (lf 1450033)) (lf 5570617367) (lf 3293463)) (node (node (lf 14564139169) (lf 9150539925943575281722) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 909835981346619400) (lf 16711688377) (lf 16711688377)) (lf 53332689952801) (lf 1035913683047514123)) (node (node (lf 10805829783) (lf 9150612004428334268512) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 7453205266386399789082) (lf 5033746499) (lf 5033746499)) (lf 66528037642343) (lf 1116998268757737483))) (node (node (node (lf 145136138895364) (lf 1117024658312331376) (lf 145136138895364) (lf 145136138895364)) (node (lf 12349391012) (lf 1103503965234642976) (lf 12349391012) (lf 12349391012)) (lf 1695943) (lf 66528373178456)) (node (node (lf 1812127763) (lf 9150620987438333214772) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 792710503452475400) (lf 12953460881) (lf 12953460881)) (lf 16711950553) (lf 3260711)) (node (node (lf 102815008792731) (lf 9150620994035402981440) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 7969660049559096819724) (lf 855787295844155546) (lf 855787295844155546)) (lf 1013431976446263456) (lf 1026919680147488820)) (node (node (lf 10625756967207516225552) (lf 134700106678280) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940561512599404548) (lf 828753601907441700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1062978719843958954) (lf 1008922874092453972)))) (node (node (node (node (lf 1106053) (lf 1035947770391609434) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 134702523580428) (lf 3422871587) (lf 3422871587)) (node (lf 14564335813) (lf 7453340386469849055280) (lf 14564335813) (lf 14564335813)) (lf 1080992568866095278)) (node (node (lf 647185) (lf 8486529180390187106332) (lf 647185) (lf 647185)) (node (lf 15906201741) (lf 1103500667370799146) (lf 15906201741) (lf 15906201741)) (lf 14698586323) (lf 3195139)) (node (node (lf 12147925139) (lf 1026937269984591926) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 882793492458504200) (lf 1482805) (lf 1482805)) (lf 999920078253867210) (lf 3293511)) (node (node (lf 15944663597068) (lf 8412724220483030745172) (lf 15944663597068) (lf 15944663597068)) (node (lf 11732412989545260630046) (lf 882806691430170636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 57731139264581) (lf 128652189450294))) (node (node (node (lf 1089541) (lf 1080987064931844192) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 1103473178237517846) (lf 15369281699) (lf 15369281699)) (lf 129207314768067) (lf 64877763379250)) (node (node (lf 1433735) (lf 7822284277342989189172) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 134704671424600) (lf 4228243499) (lf 4228243499)) (lf 9003002018649834406036) (lf 3162383)) (node (node (lf 10256632915856606773254) (lf 1117018059967332406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 909823886718533640) (lf 65425170161703) (lf 65425170161703)) (lf 6510338079) (lf 3342697)) (node (node (lf 1302559) (lf 8855446081551400173658) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 6493974572352735019030) (lf 106115691389089) (lf 106115691389089)) (lf 531481937547378726) (lf 105562445021248))) (node (node (node (lf 13221798021) (lf 1080990361923141643) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1103500666297057306) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6376005711) (lf 2023543)) (node (node (lf 5436219409) (lf 9150566944242804670516) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497424) (lf 1103496271471706186) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 531476438982475798) (lf 3277083)) (node (node (lf 118759605059732) (lf 9150611983537613340730) (lf 118759605059732) (lf 118759605059732)) (node (lf 34638576050203) (lf 5682263784414951669772) (lf 34638576050203) (lf 34638576050203)) (lf 53332622835744) (lf 1116978478555529244)) (node (node (lf 12819095707) (lf 9150639026026098540640) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 7010555466210603302938) (lf 13624713411) (lf 13624713411)) (lf 1621361844068098150) (lf 125351037075467))) (node (node (node (lf 221195) (lf 1008892084880850972) (lf 221195) (lf 221195)) (node (lf 32438747488291) (lf 134702523777060) (lf 32438747488291) (lf 32438747488291)) (lf 62128917192781) (lf 136905708437688)) (node (node (lf 14161191059) (lf 954865381221548086) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 720658405899026440) (lf 16174817457) (lf 16174817457)) (lf 1794139) (lf 3244331)) (node (node (lf 120409073885339) (lf 1026937269984591948) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 6493929530858903093260) (lf 12685107381) (lf 12685107381)) (lf 7181475939) (lf 1053941278180196404)) (node (node (lf 15100813471) (lf 134701180551176) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 828759099599880230) (lf 125908377182403) (lf 125908377182403)) (lf 1974509) (lf 1026937272601968724)))) (node (node (node (node (lf 1597573) (lf 1117012562409111559) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1103473178103300116) (lf 12013838499) (lf 12013838499)) (node (lf 14497218758) (lf 936856486981271620) (lf 14497218758) (lf 14497218758)) (lf 7584153648)) (node (node (lf 647199) (lf 8634112140179386712092) (lf 647199) (lf 647199)) (node (lf 15906152589) (lf 1103489672657010736) (lf 15906152589) (lf 15906152589)) (lf 14698569875) (lf 3293443)) (node (node (lf 12147990677) (lf 1117009263874179126) (lf 12147990677) (lf 12147990677)) (node (lf 29140413874196) (lf 792724797103849480) (lf 29140413874196) (lf 29140413874196)) (lf 999919527894007962) (lf 3342667)) (node (node (lf 88521223348365) (lf 9150593983432754987092) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 7231979437793722482700) (lf 12953575599) (lf 12953575599)) (lf 57181383442468) (lf 136348502523958))) (node (node (node (lf 4630585349) (lf 1117015860944044043) (lf 4630585349) (lf 4630585349)) (node (lf 1351813) (lf 1103486372377247766) (lf 1351813) (lf 1351813)) (lf 8634058124478159274122) (lf 2007219)) (node (node (lf 1695919) (lf 1053941275965358132) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1103490773108179006) (lf 12819243183) (lf 12819243183)) (lf 6376071251) (lf 3293455)) (node (node (lf 12416376981) (lf 1080992560946430006) (lf 12416376981) (lf 12416376981)) (node (lf 531458844581576726) (lf 118759604551688) (lf 531458844581576726) (lf 531458844581576726)) (lf 15101321423) (lf 3219847)) (node (node (lf 6375612447) (lf 9150612001129799385178) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118368) (lf 7453277321781414592534) (lf 869299194305118368) (lf 869299194305118368)) (lf 127008828350631) (lf 1026926277217255488))) (node (node (node (lf 319495) (lf 1117019160754192486) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 1103473178908606496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14027448523) (lf 974951)) (node (node (lf 11879587985) (lf 8855446060660679245876) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 134704133898320) (lf 12953460911) (lf 12953460911)) (lf 8120901717) (lf 3211553)) (node (node (lf 32437673631771) (lf 1116998268757835840) (lf 32437673631771) (lf 32437673631771)) (node (lf 32438948806682) (lf 6272559594774731063308) (lf 32438948806682) (lf 32438948806682)) (lf 123710025179345) (lf 837768496066019380)) (node (node (lf 14966841503) (lf 8855491123045232099428) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 828753601639006240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7181451306) (lf 131950724382796))) (node (node (node (lf 1269899) (lf 1080949679992520732) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 134701181108260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101206735) (lf 2007229)) (node (node (lf 12013756563) (lf 1116994970222805046) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 855766396733407240) (lf 3691421747) (lf 3691421747)) (lf 51683154083866) (lf 3244337)) (node (node (lf 6862900449933387776138) (lf 1080987063388209228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581245) (lf 6125039685380314759180) (lf 1581245) (lf 1581245)) (lf 7181459491) (lf 1116991672695062580)) (node (node (lf 106113677893777) (lf 16443179016) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 882806693175001126) (lf 125908377182341) (lf 125908377182341)) (lf 16175161551) (lf 1053958868151468043))))))
set_option maxRecDepth 524288 in
private def p26375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x321602f8c848dd3017c3744cdb80f6338266cc2b119b51a560308694993706ec64d46ed80be1bb2667c0d108f1332622b8cc899970acc665406b80ea01aa39fc1bb1a051cf60338cf88e7706ec667473988aa337239bc07519c501be02d806e82cf01dc0b3425580be0952045c075011509f603c827c82d301dc0b4416d80ee05b2204c0610811021e03a808682d701dc0b5425980be096209bc05d026d10c603d8430811301d4044473588ee112213fc07904fd10ce03d84328d331cec34c46c78e761b1a398c73d19b11a4e39e86928e371cf438d470b8e161cda393c70b0e4d1cbe39887348dcf1cc437347298e721cba386c7390e511b8e39c86e28d2f1cfc34b46e58e7e1c3234fc73f0dc9005634f80148d3b1a7400a46998d32005234bc69700291a4e349801480d3033402d8068998f017c6744c9781de017464b4baf83722eba632c56118c910e604184388b4f19442d343298caa0ca2195c6550655310e0328c428877020c21d425f80ca097a146c081051912de32984b68277018c09d409180fa02422d2c6510b4916b632885ac8b5319442d445ab8ca216aa25ec653097912e632984b8896b194c25a44bb8ca612ea193c655064d0cb632a832c864b19541924c3f80fe30fa0c0c07f030105fe03f817e830b01fc0c24c598caa3162619c065186533161668cae9983198431b4069998a01a25d7c07701d6062c0b340718aa201c20d6c58f006906ae0d6868503552e1e5c3818d03162daa5c3cb87031e2eba641c2b301a60eac16a46cb80ee0d5c15c821504fe1bdc39d86cb18a7070c02f833519811c1e2b18c52881f019c20746f1998e1bc2376c2b903860d5c64183970dda1cec383471f8e161c7a368c73d0da1340e07481369a0300c42004cff860218da67ec1cf01811bd637a827e89f713ec31b46bd8192320212bc05f04ad028e35e80a299f713c42b84cf981c611840604cf78926312267ac0e319e7118c06046a18d42022a171c2e3018133c61d581e899df1c443514ced80b601a2675c6a319a51ba637480a299d30ad464146b781c60aea2dac5b50c6d0aee04082bb018110f6041843c80db016c05186b70e7a1a8c036800719090bce17980c0887f020c21f4ce780ca0af4060407180e232840f74005866a0012672c6630c6d338e01c808a99c3033c22c833899bf114c02d83cf0811337602d840899b7033c22e85b306711b0636080a2989b153c626469b8d4e1c9219cc05b0d350cc619c83310c6d336635b80a2990b321412b4c91866a3242668c05b19a1335e35386fe99ab0334669c05b00e1334601e8068999f03341588004999b016c64c4cb580b632d2665c3ab05b533262a7847c99230ae4002c05b000a1cc437882550022001c648400580b61aac36780048dd31ba412c47098e721c2235cc01501461ae434b46f98e621be2387c73b0e1d1c663858718998f1cc436c46a18d42028a649c3570146324c0b34c4d814611f462686b6998b32840f4406b80b60314043806b19871a9c3594cc181de04da65fc4930a6213fa4c1c9bb085a260a13dc07904f532f626d81528d6b1c9c38586b48d7f1afc0514cbb86020c7265cc0dd0c5132de1a683bc996b00fc0364cb38b9a19c2362c6c50e7e1a92658c30106b532be23280c099570c0418d46f581461ae437a46f38e7a1bca653c73b0dd9328637086a78e761a9a64ec6f5194e0b5a358c73f0d6131fe63f82d68e2b1cfc37a46e999421bb2357c05f19551a8635b873d0d5d1a5637486f10d2a1a84351871719391aee35d80a28d37028c35b86bb0d2a1a6c3518715193b32740364cad8e761c52655c21504ad00160348005026d32a63588ca78e7e1bf2652c08308be030264fcc9f0145328e39d86ca99431cec35d4c9f8d7a316c09b47018d421c0264ec00908111b2639e86c89937017401e80cd193301a463ec0a318fa1a8a36bc7390dad323664686e8992f070409b4c958e7a1ba2369c73f0da51c4639e871099271b4c35cc73f0d711bbe36e81ea830701fc0c146cd8d9a1ce43774c91826e01a4647c6c9191b1cf435146df8dbe322e39f86c498af020c62b4c898d421bc2643c5770bb9321637880a30d421afa641c21504a9320616a8c7f81461bec63ec73d0d6d061e03f818698f7199433bc64f069e19da63cc161032531de16783ac98eb13843394c73891e12aa638c64f0ced087e10f803498df124c27f467586ee19d2636c1e5075d19d61a386530616049c19342fb8c9e19d2173c2fb05ce0302635c3810d0d31a632885a50d0212d2633c48f095131962368c5098c70e741b64c4b87b2312a4c4cc631312172c2e8898a9313263c2e6898898c7261c4c285cf1305000600380010562095c16b86e90e7a1bea630c37906e1317e05480ad0a8d0b6615982d9072a1bec382c73d0e0931761bf868698b71ce43664c5986ee0c2c1924221816602e401a421f843e08843264c5788d210fa62ac4710181314e2318c5183a6151a395c73d0e55313e05380b5041519e632786650cf1313639e87209897020c23384388acb1594343455b8ab61a1a624c42d09f9311e21685e0988b10b42814c438b8a30ca620c47f090a030261fc101030130f627084df133930ee32e86729873126424d8034986f19cc317831a986b0c1c1c583589867088c161825e986314c4617c49309f9) (q (ReplayFast.packedGroup 6 0x388e12082a09c430dfc03e808105e22e9270fc2ff063938761c0807d00fe38725d5c42508521ae25c0c08300fe14f428d4b7981022de45c0818d031e2eaa5c0cb7900fa02045af818b1701387629482030361386e27188429c3310b42ee4e17810601fc2918e129c2b041418e4e13892e1472708c2e90541383e29784fe97b305845ec4e0d870638325e6c37f00fa02047074ba58bee0a9a5bcc07d010201fc5bc8bcd03222e926b1c4591ac538261838e089c1f0ba41534e0d847a0aa2705c65d067d38260b0835a998700e46768cc30e6d1f4e3ea84e30fa5381e3f384e31021381603e807f0a5207f40d84e0387160eba700c029015e04ea6ffc4e3187536e61bf8db897bb12442554b89831e2e225dacbb517ba063c5ce4dfd996a323c09b4dfb870e02426fcc0e3091537de02f820f0d2537d603d845b0e6137ce15c81cb0d7537c606480d315d5048e091832c9bdf037c6f6c1d1018137ae06f8de983a603026f3c49109fd37962e885a29bc715dc2d04de1986609b26efcdd3018201fc1b84ddd81c203645b64ddb8072110c0444dd98b8a097a6ebc1c101de059a6eac4911891343e0248d0e9ba7020416280c08d8b129c3628cec9ba303a40778b568d8b1b140884dcf8bee122a6e6c6970d49372e157821104f932a665482d69b93075407c813a9b8f075c1b382c5074d3716278856a9a5334a41e24dc38882154a6e0c4f30cf134a669485709b7f123c26e84aa9b7b15d431b4dbb8aea167a6dcc2e9078936de11e83249b6b049c1a283269b67149c3434db18a4e12d26d7c0f302fd36b61f084a89b57191c2d24da9892e12d26d3c0dd091536962fa86289b47148c24b84b69b430c2c1b84d9f892e12ea6cec1770365366627186729b270fe425e4d87890615c26c0c28918c135f626f84aa98d3080c1df4b938a4a05dc28c485d87f231a242bc2f70789210e255862d0ce520b62c385850069205624b85168ff7190c28b474f869a0f0a3a0c2e105e5141626f8c3a89130de4343435d80ee01ec3a7848d06ba140c40a435d86ba35f441685050e9e17f43028d810e8201cc03d807500f21274244843b0a351eae0e882070181122624f86430c0a181c348851503ae215c060817f09120d9c2b68d6717251d3e1ae8d7d105a14146c0874100e601dc03d87ab0ff6210c3a78d6b102a14640b888578c0e181406081f5091215b2421c35d1afa20b4241884290a7181c06048439afa20b46c0850500ee01d46cc42018cb619ca0fac20103ea03023d5cd7d105a14146c087ab0fb313a42b447ab80f601d4239844b0fb1179e096832a8bcb048425b450580ee01ec297853d102a124c282435d9afa20b46c0807b00f2363440a853d0fb20d7428d85170c7a190c348885303ae0b346be882d0e8201cc03d807500f2183c06085e50bce2e4c06e8d670ad917961c48d7d0f5620b21aec8570fb20d743fd8d7d105a14f46c38d930d220e242f485e51086217432787ab8f561a1a6cdc10d032d1eae03b807b00ea112c3d584730e9e36662b681e10329210e421861d08e615a426d8d978cb619ba421c07b00ea174442185a51b2b0f842264d938cae199442e8d9189be19ca429c5e110a50d766be882d10ae125c1ae86570cca217433885d11086139c6c7c3f909690d766be882d0a7a125c28c85170ca601dc03c869107120b3423586170bd219341b2835c9b1b01dc03d8d8b8926140a6c0c07700f614842938d809b130e241d74d7d9afa361e4298d8580f601e42f04d8385120daa3d5c07700f20dec1aec35d0f5536063fd8d6b102935f62fe8d7d10ad35fe180835e89d713ac17d4d7d8fb235ee03d80751ae535e603d80791ad935de32b86729aeb0ba41de4d7388ee112a346c68d06d935c603b80751adf07940ca4d6d8aee178a6b5c4910a0535a602f8717195a322435d800d04ad359e03e80d9018135960288090872f0d5c1cb4d2f81c234ba6b1c3cf1aad33ce0e980e119e5358601f8d5f819e33b26aec0c9088a01140454d5b8a5206d26acc03f1aaf10246778cec9aab0b0431384650c2d354e278856e9aa30eac0de80689a9f071c19a81369a9b032c0228447011534862f88d209a971a8c67641ad8b2206b26a4c4f70a8d03de01880f501ee170620785bb8b7617043264d478a561a1a649c079056e324a37ac079056e0d5c37a4d458dce00526a1c5b300de314e64682568d9b0cd462986cd04a9350619a80e9198e1b3409b43bb87761a1a0d1c1a503461a1a69fc49109f934f629881ea9a77115c3984d3980c6076c0604d378072111c69acced19860222699c5830b4933f60318cfc9a6313dc0b64d2f8ac6082a0d3c1a70d0d34b602680909a570e1c2fb82a887370e6c0604d29857e077c67a4c5583be3152693c5890bdd17fe2ff80c09a4b03c409d4cc583b6018c6624d2388da103a62ac2cd18a934862c185ee9a3f154468eccd3194207aa68dc4470111346601c8cec9a2f15440f54d158e6233aa689c30106b106a606e81a901213446183835a8ddf1cc43774d0f894e0442686c3d5081d342e0678cd29a1311842074d07890618a2152c46f01810a861528683054132761578c9d04f934161aa83a9074d340e3538cd299f317cc1534ce9838a1cc2671cced191e325a670c2ff063533763538cec80e3016c03846bd80ea1af2350c0750d41) (ReplayFast.packedGroup 6 0xa8a7b7c2cf05453db632c86729ed7387c49742e1815602fc170843b054e3da600f80909ecf32e40484f6585da3d427b1c3e91ec304347764f4185da0a8c153862906c708fc06e8090849b0d8c142846b0876009c018824c9cd30e241d6424d8106394c2d285ad07ba093401a49a984520c6a44fc4231ad922663228c628faf117c21d436384ea3d541bc842306c6180c73487d71ada22644d88ee9135122666b68899114a3c6c4a048998c06137c6b688431dd2227a3ebc6031cd21f5c44c89a28faf3d043eb89a09e831f5c44b8f1b126139a67a08f611ada142e77488ea86c7193c3328ef91e4e0d8c2858e689ec323943eb88e29ddb3bb42564f5f87d212ba7aec4dd139d22664f08f1f11313d6e08688429eb3123c7184f5787b2119c21d4f5586f214940bb851910c2127c1ed8285087608847a9c08f023a06ca7a8c2410545211642286909e9f0bb41534f4d8ca612227a5c10519753d067a088f29e9317447124f4783c20eba7a2c2cf07613d0e17682aa9e8335b44744f3f83e2030279ec1611afd3cee0868cba8c6318c42f14f3987c2169279bc3e11cb13cd61eb85a49df70e7477d4f339d5619c2798c5751d85227e086889e833307940cc4f2f8aea172c2ce4f2d892212b2795c2e91e053ca62ba8cc185fe330278fc48f1e3d3c9e32786869e4b123c6be4ed99db2056263ac65b18e93c8e0868dbe9c37043470d4f2189be080278fc10d1af93c7661d88789e37043470f4f19821a12aa78bc24d0b553c56319831c9e27229c08689b29e2313cc2b44f0f839a0302786c22906413c2e086831c9e1304341904f07848216b2782c2410b4d3c0e12082aa9e03136c0aa4eff83ca064a77ec22305860a3277dc6910cd2355a65bc2e906fe32da77cc6650d213bde0f289729deb0e2c6584ef3839a082a778c2ed0c513bbe4fc833513e13bb631a831c9dd718e43484e7781a239da649c1c31925347e0688d1e8deb070c37a407181a201c2774c5cd1d891c3e1e5870e9be7017c6f94ee7819a07aa1cbc2b7072d35060e38d408d9b0ae436640f788de03da5c4c65b17113b1e2f98ec69d6b03ac75a4ee38086022a75cc05f1d7139c60e28e709b9f03746e74d1b8196346a6f7c2bf1bdd34de0658d36999303546644ccb81a6332a713c5271c4d10c622984309d6f076475e4e7380823ada6f8c0cf1be136d61be8db49b77172c6dd4dd9859637626fdc0dd1bf534be0e98d2e8e7f017439f4737818a1cda631c37518c536c61858ee29b0b0764739424b8706092a0d4c04d035114062f985008c6318c42814d7b82ee218628c864b06e1206603b80791afd178634087d88a0314046c285e08fff11c43eec2c701811f5e2bc85e28bc317dc43045019dce361429785e100ee01ec03a85f30fba35ec22685010fae0f841f4881909e236c43ff4ee79b0a1784340807b00ea35ec22587d708e63b962788568908b19141b54833841215aa3eec5f90be621123ebc5f31065178603d80790fae17c42f087dc8faf1f5c2f98d790fb93a163338e848cef199c33b4db1892e36c2771c37706d53b862c185f10b4d3b7e06786949dbb323c6764edb86160ddc1b64ed99a4a056a6abc46b058e17b430b46959aae1a5276bc5d10b9e276a5e8c3e91bc52e2626f848f09b12df65be8b8917a13b5629384b69da70a3c1b84ed1935a0fa44c5406b807201aa739c1011ce53b3e10782b904a93b3624b85189d9707646d744318796110421843ef8096166c1f74c71869631c2764c21b04bd3b1e14482a29d8b196433847eb89be13843f54ec385fe18da760c19b01213afe37582568433086431b4ebd8a2606025bec19103162df275dc1c719213ade0c88eb69d7301e410a86969d6f031c0444eb58082063c0884eb38d8e1b52741c6691d051cee19a873a9d6307942ac4eaf842a3212357c2b50d5d3ab6032826c9d1b01947464eab8c5e0c72754c5810b4d3a9e3ab81e50f993a9601c8c989d470f3c2184ea1892212a2580cea115d6063c5804ea18322062c5744e9f9b9a33b26abc013000e355a74ec2ff1c813a6e2fa85a49d3300fc67683ef1d2f1b943524e958bf23172749c5f90d0d35661e48d589d23335c16b4e8f8c4e09c2746c2cf04d93a2e1ce837507813a2629286869d0f1994742c35318e13a0e03380651d0316042e44e7f8cbe36f234ac69504ad39f6323864b044d39ee1bc836c912313844484e798a5612d273bc47919bb3374392470f88a6110421883ed0e1e1c7273ac3d7087139ce28881869ce313e40b64e6f87ba1932736c513189539ae07e813a9cd31934733c46b0bd20f7421d4e5f83ea397a732c16109fd398e33282fa9a13107468484209cc315dc2ce4e5f8a5215b2315c59f0c5619c272ec1d11ba5396e31884a50b4139662c085a49caf15d42ce4e558af21772729c3f507fa00d2728c34702ad340600d8d009c9f13a46d14d27810602046934e4d891a18da125c07d010217e412582a89c9701f404082e9047a0a82724c23d0659391e1fc841c98a7314c6764e45869a09c2721c34d1b81390633085790c6d38fe3c1810d0eb538f6041807f0a4a146a71dc66518e138e623b85529c6f08241e24e3584120efa719c3e90b3938c61f484a89c5f10b46184e2d82c232fa715c5770bbd38a62718200970314845c04e2789ce12d2712c65d0ce1))) (q (q (ReplayFast.packedGroup 6 0x20dc41885d1083230ea741c7eb1d0620aa3f5ce87107a196c3388e87107a173441385af0fd608026fbc4ed1d8d1fae01384db0fd60fe46844d4b807a37dc6a54f2b860e0e2c19e4f119c5608a413a82a29dc702441554d8386f2360a20cc0b9014e019c26d848b1cc20f8420c4ec787f2246a6e0c7eb1012137441e4db786fe3caa1cbc1c3072d0cb61c2832c9b5314948134d898bf23c1a64fc3791d8d2eae0648ee282eb14940ba49398bf23e6a491c3772099246e2918da8920f01ec5d547ab80ba327a171c2ef05c515b6290856c8f2f0e7417783c08f2b0904754455d870636da279c7ab120e13cc2ae8483127e150432d87970f2a310433885cf0c2a24e22aec65b09e215742b5852720c219ca483c35312811eae27984831b822504278855d0f2e1e5449f87ab0ba2173c49989390b0205640ad80f110fa1a04483856a90fb16947cd8e528f5737047d3894089e715743d5887d0ae213cc100894090fb21f42ae8d5309e2241e2a08ed890fb149c48d887d115e0d2c790894090fb14a443e85211246124c293891b1e321eae2ae84db0ae2149c8308e63128115763cb87950aba241c3d5869103a20b346c489411e22363e0708cae9b13241c3d5869103a20b342ae87970f2a081c06084650c2615a426d8d888f571eac49f8d8f1282196c2b085630ce619c483085d112660fe42104fab858e404c1b780ff0301363e2b0890705f536267d586728f57241c3cb87951b121a4430282cd0f5536262a087970f2a3622483c6651282241c790891a9b13081c33749078cca25042ae86430cae19a449c86731dd2136c6c7893290a713a476a466f8c0a214a2aec20903c2241c6c4855d0a4e246c83487970f2a1a4477c86570cd2250426f893903ee081c06086050cdd41a616686911df2195c33486071282137c49c866f927e173c3375067877a41961608deaa0c70e841cf80c0906713a4419456d8a7a15b27dec3751f79418626f891aa0bf01fc041851c985330a42698c22a0bb0c842c2c4af0ecd0fde2c283f70b49416e36986a4a0b3170c3264187892e126c0c350578a5604847df5055824207f4274856b0356361425b505386f640ea828c07f01020dc2827c5f50b4d412e041904a90c3077c1b6417582ea218268dc0451a3541361858326a0970f5c01a43db87b610e2824c19b033a056a110c525093e05d411090359fc61472110c525206a146421d81750441411e249848f132941160b88518a08700ec676504181fa193208dc11b006940fe186830f006940f60ee8158a07714a43435039836a06cc0f88186865b047c1965037862a193279fc1f91e7d40d629285169e6b0c0417f88f89e0b160c2f98f048deb085437a4861893e14621cdc38705120e6c0bb852510c21a3c1b7439b8512160c2f985ef08d63cd421c439987320e6a819c5f30a523172818c387011a0bbc153502f893a10ea816c46d083d40ae6e48152a05337240d748ed8b9a1744476502782ee1472812c5690ae214fc0fa50238906107a80ec64b203940860668ceca03f13c46c3501d8a7a2e4a80dc4f1084113be33384eea0330dec1d2816f06d9405e2bb8ec2a02b09d4715501387460b1c1b550118a5612da807c3e10839403626d8c3aa01710b46434fdd8b1a3f72804cfff197d08d611a82430069401e1a688568d6b1ad423c500589ba123c254900387d2230a800cf5912f5339617f8ce49fff05740d74ffd89ba3d627fdc4770ab13fe62bb86369fef11c477c4ff5827e050c0d74ff388d2151a152c0670549384e29581771c253fc62a584489fdf0bfc7f6c49319c90d261a48e3a9fd711a421e4fe9848a16a279ccf391d413dd60ae8de685e718a47ba860505e53f9e13185c89fcb10b472a43fd87fa16a24d4c2fd13513f8e234843a9fc330ec4584fdf87c23a827eec25b0b913f6e2fa8ea89fb317d42d6416781d6059c36b869c9faf12446224fd5885a11227e9c2470b593f4632e865912313f3e17f865d06793f367e0836a9f9702142274fc98af2177a7e3c1d1035d3f161b6836f01023f027e1c3f91f613f06188831300693efe03f807d0365226644c8fb49f7b0e741df4fbb8a6231227dcc4710a8d3ede08886df03d53ed61ce86909f670f5c21d4fb18a5604847d7c4ed09793e3e0908f8e9f5b123431a8e1509753b162e78ec49f57196432e89389f5316042d44f8188ee3ac277dc3751df63e027d3c65b0ce13e962fb848885cb0b941344f8b8af22772126c24d1f153e8e324836a9e9b0c7c7a685a09f430f8425d4f9f89763e760828e1e8bc3120c2f04eab9d5619ca7cdc5870476169a7ccc3e109da12d27a6c3e1020a12ea126c5f7049a148c7a64f9789da12da7cace1f187604147c9c4db096d3e4627089988a17142c479424d849a3e2a7c7c1fb03693e3622f843c9f1711ac21e4f89831e11327c3c3e909593c5678a85dc849b17dc1264f8589a62dc27c1c1051e493e061ce884482f705ec1d285190c861a427bfc4e311b53df61c48c769ef713844cb4f7985ee0ef27bbc1e507613dd616086289eab1454326462f86420c7431a862f095a166c3384e6f9c3e244a277c4ef05f535ee292837b1af532e61ed8e6e85c3013c048424d86f2020c7aa824d05c23dd4302843b004e1d040608cb9054d3dd605480bd0876007c0488f4e9ee70bfc4d44f7185da) (ReplayFast.packedGroup 6 0x1a04693886b15e6209458785271082122c3f28477085a2d4a587c80d10a2020c01680190fca10041f4842d16992bce05980a5005a00642908e170916100420d4021810601fc5a78b0f15e63a1c4288b2f0d021a14693802110d61a3c5a888251c2e42f44064b2f80fe2c3c0408b2f140a42fc3478b4500420d5c34184890f6942fe03f8b0f010642fa860c51b1049008603f8b0f01022cbc010802d00322d147e283570f6942f63f290c321812d2e5c08825085a1f92579d0bd1d0e01f45798083169e21442e5886f0bfa21ac8618b4b088a1f92861c02d00321f94200842d1c2e2092860c3e9169542fe28d8b51104942f642f8353167542ee3418ef0862b00cc0188314865b08f4196431380620a241898d2118c211ac0be84389e2f02040418d2087ff17e41ff8f16a1730a241bc8c9f216f0aa406d8090a16b0e0c11e82a2860b0c14083831ca007400c46750b38cf618a2858c8ed11c6173c47350af8a263142856c0d1019e2a92319c633063542ae101856aa153093c1364acd88222b32853c6510c9e1954474810d113942960688cb4a14700b420750a18ac6107a84fc4431ced427644a810d133d426e328864f0ca642664d389b30b9626b284bc229195535a62e785d11ad1424e3288653212642562e785d11341424e328865321232694847c5cd135538fe082867d0cfe193c32986551f7e38fc406508d9146172c45344858cfa1214833c2070ae1417e33e863d01663fde82f85469133074c0e688989f7b0e747fb8ef906ea419c7de4f6f871630d41d682751edd351e32983871a8d422e1428c60a1130904843c5f90b4d4196238906490c3076443050858ca217e40d141ed8a9e07b2841c05b019e0abc05150818d021a0c0d84cd799ae334283fc5d1112d41f632985230d0d41ee27484bc9f6f03a40dd8fb6a0f314842948180a0ef015425a4f559eaa0dc23cac5f90f2941d62f9828906de0dac32480ff1d6e17ba25dc52b097541ce04082c71b1d41c615c8258a0df0314676506d8c2e41ae238869097630b1c1464a4da0c61a4250ac56901c215aa509ca15149a06445094a15831e062c50a4ba996de2ea40c68bb0a0d300e4043506181de05a2826c4690a2639d25a0c4f916812d465a884f9169d409e2348e749f2f06ec0344cd799ae0b527bac5b30d293c4615c87309dbf0f3c22c84089d9b117c7d94ec78e02332a741c2b51d051b2e5b28b5516ae2d743658b5e9d7f01e41578c809a2f035468b4d699392268427189dc990b119c1ec840e802735a4204800f0026321275cc3d71fc53a0e75c8ebe9aeb0dfc6ba4dcd8a4214f428c4d35819e3a446764c6b83f60e048034c4f88a611ea615d03f006a045c1934c0f9872303a3ecc52709061f62611c2450b020c9434185a69827120c80d4c0f824e13b425c43dd8c8e146428e83dd1fc5222623484388cef09d4689434f89be2222135c677069e30cc1354bed8aee3c442cf4be986fe0bc41e04be580ae412a5e0c4f917a52eb61588ede8e07035c16b847b0e4e1c0a5d1c03b01d6062c066816920b633b2161c0810586030241bc0eb037205a2415c4451a6920862a681bf1dcd1cfe07c8eb68d8b00ec36243b387661a1a2dac0dd08be024400f843889b311dc2ab44d78a463b32203c06504dd10162fb8c5c85ef0e341d64251819a1cfc01d8edc816f31d420c404b8cca106402584e10efe0bdc02584db00c602dc6278153020a04d670f879e816f012c32184db0bca3702025c2f71aee02dc743877f09b23a1c32186570832306c334885b0f3e0bfc2da8809091e1014203874300b2155475381e303ce094426b813500950946743879f0cae1914795833d0f620e241bd868d06da3dd4410404b84a6094435c84a900963382346c6450c8605dc5c9837b0d1916d6743841909da1794753855489b335dc74382f70c862f946bb80b71d0e195c41b8808816f19946bb84190efe0bdc60d866910b614c441085350a6e14bc32b86430b6a1364269840510561e7c17f841909da053c0a6880906821e7c3a1806300b2094412980b715ee2e8c084810f1b9a01ba05bc79f0e8602dc05a806300b23a9c0f38b930e621ec41d386a30716334c57f44d99aee1dfc17b8c1b0cae190c5f28809175a123c5e084d8975b2f94404879f083202dc05a806700ca304c0a7814d175a2e4c3d883a70716303a5e0c64305ee35dc5f2879f066a094c5e04be58832019c27685e51d4e313c5f64bc185ee35dc3bf8643083202dc05a80670046005c4048bc118560e9c5c98c4f02622eb25e0c743083202dc05a8067029e05345d68b930f620e9c5f48b45193632aa5d6c0671d4e1d5c0868bac8b6b1e7c20c8531104214bc05b80b500ce01940318c2309da20242da8bc318020cd45e083a717263a9c6278be48b6b123c17f806500c6134c2da8bb89847019c0318c2309a62f1a60dce870f993066114826c9783019c0318bc109a630625e5c17706f60db22f2c52b0bc92f162f6843a85ef0bdc6bb84e108312eee29581211f2d20f62768da2906f123c26a4831994233b2415c85b00ca018c5dd85b317950bde74382f6904f14ac63547eb8916107a17bc34d05ee1e7c43684190172029c03280630fc6122c23b8c05178a0cd43458c1a85ef019417b82708f1b0d340ac44198f1a1fac4158e87107a3a0c41386030c12)) (q (ReplayFast.packedGroup 6 0x169e26f87668b0b0084585877b0b0a17441f085a50ee113be03f8083003200a409885250a3a191c03e81b106f64204082802109de0064014813100fa01fc29280830a3a191c8408105005a0f8420085a70452417426d8d870e9113be01085a518261d242778cbb18ea1e9a3a8c0b1020a1dac7868019005202c43a5813100fe068403e90810ea20084584881d1d52173c40b47518e96006401480b10fa204c23a5c0b1020a1d2a0d0c0b1020a00a400c81a102621d2e70b87510ed5068605881050042020c03f81fd034204843a5851d091a008463a8d7d0fdd1d2e70388430fcd02c63a580b08e9b31d441c474b8042385c5c082010e93137c27087ee8c6b20e42e88828816302c431a80210cb619cc3a6874881631dac3f380b10e9604343a8ce1f0f1502c6058876b0c6a00840fe8e070fa208a461b463580422c2440e85cf0f2a205a058c02100fa01fc0d580b10ed61d2c5bc8b1b0c6a2c2440e8f170b9e206c40b85db0b021e2c32e8e1f05fe30ec086863709b61f9c246885c8c6b02c401086350e93204c2e68603102d18d6058876b004218d43a4874d89c22c0c408474980fa01fc0d5874b164a13a463a88108c6b01f403f81ab0e9618d43f340b180fa01fc0d580211c2e02c43a687490e8a1d9c58d84df1c2e1d9c5c0876d091e38843b08eb1095211043b1474980fa01fc0d580210f121eec3a88f6d1c2e137c3a447bb8042385c05780290f761ff47b684db0f9704ec0a947bb9c2e18d608686348f1300847ed822900fa01fc0d58e17165218d40868ce10f111d3603e807f0356385c0108b2700fa01fc70b80b100422de43a687cb021a042c3fb85cd16562c043dd806f0d461bcc64a86af0f1219746708fcf071e3cac115827a8f971f2c0104b2b86fe401a3a6c0210e9a385c79287668e9b385c0108f251c3e1e22058ce1700fa01fc0d5802101621f1c59585d10ee21d340868b811b7e20a2595c07d00fe06ac3bd8753021a2e046df883881633c5c05980b10f2a185a594ce17164f3c843a447c7804220142e887f68f831f042fd87c68ee7008478b85fb0ee217343b947c580fa02042fb8e0c8f8300843e085cd0f892c965be8ba89637020c03e807f170e2c6c5e7819116f52c762738d868c6b17d418e863505fe0c8411485ad07c212b43c44b1b810601f403f8b87174d2c3e1fc8dab1c4d2c2e75580209613008440e85d110252c0e29384e71b252bb62fc8db68fa301f40408d2a8f971dc42e686030ee51d6e2488f868e2700843e085d10f950d2601087a90ba21eba010c3490e2621040108e17104a1f943ad8e2f10d51e860f28bce80431c4c1a48021101a1d6c3d0886b016600b420787e5108202cc052808300fe180c437848b08ee1f44412851f0a36123434084dd09520f841f48e5910a11f46041842d0a6230b23d0c021016600b4207852f0e2620341a488410c0621bc3f284dd1c711d6e3898f170bfa214443785cb0c12217a389c021016600b4742840e89df1d9c3b18f5f0ee10d2601080b3005a0d24277840e86930d24304886b0fa238743ad8b81104a1e841c4871316962c0a3d0ce1d0eb61e84576839d1c121ed2581c08300fe1ed41a6816117b52bb603f87130f6a0d345ec47d190d61f443d08663170220942498aed16060e2c57a87b496071f4457a87b5060e2c243c1824b1ff22142576c7d10f4202c40578389074e2ba43c183ad202e0b3c57688508693008405990a280432c0c1a380b116060084015825f045f08f4137402196060d240108b030f422ba43da85af062e02c4057808300fa02047258383047a092c3e883a7055221441c585f310d62c2c11782791c552c2e428808300fa2e845c590c30b362e7a117c0c5007241bc352869f045e2fc46b18bf2961301f404083ad19560b3c583c22905412c0e5838e8716061e0c3d0807d01022c247b982a096131f441678e6915e92c1e7438b030fa21e843da838b18ee1e0c03e8081212e0a82582c07d01022e92581ce21069a32dc7438db9077209cc114820906fe02cc052807d01022bb415385f310a221ac3f2848b17a2203457fc4ed083d2be6811820a804300843ca802115f23c5c05980b105da185a57cc02115db01f40408e2280872d6c2cd8b668043010c0108aed0b663a1c42f4aed805202bc058802b04be2bb409d8af895db02c4015825f01062c941e7845900fa2bb403f8b0501022c7403080b3015e01cc07781c109a62cac3478b23056e0d5c2668b2915fe151c27b816d0db61b5c38f80a30866032406585d9163e35545934aff8abe15845938b11019606346494717831a07aa389c08100fe2bca021c5af0042182438b8e8710d61c4c6ba804310a11c4e304886b10a216bc1a680438fa22bd43da8061010601f4039808100fe1e84700838b15e22d1c5868aff165a11641e780ef04f210243898697008a010c6f14af5810201fc1bc836e95e70dd41b747178e2e020c59e807f161638ec347860315e62d044124ae9810201fc1bb8da08e2f0d4c304802110a221ac2bb85dd0c1221ac347860315e620942d7807d08b20f3c20487130e2e1ac46448b070d5e10b457484f915ea2cac131826516362eac59c4ae980fa01fc5828ae904c609945818bab16112bce041807f15e6146a583c083010201fc5838b31161e13e48604b0f8c0621bc05980a50106) (ReplayFast.packedGroup 6 0x2d5c0ea81d71649096604b8b2b16e211745b4825919d52cae3e28b5d036e07740ef8b55164f32445b24b25800a2d9212ccc950da202843e28b5d164a16bc357825704b22d7c1068011164e2d5419a8b6503be2dc4264841516dd2c9e0db80bd017607540ee8b5716e2116c5b583d90bda0a3421f83551a612c9604b87c516ba06dc5938b65164a2dc40ee8c9116a92c9e0ef8b71164b116c584cc8516d51f1658287c51603033c57347c58f8a2d941598ae7164a1aac3808b0916e21a9c02d8b270da21b245808b5916560b523e2c1db16522d545b487c51bb12cae0db81cf039a074457a8b5516ae37445b2838f071601dc0b685390d752ca60ed81df1f0a2d52593c6a315ce2c966858b0495eb073c0e68af49637076c0eb8af595ea2d52585c0d108ae3332584c1df03a62c045ac4b0590ba2d82580c85d15d12bd664b8b5695d32d84431cae716ca0eac15980cd0ee6335c5ad485d84ca2d8a42ac0d119991f161118b5f04362d6c015802510aa171402187c516d12156019882f1093206c5b448438b8a20be237840e900b0ab40328019105e16bc619825f1d922d7c0178b5b055e2d8441a8b5509a6201441ccc5516e120d60ed813a905f02546b1803d0fcd20a623b81ef071e0eb2408c0df19f91eee165846f0c2d092e30d824a8b870d5c0b6404395ce084411485c516d22dcc2d780c3015a00f46768d630d461a945b586f30b861a7c5b08dcb046217647d980428b87038c5b685c308aa1db62e28b688b87037c5ac80c3015201e450887bb16d21db415b8b650b7a170c408881d96aa206e2698800902304ec07d90408edb016c64d87310eda2d523ddc0e316da00f43dd85af0d46325440888138b8a2d72408c211056a095a402c0e316da20440618ae701c62db406f8b59100a2d74055881b16d2204c12f481b81be2d6457381bb00b6030c2698cd116e21a9c3ed88178d1e2d92409c033015a103a408c45308aa2dac6428b68900b01e40dd82b51936324422b8b6510031a3c5b847fd855e335c682827a8f8f06fc3e38b588fef115c62647ef81861e4a3f3cb6304c62d6a3efc1bd05661cc23edc079056e1aea365c097013e1154229845716d22dac5b88083190a41943658b608fab323412c46b785620ad45b086b716bd1f4e04b809f1bba037c22a845308ae2d845b48b6b16e21b2c64247d18b662dca3e3c47116e2134c2628b55028a2dba3e2cc551f091f0600882548f77034467647b781ae186c23e47af80f23aba3d6cb5f1b8e2d5a3d4cecd16cd1e8e62a87a180322dca3c5c003001a314a365c5af00ce17145ae8b730562006430a8cf316da2b9c3c586cb16d51e2e03d845300d91b2e57385c516ba16bc0e98a110d1e2d943c58b550d960cd45b39071191a35823cecc9519d51e4e6698ae68d970f542e28fe31cda17642f6868f0d951e2e09d8e6b01f616ea002c00516a91dc63b88b628f1333b4573477384c62d8a3b8c76d02862d623b6c1b91b922d5a3b5c387011a06d23b3c4b70bca36ba3b1c5f705da42d23b0cec904e51d7e06681e8845f0de4117475393fa0eac500475192ce221408688ba8e9b007404882a08e97149482247458b8a0b2c237840f0066097a389c0d119ba092a31ac19f0a1118be02b84008b4f03146614509809a04c2277c05106931944329834886e70154098434987ae1002125c441189d08d60e086d70dc634f40b44139841e1b32081c139020508be63081d706d506860fb856e830707dc2b540b383b214240c140b181fe05fa016c235065100862839026803302c400c84830c0602cc01684f1081e107a00cc0b10342006478b8603004221544178e2f0fb5008601081a100323c5c117824b106a3f943ea424b9eda3c5c3e984e31fca2002117c0b10342180c01683f909da34220d0c1a1045e02c42fb807d01023d3c0588e210bee006405780a5010601fc1c1838706f21dcc3a2875f0eee0bb40b08d070ec61db4105842d0f4106860588e21034200643e0900b0f6d08be01080b10342173403e808105da2c1415083790452180c65587ac834302c403e808103421dc41768b0505420de41148cab0f5106863e280b1804202c412585d103422ba41a3834906e61c4c117824f0f26197479543739c9606860588021049617443b883730e260d340d0824f0f2632dc1c48fce86e702c4010824b0ba21dc405880210496174403e808106e608a415082cf075a0e2457a834907161e4a1b9c0b1010201fc655834906360bf4630424b84961dec0108f210402201426d8e01024e3942125c0b11092092c3a984ef100a0dcc0828e1f0f3913be010810d0c5d0dce05884ed04961d4c010807d00fe0dcc389834d176a056c10484e110710dce05884ed0496008442480af0052020403f84ef1daa1234325865b0f9607841d7838906e61ebc1808cab0b0b166431b44ef875202bc052802904161f2a125c0b11092008403e807f049606ac0fe874c849702c40108105024218bc3e341a185d209c2058cf17004217e412090891d5215cc0d080b10fbe173c3ed41a18042218c2e788548163386400cc0190162049c2768e011ca102c600c87c5003202c41258b088163092c3e38021170238a431a80208033020c03e8029003201fc058810503421d2c09890810ea214940d8851d06f6191c27780210b0a169c65d84df0f45)))) (q (q (ReplayFast.packedGroup 6 0x2d845af8b010f5d02565738095012e334a04ac00700862d5416d8b6d08ae2dc404a8b5d05cf0cd440b42db8086105416d87d302a50b6e3518c9508a2095440982550b5e001c0218b550046002c19a86af16ca374c5af42558062103c2308b6d0d9a010c5aa805d08a211b45b881c90012119c5b5807b0e621a8c2648b6f08262d9c65a8ae6800f001c2368b7100862d5422881c908c22db436680e70012119c5b5807b0f55001e003809516b9001e57382e718b61aa43678c89001209540038b61012e0b6a003c009000e33b212acd5f000f001c12a42e780862d540188a1105ce07045ab80ff02021702173c04316aa039c09b42db8582010c5aa800901ce008c014800b0182030c06f8ae716b206ec09b87ab18b6000c3548cec84ff21745ae41c38daa329c10a80fd866a0952021c03101fa1f1402182cb16ba0b1c5af82150012070c3e882568387010c1658b5d00be03e45ab82cd16ca0b1c5af8357042a0b045b08b01038602fc03b800901ce00c43758ca70e2a1b4c35d827f02da11642ec82da81fb010c1658b5d058e2d7c10a82c116c22c041668b65017e03e45ab80fd01f6002450885af0b762da419b86f104ad0b6e27b843f16d5070e02180ab01f22d5c0118029038a070c5b88c5516c9010e014802300160e5c06080c305f22d940218b5d00be03e45ab807701fa03ec00480e7006200bc508868b0d1e19345b881c508662dac22d8df509f2028c36086fb0dae1c7c738835509f60a345af87af0b5e185c1d3861907520b9c16d8b6089f717642c48842886717a421d439786c21dc407c8b5700862d742288077065f002402f86bb0d4e1e4a17cc04316ba017c07c8b5700ee03ec00480e7005e0e240e183610db61b5c197845108de11c423586c116d22dc45b5871f09f239c41e7835705f210ca197c6db0dae0d8407c8b570712010c5ae80fd01f600bc508832f0b5e16ec5b4833705de2d7a19bc1c30012039c018821506ae1ebc357816d08b21bac27b8b6b0e2a10fc2ec827e85df1824177432f8db61b5c1b080f916ae070c1c4804316ba03f407d80e7006200bc2e3881b065e2dac3fb82ef18ae2d7c27b85c2865f00c440d836101f22d5c0e1804316ba03ec07e85c70db61c2436b838901ce00bc50885eb05de2d7c3448357072e19340b68337065e15cc27d45eb80be28442ec86890c9a17ac37a481b86c203e45ab80770012070c0218b5d00be00c407d80fd0b8e1b0438f86db0dae0e24073802f16e2206c5b584f91ce20d5c5af82ef0bb2210e21983cf0f89206e5ab843b0fef017c2ec85ed0deb1bd45af45c78b8e2dc422e87c5905e2da22e3ca11105e2da42e3845916d5171e2e385fd1fc51b6e35480f916ae070c03b800900862d7402f8361014600a4011800b08a21fbc06045c78c2e16fe2f485bd8d1219321b0c0230052002c06186cd018211945b642f98bb22d7c177ce7b0519026e2df85c70c99010e50880fd01f600bc04c4009855a010c01780090c12097a04ac0311085010e00482ad005e097c3098009055a008c014802f0016030404a828d16be0abc5b0809b00861f9a04dc2f90c2d025601482ad00460024018801b005e28447e080950133097c2de9058812b00c4014802300363f0400482ad005e03f40808b5504be17145b4881b1cf5002604a82ad01ce00c400d80230052002c5ae82b905620ad45b28b6116be0264573809b06aa3f041b3836116ae0024769874116b61a3c30b803d16e21a2c177849f087e2dac668905b1ce10bbe2d78095142219342dd8b691ac6399c5b5400996ba0ae45b2880116ba0ad45af85ed16d6176415c8b6501360d9c5ab835505622d84014809915ce008c6f78b590142039c27c8e710daa1b6c353871f08660024810409b96ba0ac45b0800b00520ab404c82b916ca008c06082ef074d02665ae846b16d611bc5b483cf08e22dc415a8b5f05622d8415c8b650136026415680e7005e183c146828f06aa0d9c5ad8b57041e39c436a8699007a2b9a35bc00b08ca1ada39cc1bf0fed1ca62d785c50e722da2129c2c1195d004e03c8c7e8017004c5b686cd0016115c5b88b2b15cd002e573801316da1b343e28b5d04a601dc001800b16ae07540eb8b5516ca3b746a742538e522d640098b6d0d9a094c3e28b5d036e2cac0368b7105720ac42a78cd30d521b8c1d681ee8e53004c5b686cd04a61f145ae81b7039a07445738b5716ca01dc15c806c8d9b0344573425395ce1b343e28b5d0572094c5b28b3116351b362d786cd16de2cbc0018b248d9b1b345b481b708262d9c01f8ccd00f62c22366c01316da1b345aa81cf16b2035422a81d516ae01dc0db87c516ba017c0ed8b65057207745b8854f15ce028c39480bd0a7613dc27c8b6b199a39d401f8b668d9b004c5b684550f8a2d740db86cd16b203542698b7103be07645b28b571ba20ae419a80770f551b360e98f848027004c5734259866a3b3a009cb730f8a2d7400980cd16b2073c0e681d116aa2d5c5b2833515ea1b3462d80070d5201ba009c2590f8a2d740db8b2d16d216cc00982b916522d92598cc8f19a52cbe3e28b5d16562cbc5b84b2d965a2dac03d87c516ba2cac5b88259082a2dbc597ccd30d4e37cc5b281db09922d52596c7c516ba09642088b67007e2c9415a8b5f0bda3d5a592c7c516ba017c0db8c9900ee) (q (ReplayFast.packedGroup 6 0x1c00280df16c20acc5b2822316aa2124004c007055e2d7c1588c4316b9001e00280a7000e00243658ddc8013001c007800501ca2d640048b6901321f9c573800f16c2001406180ab0016334435186ab0de61c0401b8b5f190600345b24037800e00246218b68801f001c04f822316aa00140618ae701c62db422b800f16e22d743478b26801f00245b48ae708ae2dc42e282548013088c5aa800508aa11745b68ddd00122dc2006c2110ff9001e003822316aa00140618ae700b600341d480370d461aa400786e316b206ec3af873100ee065a007c3b716c50036003822316aa003c00681c9100100de3f78004801b0034002400f80f201dc3d6400d81862b9c02d8d14800f088c5aa800501862b9c5b281c700da2c1400280c315ce088c5aa8b65038e01b41118b5516ca071c573805b000a030c00687310d46003c5b38043006e00f45ad821b000a02ac05380a515ce001c12f85af006a412c1ea8b6b19b62da2021c22316aa2d940e38ae700b60014061800d1931003e573803f008500365b2822316aa000c006800f16b6010c3518c9501fa1dcc5ae4043800a030c3c4400f859e08a4136800516ca010c5ac8ddd00f22d7c6198ae7001e00140618cd10d461c44394404395ce01dc5ab800304462d540e380050186001c00583ab1aa233440c486a302fe1c141aa83948027158416d4005812a2da4002822316aa071c5b281c116ae01fc03381c91071001613f8b5f0102001404a8b6900ce010c0098b5d05622b9c580805b0016094c35d807b16d6119c3ee427f800a010c0098b5d05622b9c580805b00f21aec129cae704a6010a002c27f16e2010c0098b5d05622c045738223000a2d9404a8b6900ce1e8a13fc04300262d741588b0115ce088c0028b65012a2da4033800b08ae116c5b68b6b059a3292111c007001604ea04ac0070016088c04f813b0129088e57380431602004c5ae82b10445025613f8b6d0086004c5ae82b115ce2c045aa8b63012a16bc34a845d16e20024266814f16dd02565aa827f16da010c0098b5d05622b9c580800b16e616cc1ae8bad19b633645b58b710012025483985ed004e3f8a13fc04300262d741588ae716021154111c7d10d29004e165801316da01945b9800b003232ba009c0650086002c5b980190182088c2378b690026097a111c76d0b5e2b9c0218b0108d6088a021cb6116e609fc0218019001616cc5b482a585820a92021c2c50086019c5b480631039010e573806516ba018c0218b6505720012162c01915ce002c04b82c116da0304366846f08d62da4111cb6b19be1c643568792802711ac5b5847116e20f3c03d80610d9a1144127821b04462d6c5af82af0f8e004c35f86bb0c361be46568dcb0812176c26885b684ab21742368b61081e0f545b3803f07b22dac389861b16e5094e5808d02800b2d540e3800482fb160c2d5404380322c045b086cd16da002c021873d16d203345ac8b55099a2dbc0a78b6281332dcc00c841116ce2b9c02d806700162d7435b809916d6025c5b082711ac21a8c64a817d16ca094c5ac907316be331c19a814316a9094e5808007001606f409d800482fb002c5b9801900ce025c5b08b01059a363c5ac8801020306fc6fa409996ba0f640338b73003210445b38ae70016025c5b08d610d4632547ab85ed16be1abc2d7882e812f038c129400995ce002440b8097013e0194036cc9116b900263d0800b00120b0467a400996b22b9c5b0800916ba1a3c43140098e76205a003ca110062001c5b4806d16ae03fc080800908a2117422c8b7116d6144c2df843e80872c040214009858a2dc40048b0104aa010e1608b608013010c5aa82c516e200240e38816801300245b282cd02fa02641978b5c8013001c5b4804316aa02645ae833505ce05f43e8800901321ba45ae42e785ce01e41638b5e85cf02645ae804316aa017400486bb194e0b1c6638b5e81330b2c0368b57020203fc0178a1101310b6e23490ae859311a4289843884ab008c014800b01861b34060846316d905f60368b57006200bc03c807b16be05f45b541c38bda2ec20bec46b0bda0a340be843e80db070c0368b5d00862d540e08077000e2da400480e7004600a400582c106c2095406080e316da115426987ab05ce2dc212ac04316aa001c5b484711f09070e0218b5500da2d740e1833504a90b160038b690086134c5aa41c396c2070c12acb6500862d5400388488387070c580806d16ba09540038b6900862d5401180290016114422a80c11bba2b9c39d8b5883872c040368b5d00862d540e0800716d200240738031017e0b341638b6516be0cd41ab81c304aa05b422c84f716d6184421f42bd857a097a036c06d005e0afe165825e80db01b4164836100862d540e08077000e2da402e80090f261a8c398845d100109560218b5500ee070407380090f5501b60038b69004600a400582cb00da114422a80c116da37740718ae916b101b616583610b5e010c5aa81c100ee001c5b4800906722b9a003c25510262b9c12a85af000e010c5aa833500da2d945b18093037607045ac8b57076e371c04acb5f0f3a1aba036c02900862d54003833516ca002412a85af012a2b9c15f800b16c60b145b083b50e7a2db436687af16be371c5ab807700d90b16573809504aa16bc0048b010f1601b215fc2bf058a) (ReplayFast.packedGroup 6 0x7f4294827e90bb127401a4857928625cc1c5895c909315c40e9856890871a442b582f30ad120e62358042906f30f44ec84dd136520ce1bc828919f120b61c18e48905311ac5e2424b81ae092a3ffc0810ffd0d9603b8ce88163075c1b280b090430ac406780011a6920760678e911ac1206e0e7813a902f419434846df807640822f4c079055e1aea2b9c5f905f102ce6c28ecb016612da25fc4ed0bd1021e1c38087111a123c1c1887306f2220c18084bf1146197c2b9889d0c6e15e478288a48ae70e1c25f88a30cbe021c446848f070621cc1bc8883060236f225fc387010e2234247838310e615cc44e84bf19ca22022b9c379070e220c1c188730d06425c75440878ae60e1c043838310e60de444183010d0a139c70a84bc8ae70e1c4408387102e124c27b86df070621cc1bc888306020dfc44286830cc618dc61a857304ea0d5a40bc387010e223c727838706f2220c1c18f4b10e51b7e1c38087070621cc1bc88830602229436f88811fda223c24b84e91e963b5236fc5770af222743ca88a28ab30f847d644c789ce108225fc387102d021e0438387112a0e0c439837911060c0444386df113a156445384771ff6155c25f84c71b7a18dc45188178aee18244524559870e156430188a28ab30e1c1c1887306f2220c180865f1b7a42ec2398559097e155a36fc38706fe22141c1887306f2220c18086850f2a228c32f90890ae6160c31b8493111e0f740ae8ef51101021e36f8387010e180c4534087870e22543ca889d110e0e0c1c3887306f2220c1bf888503ce0c0418e8cab066e011c08284770942166c227808709da1acc6d186c7111e3ad465f46df870e228c36f8383070e205c43946df870e0de4441838310e61a1408286df020a20f236fc65f0602223c2498dbd0dbe227240bc379102b32ec44145bf85da090477083870d0609047838da5127216fa409c49102c2379c255854d18f1201670f88fe9003021458347fd8ae60f842d447f787c208a42d447ef88d610e23f3c24105da3f6449c8ee11b4a16fe39e85be8fbb00c400f81308f8f005c01187c68fa7019c20f47d1915221d408688f68f8f04c40ab47c5846608fc01a47c1818e022a3ddc0cd1d751ebe1c58d108f5b236443881e511711eae0f28e028f530ae415b8bf48f47276477b88a68de30ac40c686f08f43226c47389a51eb6278a0c2c0fb106904960c2851c8233046409280348e1306e438445e98a4617a2179c0e105e51e760dc8ba2881f00fc20740fd857203f23cbc37920e91e4e03c9082844300bc110478b88b23a8a34ac4ed0d291e262e287ba806f0e0c01b432d868e0cb23bbd09321351dd6057905e8ee700e4837448589e212123b8c45f1b4d1db60c588368587019416147618a4620523afc5f11a651cf606e8d648443006c110473b8a524152394c0cf1ac505ee2a2817a8e3f17e47b247178ec209c238ac0d91ac91c4e06c8ec084a7144c129421f80a6087a384c0c70e2d1c166518ca70f82353a37ac0c918fd1bc60648ca9010d1bae26f8c668dd312447508dc309f904be743812f11e51b7e2768d928db70b4430f46d38a4a3e92367c5f71a8d144632586431f6a144463146cd89c2365a097c12f18ea2372365c3750f2d16ee2dd82e68d83023407246bf8842343420f46b7892e2eea34ac12507f612e2319ce6b1a4a12da124c529070234a4124462387e612d22f2c4e90bc917fe0828ffe8bd714a485545e992363b3440a45e18ca23a4a097c4f1025d15be0678c9885e71194006412f9cc623cc17988af11e2197433885d1025e1e5447242f385e6120c2b786810bea17842b488e5117e232c26d8f588adf13c424182f30eea1ddc2b78d0701be07dc33745e787463eaa2edc5271065142e3298db285e7120c28587750eee1504179450b8a161a0480f450b8ac217d447286031cc6142a2e3c5f906fe0ba47a84193821a064a2e1c07500b6031475245c18c1e03022dfc2ab05420de45d845bb88ca0dfc7bc885701c200322dbd0650c51085610a8e828b1315d471943bf877e1a4217ac4770c45081610282f482fb17c40be44fb8c66167a17ac2f5078913460dd81ea877f0efc83283bc830b05fc0c281d90a2d10ce334869087e3166c0378e9707e1103e4108ca120410ff668b86df1a1d0ede07586c4876b06c402681ae872f016c1588c98805b0d1c2938127096e192c24c849b00590e561bf85f720f90d86079818086af17bc2358e74867317cc144837905510cde23b861c865f41e4343432b8bee08fc7a142f990fa3e6c4168e531fa50b9e2fb82f10c510b6e30085fe858b16041fe42b581b609c213fc387035d095604184691bd1094e0ec8ff284930e0463442238b961872097c8eb0b9e23c204fc3850bcd0266264833e812b137c7ac406da0520542021c5f3051217ba01bc249025e0caa007c45703961cc2006c2cd1bd9002e1c083c08013035469d400780a2412a002c007001a2d740028b6505662c12002c00d16ba21740068b5d15ce002c00380a1000a030c5b080e5055e00245af8b6916e630cc40285af16d635642f687a8801b2d8c00382b516be0ae45b28005014e1adc5b682b116c2088c5aa8ae700162d64050809d01860ed40068b5b007a334435486ad0dc61c9c3478dc716e22d5c2a78cc919c620a473b400d800e0ac41338b608017))) (q (q (ReplayFast.packedGroup 6 0x39fa438c5930b6d16ee1a685ba8bb714f42ed48278ca6209a0c1c541030500b6274802c90db419c06048678cd21f4a42ec1e51d62186c1d8485b85ba0bac06041ff82de0b8a0f9c1ff03e6314400b817715e521362958da3096e126c81c4843908621342218441172d213660e84471731210e5cd8c27088a307a40bc0c103ea1daa404c5310aad200e2988e38847308e424f47ff84b639f23e1c7c303ea030406e8d5a8ff3075c7e3473b8a561cec2f2812109d207f447285710ad601446c280228fe714a42034017802e1ffa3f5c01711950efe00b83be8fc7005c42e47d3802e210a3e6c01710e1087e00b821e8f93005c40b47c5802e1f1208cc017023115ce00b85728b83005c2e047c7802e3ef2179c01705e5092600b82488b6f005c2db45bb802e16ea016c0170059095600b82548f87005c72f42db802e0b6a3dfc0171949001e00b80068f73005c5f24097802e025a006c01700191ec600b8a4c8f3f005c8394799802e3f32171c01705c51e4600b90628cdf005c3374787802e419217cc01705f11e1600b8f3e8eff005c8254399802e0e623bcc017207d1dbe00b8fc08ecb005c7e2475d802e394a3abc0171cb90aee00b82ba8e9f005c6f54747802e377a3a1c0171bdd1d0600b87408c6b005c6b341f5802e07d22c9c01719e515be00b8c548183005c0604535802e310201ac0170069127e00b8c3888330c2c1a3855c880f005c812437d8a5e33da1bbc53d1b9a40bc28d434b821a31ca1a2c3e91e5d0cbe1bc8a10852b0a247d18042835b192c6d4413586f63a22094c37b1b39046e32680b9802e06b205bc0170a7a2e0442140b5859e1d3a053c53d0ad5027e2f9868680cf005c6bd8b93050a127a032c0170252046a02cc3c907d9005e02c82e9002d018e1a2837d1c69016600b80651c89012e096809f0c9612da013c5231b3d009609688e4804706bc6fd81aa802f005c11480b7026a01641a38063004604d405b8017014e01641a983470452019c276841d07c20094670877e804b33843bc8de50edd008e02c8347002e009409a80b7014e099c1148067004e008c45485f70096180c2fe859300c6194c2768d47083a02d425984b11f4a40da053c059068e08a403180670529018e6708764802f02dc09a805900c6008c00b80a706ee02e41a385f91e0e0fe41a58131197a30ea14ac4ed1c8d02e61bb80b9016e04d402c8353065e200c3f988090ba20a52197c059068e0d4c03184ed02a604142038e25065d101e0828067083a12cc25884070ef23e5443644079c3e1dfc2e8876e8697018c0118017101213d41a5813102a50dde0f0840700ca3d1413642959c4a2022053c0a701730bb475640a7814e3a3405b805901720d4c40440b980c613b4090815303c20ec420340a7816e04d405c80a700ce018c14a865d100619c42e885cf0fe61e543fc429589da04840a981fd0fd502de02c8347091e04d43318295094201641a983770832370402580b70efe0bfc29a885b0fc63ff4720884d10ce14de6d6875e816f04d414a8377016d14d603380650c123a04433901710990dde02c835300c613c40fe8153020a3c84197ce1f0efd0a5614a850502690a5609a832f0eae01641a38f1b0efd02d605a80a700ce018c57c8152826b0a54278805900ce04d43a3832f0f3e1f4c3cc841d1f4e17443c8834707f21d7478f8786865f0d4c02c413580b204d414a84f100c607f40a981211f061e1a14ac41900b20d4c63a879e826b0d4c3cf405980b202dc03184f102b207f40338295065e04d4614432f80ce018c5e18bc7098a2f2214ac0671a5e107a09ac40703c20ebc0328067099a132459d8c01184a34bc61080d11d75016602c8e3b101213b44758105024e04d43bf40599c76101c03180590a6a1dfc14a832f09e23d1c0ac432f880e38ec29a80590efe0a54031832f023e3d1c0a8432f9c761064203853500b21dfc14a8ea7075d0a5632a83890f3e0e2c3d8892318b20ddc76d8db1020a047c0ae8757052a3bfc20c4295816a008c14a832e8a6b38a420c84f11f0623aa02cc0630c6a04140ab84db0402101c71d86350f72018c082841902a2055c26d81e10aaa1e1429b8535021e1e7c3a18059075e0ec41c7856e8f73041427888ea8f0b019c0318afd09a62cea31ace3b0f0a0c5c2508063004605640ab87c70c6a06240fe8dc1167e01ac5ce478589e236fc20c44bb825a0e1425d864b064d101e57487c90f0a1f0c2038229048236ec3df478595d21f243dc87950f7e38ec3e68f490f09101e3dc840695d31e1460d87b900ce01941388627201a107a3dcc347160a10645748af50f92180c3e1806700960bec3e68659083a3ba43df83f91b321ee2582cae915ea1f243e9c4830fa52ba657484f108312ba663a8ae896030fe43af4af595d23b143e186691f4e019c03285d11d021efa574c3530f992b9e2938b1c942317cc6c0863f0d0d23de24b8c3e8d2b13b434a48f39c5a26fa478c54309ad0efe83183be840b0d341024695824e0d144758e4b0d2923ae03181568d2b36d4325834506fa23ac34a8c2b07e6303a475c30d1b69239629584bc8e6f110c39b48dd9dfa0a8a465c07f1e1d22fe33e8568917319fc1e2450f8a1e11a41ed48af86f20daa454c5f71a0d21f62738527097921d61f4844e90e3046425c485d8c9a127e24f885c90c7) (ReplayFast.packedGroup 6 0x1bc627084df118912fe06384bf0de222c225fc0c7097e1ffe61e8c3a8ecb24d42e6893a8e3f3c8446646f1919a37fc46f44bf925a22b448e44498ff61c7a1dfc3bf0892112e1bf82e911d50efe22483bf1b121cf457643bf8402112422585cf0ba213841df89c88897080422480c70eca0efe334837f00320d341028465077d1126378844b089217e458744498a8212fc23980c70cd626243ff83e110fe173c2e88983089121fe063865b09ce00643e085cd10fe23b22a0c52709ce006433487d30a82185429a487f93ca2704482893a8f83149c4c288e713be24d44de8493085a13f47ca852f0c861f4a25fc53d097d112e378881d08951d963e085cd0ff5112e37887650ba2217426d84731122138446c892912fa272c17f831d020a368c22589b48ecb031c37884730eca19b43fd887f09c2237a43fc4db09c224b44ea8e1f202e04142498da3136d1fee27089cc8ecb031c339865d121224b4758887e8de31bc43ca8d8904821cf46aa87648de325dc32d86f10b9e17446c889a08de325dc378865b0ce6136c32d89230a7a02dc2908b5d0ff51bc6063866b0de223da4bbc4730cd220844c985d10402136c05b89a509be231c4d1888b12ee264470f844b892610b4622818f0895269626f8916932719a432d867309b602dc491c0c711fa137c16c88cd135e264c482c493202d23f626f89a491ef23dc42ec5d10ce61974494890510ba21e247bc0c70ce6197416c88b1125a22b670d887e9043031c08182008de32d5c6b489230b9a1bc240ec3f91b111ffe2738d090932389a3e0c4e113a11d966f082a08ec723dc63046f194222732350c15b01e205622ddc0190c863f7424f44b9863a32ec17f88fc86570a143ff42d9923a174448b4103987a17445ac40c7818e180c3b140c78bee0bb431485bb05da180c45685f70032031c1c3832b16d208cc24f8bba818f0bb430188ad0bee006425c823f0466031c3428118818f22b42fb860305da12e400c8233090e0b8424087cd20fa30cc5d88f8d16ca1d9413888ad00321f141f983a5036e0d543018c33046608fc17686190206041409f81490d420b6440e80c70de200e40628af11d762eda378c2b916322c5c57b8b131aba0cd441040c7903a031c37887c10b4e3aec5de8445177d1f0615c8b37166a2bec0228445066a1f04410c7050d65207640e8b7517062bac6f88eba903b1bc45bb87bb15dd0b6640e8821056637c416b82d90dfe2c443538d1890432fec58f87ad17f10b661d582d8903b2dfc5c686f1875637c416c46a1836e180c61982ed0c3220843788861161a207406386a10072169c5788c17088a3052578c2b11a691a8602f8b4316922d1c599804508b6111415886a0903b2e7c5ca8af105622072586cc0d172230443d68b228de3180c61982fd06d21bc45aa4821962a2e145f58be70f5b11142d346f191521f9c17686190de2173418e87ac8de32db4378882100d606345eb46f196862c3459980450de12db65ca882115e12d565f08b9117aa2c8c0c6806a89732da41368c3305960a8412f801d1bf5040e276849f09720fcc3b781030069188e27684208233127c27684b709da188c08c48ad915a0cb4456838716aa0bb42fb879504822da25aac8a90c0608045aa8b5796ae173446c84e3118d2d5645482010c0617dc456838705da2da41148b590b9a33845aa4b6b8cba19644984b6984da2d9e61982a286570e1c047832a915b1f9c3018763115222b45ac85cd16ae13841a78f1f13311d8e1768b670ec522b63f38603115222b25b3cc33047a09b246ec8dd04d91e6600e82331dc51d961d2817986f200c400d87990eca0a040bc80c096cb00643374b639f2a23625b0c5450ec12446488867296bf138426f8998922318b432e86591fa22d7c4884b5989be3dea456c6730cba19647e88b5910f6386c4564b5f9c6224c25aecf5716b73b3420e4b59925617344944b579efe23225aac92b09c62462193c0b103ae36bc19344bb825a0e1425d832716a70fec1f9877880cb0e140328779064d2d461a3812709da056c0ab81cf041520f6093883c969f31d449449ab89da246a3f3c5f70fcd1f363e682a2924726ac49189d0969b03641534125824a368a5a5c53d01621a42036c1fb00d9040e0bc81028b7700642dd471f987624d22dfc5bf0e3d2d16175827296831e140da4b3f90da14fc3e94b3d87f2149c2738b3b803216b425a8499093608da59cc68305f1248e70d88a0846f091c11b80348b5b16a42d6864712452cc608c885287ef0fe427683f6965f13844a447cd85c20a9a1fbc3f70032169432385870f992cb617981529657120c278841f0842276e2378d0c9307260c4ed4ae989da368c574891a96530bb464f4b278a421a1a11cc3811f1d049624b8523024a03cc28e4037806e08e2592c3fb0841100e2018b888d83120424380c08b1b1e1406087410d81162e2c686470b16046425b4b1da0ee12da454c2ed11512c6e0ef80c096130e2465b4b0788e20b040604b0598ea237a57ec493136d2be6103800c95eb383c3e9486d89e2060c29a886c816f148405b4ae987e604623f9c52909e21fcc0c18534949b185430980c09423226c4d28e1b11cd248e34084b484930d3412448eb869a38da306c5f7070e3dc22f5c2e90406002a124c2031c3a09242f5460b8c16183406048cb8926)) (q (ReplayFast.packedGroup 6 0x14942f0437d892e0df41eb851c898f19442fc8387207512fe114862a89770f8422740a78a42029a224c52502ee0f72203c08100fa0aa2201c5f7010201f47a743f7859e3d421f8c6c10b190efe2708974872f124c660438586f61cea1bec497206a135a1a7c08d01810cae3608628808b03140224179805205e2033ce3d00cd0ca6062906883db03540f641a18c8a068217cce1715d104a62928128852b0de414a404b8a56012a110c03104410b6602d8e9e858b00f41f8425b819e0e5a11ac0ef0469091e05d85e6808b0114415424581a61f7a004c1bf0011061e0c38766844f17cc85c41ed837e07b2104c4e1069d07d615582a905ba0a320d0c64b1696373208fc1f5035d045e03a86f482070e941d18746818f0e944308432816f008c712409b80463e9a031c0230ce100b6090852b04fd008e04d85cf0046018c0168f21123100b63ca802c80c700b47e183f7034202da016c0230136174401689a5040100b60318023013617442e78931003200b408b80b680c7026c2e88b4f004719743398063018e02dc7d883fb00322eec24f811f0d6e008c04d85cf0ba213844e4825b11b2272c4be89b519c2311c11482751cf9031e32e867300c620f408f80230136174400c83470976224427089cb12fa26d433a8493188a05844a9402380c600642738527005a02dc0908fb103fa008a031c0c71876047c0818063016e047c04d85cf0ba2006428289a10c2a1fca036c381069a01b2031c11f018e12fc08f80630135047e3ca811f048a112410483f90a56403459d42098136173c08f8b5f1875068627681270d02364a08fc795048a026c2e780b7167a006410481051c3e0df208bc4e70a5200642a08615080d026e063811f1142089c0d0809b0cba047c06381171776123458282ff18761fec31b85990635089e0d0809b023e031c00c8347097612fa0d0c09b1f86045e08f80c70ffd026e08f80b70caa045c16284ed024e1a541a38b511ca2056c05480df01c239ac09d8271083e0c3c04d4117816e047c1a3811709da049c34a8b5102b602ac06f8716822f045c063811f115a37fc84841178032045c05b411f818e068416c80c7023e02dc0d082470eca22c400c812110fa214c1f083fb07e6089c2dd4247823e02dc06381a1048e0b66790891c848f048458141a189e2047c05b81fd0a52091c7d8812100470fec0a98dc90c66008c0ee81a0848f047c16c865b09e2091c3118c3a85b3047c05b8fc3018e047c05b80190e3e0bfc70a82098a5207f4278815302b637247fa868305f215c400d8022823f13c4104811f03fa14a41c281af1b923942104c245003200b41048247818e2444790908f11f9091600c8117848a091c1a38329064a045c59c42478c920c34187875d1fd1082605b82470411093e0ac86a11069082605b832b0412018e27885d1018e018c1df82d912c619741a3823d083209bc127894a877f0d1c26f83be87eb07840ac4209865613c432d80b707ea018e1a3820900c63b640ed878c87eb0d1c06383f509be0b644b28347047a1064137894d049f093c79543f5818e21741dfcf2518ce04141f08157083a04cc201432b816e2084123c58100320d1c1238fe918460fd43bc42c5818e30f410040b7858a031c05b844921622cf419585cf06fb3c84464432b88920b1406380b721622cf438f40b78f2a0b140978449077e0cac2e884c7118e139c29388bd003219a405b87d306fa2342263d01b07c21baa195c2c5018e112419584e70a4e2304063812f003219a405b87d306fa2352195c2c5018e233426f887e8633226c2e7907e858b0cac18c85d10b9e0b1422483bf0a4e031c3358b3d098e3b5c44b893107c2387c7ca8989091a125c4dd89831f123112195c449058a139c18c85d1167a0efc592801915fe103419580190a4e3e5424f8ce104b608a413684b9858221b2195c5271266243c33484e30fa60df449043198656112416280c7167a0c643b2432b858a112459e80c709ce0efc59284c707e60f8400c8aff044e0c6617f80c7167a196c29384e700323e54246849719c218dc2cc87c0844f139c293858b0cb6194c49f89350aee378c1148319063a12e417e832b1662026c142822686570cac24f4319820a0c647268852858b0b1422483bf1e423f4433984db083e276c80d466d8c2a0302162c7950cd9091e12382c48cdb1e242e8887b0cda137c445466d8f12174443d89a505fe19b422484f11e361fc44d187f51c3e042c0838ce10cd202dc4c884930c6e15fc2be80150dce08c243dc5d110f63d6c78e487b818e217661d82d88f13264c22446239246138e33480b688930efc27186230f12138c22485d1077e236457f8f5709c222f471c852f0a621d84468478989c60efc31184490ba21e24448878909b6138c22485d1077e1384494897d1396387c0828da3136a108421683e1092611340c785028f13138c22483bf10ba0ba40638aff069a1e2413844e384021bc422485cf11ee21ec32e82ff0ce63e442718f0b112521ee48c8f1f10f523de3ca882091d7138426f8914897f040c61d4449877e112425f862387f2188a224c0c708922c12456c9cd0b9a2742224c821089222b40638c3b09b60bfc32e8e1f020a33846d185990c6e138457e48ad818e228663a892c8893031c224489b9142173444d4341a1520d0243fc0c71fc1) (ReplayFast.packedGroup 6 0x262c23b8cab0452344c13a82a305e30b3c31042e3907a228c17189c302c2048c4778b0919610b8e17189ad06fe0bc42f9907c85c71fc417885f3127a217c1ca852518ba18f430786eb05c6387c1bf885f020a07ec1e0876b0f210e56250873a85e3279c4ee8577127a0c1c1ca82f1091e26b21cac32d0c6d0bc64ee89e705e2270c09188ef06bf15dc7f7893c85e32774178898b024623bc4f489e7092e148c1af84230bb6262c2bb893d060e274c2f182751e9a35cc11480851c210d7e291849713d20d5428e851716c214bc29e89d3030f38e426d818685e31fc41ca89c30bee0bc449e8307104e228c0b08cb106be0e2413a887e8e77112c05c873b18e5029e27880a68a0714c42aa81e12011106613a84190a051fc609188ee8ddf033437747d79102043448f449f90f623a2095c12b093d15a61cd87f102f9090e293853d1236029c50a85690ec20f5c0fb84ad0fad08261048242868f0d1c4bc488b88ba222a43fcbe906fe21fa23ec0d905c107be06a847d03de0b441d648a180c201ec22c86ba83ff0de41ce81ff0ab9226e6c086490085225e08287389127137448f4891869a36e21c2c121070a07f46ad455b824241ea14fc04f1bf60a7c2ad4363809e37ec1b18dcf1d11032606485e89117033c1588f748fa7114c2208cce8b5700fc67690a5019a2f8a1ffcc0108ba302211dc23b07fe389a2c3c52f0fa50ee61bf83b910fd08ee2fc8587047616aa1ffc64707fe127a43fcb4d0f991f763e282a08fb309d47e4458f8fba342219cc48d020a214a0b9c8a5021a26c205cc9ad021a228a047c58f02e602e43e2808f067116de2418ae70b6e1f6243dc8f50b9623ba35bc8e109ba233a1dfc4df077d0fee040807d054d0d5e2f98fb10d6e2eec1fd864706ae127a3ffc08f0ffd138629481fd19f50c9e2708326849313c41244877907a12fa08ac173022a06ba0ffc1ff10652176505806b14310e668188398907b0ba41e2c381069a0f122ffccbb0bfe32c241ac2fd045220f2366c39d196d12fe09184bf106a1b342e685d100460a34114860919c224ea366c4bf004620d430488ec897f12fc146c123051a1a0c366865b013619c463a85fd139a173c30489c88f431a94037428d8d9a1a0c32d87a110ba3c7c33a887710f6006404d8e1f020a0a3429388530c8618463088746851b026c14685cf0c12268243dc65b0cea389443bc09b0d9a1a0c33886090cb9217634186cd013622ac2fe8e250c1242c23d0c6cd0d0621e404d8e250bfa182418c428d8cd623f43d041f5851a07d241ecd830ecb3df464f46cd8eca19d4366883d0ba231d44bf483d8d9a1d94712883c8d9b1d9433a809b0d9a31d42e886830c1222b2366ce250cea20b43b2809b10ba3ba4366887703ca182449d84e11ff521de304892a8d9b1b3443b485d8d9a240a41ecc7512191d9633a866702461a0c3358fa70ba21d9485883190cb63c6c2dd852705fe3e54246858519c120d62fe8022905b0d34174827286fb148c1be4695866a1a5221ac49d086907ce23881f2823f14a408f47399f7e2d02382c0d50e711a5615c87048abb0a243cb8844844f0a2411387f10d2a006c00f8027105619242ae8d809057010c41c843883ff0a2414a8af308d607fa18ac3151971138e1c384e2904303041038152851b0134146481b891e33fa1e2c1fb0789204e098815a8fff14ac00d812b207108e629582388ff7190483647f58a8a19ba3f8c22700a20ce23efc1d90181055e0ad881b02ad0a362f38d2d01560a323c6cee100450d5e14383568eff26fc3b3c9e119ee261a37ac947085a2542315cf17095917064c389bf085a27822aec22f0301139e4aa84dd129d12b630885c08833108c69043838a6a15c21a3c4dd13010af615e891e86873d744d3432d8cc6197c49e432789be266a192c9d709ba26c2187c9cf113a07944b642bd89ba24ba121c89509ba223211ec75f004506864cf83e91301048e20c82bd09ce0cb41a182bd0cd2090c0d08347064a08f41c1855d105a192c186830f020a180c091878d006a09cc2058b4504de184c673862b0efe0c9a1a1c83d04870cb43ef834303420d1c192882d020a1bd20d0c32d057a0d1c2ae830d068618245d8882d020a0e0c11e832503421f7c09185e70d021e543b384ad0486253a256c61318e612b426d83e903061f9442d82728fbf0d1c093882c8f8314c44e74243923e090c4b3478d901a163463946f58f1a1fd43e087f10dea1f7a3fac88d1b7e22523f8c7c10fbe204c0b087af125d1f7e6df89b88f832654716899e8f1b253c6df89548d7f40b435f45ad87f216b23c4c9b1131a3ff44eb45418a82263a3b3c96d12ae227449b89bf1c12255c3a4c38b126d1d1e2788b3e8e7726b426e89d28deb204c4b543258136182415ec383047a0d1c15e83248dd715143a54695844e013419c43278a8a1a44193851e8d073b8404d46758bfa026a333c6090135197649a85cf126118ce26f8b2e8c57106c6fc82728c4740f476c44af895e396c25445e7a16e0a8a2ddd091136512b624784ac84871ebc4ca81611119048e1218122857b0c3413982bd04dd0d0e11e82e9068510d62a184348b1b1d2440684dd1081162e0608535081a107a1a1c34304e516066438f8b0bb915061f489b2886b10d428f4505819a07ba1bbc52106ed139e3338c7089c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec5dc81bb00b6000c0718c050186104c600845500b2036c5fb8cd50d4e17a45fa8225038a01ec03b8c0317a603fc00341c586be01545ef84131802016406d8bf701c6301422a805b048a1a8c0f440fb800602a407d813a80ab07145ff80a5015a02ac3a78bf7015218d45c78b210006191432580e3180a2a143b986a30de6169c2218c0307ae0b247f18bd30bb201ac0c78bb301ea015401a821f044a2fbc6e58bf4838b02a405580ad0c6a2e3c0718c05088e071215ac4f70862300a0f4ccd5164104c60c481230261000e0648003038b169c59040038006038c60284431806143c5428e670b7903e61ee8bb281cb0d845e94059971e2c8401c80e3180a115426d80c303c2178c07286b30daa1b8438e8725059e1dcc351805917fe03e423c8709088605ae5e9904d180503e603a80e3180a115403080c30a92317c27b80f90886300c2898bd3031a06e40f4816b05ee1cc207cc0c3015239cc044878b07e101663b986a50dca00e42238e7318e60162064c2b5171d000e00180e3180a30242a78bdf01be09c2001cc090006300415a8b8f05c62f7c06484ff18050326590803901c6301422b8e7701be2fdc59080e3180a115c05684470b522ffc5fa83d70876176406485e30ded0326157806104fa372c1068bef0f72178c06481c503922f4c07c8bb885c70b8c59045a9888e20a41eb8bfe85c706fc0718c0508ae030c05685e30e4a1cb423c8443088e300c5ff853b09ee39d204ec6a705c5000e60480030b52300c1ec809d171e036c307409d9812000c04e8b208c1f2fdc157882917e9178e3538772813b16a4601809d01c6301422b87730d461cac62584f70a7516a60718c0508ae0fdc39286a70b522fdc06d82e3171d16a66858b2087ef038c60280c308f2110c5c780db0b522fda001c0e3180a302422b83f7171e036c06c8bf70b522c845ef80e3180a030c02d87250e421a9c004800319d90fde0718c051812115c061807507ee2ee402e81c90e621c8423c844717fe13242098c0687ef038c6028c0908ae030c05680ab014a0fdc5ef881116422fdc01c8ced0d5a1c9c2d4c7b7181513fe590803901c6301422b909e87ef01d40718c0518120fdc004805b16410fde06186a31a322c821f8cbb318060f760c4818d17a603cc75e40e381c609c21bec1bf037a30241afc68f17f90b8e3b98b20851728c4343424382ee0cba109c2410d05059e114878c822b123428e904681733c4c47a408f813625c44a0838b12b5002e3f8808f0172194c171895906f2048c47781151386002c293809f0bc2279c1af89dc8017059c00589e882cf274c08a89c3131617f471789e68017262c005896f011e228c4e981e5022a270c23b8808826b0a0430b4115801625bc04788a305c6256442f8523022a136c6d1891b048604144e98eff02ba0cbc1be411593160b8c4ac86530a463e944f4808f1146002c4b781151f0213a44e9411585c6256432985231f4a27a44c5808f001625bc451885f04863e044e940b98172387c49e408f826a279c08a898b04260f840474135822a274c09a89e9131611dc10983e1024623bc171816712b1084e09188ef026a27a408a89d305c625644c5821308ee0a2c4f38167889e1cd4042842d02ce270c4d68129020a3bb2145c213022a262c047c13513d2274c171895910be0a2c021808f11350a2e21187348427084c4ee8fb11da1084e08a89d3026a27a44c5847704820b8c4ac821305160a1413a89e710be0fc44e1852502ee0f74110875d0b510fc62168fd50ffa178a145c00b07e225bc734828a87e30b8c4ac85f906f60fda145c115131604d41718959042627a44f389d306f636c41b5836f11de19240bb893d1386338421687f70e69084e171839b12b1059e1718959084610b470989c2826b04544e982e312b21b3c4d6816713ba19442fa81351316270c24885fd1f76279a0b3c2e312b2059c80c837b10be404c33780ad07e1059e08a89d305c6256436789ad0c7e262c76885fd13ce1b4c4e1849118923a842168ff0822b1fc408a879713860e24249800b12de0b8c4ac837b031221641ae885f127a0cb41c882ff04260db41b5901902ba13fc145831d02ce0414297860f0f8513fe4f38c451315084e08a800b12de24f41c88389065a1e5c4e1849305c6062442c835d0c8a1a44297816785fe3b0c18e84fd07a60c6c27f8213008e059a3cbc38905c6256480e8bca822b002c4b7852905c625641bd8115138605dc1d781e1076a14f40334115801625bc4c5879713ba0ebc0f0852905c625641bd887f0ff6194c31f89ad1da212447188f2d09b604142b5811510c21f2a43fc5f32016279a3fdc2e320a625623cbc2e312b20dec32885f920750b8e1718387001625bc49e812311de1e5c3408cab04523dba3cbc00b12de048c47782e3127a0e2c39dc3870bb70b7c1d742e3801625bc49e838b11460b8c451800b12de24f409188ef0f5e05740b089c30a7a135c79d89ac872b0e24348852f0aae0b9e1d5862085c731b44e942df83c217fa005c00b196d0a5614a87971df5002e005839d12b1002e584812311de002c45182e30bf224f4183837f196205844e1907d1e1626b2005c7f105c607ec173838900162fa416f8cab0452421c77087fa85cf07ec42f839513d22fa41cf83a10d820b9a1cac2e30bf20dfc328903b13a6) (q (ReplayFast.packedGroup 6 0x33405840e5808a2e3c0cf8bdf033a2f4c0dc8189000e03942088b210a9203340f586e10dc61a9c0788cd117dd03c6542829905260a7c5fb8bf507fe1e4a072cb21008a2e3c0cf8bdf033a2f4c0dc80070a92062460280d51a39036620b8c068193070436486d10e62325c6eb82ad07260d541d38bfc816307ac06c86e0808b06240c240098de21ada003c0070012117c00180c904e1002602280090282301a004c0e5171e02c402280f1000e002426d841d08c203945c78dcf03522a140d340f181e2048c28440e580122c845ff87ad180501165dc8c0301ca011460340e5800e1054600805d09a60394604412788c600fc00c805d000603340dd8f97196a1a8c36887310d1e0ab45fe80c1071a07646eb8bd281cb001c2318415180211640048bff164200fc03d8003009a1a8c3478bfd02962f7c1228bf70193189c2454045981600645dc8009000e02c426d84c9181201140ac8593024618542c740459642136c601800917fe06240228b8f033e0562026c06f1641002600384170822301c6008009099a2ee2004c007027a10446008417180e13143118c08800f0134004841f180a03945ff80070012301c2a88bdf019230240e9800308da29346864007800e04f45dc80c91812001c0e980e517fe00246038003099a30041ea8d23181600645264007980a2f7c06a80c9181203945ff80091642049c0b58b8f0ee604c40ac86ad03ba1c9c1ee8c0308a6001a0b5c0031a59049e5908c0517be032460480e517fe06240988127171d04c606a87730d4a1aa435886e31bb61c240b5412783122c840048c07180a06745e981b91a3d03260048c07180a03240c48b21024e04c45ef4127824e04f45dc4131837e347a093c00901ff132460340c98012301c0648bdf027a13245dc40c980120fd40728bff016203c406440f996421a9c85240e587c21084004cc050006136c0a5814117be2c845dc80e51802104c5ff8c0b214a006435186ab0e361c0407f8c0901422f4c0048bf70c36332c07c40ffa14a1ab439386a90dc603542a7845709a2333c0c480de814311b412981d9180608942a34009a14a1a9437286a30d92006401f8c010376016c06a8a8500ee03bc64b8663014200243988453180603dc1ec80ff0d2e083401a8053023a2fbc06f83ee81ff0f3426a40a1a14a1a8c3648c970d5a1c9c35486e3007e06ec00182ad014203fc5fe81ef0a9e30242368b1a81ff0e3c3d48f97031a0a445c740e582962f7c0a08bb903762c8402d8c0501aa115426984cf1812302c00c80e517a601dc07a86b30daa1aec07f8bf7014a2e3c0c690611bb613f207fc003056603e62b78bfc81eb340c59040e598162c8412981d91806340c00c800311420ab4071c4710181037e001844701b734b45c740d98d4e32d2064c12306e502c627680b1083e13b433c8121024e302c0588105000603246fb83f90ebe34b46258023108639bc46140c989da02c42108121024e302c27680b1180a000c25884b307e635945c7882f16421dcc354870d0032301c2508003081a0324604854b09ca12fc5b189288193188c0e9866c8163000c74784650915029614c826e813b0ea459080d100ee2a1404e83b307762ff45fb82b310a9027614e829717ee3afc5fa40898f522c2a02ac74304e1013600c8c0a808305145dc403988ae1e1c6044007888611e2001c0c9000e30240268bdf01c630142a784570186015423c87230d62000c04480391641000e0208bb3009a2f7c00180a903120634072405581c63014223805517fd01060718c05000e30240268bdf0a9e115c0618041032203e45ff80550d6a022202ac00301c63014056844300a9013602686b3015202ac0568635171e2c8400180e3180a353439b8bff00ab39d4601404d815202ac0568635013a2e3a001c05501622f4c0268b8f031a063c5ef8bb301be000c02982688007000c02a80b117a601345c7818f176603d400384d70261013600380030c9602c428c86850d02135c28f8bd300aa062405280d917be062c5d980f5009a1424191830b0ef20c3421b81f4816301540c480e3180a001c6048457000602a407f80b102fe2ff41b481cb17ea07145c780db01b22c845fb8bdf0f26153c1d586e30a0907160018055031203fc054817f06d22fd403c80b117fa1ea40038c0903962c840718c05000e302422b803910a9015602a8b8f030b01ac59040fb9b922ee207cc4470d6a346a034c72b0a7501560718c05000e302400180c301b603645908bf717be016c2a78055030a2ff41e183ab056607b436e800f1aa61ef202ac0e3180a001c60480d917be153c0618bb909a21b8435381e8800f000c0718c05018601545ef81c5000e2ffc59085ab007e1a8c35286a90da21ac4371821f17a603e468d806903d62e3c2a480db18be2fdc27b83ab02d22ff407780fa81f303e4064421f800e2ffc0718055164216ac351871b043e000c60280a901fe060475b82b481f3001c5ff80e300aa2c842d586a30e36087c5ef8003180a02a40c680f917a6300c07f8181044b13dc218421f8312001c5ff80e3180a2c8469b80c8800f001c59041c5837a06ec5fe80fb830a2ee2003c05517be038c60280a901f62ee40dd8007180e15440f486a90d5a1b8c3938ee7038a300c06480f9832203e20e2c0e3180a114c1fb40598f3a2f4a003c05517be) (ReplayFast.packedGroup 6 0x1840038bb30006105c6028b211816035401d8ced003203d435186d50d9215bc5fe81bd0fb62fd400b81d903ba2f4c5dc80eb03162ebc7cb8c35026d00e60098c03003e300422c806100f6001c5d9800317fe00e42318b211816033465a80190d460df439882ad018207640ee8bd31772062c0934039803e106a010c0190006186c5838bf6803f004c601807b000e2ecc2098bff00920f2c20a8c0501aa114c2208b21181601148528e990a921a8c356859b0da21c6c3938bef0142092c5e98bf7051e03ac0dc8baf199a0b6413b8bf48027007c5c780130265007e0098bdf009e2ffc0038bb30006008460280d5003e02f42288469181200e40df854f03d606240c5809117a62c8400d90a50082060200fc01f00262f7c0038bb3009a30046258e6d09ee2f4c02ac79d164101365908021180a013c5ff801f0a5e004c5ef80071766108c85286a30da201342a4825317a603ac0dc818b185e05a2026c021180a013c5ff90a50d521b8c22a8061003e004c5ef80d50106001c5d9800301620304156804d17a6144c256843c809b01dc0dc818b0ddd007e0098bdf0042301406a804f17fe000c6048457037e153c01c81eb03120244590801f214a10e4020c6a309ee01a201cc04f17fe03e4370402180262f7c010841501e1004e0108003150a004c5c7803908be159c24580410176117c041862505b6068c7b4843a8083008401c845f082a3004041800304aa33f460484d3177100e60278bff0042020c0018c051642016c06890a50d461b4402680411802119c1ec8145177200e406082550fd606dc0e88c0917a637f45fe845706ca1ea41c985ed02da13dc21f40398106008460280411802119c0a28bb9009e2ffc59090a50d4e02ec6028b2101a2016c001805517fa071c138803905761f6c5fa40418042010422a8021009e2ffc59090a50d4e034402d800309a630242b0825304aa2f4c156807703821aea026c007176603a40204013800e2ecc0098bd3031e0612009c021028a2ee40098c09009a01742698c0080bb1054010404d804205145dc8013181207240038bb300ba01d40278bff0092000c60280cb09a6115c60084670fd60ab463e804c809f00840038bb3009e2e3c2098c01030a06440c78bdf17a605145dc84d300263022027c051000602442358e750a4a000c028809107ae052c21d4021804230240628b8f0846029406d4021800e2ecc0108bff009211a407f8bd3018a2e3c0018093003e013c21c8fe316422fbc27b85d90f3a2f7c12a82ad05062fd4108827d0dee1a9c0528cec812700845ff8469000e2ecc07f8bd301d603145c78c07000602440c48d0f0d861b440728bdf034a052c21e84f702d2024c3628b2081cb001c5d98c0701fe2f4c0758d0f0d8e06e41fe8c0501ee0774072414b870e2a1404f402181fe03145c78083000e000c0108eb91aca09fc0e984ac81ff301c0a58c090a2605645dc84cd01fd05660a58c09018a2e3c824873e8297052c60284231642034406d414b818a2e3c2118003150a117c0ac8c09029614340b5818901222c8406d801f019e033421d8bf717be17cc1dd829b0aca3bca0b5c14b0a2a000c0628b8f02b23024603816b0e96073439e8bdf1642103c5ff416b829614340038da3000603145c7845f180e2ecc0b580910e7a0b8400d801f17fe0a340bf843b094e22341bc85f31e4d05ae00180c5171e0564604842303362f7c59080cd01b5052e00181591812301c625814a82b3020c28981d9095a3e32099cbdf01f7001c5d98191030903de3708132818b2c843b980f70846031460480fb180206140c4873f02b22ee207dc423018a302459083d901f505662698c090a263adc0188888818b2c8406280da814b2c8406780a517ed036e601815902d6036c210416b88d6300a06dc1591cea13dc5908c07180a001c5d9803b19da13245dc80590d5a1c9c2a58457083e036c6054059800e2ecc0e781d500b22f7a0accc0702b213245dc845f0006122c6038007098a30047ab815b0106000c3008cfc82b3301c041800717662c8400184c9177213146008f571896321427b8dc917a61e7430581f717bd052e2628c008283104460040fb8ee60b2407bcbd30d4a1ac40038bb3031e0ca2078cb21028230040038bb3019a052c35486e301e206240c88b8f0b6a144c60484d301f503c622f800302b2122c313837d01e22fdc3df80df01ed05662a4855f03d606fc604414b800e1b7c5d94141800e2ecc590803b019a20c459080cd000e2ecc5e981b90316108c0f58c310f3904ce0dc800301e21efa07fcc4b180103c616082cd17ee037c5fe40e583c2001c78040df81a633c206dc01900061edc1528bf68163001c5d981dd03a607645dc8bdf17a6062c2684045a14a1a6c3e9400781e2000c02280071a5a2e3c35486e301622ee42a4813d17be1c246e48bd2816304cc06d80b102b1036e0728bff008a001c00180ff1812158c60280df1642169c06d40ff816203fa078cb21008a03c2098c03f204103de0eb8bfc81cb02c4603800701ca300407b8c05098a30242b1862281ef03940588473083d03c63b9816b171d039659080e508223012072c0e5171e03c42d384431806020c1ea87c504dd03c654280f681cb000c0228d2c816313c4003404581ca2ffc0228b8f033e2f7c0ce8bd30372001c0c485491642))) (q (q (ReplayFast.packedGroup 6 0xefc1004095812a31d400940db81b6009a0b4c8e9119e400c25741679ed6018a0acc0330be616440b34081810205620b3c28702b1056e01a876f211505663f785ee8257239473c8e7d0255038e0e980e282af017c7884155995623ea0a5c8ab021a21e20a0c7430f9104ee1508efd04d904ce29585570aa6078426d81b511ca049e04284ba8227423444e41018b76425484c40ff8ba2002a07dc5f71de103e6655809081ef32c40c58cba81eb11dc1ca83ac809305dc02440f1870e027a075ce411e5e321c30e848f09261c3a072cf73193d037e1d68cab059e08a433b82a281b714ac24b8e13172605dc1eb832f1fc503660de80de81ab0fe411d40d3870e1ffa065c52b0ab5032632d832c818b00c447a40b7840607ca058c5f51f362ec42df40a7a12e3b82052c2e90b8e0904135406380c63a1c47040638cce236c32c80a511be17f403140a58cce3b1446d40a1990e1874220859c813b194474a40938f460ec44b9409191f2024c61d80908127024c26d809d1cc6255204ec0b711f1024e049809d1602254a04ec09101261e9c1ab84be812718cc048ce8712a902267b9868280d301a4309853d0c120ddc21981d71702185429a8af90ad901a60538b810a7a148403486910c86145c6e68c85039a081c25680890ace2d6a044c53d0a423b92034cb810a420b34345874680cb0dfc04f405d89c61f9a02cc8011add01563e88320809f1f5c459404d8d0e18fc1b54049835a0dc2022c9430b9624da01cc2410ad100c638f8b050ef6149c01888e7097e156c1f08357025e008c73040318cb60fe411e86708053020404185f30bdd0086858849e803f0c9c19240139d0e048c4628915003e008430489990026265c7b985688027267c43b80128043007c2ec899f122a048c462894900522584712838b195600841d783ad132e034c61a85d104563272014c9490246231448a899f10ee265c010ce2502ce32aa00fc99f0046389448a401b8d821d046d240138026267400d85cd1d0e267a00dc4fb04522ca42fb837905da2fb44cd401392c224542e584fb045a08ac1148f2f0aea1fa43f682ff0cc23b0c70f83cd01da1a6437b801312920e2c68883ad075e0cfc169818b1f6d004e36d835504f63f244cd8c9f059e187a003c5250485000e00f8bdf0042000c5ff801b082230140098c0308862e3c38a83d500a22c840038bb30076034467686a5191606243898bd301d604442509085080100865908007176600ec00d800317fe104460280d119da1ab439380131806114c6058029180e007c5ef847908f6152c60481d30041000e0038bb3164200ec3d08007176600a460384a71642004c60183cb0076302c1628bef003e2f7c00186e519160fb42228b8f05c206240cd804d1a1d00a60038bb3164200ec00d801f17be004c601807b000610542098c0518162ffc06890a5008a110400c83cb1d321a8c356859b0e361c9c5f78431049613dc5fb828f18ca11bc0068c0917fa14cc044401b803e2f7c01c8c01000e00a40188c07098a302402a8049180a1c1c6d186790412007c5ef81cf000e2ecc001813b1b92006c5e9818f01222e3a024cc010062301c01c801f17be00a45908007176600ec0e784c10996004c60183cf08b2018403d80d1009233b426e86a30d4a1c446458edf0276039c349804f022501566008031180e13146048029003e2f7c0098c0308b215242b18c051642012600f8bdf0026300c0038bb3007603440228ced17fe1ab4393847908861c545c74031803e2f7c0a280388053007c5ef8039028a001c014801b02ad00a66008c07098a3024024801f17be00e40e78013000e39ac09d8dc9202200bc014803101ce019402a85250a39015660384c5181213042658b21000e2ecc01d801318060f3c030801f17be01ec3838679180a00240688ced0d461c443498edf009f15ec18186368093007c8508bde80732c8401c8bb91802134c2668c09180e007c5ef856103a6001c5d9803b0026300c6008049180a034467686a30e361e2c27b8fb88093007c5ef856103a6000c231848b16ca302a01ccbb90026300c600801f17be000c5428039180a01245ff8445171e01f42698c0908c6158c2c9848b18a20d8c1724049977200e46028c01099a036201cc0131806007c5ef844308822e3c5ff80510e2a1c4c0c481a517a600e40688b20807307040038bb30026300c600845900c2007c5ef807b09a630240e98b21007633b404e80c90d45007e00f803917fd007e0098c03003e0124602854f008a2c8201cc04901f62e3c00f8c050a9e03540df800301ea1b8401c81ea8093007c0df80131806001c5d9805517fe012402c804f082a2c8460080cd19da1a9c450404f8026300c02a8bff003e001c5d98c0700ba2f4c6e4804e80bb03ac0c584f91a1e3acc3b6405996420ab400f80691802134c5dc805d00b2302c5fb8019012d01a6001841508c2301c60584c900322ee406080598026300c0ea8bc100b1017600182b3055e2ff45fa80811989015602a8bd300fe01740ea8b210026300c00f80071766000c02d803b019a33b43518101055a1194060405d803e2ee4269814080ab007c0098c03000e2ecc27c8054809f001c0f08154803f007c0f0800702b501360758bd28083332c12286fa803f007c60440398312359200fc0390026300c00f8c0108b2) (ReplayFast.packedGroup 6 0x3ff4117cf231139088e33289a712f21994334800b136611dc11141e98c8a07a2112c08918cd087e33290470112087c48f892f124e244c29884a907c20fa449b875f1892250210fc6570cca19a400581ff208e3cc410f8665011219041128995134e25e42988e391366090482742258046087c0ff82ff0cca411c334800b0112195c2988225130e08bc2fe8e3913c508be10a8636844b19940ff821f05fe411c04482250cca19a4005822f0bea39044c6880313d508be3208f38844b199482380890a6d087e0ff86650cd2002c4dc8fef0aea15e44e789d70cca26e400980891fbe1d7a10ac5750af227820ffc6650246018c4678203200a23a20f4c68b1b0505ce0b98dbe81d73c6c44a40898cca07fc0f480890cd2002c41b82030686172c0918009057a0bfc2c682150382004c6dd8229045a03ac00f85f3043e139c7b7838b18da021a10fc6410c8a327c144822f1072216a10ac66503fe022410183430cd2002c41b8f2f0cca022410183430246002415e82ff0cd2002c32b84a31b7907a633481e8840f3f9401140898cca048c004809511d602245ac41ff8cea1994091800903fe224c17f865704060d0c2fe801f202e0c6c11484c305da0d02101c641211107fe332864103fe42244e741ff80261994247892f0cd2002c0918f29001107de1df834683eb205443941f38d42204a0f7cb590ce507b630481e9996e0d34174839f0e2d07565b5867083a3197c40d41cd80ba02c20e3c6051fee19ba02ec3790bf2017484486490c82414430281c70d220e9408187411b4a037478141c786f222a40e340f981f2018a0e3c8610a8d07163e68799176107060e081c51202048c04488b6838b3a1c4b38963038a25942e88e251201071633a81c19d0e259a0dcc1bd0566036437180a282af3cdc6334007800e055a020c007008106d6003825a801f001c00741ad800e21520d4c0070e09069e00386b8834b001c66641a3800e352a0cec0070d39066600386968147001c0514195800e1cc200ac0070029056600386988257001c6404117831608d2076c161083235fa011c02301da006c74389c6803717f42fb802301da006c74389bf104a04ac2db89c5024625ec1768629090e19bc0db89b911ae207c0ca82290d9e223c0d18969033a321c7158c6d0566109c13a811705420a8c0cc8d6502b1068e0d1837f11b906564128629090e19bc23985b70c06002c0ca8951024632ac46b41958cbe26e42bb812311ae1b3c44781a312d2321c71585a11d6207942228557032a13146368ce10dda16e20d1c8991d1506764dc8f7712d104ae3018b2b1372265426e90008037006c74388248037181c3028573003604ac2fe80b0825702a41d2817881db03b432d809b0c1217f44e08cb3137903b634182290246026c2fe88d519c22492011c0ed042603b40d1802281db3a1c076812b0d9a25420cbc55703c218841678e8a8257065c6558229105900c61ce8031052903b6743819701da0674114812b12a20c0418e819d045225a409589511e0a26fc2f9860900163cbc1f081591ede249a0acc1050d0a021c0868faf132904ae78289bf0c12327c16e815904be182400585cb12f60a244128f2f0b120f844ca84ed0256089a076ce87032e0674743819712d203b44a8892706020c74082838b1c061ebc0f080f702ba223c043827f0d02037a076ce87138a065c0d289bf045a15dc1aa892705fe387c0d385dd138a387c17f81a5137e08ac116857719ca001c40f862d01da0f4434c86f71c56085413d82b70679069e2e58e571caa390430e84a50e1d069600389c5103e16543ca800b1f92395449382ff19c2387c7208047042208c407683d11a89068e2e88fa6833b3384493419b89da16b2011c19b0046173c30489ba83373894490419782463a1c46b81971d0e048c46b865b02463a1c33888d6832f048c01185cf0c12234a0c8c3790ab9063e2478dad1d3506160e7879e830318642d785fb0046175a05bc4630fbd01ee03489ce80ef0f847964031873a0e040ff8289108a02341b781d90959005e78588351e11001e03b80170f36001c4548c750f1d005e00b85fd000e01ec1ae8ee90246211c044803080f7182400b407780ee196c0034077800e19c401185cf0c120d7203ac5070499005e04d8007800e13d47318007831e005c3e780070eb201dc03a81971ae2041441f8e4f1016366c0c240079d0e01ec0c08007016e21a20c0ce87031d02de743819a80f73a1c3d98e87024620643c0407986de0e8c060407385120dbc1d284ac802f005c72181850a0201cc1ba80b680e701cc00b807700f61a1c5938527104635ac40540738cf6194c33f880b00e61d6400b807700f601d46cd8d6b0f02208c32a8b2680e7005c039807700f206440918781033621a4819863b030220e42f982890731066e0cd8d79109d066e03b807b00f2138c3188822832317ac00b418f9b1a208a00bc18f002e066c0c888228337048c039835103221da43e388190f49064603d8c30831f005c03b807b1b16203a0c2c1230f0106066bf87b2802f048c63d8781002e02de40c87b2802f048c1ba839d0a2206043ac817717261bac1b78017016e1b2a0c0c78100ee01d4280907d1b36202a069c6470936125c24c81591056034c01a417f81be018a04ac09502db026c25f816b870e415c1ab4095812a)) (q (ReplayFast.packedGroup 6 0x19fc33d80eb082a283c57180970516000c555813f1496098c54980cf1d762b14264868f15c9025e0758a0f159a00fc0018aab019e10545718ced0d521c3435286b1094e1184035863b0cf6025c6428adb1aba286c06e8293091617bc2a4809b09c9025e33f80030cf60fec20a8ae3159a04145078aab019e102c09b86c5012e292c0a984c901c22b940e98a4c812f050c6e4809714e104de33f80030cf60fec07387c481d701ac33e867f0cf6283c20e814d051603ac0a38a4a81d72b540758263152503ae0018aab019e410c35184d315ca1b240748d4f0d1e2b1205fc63b0c723f9a035c0bf000619fc33d89ff155e015c07584111562105c09b85af08ca0b2c30b806b09de355c153406b956e27fc31d86530cf619542f78293142e133451e806b030a06240f94137955e1044558800315361944329862f07ae2acc76f871901df1ab468540eb800609c2061c2b10faa357a05fc00304e202fc232863b0cf60b2c061829301de17bc075861681df0f843b884f10839030e165821b017e03bc1f080030c7e19fc329867b07f60a9c6ab81c3011210742d780c709b62aec3df80c30006193c329853510520f1c54d89ff1562285c6b0803f0d461a9435587110d621cbc204808b0baa175c22e8e39034103be12f80eb8b5e000c54d89ff15622acc01f8728817f000c13882331bb1000e05f800300322aea05fc0030cf619fc1338406815b2d641a140978316296a001c00308de194c044800308d6000c23880bf09b6000c05680bd0cfa18f428b809708360f8430986050c9e002c3299047004604dc07780eb1cad04de57280eb89521dda05fc003017a11bc04b841e815b02f405680bf08fe13c42c586bf117d000e001867d0971000e001885a81773aec5124003815202ec174867d0c7a000c1328267026e1d0c69c81df03ae146407580230ca6022432a864f074a0e2433e867f0a62018c009892f01223cd43318f3b112a1fe4082809917b903be328864f0f8103ae0ef81d714de29245068ae5152229f452c80cd19aa00f410780ef0d4a338c0d1869f06660cec24a80ea8273194c04441378ca2194c0ea86390c7e19fc327865302821a440ee886103b215148238137027227dc51a8a5d0f7629ca09cc1ad13e227cc09c89f8835b00f403786a3192a06b45258a370572083c7678d4304ae054452185af0b36343452041ad807a01bc3518c9504b2297c5498a4f019a338c0a8859906610546328864f12ae0e2c4b6413794022b145328a3f14a62a1c53c80cd19aa00f410786a519c61a7c199833b01d7161411840038c7205040db82e90c7218fc33f864f0ca603ac0a880890d22077443081d913fe298c55a8aad147a29440668cd51d7603bc35180030d9209843a2813714ee2ac401e8455035a0e4c1c7894482a32aec4ff8a63155a033477581dd0c46054451e84db082a105c0828ebb15622abc00184cf0792098453b84ab058903ae05480bb1a72077c12780eb082a28f455c84d3156103ae0ef81d70c9e194c32a89ff14c628f455c8a51156a033466a854f0d461aa403180130d9208d464b81891e3e03aa050c577014106763ca85c70fb2002a0b9c57903a1052e0a580891d0e26c20a5c123025e0224743817313ad022604d8089033a052a0eac09503a9067604d807386f607bc41982eb033a226c0418072833b07bc41982eb00fe06720f7c37b00fa0234039819d82de12b20a5c14b012a06740eac65b03dd067634182010452052c091863319561bc20a5c06d02960e1c702809b0a5218420a5c09b011317f410981230cd6026c30480890296040418c8f1b2161052e25f81d48113084c25f812301361824455891702961974799406d80da3c84044406d824619940368641033a4224474419d80da048c33288c30cd2002c0ce80890b2a17f4010858880db01b404484df1aee01b60ce806d1dc20904036c19d0bfa1994334800b011201b449b89430b961624489406d811201b403480230cca411c334800b033a195c31c812305fe07fc1018f0b031e2272101c58907d2172c796818f017107fe7988986833b026c0ce806d00d2199482386690246195c0ff88e911ae04bc80588c283ff026c005821503fe3b0c49b41ff8136002c7988069013607fa0cec06d0cca0224091819d09e604bc17f84c71e1622920cec66500da01a482386690016195c0348203033a15e4761420380d2048c46b8fe5118507fe279819d924e3f944894089840601b403481230cca19a432b80890016411c467891f1e62269a0c7c52901e1022604d86570ce219a433285fd020101b603680891aed01b6332864100da247c49789131ffa422449b406d8cca022403680131302063c7ac89ce831f01b43328669001607fc009848f1d3a275c2f886410b4a0f84112406d843e1994334864300da063c406819d045217dc176860704da0cac619825f01521bac3a6419d99c207fa0c7c06d011219040c7819d04461994334800b091e07fc17f822507d239044c642238bfa01b20cec66503fe01b417f86690bfa123c0058e4113c101b60ff821f0112080c111848f0cca0bfc334800b0cae08ec11e806d1eb2278a036c48f05fe13dc7fe884b12ae12a46398ffb0c6e3c641f583e3020a04242bd889d033a149436b806d0eda1ebc4b6423d9b7a261a11dc6650d1a08ec1a588868477) (ReplayFast.packedGroup 6 0x27f401e8a83215a334c354870d0d46193c32986550272013405c804f00d6223454d834d0ea2025c23a8c6d0722001a04bc0030ca6004c272809680d7001400189fd007a2a0c03586530caa193c0278003215a334c35486e30cfa2a6c1a68751075a3aec1c88a3b0762051c0a181eb0ae20434031409789e22a9a035c64f0caa194c002800313fa00f454190ad09ba2a9c54d8147069a28ec3a88ebb07590186328864f0ca6429c4d3404d827200140018aa513fa00f454190ad09c20f14327818919a61aa4371804d12d624bc1d6839103d60ec2026c0031536062401d8cd30d4a322c0268a3b1d7603a408884dd154e053c53083ad1f2d0136001814702862a9c2a88a60807b00f461980030cfe19ec151821b057e00f60268a0f00060014030804d0b5e19fc33d8adf0b8a2b5420d8abb04c60aac53f84ef007a357c56d8cef19bd0186026800315550136001806113fa001455280d10b5e19fc33d85c51542106c035826314ea00f46b1804d154501ae0018a9b00c316bc0028061012e186c2e28ab5000a2b3c20d8003215a19fc33d826300d600f46b1804d15ad025e2d78061000a025c2eb85d3015712fc2708094812f1c2c077406b94f6098c55a4061800a282430d85af0ca601840448a0b000a282430d80030ca219fc327867b0bae278c399871113fe098c0358413055628142778edf140d018600c80050cfa193c32984db083e103441b8849090a097406040578b9603fa029c4a71975013627782aa800b0014001867f0cf6013402b846500a60aac15180dd00c101ae4fb859b1405018631c863f0cfe1a4430481031df9015e02680530c12000c33f804d08c6001431f867b05560a8c46e80dd018e0b0a029c005000619fc33d8b66809b0014014404581c21d5a01acae50992292a014c00304d90016001863b0c7219ec035800500ae10441a482630b9204e401a80290bde0a0c0228ad515b6283c5558a9300c2116406782b1009a1a44562859314e206f41d5812a809b01ac00282630c7218ec02b84110b9204e401a8029069219ec2f78283008a283c1498a1b1526000c55582b115aa2b6c22c868f05e62b9453881bf0b850116149846507c21ddc32a86510c9e008433e867f1ec23bb444b8112806b0014208806b04c6193c31c863b0b9204e400584650c7e19fc30b82cd202600d402685b3008a2afa026c00500d6098c31c863b0822172432780350272002c31f867f08ca185c80982cd150e01161a680e2806b01ac00282630c7218ec20885c908ca185c16686910c7e19fc80980ab141e2b1424580031556033c02b841115aa0d2456d845900c219fc33d8563038a29c40c481b8800b194c044806b017e014c00280970ca218ec31c864f0caa013420a8147029e172401087770016043402280351ddd0136035834d00a60e240028105012e19f4328863f0cfe193c329867b016e04040e0891f0716253c063804d01d60db205bc097083a11840358053000a041400c82290ca2193c32a80d9016e002c02280f399c20082075c79f20550116328864f0089038e328864f10ae172c0a88936816f0e2433e86390cfe185434887390f0a037405b81ae81b30364114864f0ca619540278ce110e503661a68389003219f433f864f0ca619ec32a8189021a1d4402790a710f60e2c45a804d0c1218544369015029502fe131806a80a701ac1318005012e00640358053017e050c0a380030cfa19fc6e48ff501b22a7455e8ac114ca294c067818b076d03666e4867d0c9e194c0ed82cd198a0e0c06e81851426082205fc143028e006433e867f0c9e194c4fa8a011416076c6e482cd1fea27cc1c1818b0411014e002809700a6041400c8a89146e2a1c05f8777094e2a3c20a8a8b09a61a3c54840bf8c7618e40754053800a041404b80190c7618e405f8a3f01d6000c51d82b113e200ec51f864f00a6105452185b31a86002c06182171c1502fe0028097003201ac00186510c9e195406c8a9d14022af468586a3192a038c0108777094e2b0420a814f017e0324339800a81c7041431d86390b5e17243578415152a2b040a982c7099203840718ac281b300140828097003218ec31c80d901d7172420a8b2c81b3001404b806b0ca2193c329865500421ddc0298415029e02fc044800a817f16cc2d88a05158e29a42528cc104a1014e0828019083a054c23080e1001900d60018035147629843dd8a82806b033c68586a90dc603645198ebb14bd001604b80050c9e194432a8f0d004100160358003017e10542058263000a04fc0a4803513fa2a9c51d8a611506033475d8a9d0d1e1324554403580d602fc20a840b04c600140a4813f006a282c4f880530d1e1324506405393ea27e44f880030cfe193c3298a0107821d4c19a81c109be242a01ac06b012e02fc20a840b04c600140a4813f00a616bc00c82290c7e033c68586a30d5632543808137028208741638293006a03cc0c280eb0d1e0bba075c67d0c9e194c32a80ea830b29b442e8a19031a295a0a0c0cf000619fc33d82a7152e2a0451c80dd1d762a542b784c9153104de00c80030cfa19fc32786530cf6195413a82af0d5e0a9c16a8a8f14be03741d58a870ade03ae2b58321001100162d7800313de288c5138a1f1ac21a8c3528c950d621abc510800314460a4c0028d5d105228aa04bc06b0cfa)))) (q (q (ReplayFast.packedGroup 6 0xd60028001000e120c3ba84870bfa1fd47f540298d1e0012008c001000642cc00281d9000201fc243866e801f0004001867f0cf6180c15f8c3304360a8a006c003002227f400280010c3219ec314800f0d1e27c4500874513f209c434a86ff199627d40e9879f029200344fd4011800a000430c80030cf600a400384110d1e004455e8a9f14822b3406780191d76334c54486ab05961c044388ccb14cd00460148003006a28ec002868f153a00fc03786a30d9232543a28a831a9e004407e4035807e001434780cf19da1aac00387450e02000424380050c3200ec5498a870032332c01a8a5e807700fc000861915e100d60e9866e8053000400190b3001f00140ee80010cfa18f42438483038d00366a089ee800b00a4007805b000e000430c8003090e001420a8417001a2aa45658ad315ca00fc1e48d610d4a1aac380872f030200d4524814d029e28bc53780e904a2332c0cc8ac30cc6133c1068309059a097c10c8a90806b000c554803b1586332c0a28a6e801b105430c8147029a053c00680cf006a342c00c86a90d561c043978181007a290c5148a6919962afc16686c103ae045c52a403d9a161a9c067805b08ba222c2698a37146606fc2f48c33147100d601a8ad4801b000c55084d31475001631c8691000a403c0028001000e121c0068ad515ca00ec01ac4d3149500360028007000212042438019198a003416686c103ae00d45238ae109a62b4201ac005083a0004003867d0ca2194c680848308e619fc327865503ee054c1b98fcb036100160078007000210440028eeb006a290456584c9159100d601e803515c500f600182cd00321b040db81d7007a2aa451d84c9154d00f633e863d0a32312c01f8d610d561cbc0c0803d15c22b6422d81b50e8a2a3a01ec653090619f4328864f0caa02b400481f707d2165c04a80c9123e045476140058002000c0038411090e00a40078619007600145548acb1586358435587011996050c537403b9c023312002c0010c32001c0078029090e120c002803b0286299201dc0010c32001c0078029090e120c002803b005200f40a18a70807b003c0008003005200f40a18a60807b00fc0e580cf056635840d286ab08b61cbc0c08143190a29aa01dc4110286299a002c411000603340028acd153e00646628cd3157a3b1c3554005800600145538ae30032358466286ab1d8e2b02002c0030cfa19fc329867b0caa1534098840f0026018c354810d0dc6001409f8a2307560a2c5128019198900a6007800700021864001802915362ae401d8a63090e00f40208411155e2aec09880190d5633143808ccb1559010655b8ab9098a2ac201ec48700062a6c02d8619082a2aec558801908ba33140208aac8077000400380290076073c070867d0cfe120c105813d1f7e19ba01dc0030cfe19ec1de88b9090201140fd83b880532ae451e80070992134c55b84151561003e506800f13e200a42648a0a8053283400789f1000e10542698a04801f27fc50680070cfa194c0a38143027e282c4fa856b13de153400984c5094e28142088a02800f000400190b2800b06fc28240018006001401e80070002016c856804f009a334c351802903c2053c0a1803b05a20184035805f148a003c524405f800642b4264805f152101ae56e8a4715c2115c0e4819480c3001401e8001009a00a40a78143007601ac00190ad027201840388a8f148e3aec3478ac080e3194c0f080030c9e0af470184e7193e01cc23e883280c3001401e8001009a00a40a4814300d6000c09c80711c7e074c329867f0cf6022c23886150f0a18d4030814b202a0a9a045c005009a00a40a786be80d701340148143029e0524000803d000a194c45f8071011201aa038c003215a287c50e868f017501ae003804f000a00f4000804d005207840a7814300761524035861b000642b466986a90e1a2b8c272800509c201340308007009e00f4000802903c2050c01d806b0c36129c01e80031832168a035c003215a2a34522805f9d760eba01dc04d0052053c0a4834d000a193c3298655038200ec5168add09ba137c3a884e112d500ee026834d0006013c003803d0c363064328864f0caa04e44b684fb117500a6001803d04da04e4002805f005208a432986510c9e195419080708053001402f804f0002001c01e865300520224114803b0c9e1944045806b19c224da045c6530ca2193c32a8071919e018c26e816880d736ec27d861b151a3384061405f8cfa33ea027c005009e017a007c00f075d017e3278651128602ac49a404f800600f460c864f0caa3384062404d800600f413840018002013c026400180020014210404f829e27fa026c04d000a282401e89f900be001c15889f503522834000800304e210841a6814713e21a3c5008753066a2422026c007000a01345044001800a28240038001009b186c5074001805201344f680051412194432982330002110c68087b9140d000633f80030cf601340028a09000e035c4f6803d13f20ac416b86fd0d620a9c381808b08a6000450385af1aad01365078005141213bc5038029000e00f44fc82b101ae1944329861b05ae1bfc3178cad07aa28142d98ede805300f40144007800e001400189fd007a2a0c0018aa5215a2a6c0a6813f02922a9c51d8a611d7606ec1d68070800f000c5118005154a) (q (ReplayFast.packedGroup 6 0x16001800512e2112c0018123025e007c452814b000a25c4435837f12820bfc65b820507120e7c1ce83a10182256c1ad815d02c223c401140058006048c097801f114a25040028f1b136100160018123025e250417f804d003e229403589d703ca198c002803b13d601ec6fb80230a62015203dc003024604bc02682ff0cc6001401d89eb003e2294432802500f3198c0f282ff19c231b418e822b045a0e241c8838f020e0ec416782d3000e0a1403c82f9004501e62498809186218dc23a83d3034d0016001801f114a07942918023131a124c29884d913d607340128dbd000901ae001894100f2009433180690046124c00f8527024604bc17f804d10d60c746de81050016184c274885300d6060c735882080f3149c02685f90069015626c898c809b000c02689d70006007c45280690046256c0b087af12810136001801f114a07944ad8e031281007e001804d12e2048c097801f011e0152026c003009a275c4c68c6b13d611dc17883c4809b000c2948123025e007c4ad8249070e25c404785da803f013400f85290076131c03d401f8006013400f807b1f8601b44c689d713d611dc03c89711f6a14bc0cb40798006007c091812f009a008c4eb807b1f8626c4248806d0bf226344f5847706f621941ca89411c3e33841d780f50212043c11481e303ce0b3c16882ab0f2a02140058d73198215ec483401f80062634026802300ba1b3c01289b107d2124400f84a8809b000c292803b13d6000c4a0852502ee0dec091812f009a3e740d9404d800621ac034837b009a14940bd822100f207844c689d7033e036c00f8ffa80f314940bb837b076a06c40ad808d052e10d403c407b8006009403d800313d6275c4c6847700460dec03f8531024204ca03fc0030f1101ee0018123025e27ac4a0802510d614a44c68e1f020a01ec03f861300ae002c2c48f2f1e5215644d8407f8a520dec03f83a50746205a03fc845086604d203dc0030046048c09782ff06f621ac297853f0cc6124c6378dbd02ba002c30a811e80b30e1c0ae81b304fe02140f08d7309f2136202ac00312b60ebc0f0838701be1a042ff400380f601541468241000608a4091805902aa22aa03dc05506f2026c2f982891e82026c02a828d0482000c02c86090cb61974338406782ea008a02dc4970045015604d816b011100563738014807b338465580548037006c41c804307b60de402182890079013e24b84990c8e013a02cc16d0111013e2f9808101a5010628b8022806f135c011402785a20bda012c987006e273c02080270312016c29581210046124c2988c4913c201cc4ab8387004a140a013c037009e255c013830f12da380c49b404f804e25b401b830f130e273c020804f13c611dc26c88090a5e008c04a84d6809f0104027807b0075013e0458987006e273c23b8027061e010442884ed1012008c291849705f22c74017831103d2013a020c037139e048c47489a7045e00dc4e7805b004601044ab8073012d01060138037130e01044d3812311d225b44f189cf070e11dc0368cbb020a012c03f815d04fe06cc0f080851ff6014c227404b8d020e5406f40418096227402d85fd13c217043018580806f00dc44e80410097048c47489a7021a387c49b404180d200dc29384e90046124c44e802712da01044ab81610f5e24da020c0690046048c474885106f2016449b89e10b820bfc72084fd001614bc43340378312012c0fe8529006e14bc6e240278d9a009c22589ce804f048c47489570602010404f805b113a009c033409f804607b404bc5c11861010636685fd024623a44ab804113c2180c005857900f607444d3407b8a46149c01189cf0a621d9a033cf0b134d016e02d8957107a25b43a4812311d2016c4ab883d12da149439d405b907a25b4292817706f601ec1c4805b00ce3d1c1da405b80f60e941d18851126e048c02d88e880f721441bd893702ee048c4748bcb06de192c1408b930dd6016e2a180c1011a3e74094404b89d2227402d804b1da9016e090889c806f152403d80230a52016c2e08d3f134d0096428889d09b6009447480871e9600da025c52b10a2190c06984970b0e1dfa01bc85106aa14ac6d19011097a213406983e1010a17042264025825a0094025901116a600da013c9e3130e0d540c488f3004e108c3b081250a5e136c71c4027824623a439a83e11e96009a04ac177113a05744c383a900f6048c03481e511d2064c77f89a7020a148c24b84b70076136c03789e2811717f44f1407f88ee01c61ca8cb080df31d41878ffa80d70de4123406580d2008a000c001031d0186000831480bf0004032405b800203c202cc001013d013e000811a809b00047444045800240ea020c001080900fe00087e2807b00047aa403b80023e9201ac001091100a6000868680370004326401180c621cc71688b4801f198c440400d9c3e0ce480b400786f222bc1b782fd02ba016418d40058c06002a001c28d045219ac09180030b5e19d40798e248007026c30484bf0246238c7b9828c80030044000800d0c7618e400785c9000a14bc001867d0ca218fc33f864f0ca619ec32a863d000e120c3ba802906da02242fe8035022a181c28e887100360f04064803b011e31244618987202e244a01dc0290c72193c006863b001e1724329808900162afc54385b31589) (ReplayFast.packedGroup 6 0x1824005814500321ba40048cab00a608a477080251e5e20da0a2c0690a5214ac011812d0282024404681110dd1050e009847700a90506091868100461a1406c809701ae32ac114813f9ede036a096c52f0a5601b43488389024614a4034868100461a1429880e102fe0242079c1071cad02ee7208124814b36ec00540a19e5e020e304800a80fb3b8401240738aea36ec1cb8088804701f4011802d010603cc01280730aee048c01a812f0149008e03e8083004604b41d28073024600d407980250176352405280a0817704e405740a186f6415c1d185930a560e9403985d91a92016c08a8eb91eae106a03ec12d0106008c29783a5074603cc0398123006a0dec09e80a500d202bc03e81b103c21e14075858d0aa901f603e834e8047008c041c37b1c0a04b41d187f2804701cc091803501e60dec09e80a500d2008c05d80670142020c7a9815a827b009409cc577025f124c097842d09fa3394298809a825f339406d412d825e09d40398123006a03cc012837b02720294034836d0c9604b209cc02504ea15dc6b6842d027904be079802500e615dc1bd836f06d605740b780a50c961914348906b0a5e38646f380dd0bca3522039c073000904b644f8114824b3aa400540f381e60e6c0918005006a1e5400585791fca0e5c06d40f386f601a42f040bb814a01a408c40b384920042049ce1f0111017e618809e80a30124020402b859e0bb417480928043016c02484b6802301ec01a80bf0032031406c80210186017c05d80631f02004402880b302ba00ac01140b38042030c01a80b3017d02ee032816101671ebc05d405f8032031406c807b006a02fc01080c30a5e02a4031806502c231ba028c05b001100ae02480088043036400c80c5006a049403280630042016c024805f025e0144020801f00550146024805b0a5e38e426d80b3096a3ae408a401f8cd20104309801e8043036400c80c500ca018c23b83a9006a02fc03d80f3016e01b402e869101760e2419b8621060e34441ac82af02be04b4097802100a2009443a8c87084e1af2028c0650bf20142010c01900720082096c60902590176032806300320314297805c825b006406283371e0a0082092c0d9006a02fc03d81610022049429380b71fae07b409741299e0a0092092c035017e058406c805f025e124c6224011806a004208ec4f70a59008e28c80228233146c01141158a3a008a089c51f004503ee0b88022817b10dc01140b18a8a008a057c543004502960bb80228143127401140698a4a008a024c523004500ee2908022807302940924031803200c201ac039000a00ec0128035190d00fe4d58022806b02843348019018a03640348063007200141bc80fd084610b401180af00121b340618f8100f611246d485250092192c01a8297050a00fc08e8128815f036401c8005085a008c211806900c600640628e130ec201ec366852f018602a60f284d88143006406280d90072001401d802500420282034c0d9007200140348023085a04e401dc03b0269014605b800902ad00ee2fc80d90032031401c800506f2207405b82410152018c23b8fe5004639547e4842304ea01242f382a900a2021401d40a98072001403ac069040d00e630485f306f200e406c800b0032031401280211e5e0cdc08a850b00c501760048e38807b015c0504033823e000c0314007862e04040f28c6d07620e24167800704ea0a240028fc900161e54019403b90ea00be6c480248057108c72a800a803b387c06d4019803203ec2fb860706f20074301862718663b24151401d824600ac05780a9017a0e942fe8379007601740bc801d005e40640b7864b0c8a19241b782750c4e00f40198004807b0bec20a841704da0f7c3e240339c560092017c02b005e189c1bc85f7074a17f402e80a90c061f3413a803d1df200ca01ec6030d1213ac019c00b000a04b42ef402f915200ac1d2803b00da1a442a2852c8057181c36083790805007603a8f8c80333a1c00c85fd0009006609185d901620094301800b0af217dc1768629090e0074136822900560e1c342823f0466167c2d08019023200f408a402b8bb200a40e285250a56321c2d081131956045200ec5f70c0630cc3038ec90c1a180c303825f006600bc015801d18660bb47b387dc827b3fbc06d4139990e009209bd00b000904d63ca800a8007000c84e402580060092008c0030021003e001800e8263000c402412d80060852095c00303e90496001819c823f000c0b340938006024a08dc0030fad02e600180b88017000c005411780063c4a08ac0032005044e00186f48223000c273410780060682081c0030a81021e00180868203000c3a840ff80061f9207ec0030f0503ce001877c81e3000c3aa40ef800620ea075c003108103a6001886e81c7000c4a240e1800625aa06fc00312e50376001897881b7000c48940d98006230a06bc00312bd034e001898e81a3000c4c040cf80061f82066c003110d03260018894818f000c45340c3800622ea05fc003116902ee00188b2816f000c46740ad8006242a055c003123d027e00189d88137000c49740978006251a04ac00312b9023e00188fe811b000c4a7408b80061ed2044c00312850206001888480ff000c441407b800621ca035c00311010186001888c80ab000c4d9404d8006201a00fc0610875))) (q (q (ReplayFast.packedGroup 6 0x4002800302460034012844b013615dc7f740038002000c0028015004a006c80580648037035c00d804b000e048c06c801b070e036c1c582df1c05006e0328007019a05843d780da802b01940038123098e005407f80d9019a32ec0b081050176149c27488530c86161c6374015800a01d409a40038246001c000800500c6034407780eb197632ac0238229002a048c0318007197603840688001000a15dc70c8029000602941c385db0716026a00ac0250bf23aa40058fc91caa09e421585730462039c00a401780060c7a000c0170246000403180071976041400d80250c12002c02b80f31e5e016c0248fa08037048c000806303da001c65d8105002e0064021801b01f603e200dc001000e048c0318cbb002e00a40014017800e048c0008063060207b400c86090016197c2498dbd004a010c07680870bc10006304800102460044005800706023c1401288cb00c900360598062800f005c0038097001a0064002801b0122025423b801d00163f2430e82750c42015c16780250482362409382a0803b006400280e30036024404a84770cd20e540028795004a15dc23b8e2f003a113c2d08085045231dc09d401d87c20fa401f808c803700ac032400d8896005c0028007012e006404a809108ee0034334837f0116224465b820503c21e440338809015d003630e805700720092003c6cd000a001c0068123006a006c00c80928037048c01a80230076006c70f80db005a048c032811f1dfe02a40ae852f006d006e09180351c3e02b2006c007000a041400c800d003600742768021085a017a00ec023001a006c00e8029085a124c6188c4503160322014c105006100760118123006a003400d8105003a03bc07080c901360ebc1d8810b060a0e3c1c882d3005200c62768020805304bc67b857d0afe14e40d3401d88ee3fec40480bc80370414011837900ca142c21685f9004a35b413a852709d2214c0c1864b0ec50036091803506f2006406d86630036142c00685f90049006e01180d719c208a406680cf01a6034427680790b5a0092003c023024600d4002801b00ca007401480330846001c018403b9c3e01aa003c023024600d400c80b9000e046c39a8e5500c233841f083e9001608a47d480248067008c0328029024600d40368019006602e40038101023611dc0298ce104520134020803b0225013601a82ff004601842468e410412002c7fe8c6700de0f847d4403b86f21a0407a8691059e0d9c1514033824600d4018cdbf1c3e02aa00dc0050036008c0918035023a0de409c85e1004900a609180328037008c0918035000a006c2fc80252016007605d801c80370de400280290056006a016c42d02463c5401a402b885a321c7f280ca8037006401d80da802f006409185f3005600b401a83790062006c00b8549009a00a200bc023024600d43048069004a005c02b80fc802f008c09180350062006406380df002e015200dc023024600d4304800b03d20064113822900e6006c012402d83da00ac04b8019012a038c0418089012211dc2988cbf101202a40ae81e1005a01fa044c0830116022406a80248113006404a8089020a21f41f080a08113048c09880be8107023400c8097012a04a41a2808280573c14012802b012e18240058089011a048c05f8019012a012402d808f1e5e0f847cf408980ca3ff4048402b804a019400c8123004600d430480fd00ae00ac072808881fb048c01a802509f608a464f8227059e00ac07e8e1f01b60bd404d40fd80060bd405d40318be62f3401840fb83f207c431540f984fe1dac07d862a8013041409181210012008c65d8110819704d401240bd80b601247c940bb81ba0434066407d80ca0004002807d085a0e1406580851b2901f60028055020a034c7eb815d10c5019e30987b080b302dc02e801100ce0024718802501fa15ca022c019018a02dc1d4804b070e17cc0228063092201f40828059197d01f605b8009095500ee091804b002200ec05d807d004902ee17f804b017a02ec78580cc817700ec2a480ba817b00ec2a480dd0177013409b407d99c208a43408043000a01f406e842d1caa049203ec2ff092202ea026c07d00860094025804d022e01540818eec809b012c02680cd01ba3cec00b8096814b012c0098003020e3bb2026c609014a08ac116822900961764304800b00ae3cbc2c486db07ca041c030804d00760c140ac86f704fa3cf40468765032101f60918043004a012c06b807d01c2149c01d81010eb6070203ec0df01ae012c0408043004a01f407180bd1ec6070205ece2d009101f606b86090016015c6dd85890452089c0e040438246010c0618ee100d2425c07140438096010c03bc1230021014e064852f0412154a021c0a700a6160c78b804b00ee047403e83130ad2010c05e823680fb012c029807700fe0234791809080ef014c025804900d201fc04b8095012214c4054406983d2006a029c06900a6149c036803b009601dc00d807f021a023200dc583003626a42b440778b060c7419082fd0452006c0be8077011901a6091804b0021014e091804b014e0042025c1410a5214ac0918685003201b40a28053016e070400980550286012a029c0690a52008c0968123028200646ea80050c12002c02980f9013e08a41a2807c80a714a4034852b024604b40a08dd5000a) (ReplayFast.packedGroup 5 0x11dc0048809197e07840ae801b0242007200dc0010026001c00a853119ee001471680a7004a006c040401d9f62049c0d5401b8002000c00984770246001c1aa80151012079c65f816302ca30c421484251c5a03c40958cab004e011c11581a6802f00540008003002611dc0048123018614c42ab81e500f604841c38132802b000400980090006001c1aa804900b600542118051022a14bc0588186802b002400080130006016c0248f990e69004e0098009002a08a40cd4015800e048c65580d88027009400380010012048c06c80d701b61eac33180cd1776123402790170009002600085490012004c06e81f718cd004e1f0802f001203740008549002a001c180831d002600146558109021e035c067859504560f9c0ac86d501b61ebc701813d0ed9004e0048015000e0c04655822901ba3c2c06b80870be604fa004c0090002000c23b8007002a0c042a4831d020a32fc4018e2d1012057410481e1003900260038015000200240e08cab04523ff426e80128013001c0008009002e01843d580aa802f0024003801506020004001801b002e344c13a801f03ca079c0f180f1063a32ac01383ad021e04243b6822904220b3c36a86d90dae0a840ac86f90146021413e842f1ae5007e1d78017801200040018477002a001c2a480171ff63cec104401b800e00540008009000611dc2a48cb1002e3fec0c98208802f0b9c00140098006001c0008549003614bc26c81e11c7211dc00a806d0012005c00ec04b04fd006e0258001000611dc0038015060201b418e81050036057408c84231ae602140d581e1072a0eba00dc0070002005403680710005005e0ae8070802b048c000854901b202dc00a848f00b1005600a8c31000100560918077018603642118015085a011400240158002152409180770096036402e8059091a0102001c0010a92048c003801901a60314180831b0452000c02a88371eb2004e633802507c205f47d4800502e6002a001c00302460064062800d800e0c04014831c800700042a48123003203140038301063a0414069805f1c5a10b406380050096021c28184db106e013c8084001803200040038123018a32ec00c8001013e000c03e80d28007000400c8123013e01942498007018a03a406381611976041405c84e910a6149c3218af48003000c2258003002a001c000800501a2005c005809d0af2006c009812303a2003200dce190091005e3ca80158006048c006800708960ba41808015069a0f141398229002d005600080030246001c225837f01d6006c30a801506aa012402d801f016202bc10280c0803700040028003004a112c01e80d0802b)) (q (ReplayFast.packedGroup 3 0x14bc2ab81e100120184001818b19620e2405a86208027004c002800d00120184000800b000e1524007830100da1a4405583890cc6344465d818b01321362009c005001a002403080010016001c2a4800f00da38e47fd852f0d220e2407b40098002002c2a48005001a003c7fe80090049003e06e81f7017631ca006c83d0005002e001883d003200140038123018a045c65d4009800211dc2fc8003000e0dfc1aa8621059e24e40538bb1212e0a8a002c003000a209c11c829d078900160048493000214c400380770602399427e80cd085a00140078609001636f405380248013003403b4003802e00040098003002a) (ReplayFast.packedGroup 1 0x306a60002001ce3b00030004091800d002100060038cbb00021524002800b000e003400784770026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26375 : (runProg 6 (evenMask 217) (s26375,get4 s26375 0) p26375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h86 h91 h100 h102 h107 h116 h119 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4576,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R Z5994 u68 68),Z799,Z799⟩,⟨(R Z1763 u102 102),(R Z7590 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u119 Z2855 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4964 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1051 86),Z6402,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u100 Z2062 100),(R u126 Z3207 126)⟩,⟨⟨(R u65 Z431 65),(R Z5433 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z6764 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3550⟩,⟨⟨Z647,(R Z5736 u102 102),Z647,Z647⟩,⟨(R u126 Z1542 126),Z6934,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2535 121),Z4307⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z6122,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),(R Z7749 u28 28),(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z5048,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1123 86),Z6506,(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2136,Z3326⟩,⟨⟨(R u76 Z479 76),(R Z5482 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6808 u28 28) u68 68),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2377 126),Z3689⟩,⟨⟨Z691,Z5774,Z691,Z691⟩,⟨(R u127 Z1589 127),Z7003,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 (R u84 Z903 84) 86),Z6202,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,Z1925,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z333 71),(R Z5370 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6586,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R u43 Z2191 43),Z3390⟩,⟨⟨(R u76 Z576 76),(R Z5504 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6845 u28 28) u68 68),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u127 Z2437 127),Z3955⟩,⟨⟨(R u7 Z716 7),Z5829,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u128 128),(R Z7248 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u119 Z2656 119),Z4448⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4711,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),Z6306,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2010 71),(R u57 Z3033 57)⟩,⟨⟨(R u71 Z369 71),Z5401,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u86 Z1212 86),Z6690,(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u43 Z2248 43),Z3471⟩,⟨⟨Z609,Z5610,Z609,Z609⟩,⟨Z1475,Z6890,Z1475,Z1475⟩,Z2487,Z4264⟩,⟨⟨Z758,Z5858,Z758,Z758⟩,⟨Z1712,Z7414,Z1712,Z1712⟩,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R Z4545 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4582,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z803 76),(R Z6010 u68 68),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1788 u36 36),(R Z7594 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨Z269,Z5014,Z269,Z269⟩,⟨(R u86 Z1058 86),Z6418,(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2076,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z450,(R Z5440 u91 91),Z450,Z450⟩,⟨(R u57 Z1250 57),(R Z6768 u68 68),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2325,Z3610⟩,⟨⟨Z652,(R Z5744 u102 102),Z652,Z652⟩,⟨Z1553,Z6942,Z1553,Z1553⟩,(R u121 Z2544 121),(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,Z6142,Z864,Z864⟩,⟨Z1876,(R Z7763 u28 28),Z1876,Z1876⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z5313 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u86 Z1127 86),Z6522,(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3355⟩,⟨⟨Z483,(R Z5488 u91 91),Z483,Z483⟩,⟨Z1338,(R Z6814 u68 68),Z1338,Z1338⟩,(R u126 Z2390 126),Z3729⟩,⟨⟨Z696,Z5779,Z696,Z696⟩,⟨Z1606,Z7064,Z1606,Z1606⟩,(R Z2610 u116 116),Z4400⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z907 86),Z6222,(R u86 Z907 86),(R u86 Z907 86)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),Z5377,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z6614,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2196 43),Z3422⟩,⟨⟨(R u76 Z584 76),Z5544,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 Z1435 84),(R Z6853 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2454,Z4084⟩,⟨⟨(R u7 Z723 7),Z5838,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z7254 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2663 u116 116),Z4458⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4715,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z6322,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,(R u71 Z2018 71),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u1 Z389 1),Z5406,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 (R u84 Z1219 84) 86),(R Z6715 u68 68),(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,(R u76 Z2281 76),Z3498⟩,⟨⟨Z621,Z5630,Z621,Z621⟩,⟨Z1490,Z6894,Z1490,Z1490⟩,(R Z2501 u128 128),Z4283⟩,⟨⟨(R Z779 u12 12),Z5866,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,Z7454,Z1729,Z1729⟩,(R u119 Z2757 119),Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4624,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z6030,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),Z7599,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R Z295 u102 102),Z5036,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u86 Z1105 86),Z6438,(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u57 Z2089 57),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z462 u12 12),(R (R Z5459 u91 91) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),(R Z6780 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2334,Z3642⟩,⟨⟨Z663,Z5762,Z663,Z663⟩,⟨Z1559,Z6962,Z1559,Z1559⟩,(R u121 Z2551 121),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z6162 u116 116),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z1893,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z325 71),(R Z5324 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z6542 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2171,Z3373⟩,⟨⟨Z491,(R Z5494 u91 91),Z491,Z491⟩,⟨Z1353,(R Z6826 u68 68),Z1353,Z1353⟩,(R u43 Z2402 43),Z3756⟩,⟨⟨Z702,Z5784,Z702,Z702⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7078,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2617,Z4414⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R Z6254 u28 28),Z932,Z932⟩,Z1977,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z341 7),Z5391,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z6638,Z1191,Z1191⟩,(R u43 Z2206 43),Z3441⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5564,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R Z6866 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2472,Z4104⟩,⟨⟨(R u71 Z739 71),Z5844,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1677 1),Z7303,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2677,Z4464⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4946,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z6342 u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,(R u119 (R u71 Z2023 71) 119),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z415 65),Z5412,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u86 Z1223 86),(R Z6722 u68 68),(R u86 Z1223 86),(R u86 Z1223 86)⟩,(R u100 (R u76 Z2286 76) 100),Z3505⟩,⟨⟨Z629,Z5648,Z629,Z629⟩,⟨(R Z1498 u125 125),Z6898,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2506 u128 128),Z4292⟩,⟨⟨(R u76 Z785 76),(R Z5962 u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1736 u36 36),Z7532,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u126 Z2803 126),Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z6086,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z7734 u28 28),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,Z2878⟩,⟨⟨(R u7 Z309 7),Z5043,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u86 Z1114 86),Z6482,(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u121 Z2117 121),Z3321⟩,⟨⟨(R u76 Z470 76),(R Z5468 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1296,(R Z6787 u68 68),Z1296,Z1296⟩,(R Z2344 u125 125),Z3651⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5769,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1581,(R Z6995 u28 28),Z1581,Z1581⟩,Z2564,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4664,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z895 86),Z6186,(R u86 Z895 86),(R u86 Z895 86)⟩,(R Z1919 u102 102),(R u121 Z2949 121)⟩,⟨⟨(R u71 Z329 71),Z5346,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z6558 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2186,Z3384⟩,⟨⟨(R u76 Z520 76),(R Z5499 u91 91),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1360,(R Z6836 u68 68),Z1360,Z1360⟩,(R u43 Z2412 43),Z3823⟩,⟨⟨(R u7 Z707 7),Z5821,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z7217 u28 28),Z1640,Z1640⟩,(R (R Z2639 u55 55) u179 179),Z4430⟩⟩,⟨⟨⟨Z88,Z4701,Z88,Z88⟩,⟨(R Z942 u20 20),Z6282,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1990 7),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),Z5397,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u22 22),Z6658,(R Z1206 u22 22),(R Z1206 u22 22)⟩,(R (R u43 Z2213 43) u171 171),Z3447⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5579,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6886,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4115⟩,⟨⟨(R u71 Z746 71),Z5850,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z7353 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4960 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,Z6366,Z1041,Z1041⟩,(R Z2052 u36 36),(R Z3120 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5424 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z6751 u68 68),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2310,Z3524⟩,⟨⟨Z637,(R Z5715 u102 102),Z637,Z637⟩,⟨(R u126 (R u86 Z1535 86) 126),Z6920,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,(R u57 Z2518 57),Z4302⟩,⟨⟨(R u76 Z795 76),(R Z5978 u68 68),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1752 100),Z7580,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 (R u86 Z2816 86) 126),Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4578,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z5998 u68 68),Z800,Z800⟩,⟨Z1765,(R Z7591 u28 28),Z1765,Z1765⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4977,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1053 86),Z6406,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u100 Z2073 100),(R u126 Z3208 126)⟩,⟨⟨Z436,(R Z5436 u91 91),Z436,Z436⟩,⟨(R u57 Z1244 57),(R Z6765 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3551⟩,⟨⟨Z649,(R Z5738 u102 102),Z649,Z649⟩,⟨(R u126 (R u86 Z1544 86) 126),Z6935,(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,(R u121 Z2538 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4643,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z6126,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z7750 u28 28),Z1871,Z1871⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z317 7),Z5049,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u86 Z1124 86),Z6510,(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2138,Z3351⟩,⟨⟨(R u76 Z480 76),(R Z5484 u91 91),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,(R Z6809 u68 68),Z1322,Z1322⟩,(R u126 Z2380 126),Z3690⟩,⟨⟨Z692,Z5775,Z692,Z692⟩,⟨(R u127 Z1594 127),Z7038,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z6206,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1928,(R u121 Z2956 121)⟩,⟨⟨Z334,(R Z5371 u102 102),Z334,Z334⟩,⟨(R u71 Z1167 71),Z6590,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2193 43),Z3412⟩,⟨⟨(R u76 Z578 76),(R Z5506 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1431 84),(R Z6848 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u127 Z2441 127),Z3967⟩,⟨⟨(R u7 Z719 7),Z5830,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u128 128),(R Z7250 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u119 Z2657 119),Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4712,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z6310 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2012 71),(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u71 Z370 71),Z5403,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R Z6694 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2254,Z3472⟩,⟨⟨Z615,Z5611,Z615,Z615⟩,⟨Z1484,(R Z6891 u28 28),Z1484,Z1484⟩,Z2489,(R Z4272 u102 102)⟩,⟨⟨Z768,Z5860,Z768,Z768⟩,⟨Z1717,Z7418,Z1717,Z1717⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4546 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R Z6014 u68 68),Z808,Z808⟩,⟨(R u100 Z1794 100),(R (R Z7595 u28 28) u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u119 Z2863 119)⟩,⟨⟨(R Z270 u22 22),Z5015,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1064,Z6422,Z1064,Z1064⟩,(R Z2080 u102 102),(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z457,(R Z5441 u91 91),Z457,Z457⟩,⟨(R u121 Z1268 121),(R (R Z6769 u28 28) u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2326,Z3613⟩,⟨⟨Z653,(R Z5745 u102 102),Z653,Z653⟩,⟨Z1554,Z6950,Z1554,Z1554⟩,(R u121 Z2547 121),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,Z6146,Z873,Z873⟩,⟨Z1877,Z7778,Z1877,Z1877⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z321 71),(R Z5321 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u86 Z1128 86),(R Z6526 u116 116),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3357⟩,⟨⟨Z484,(R Z5489 u91 91),Z484,Z484⟩,⟨Z1339,(R Z6815 u68 68),Z1339,Z1339⟩,(R u126 Z2393 126),Z3750⟩,⟨⟨Z699,Z5780,Z699,Z699⟩,⟨Z1614,Z7070,Z1614,Z1614⟩,Z2611,Z4403⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4685,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z908 86),(R Z6226 u116 116),(R u86 Z908 86),(R u86 Z908 86)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u121 Z2963 121)⟩,⟨⟨(R u7 Z338 7),Z5378,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6618,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u43 Z2197 43),Z3425⟩,⟨⟨(R u76 Z585 76),Z5545,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1436 76),(R Z6856 u68 68),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2459,Z4092⟩,⟨⟨(R u7 Z725 7),Z5839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z7288 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2667,Z4460⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4716,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6326,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u119 (R u71 Z2019 71) 119),Z3071⟩,⟨⟨(R u1 Z392 1),Z5408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z6716 u68 68),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,(R u100 Z2282 100),Z3500⟩,⟨⟨Z623,Z5636,Z623,Z623⟩,⟨(R Z1495 u125 125),Z6895,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2503 u128 128),Z4284⟩,⟨⟨(R Z780 u12 12),Z5869,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1730,Z7455,Z1730,Z1730⟩,(R u119 Z2758 119),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4628,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z6038,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1846 100),Z7614,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R u7 Z304 7),Z5037,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u86 Z1108 86),(R Z6442 u116 116),(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u57 (R u43 Z2095 43) 57),Z3317⟩,⟨⟨(R Z464 u12 12),(R (R Z5462 u91 91) u102 102),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),(R Z6782 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3644⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5765,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1564,Z6976,Z1564,Z1564⟩,Z2556,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4659,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 (R u84 Z891 84) 86),Z6174,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,Z1897,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z326 71),(R Z5325 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z6546 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2180,Z3375⟩,⟨⟨Z493,(R Z5495 u91 91),Z493,Z493⟩,⟨Z1355,(R Z6830 u68 68),Z1355,Z1355⟩,Z2405,Z3793⟩,⟨⟨Z703,Z5786,Z703,Z703⟩,⟨Z1635,(R Z7097 u28 28),Z1635,Z1635⟩,Z2623,Z4415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4695,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z6258,Z935,Z935⟩,(R u7 Z1981 7),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z342 7),Z5392,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,Z6642,Z1202,Z1202⟩,(R u43 Z2207 43),Z3443⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5566,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6869 u68 68),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4112⟩,⟨⟨(R u71 Z740 71),Z5845,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),(R Z7322 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z2689 u20 20) u36 36),(R Z4516 u102 102)⟩⟩,⟨⟨⟨Z194,Z4950,Z194,Z194⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z6350,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,Z2030,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z418 65),Z5413,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 Z1224 86),(R Z6724 u68 68),(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R u76 Z2287 76),Z3517⟩,⟨⟨Z631,Z5650,Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z6899 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2507,Z4296⟩,⟨⟨Z787,(R Z5966 u68 68),Z787,Z787⟩,⟨(R u100 Z1740 100),Z7533,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 (R u86 Z2807 86) 126),Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4636,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z6094 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z7736 u28 28),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,Z2897⟩,⟨⟨(R u7 Z312 7),Z5044,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u86 Z1116 86),(R Z6494 u28 28),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u121 Z2119 121),Z3322⟩,⟨⟨Z472,(R Z5469 u91 91),Z472,Z472⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6803 u68 68),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2345 u125 125),Z3661⟩,⟨⟨Z680,Z5770,Z680,Z680⟩,⟨Z1582,(R Z6996 u28 28),Z1582,Z1582⟩,Z2576,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z897 86),Z6190,(R u86 Z897 86),(R u86 Z897 86)⟩,(R Z1920 u102 102),(R u121 Z2951 121)⟩,⟨⟨(R u71 Z330 71),Z5350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z6562 u28 28) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2187,Z3385⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5500 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1361,(R (R Z6841 u28 28) u68 68),Z1361,Z1361⟩,(R Z2425 u63 63),Z3854⟩,⟨⟨(R u7 Z710 7),Z5823,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,Z7223,Z1646,Z1646⟩,(R u119 Z2651 119),Z4432⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z6286 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1992 7),(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u71 Z363 71),Z5398,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z6666 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2242,Z3449⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5582,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6887,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2482,Z4116⟩,⟨⟨(R u71 Z748 71),Z5853,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z7356 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2738,(R Z4536 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4961 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u22 22),Z6382,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R Z2053 u36 36),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),(R Z5425 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R Z6753 u68 68),Z1228,Z1228⟩,Z2313,Z3545⟩,⟨⟨Z641,(R Z5730 u102 102),Z641,Z641⟩,⟨(R u126 Z1536 126),Z6926,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2522 57),Z4304⟩,⟨⟨(R u76 Z796 76),(R Z5982 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1753 100),Z7582,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u119 Z2852 119),Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4580,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z6002 u68 68),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u43 Z1779 43),(R Z7592 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨Z247,Z4989,Z247,Z247⟩,⟨(R u86 Z1054 86),(R Z6410 u28 28),(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R u100 Z2074 100),(R u126 Z3209 126)⟩,⟨⟨Z440,(R Z5437 u91 91),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z6766 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2321 u61 61) u173 173),Z3606⟩,⟨⟨Z650,(R Z5740 u102 102),Z650,Z650⟩,⟨(R u126 Z1545 126),Z6937,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2541 121),(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z6134,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z7751 u28 28),Z1873,Z1873⟩,(R u119 Z2907 119)⟩,⟨⟨(R u71 Z318 71),Z5052,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u86 Z1125 86),Z6514,(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2145,Z3352⟩,⟨⟨(R u76 Z481 76),(R Z5485 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1336,(R Z6812 u68 68),Z1336,Z1336⟩,(R u126 Z2384 126),Z3691⟩,⟨⟨Z693,Z5776,Z693,Z693⟩,⟨(R u127 Z1595 127),Z7056,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2607 u116 116),Z4391⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z6214,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1931,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),Z5375,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z6594 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2194 43),Z3413⟩,⟨⟨(R u76 Z579 76),Z5519,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1432 76),(R Z6849 u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u127 Z2443 127),Z4060⟩,⟨⟨(R u7 Z720 7),Z5833,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u128 128),(R Z7252 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u119 Z2658 119),Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z6314,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u119 (R u71 Z2013 71) 119),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z386 u68 68),Z5404,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u84 Z1215 84),(R Z6702 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2268 u12 12) u36 36),Z3489⟩,⟨⟨Z618,Z5614,Z618,Z618⟩,⟨Z1485,Z6892,Z1485,Z1485⟩,Z2495,Z4274⟩,⟨⟨Z774,Z5863,Z774,Z774⟩,⟨Z1718,(R Z7446 u28 28),Z1718,Z1718⟩,(R u119 Z2748 119),(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4584,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z6018 u68 68),Z811,Z811⟩,⟨(R u100 Z1797 100),Z7597,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u119 Z2864 119)⟩,⟨⟨(R u86 Z287 86),Z5019,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1075,Z6430,Z1075,Z1075⟩,Z2083,(R u127 Z3256 127)⟩,⟨⟨Z459,(R (R Z5457 u91 91) u102 102),Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z6770 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2330,Z3633⟩,⟨⟨Z654,(R Z5748 u102 102),Z654,Z654⟩,⟨Z1555,Z6960,Z1555,Z1555⟩,(R u121 Z2548 121),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4655,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,Z6150,Z884,Z884⟩,⟨Z1879,Z7834,Z1879,Z1879⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z322 71),(R Z5322 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z6534 u28 28),Z1129,Z1129⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3359⟩,⟨⟨Z485,(R Z5491 u91 91),Z485,Z485⟩,⟨Z1340,(R Z6820 u68 68),Z1340,Z1340⟩,(R Z2396 u102 102),Z3753⟩,⟨⟨Z700,Z5781,Z700,Z700⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7075,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2612 u116 116),Z4404⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z909 86),Z6234,(R u86 Z909 86),(R u86 Z909 86)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z339 7),Z5379,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z6622 u116 116),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R u43 Z2198 43),Z3427⟩,⟨⟨(R u76 Z588 76),Z5548,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6857 u68 68),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2461,Z4100⟩,⟨⟨(R u71 Z733 71),Z5840,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),Z7295,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2668,Z4462⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4722,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z6334,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R u71 Z2021 71),Z3079⟩,⟨⟨(R u1 Z396 1),Z5409,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u86 (R u84 Z1221 84) 86),(R Z6718 u68 68),(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,(R u100 (R u76 Z2283 76) 100),Z3501⟩,⟨⟨Z625,Z5641,Z625,Z625⟩,⟨(R Z1496 u125 125),Z6896,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2504 u128 128),Z4288⟩,⟨⟨Z782,(R Z5954 u68 68),Z782,Z782⟩,⟨(R Z1734 u36 36),Z7470,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u119 Z2761 119),Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4631,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z6042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1849 100),Z7697,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R u7 Z305 7),Z5040,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u86 Z1109 86),Z6458,(R u86 Z1109 86),(R u86 Z1109 86)⟩,(R u57 (R u43 Z2097 43) 57),Z3318⟩,⟨⟨(R u76 Z467 76),(R Z5466 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1282 u91 91),(R Z6784 u68 68),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2339,Z3645⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5766,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1577 u63 63),Z6983,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2560,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4660,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z6178,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1908,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z327 71),Z5338,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z6550 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2183,Z3380⟩,⟨⟨(R u43 Z509 43),(R Z5496 u91 91),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1358,(R Z6831 u68 68),Z1358,Z1358⟩,(R u43 Z2406 43),Z3799⟩,⟨⟨Z704,Z5817,Z704,Z704⟩,⟨Z1637,(R Z7133 u28 28),Z1637,Z1637⟩,Z2629,Z4416⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z6266,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1984 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z343 7),Z5394,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6646 u116 116),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R (R u43 Z2210 43) u171 171),Z3445⟩,⟨⟨(R u76 Z595 76),Z5570,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1447,Z6884,Z1447,Z1447⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4113⟩,⟨⟨(R u71 Z742 71),Z5847,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z7323,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2690 u20 20) u36 36),(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4952 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z6358,Z1023,Z1023⟩,Z2038,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5415,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z6728 u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u100 (R u76 Z2288 76) 100),Z3519⟩,⟨⟨Z632,(R Z5710 u102 102),Z632,Z632⟩,⟨(R u126 Z1530 126),Z6902,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2509 57),Z4298⟩,⟨⟨Z788,(R Z5970 u68 68),Z788,Z788⟩,⟨(R u100 Z1741 100),(R Z7568 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z2809 126),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4640,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z6102,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z7742 u28 28),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z5045,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u86 Z1118 86),Z6498,(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R u121 Z2126 121),Z3323⟩,⟨⟨(R u76 Z477 76),(R Z5470 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6806 u68 68),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2346 u125 125),Z3665⟩,⟨⟨Z683,Z5771,Z683,Z683⟩,⟨(R u127 Z1583 127),(R Z6997 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 (R u84 Z901 84) 86),(R Z6194 u28 28),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,(R Z1921 u102 102),(R u121 Z2952 121)⟩,⟨⟨(R u71 Z331 71),(R Z5367 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z6570,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2188,Z3386⟩,⟨⟨(R u76 Z573 76),(R Z5501 u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z6842 u28 28) u68 68),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u127 Z2430 127),Z3866⟩,⟨⟨(R u7 Z713 7),Z5825,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z7240,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u119 Z2652 119),Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4703,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z6294,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1995 7),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),Z5399,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z6674,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,(R u43 Z2243 43),Z3469⟩,⟨⟨Z599,Z5584,Z599,Z599⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6888,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2484,(R Z4254 u91 91)⟩,⟨⟨(R u71 Z749 71),Z5855,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z7358 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4962 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u22 22),Z6390,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R Z2055 u36 36),(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),(R Z5428 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z6754 u28 28) u68 68),Z1235,Z1235⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3546⟩,⟨⟨Z644,(R Z5732 u102 102),Z644,Z644⟩,⟨(R u126 Z1539 126),Z6928,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2524 57),Z4305⟩,⟨⟨(R u76 Z797 76),(R Z5986 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1754 100),(R Z7588 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u127 (R u119 Z2853 119) 127),Z4572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4581,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),(R Z6006 u68 68),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u43 Z1782 43),(R Z7593 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨(R Z268 u22 22),(R Z5010 u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1056 86),Z6414,(R u86 Z1056 86),(R u86 Z1056 86)⟩,(R u100 Z2075 100),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z446,(R Z5439 u91 91),Z446,Z446⟩,⟨(R u57 Z1248 57),(R Z6767 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2323,Z3609⟩,⟨⟨Z651,(R Z5741 u102 102),Z651,Z651⟩,⟨(R u126 (R u86 Z1546 86) 126),Z6940,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,(R u121 Z2542 121),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4650,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,Z6138,Z859,Z859⟩,⟨Z1874,(R Z7754 u28 28),Z1874,Z1874⟩,(R u119 Z2914 119)⟩,⟨⟨(R u71 Z319 71),Z5054,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u86 Z1126 86),Z6518,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2151,Z3353⟩,⟨⟨(R u76 Z482 76),(R Z5486 u91 91),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1337,(R Z6813 u68 68),Z1337,Z1337⟩,(R u126 Z2386 126),Z3696⟩,⟨⟨Z695,Z5777,Z695,Z695⟩,⟨(R Z1600 u91 91),Z7062,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2608 u116 116),Z4396⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z6218,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1937,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z336 7),Z5376,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6602,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u43 Z2195 43),Z3415⟩,⟨⟨(R u76 Z582 76),(R Z5540 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6850 u68 68),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2449 u107 107),(R Z4062 u91 91)⟩,⟨⟨(R u7 Z722 7),Z5835,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z7253 u28 28),Z1659,Z1659⟩,Z2659,Z4456⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4714,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),Z6318,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2016 71),(R u121 Z3046 121)⟩,⟨⟨Z387,Z5405,Z387,Z387⟩,⟨Z1217,(R Z6713 u68 68),Z1217,Z1217⟩,(R u100 Z2279 100),Z3495⟩,⟨⟨Z620,Z5615,Z620,Z620⟩,⟨Z1487,Z6893,Z1487,Z1487⟩,Z2498,Z4276⟩,⟨⟨Z778,Z5864,Z778,Z778⟩,⟨Z1720,Z7453,Z1720,Z1720⟩,(R u119 Z2749 119),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4623,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z6022 u68 68) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z7598,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R u86 Z290 86),Z5034,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1103 86),Z6434,(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R u57 (R u43 Z2086 43) 57),(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z460,(R (R Z5458 u91 91) u102 102),Z460,Z460⟩,⟨(R u121 Z1271 121),(R Z6772 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2332,Z3635⟩,⟨⟨Z657,(R Z5750 u102 102),Z657,Z657⟩,⟨Z1558,(R Z6961 u28 28),Z1558,Z1558⟩,(R u121 Z2550 121),(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z6158,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,Z1883,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z324 71),(R Z5323 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z6538 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3372⟩,⟨⟨Z486,(R Z5492 u91 91),Z486,Z486⟩,⟨Z1352,(R Z6822 u68 68),Z1352,Z1352⟩,Z2401,Z3754⟩,⟨⟨Z701,Z5783,Z701,Z701⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7076,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2613,Z4412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z6242,Z917,Z917⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z340 7),Z5380,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z6634,Z1182,Z1182⟩,(R u43 Z2204 43),Z3428⟩,⟨⟨(R u76 Z591 76),Z5549,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1438 84),(R Z6863 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2463,Z4103⟩,⟨⟨(R u71 Z736 71),Z5841,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z7301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2671,Z4463⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4724,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z6338,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,(R u119 (R u71 Z2022 71) 119),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z398 1),Z5410,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u86 Z1222 86),(R Z6720 u68 68),(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u100 Z2285 100),Z3503⟩,⟨⟨Z628,Z5645,Z628,Z628⟩,⟨(R Z1497 u125 125),Z6897,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2505 u128 128),Z4290⟩,⟨⟨(R Z783 u12 12),(R Z5958 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1735 u36 36),(R Z7491 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2770 u125 125),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z6062 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1855 100),Z7699,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u119 Z2874 119)⟩,⟨⟨(R u7 Z306 7),Z5042,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1112 86),Z6478,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u121 Z2115 121),Z3319⟩,⟨⟨(R u76 Z469 76),(R Z5467 u91 91),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,(R Z6785 u68 68),Z1288,Z1288⟩,(R Z2342 u125 125),Z3649⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5768,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u63 63),(R Z6993 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2563,(R Z4356 u91 91)⟩⟩,⟨⟨⟨Z35,Z4662,Z35,Z35⟩,⟨(R u84 Z894 84),Z6182,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1914,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z328 71),Z5342,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z6554 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2185,Z3382⟩,⟨⟨(R Z514 u12 12),(R Z5497 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1359,(R Z6833 u68 68),Z1359,Z1359⟩,(R u43 Z2408 43),Z3800⟩,⟨⟨Z705,Z5820,Z705,Z705⟩,⟨Z1638,Z7191,Z1638,Z1638⟩,(R (R Z2635 u55 55) u179 179),(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4699,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z6278,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1986 7),Z3018⟩,⟨⟨(R u7 Z344 7),Z5395,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z6654,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,(R (R u43 Z2212 43) u171 171),Z3446⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5575,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1461,Z6885,Z1461,Z1461⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4114⟩,⟨⟨(R u71 Z745 71),Z5848,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z7344,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2691 u20 20) u36 36),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4959 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1034,(R Z6362 u28 28),Z1034,Z1034⟩,Z2044,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z5421 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z6749 u68 68),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2295,Z3521⟩,⟨⟨Z635,(R Z5711 u102 102),Z635,Z635⟩,⟨(R u126 Z1533 126),Z6906,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2512 57),Z4300⟩,⟨⟨(R u76 Z791 76),(R Z5974 u68 68),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1746,(R Z7578 u28 28),Z1746,Z1746⟩,(R u126 (R u86 Z2813 86) 126),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z6118,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),(R Z7743 u28 28),(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z5047,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u86 Z1121 86),Z6502,(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u121 Z2128 121),Z3325⟩,⟨⟨(R u76 Z478 76),(R Z5471 u91 91),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6807 u68 68),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2347 u125 125),Z3670⟩,⟨⟨Z689,Z5772,Z689,Z689⟩,⟨(R u127 Z1588 127),Z7001,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4667,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z6198,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,Z1923,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z332 71),(R Z5369 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z6574,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 Z2190 43),Z3388⟩,⟨⟨(R u76 Z575 76),(R Z5503 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z6844 u28 28) u68 68),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u127 Z2435 127),Z3868⟩,⟨⟨(R u7 Z714 7),Z5826,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u128 128),Z7242,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2655,Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4704,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u91 91),Z6298,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u71 Z2007 71),(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u71 Z368 71),Z5400,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u86 Z1210 86),(R Z6682 u116 116),(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u43 Z2245 43),Z3470⟩,⟨⟨Z602,(R Z5606 u102 102),Z602,Z602⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6889,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2485,Z4260⟩,⟨⟨(R u71 Z751 71),Z5857,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z7413 u28 28),Z1706,Z1706⟩,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R Z4544 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4963 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z6394 u116 116),Z1049,Z1049⟩,(R u100 Z2061 100),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z430 65),(R Z5429 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z6755 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3547⟩,⟨⟨Z646,(R Z5735 u102 102),Z646,Z646⟩,⟨(R u126 (R u86 Z1541 86) 126),Z6933,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,(R u57 Z2525 57),Z4306⟩,⟨⟨Z798,(R (R Z5990 u28 28) u68 68),Z798,Z798⟩,⟨Z1758,(R Z7589 u28 28),Z1758,Z1758⟩,(R u119 Z2854 119),Z4575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26375 ok26375)
