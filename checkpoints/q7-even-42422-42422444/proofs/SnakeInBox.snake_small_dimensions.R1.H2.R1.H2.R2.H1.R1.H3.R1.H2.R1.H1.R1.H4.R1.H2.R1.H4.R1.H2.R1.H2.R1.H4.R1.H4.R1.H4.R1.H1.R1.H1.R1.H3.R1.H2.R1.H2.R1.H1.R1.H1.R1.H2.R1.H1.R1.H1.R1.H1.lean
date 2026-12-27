import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26518 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116555346771979) (lf 155653) (lf 155653)) (node (lf 127555698294950) (lf 1116991671687921716) (lf 127555698294950) (lf 127555698294950)) (node (lf 16040714443) (lf 1144050653250650218) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640382) (lf 111061815083046) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95118293049477) (lf 98960878764056) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 8412634131997808754742) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275530) (lf 1130531060154433562) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943)) (node (node (lf 954862087519248530) (lf 6641602571436743295004) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 1144039658134208570) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099005867797004484) (lf 16443572328) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3514795)) (node (node (lf 1335331) (lf 7822230229749414133804) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 2056437) (lf 90169885884436) (lf 2056437) (lf 2056437)) (lf 981870490002604060))) (node (node (node (lf 1335435) (lf 1026940568519524363) (lf 1335435) (lf 1335435)) (node (lf 3288703019) (lf 9150503893848021368884) (lf 3288703019) (lf 3288703019)) (node (lf 5839167571) (lf 134705744510984) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 127555160834096) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 1144014369366392856) (lf 1695919) (lf 1695919)) (node (lf 819754100241744018) (lf 9371954895824997842998) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101304989) (lf 1130517866820010022) (lf 15101304989) (lf 15101304989)) (lf 3408183)) (node (node (lf 153933305790484) (lf 7822239228152575868956) (lf 153933305790484) (lf 153933305790484)) (node (lf 35738356244511) (lf 9150539929242110165056) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108016365787996386) (lf 936830091722391560) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3539321)) (node (node (lf 55528894275589) (lf 11543199788) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 125358553464916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007269) (lf 8560172037099036901396) (lf 2007269) (lf 2007269)) (lf 98965375221812))) (node (node (node (lf 13221601413) (lf 1106026) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 9371972909123995729972) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1130500273425743892) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 114361960628286) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 136347495497752) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 1008911876090232890) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105784551419033653416149022) (lf 1130507971886301232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522881)) (node (node (lf 1279038238836817932) (lf 105563585773596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139650863194294) (lf 12885770304) (lf 139650863194294) (lf 139650863194294)) (node (lf 7449960491) (lf 12348801032) (lf 7449960491) (lf 7449960491)) (lf 94567060045848)) (node (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 1144031961552863318) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130775) (lf 12349259798) (lf 16712130775) (lf 16712130775)) (lf 100062672109579))) (node (node (node (lf 221195) (lf 981870486713761816) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 12214288438) (lf 12819226795) (lf 12819226795)) (node (lf 1540295949585891350) (lf 16845553686) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3522841)) (node (node (lf 15944596496389) (lf 14630469656) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925142) (lf 1117009263874179130) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024067) (lf 138004682702958) (lf 6913024067) (lf 6913024067)) (lf 3408215)) (node (node (lf 121506572181645) (lf 117658213859356) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744817) (lf 1026940568519524424) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324303) (lf 91268860657676) (lf 69826438324303) (lf 69826438324303)) (lf 123151744958475)) (node (node (lf 15503646887) (lf 139649520484396) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 126458870415456) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016057) (lf 936849887898239002) (lf 16712016057) (lf 16712016057)) (lf 136347495383051)))) (node (node (node (node (lf 548883) (lf 1117009263874179083) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 8412580087702768582708) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 137998775795720) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445881521099734106302) (lf 7010555475006696325162) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6346382602072256233604) (lf 98963160465432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 8043735279319965663286) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 138001058660388) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 47830433718291) (lf 94568469331996) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414162721943142426) (lf 868410) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099005867796758692) (lf 138002266046538) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3482023)) (node (node (lf 11208532131) (lf 819749694074175532) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 125358016593996) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056439) (lf 96766955749396) (lf 2056439) (lf 2056439)) (lf 1116978477548142603))) (node (node (node (lf 1597603) (lf 1144034161448697946) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 9150539922645040398388) (lf 3288703013) (lf 3288703013)) (node (lf 5839151123) (lf 1130496974353940492) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 1044939579503476798) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 475160) (lf 3288473613) (lf 3288473613)) (node (lf 169328347742228) (lf 1035927976967716918) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 963875880487796800) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365787996326) (lf 1044917583901540360) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3359103)) (node (node (lf 11611185315) (lf 8412580083304722071596) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 136353669906516) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 127553281785876) (lf 8523817079) (lf 8523817079)) (lf 954862086377865268))) (node (node (node (lf 882795696851353733) (lf 136348770959466) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7449485359) (lf 1144013269855191092) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 16845537300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 13154107460) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 981901273039798296) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 12885426234) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 1103496269726875696) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 156132597465100) (lf 10469572636) (lf 156132597465100) (lf 156132597465100)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 13153894408) (lf 61030076604459) (lf 61030076604459)) (lf 100064618266648)) (node (node (lf 8412526040113556504708) (lf 8486484153190006341676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981896882577490058) (lf 8486529214475047567450) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114783927) (lf 1071957876451164182) (lf 17114783927) (lf 17114783927)) (lf 105557411708939))) (node (node (node (lf 1269899) (lf 10469212184) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 7822284278442500816950) (lf 16040583343) (lf 16040583343)) (node (lf 15101255893) (lf 1130534358420930582) (lf 15101255893) (lf 15101255893)) (lf 3277083)) (node (node (lf 46732801155093) (lf 1144037459110920216) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 1144031961552699450) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 6375596059) (lf 9150566931048665137180) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 15033172040) (lf 12953526449) (lf 12953526449)) (node (lf 139654017630382) (lf 7010555458514021908492) (lf 139654017630382) (lf 139654017630382)) (lf 136348502523928)) (node (node (lf 15637733541) (lf 7896026217641687826484) (lf 15637733541) (lf 15637733541)) (node (lf 990906280989769868) (lf 126459138850916) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105595) (lf 111061009776666) (lf 2105595) (lf 2105595)) (lf 12886040640)))) (node (node (node (node (lf 1138821) (lf 1026938371845161046) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 9150449850652492824628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 138000520839176) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249067233) (lf 114360618450986) (lf 17249067233) (lf 17249067233))) (node (node (lf 1187979) (lf 100059450884120) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 8486466144289054965814) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 1103509463061299236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244337)) (node (node (lf 84022336846697872777953286) (lf 8043591149838238384156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559197) (lf 17046683706) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118798886) (lf 138004279394398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547)) (node (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 136353133035596) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056419) (lf 936849887495585812) (lf 2056419) (lf 2056419)) (lf 954857684640038923))) (node (node (node (lf 1409359877) (lf 15301640199) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 9371909858729212428340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 16442818572) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 13960151120) (lf 3449251) (lf 3449251))) (node (node (lf 5436219409) (lf 981890277923356696) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 1116992771199942710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 16845717546) (lf 69825498701911) (lf 69825498701911)) (lf 3244351)) (node (node (lf 85232590957989897410068490) (lf 981870486714007580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 9150566950839874437184) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273498697) (lf 101166210138120) (lf 57731273498697) (lf 57731273498697)) (lf 3506559)) (node (node (lf 125905692565667) (lf 918828887084433452) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 828747003898052630) (lf 8523800679) (lf 8523800679)) (lf 12080021511))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 918834384642457654) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1130488178931875862) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 15570108510) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 1117009263874179096) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 589882) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843421) (lf 138001461477438) (lf 1843421) (lf 1843421)) (lf 3342673)) (node (node (lf 86322065875085) (lf 8043735265026314502172) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369008) (lf 1026937269984591944) (lf 21475369008) (lf 21475369008)) (node (lf 876589) (lf 15972810760) (lf 876589) (lf 876589)) (lf 105557411430411)) (node (node (lf 10846928735012479320070) (lf 1026915280154820652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 9371972930014716657754) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 111060741341206) (lf 2039929) (lf 2039929)) (lf 119852807700491))) (node (node (node (lf 80999653353768227677749252) (lf 94562832187416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8412580088802280210486) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034138836) (lf 1130500273828397082) (lf 15034138836) (lf 15034138836)) (lf 3391773)) (node (node (lf 117108525670547) (lf 1144039658134208536) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 14630469690) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 16443277380) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 12953297041) (lf 1035913683316555804) (lf 12953297041) (lf 12953297041)) (node (lf 5033730115) (lf 15301640264) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 127552744914956) (lf 974947) (lf 974947)) (lf 810733704162213916)) (node (node (lf 12416589989) (lf 819754095341912116) (lf 12416589989) (lf 12416589989)) (node (lf 5436465227) (lf 136354743648356) (lf 5436465227) (lf 5436465227)) (node (lf 2105565) (lf 104464611000356) (lf 2105565) (lf 2105565)) (lf 1105992)))) (node (node (node (node (lf 1204359) (lf 14362435670) (lf 1204359) (lf 1204359)) (node (lf 95668988559498) (lf 1116991671688036404) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912791199888) (lf 2056200) (lf 114912791199888) (lf 114912791199888)) (node (lf 17248821441) (lf 1071957878195994672) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 1026920777309929496) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 8412697182392592056374) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 1130507971215212582) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 117657878806662) (lf 98966515908636) (lf 117657878806662) (lf 117657878806662)) (node (lf 864795044384964764) (lf 9371864829330008408128) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 135805726957799) (lf 9395339272) (lf 135805726957799) (lf 135805726957799)) (lf 3424633)) (node (node (lf 15235113123) (lf 981879282807029804) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 119860995244116) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859763) (lf 104463537258516) (lf 1859763) (lf 1859763)) (lf 11543863340))) (node (node (node (lf 2483134469) (lf 1117018061242564708) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 123157382692916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1103509461450686476) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 114361558089808) (lf 3211529) (lf 3211529))) (node (node (lf 1450129) (lf 12885426200) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424645268) (lf 9372062982216054931510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451407) (lf 1103509463463952426) (lf 69825364451407) (lf 69825364451407)) (lf 3375425)) (node (node (lf 981870491076804746) (lf 7822284264148849655836) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117047) (lf 9371972915721065496640) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257893) (lf 11811553288) (lf 15638257893) (lf 15638257893)) (lf 117656804573195)) (node (node (lf 15369347237) (lf 8412634126500250615852) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 9371972927815693402198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 8560036930209727168534) (lf 7986798647) (lf 7986798647)) (lf 100059450884107))) (node (node (node (lf 40133852274697) (lf 819740897712504856) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 1008906378532044854) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1130500273559961622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 1071984262045827166) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 14362001432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 13690830906) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821457) (lf 138002266783818) (lf 17248821457) (lf 17248821457)) (lf 3473749)) (node (node (lf 12684861589) (lf 9150539909450900865052) (lf 12684861589) (lf 12684861589)) (node (lf 106115691389105) (lf 117654858416200) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999)) (lf 116553869885451)) (node (node (lf 12282290339) (lf 11543593004) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082829) (lf 136354072559706) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924200) (lf 8560226081394077073430) (lf 25233924200) (lf 25233924200)) (lf 9329000506))) (node (node (node (lf 95117487743109) (lf 1144008871808172056) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 9150449851752004452406) (lf 11879702701) (lf 11879702701)) (node (lf 16644833492) (lf 16845586458) (lf 16644833492) (lf 16644833492)) (lf 3195173)) (node (node (lf 117110136348821) (lf 139646433312792) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 15033172026) (lf 16711622837) (lf 16711622837)) (node (lf 128108474425541) (lf 16443375696) (lf 128108474425541) (lf 128108474425541)) (lf 3375457)) (node (node (lf 12886179984) (lf 1144000075715657756) (lf 12886179984) (lf 12886179984)) (node (lf 15235326147) (lf 16643981384) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 82473304375316) (lf 811059) (lf 811059)) (lf 954848888546885643)) (node (node (lf 101166882275492) (lf 954862082686664756) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 139653412798566) (lf 7449731147) (lf 7449731147)) (node (lf 1153058959936684220) (lf 12349390886) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 13690830859))))) (node (node (node (node (node (lf 286725) (lf 14227767303) (lf 286725) (lf 286725)) (node (lf 127555698294948) (lf 1144013269854797876) (lf 127555698294948) (lf 127555698294948)) (node (lf 1712209) (lf 139654620758136) (lf 1712209) (lf 1712209)) (node (lf 1720444884563509310) (lf 114360350015526) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112710479093893) (lf 918833285130780696) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 918834386655871030) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 1130534358689366042) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711)) (node (node (lf 954862087049461892) (lf 7822194192156302082076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 126450951569466) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099005867797004452) (lf 16846225512) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383)) (node (node (lf 2617548835) (lf 810742498040643628) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 119860458373196) (lf 46734143692867) (lf 46734143692867)) (node (lf 2007267) (lf 91269397528596) (lf 2007267) (lf 2007267)) (lf 1026906483658555403))) (node (node (node (lf 1597579) (lf 119853881704459) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 8412670159695316156468) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 138004279394312) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 8781695110963702595632) (lf 3219847) (lf 3219847))) (node (node (lf 927837190414745734) (lf 105557411708952) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1482805) (lf 1026920777712959542) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 137999850127398) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 153933305790472) (lf 8043600157037493141532) (lf 153933305790472) (lf 153933305790472)) (node (lf 69823350956091) (lf 9371900858127027437632) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266394278) (lf 81370168852488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 1116987273641410604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839556) (lf 126458065109076) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007253) (lf 111060607123476) (lf 2007253) (lf 2007253)) (lf 918833285130780683))) (node (node (node (lf 11074183301) (lf 868363) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 138001058529300) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244301) (lf 12751454270) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 112157300195352) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1026926274868150330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424664121374) (lf 16443113520) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 156132597514260) (lf 9150449837458353291292) (lf 156132597514260) (lf 156132597514260)) (node (lf 139650863194286) (lf 1116998268758081600) (lf 139650863194286) (lf 139650863194286)) (node (lf 7181459499) (lf 127555697704968) (lf 7181459499) (lf 7181459499)) (lf 94560952975371)) (node (node (lf 125906229502117) (lf 9150539918246993887276) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 136353804124246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130743) (lf 936849887629803542) (lf 16712130743) (lf 16712130743)) (lf 12214919222))) (node (node (node (lf 352267) (lf 1026906483658555416) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1116992771199549494) (lf 16040452267) (lf 16040452267)) (node (lf 1540295950055694358) (lf 1130514567211335702) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3162395)) (node (node (lf 29139004497941) (lf 1117012562409111576) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1144030862041055290) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181459523) (lf 16443228222) (lf 7181459523) (lf 7181459523)) (lf 3424599)) (node (node (lf 8117414155484147122316) (lf 8265123215508996046876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559295) (lf 14630469704) (lf 17248559295) (lf 17248559295)) (node (lf 140203773452495) (lf 828755799320117260) (lf 140203773452495) (lf 140203773452495)) (lf 125351036649483)) (node (node (lf 8486322024707295297670) (lf 819754092120686644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 15033253984) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302812360888) (lf 1044936278955327514) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 105562445267008)))) (node (node (node (node (lf 548899) (lf 1144030862041055243) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 8486367063997741006900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388905489) (lf 137999044263944) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153061709118619838) (lf 12349423658) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7526974222789667537028) (lf 12080021528) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (node (lf 1126020867820241098) (lf 1130507971080994852) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244331)) (node (node (lf 30238650343447) (lf 9150359765465805717532) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834533905444192282) (lf 136347495776314) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892455) (lf 1130531063375659082) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 11476967587) (lf 7084369473998944649260) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 126457528238156) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651)) (lf 1144000075715018763))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288702989) (lf 9371900851529957670964) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 136347495383064) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 126456051843126) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 1130500274902138922) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)) (node (node (lf 50031738740763) (lf 9371765730346996776988) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 117660629778496) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720846502) (lf 101165404733448) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 12148056227) (lf 864785693569187884) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874249) (lf 139652204838996) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147495) (lf 130851816718356) (lf 8121147495) (lf 8121147495)) (lf 963869282075574283))) (node (node (node (lf 1105927) (lf 139647037456490) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (node (lf 186922681532436) (lf 1130514567077117972) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260687) (lf 127556503011396) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 1026937269984591896) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 1116998268757737530) (lf 105015777091763) (lf 105015777091763)) (node (lf 23623114846) (lf 1130517867491098672) (lf 23623114846) (lf 23623114846)) (lf 3293515)) (node (node (lf 10537361557) (lf 1116978477548503068) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 9372062987713613070400) (lf 175926223028272) (lf 175926223028272)) (node (lf 13355938164155175485482) (lf 13959299080) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 100059182202891)) (node (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1026940568922259546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781975) (lf 104463671476246) (lf 16577781975) (lf 16577781975)) (lf 9328721978))) (node (node (node (lf 1400971) (lf 1116978477548142616) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 7896071254737473241142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711868629) (lf 1130493676758532122) (lf 16711868629) (lf 16711868629)) (lf 3293467)) (node (node (lf 46732801187861) (lf 125351439925272) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1026940568519524410) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 138001460740158) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 4228112407) (lf 1026906484061798428) (lf 4228112407) (lf 4228112407)) (node (lf 17248559289) (lf 1144037459110920264) (lf 17248559289) (lf 17248559289)) (node (lf 131407076245678) (lf 7674638245168773726220) (lf 131407076245678) (lf 131407076245678)) (lf 774704900767711243)) (node (node (lf 12416589991) (lf 8043600170231632674868) (lf 12416589991) (lf 12416589991)) (node (lf 990904631520952460) (lf 15301689444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056413) (lf 91270471270436) (lf 2056413) (lf 2056413)) (lf 116557561364552)))) (node (node (node (node (lf 1204357) (lf 1035945571099918422) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 9371810779537410097204) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556881) (lf 16845832200) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249067201) (lf 127554758180906) (lf 17249067201) (lf 17249067201))) (node (node (lf 1187975) (lf 864791188308672536) (lf 1187975) (lf 1187975)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (node (lf 1126020317460381850) (lf 1130496976098770982) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309873)) (node (node (lf 84023517546408279781031942) (lf 8412526031313100505116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 1144050653250650170) (lf 12685058221) (lf 12685058221)) (node (lf 13208400238713586335782) (lf 138004682096734) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3252619)) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 139651667968076) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056403) (lf 101165002637332) (lf 2056403) (lf 2056403)) (lf 963864884028997643))) (node (node (node (lf 2483101701) (lf 15301640203) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 119858847760436) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 16845471756) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 1507422) (lf 3514795) (lf 3514795))) (node (node (lf 1187981) (lf 1008911876090232856) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424759956) (lf 1144014369366818870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 1130514568553513002) (lf 53332690001951) (lf 53332690001951)) (lf 3277119)) (node (node (lf 120407060603027) (lf 1026906483658801180) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 9371954901322555981888) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755017) (lf 11140382728) (lf 66527500755017) (lf 66527500755017)) (lf 3539327)) (node (node (lf 125906229436579) (lf 963864884029227052) (lf 125906229436579) (lf 125906229436579)) (node (lf 50032947060803) (lf 123159664394326) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800663) (lf 84672461881366) (lf 8523800663) (lf 8523800663)) (lf 12080021515))) (node (node (node (lf 1237127) (lf 16644137080) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 954863182198292534) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 1130493676490096662) (lf 14832804037) (lf 14832804037)) (node (lf 3162391) (lf 15972810846) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 1144030862041055256) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 136347495497786) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305041) (lf 138001864130628) (lf 15101305041) (lf 15101305041)) (lf 3375445)) (node (node (lf 103914386186381) (lf 8412670146501176623132) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 14227767368) (lf 106115691421881) (lf 106115691421881)) (node (lf 827469) (lf 114355518177288) (lf 827469) (lf 827469)) (lf 9328721944)) (node (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996997) (lf 126458467762266) (lf 5167996997) (lf 5167996997)) (node (lf 206716307161192) (lf 114359276273686) (lf 206716307161192) (lf 206716307161192)) (lf 119856096297018))) (node (node (node (lf 81000833945388945089052676) (lf 954857684640038936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474381430828) (lf 8486367065097252634678) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 136354475983060) (lf 138001058578458) (lf 136354475983060) (lf 136354475983060)) (lf 3440925)) (node (node (lf 117110136283283) (lf 15435874328) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 1117012562409111610) (lf 16711622839) (lf 16711622839)) (node (lf 6778806309) (lf 16845930564) (lf 6778806309) (lf 6778806309)) (lf 3277151)) (node (node (lf 15100780689) (lf 126454307012636) (lf 15100780689) (lf 15100780689)) (node (lf 11880144581317376901187) (lf 1117018059967332424) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 974931) (lf 8781695091172493295628) (lf 974931) (lf 974931)) (lf 85765799510027)) (node (node (lf 15637815461) (lf 100067638165556) (lf 15637815461) (lf 15637815461)) (node (lf 6376005711) (lf 139653278580836) (lf 6376005711) (lf 6376005711)) (node (lf 2105533) (lf 114360215797796) (lf 2105533) (lf 2105533)) (lf 1138760)))) (node (node (node (node (lf 1335431) (lf 1117010364392734806) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8412634130898297126964) (lf 1417261) (lf 1417261)) (node (lf 123159329751184) (lf 138002265882632) (lf 123159329751184) (lf 123159329751184)) (node (lf 1157564758855778496) (lf 104465416306736) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1695883) (lf 1035927976698888216) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 981884781439172662) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 16443031590) (lf 14832853149) (lf 14832853149)) (lf 3506485)) (node (node (lf 963870385950048390) (lf 9150395794262824747036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 8043735284817523802176) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 936825693675814920) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 1351717) (lf 1026915279751823404) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 9150566961834990714964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 855765299369590804) (lf 1728691) (lf 1728691)) (lf 1116987273641295883))) (node (node (node (lf 2483200005) (lf 1144039658134208523) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123788) (lf 1026919678201331764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 1130534357749841932) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 130854232637534) (lf 3227913) (lf 3227913))) (node (node (lf 1712273) (lf 1116998268757737496) (lf 1712273) (lf 1712273)) (node (lf 1499191) (lf 918839882200645690) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 1130531061228175402) (lf 69825364451359) (lf 69825364451359)) (lf 3408193)) (node (node (lf 119857170497674) (lf 8043645193033766928412) (lf 119857170497674) (lf 119857170497674)) (node (lf 140200686117039) (lf 1035933474525855808) (lf 140200686117039) (lf 140200686117039)) (node (lf 16712016103) (lf 104465953177608) (lf 16712016103) (lf 16712016103)) (lf 85770966892568)) (node (node (lf 12148056197) (lf 918828889097732140) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 126458199326806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 93468555034646) (lf 7986667575) (lf 7986667575)) (lf 954863182198259723))) (node (node (node (lf 9739988966106397196292) (lf 85765799510040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 1026920777309962294) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 138001058545686) (lf 1761367) (lf 1761367)) (lf 3375385)) (node (node (lf 1220629) (lf 1144031961552699416) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1144026463994478650) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 138002669437008) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 14832345237) (lf 9371900838335818137628) (lf 14832345237) (lf 14832345237)) (node (lf 12953575609) (lf 14362001480) (lf 12953575609) (lf 12953575609)) (node (lf 69826438324327) (lf 6272586616372495335436) (lf 69826438324327) (lf 69826438324327)) (lf 116557561364504)) (node (node (lf 15503515811) (lf 1116987273641803820) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849541) (lf 139652607492186) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130793) (lf 8781695096670051434518) (lf 16712130793) (lf 16712130793)) (lf 1105978))) (node (node (node (lf 95118293082253) (lf 819754091852234776) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 12214403126) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 1130514567479771162) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 117110136283269) (lf 16643981336) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 1144037459110920250) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425509) (lf 16846028880) (lf 128108474425509) (lf 128108474425509)) (lf 3408225)) (node (node (lf 15033663632) (lf 136349911810076) (lf 15033663632) (lf 15033663632)) (node (lf 14161633475) (lf 17046683720) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 84672327663636) (lf 679987) (lf 679987)) (lf 954848892238331932)) (node (node (lf 1044936280432230564) (lf 981883680853540916) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449862223) (lf 9372063008604333998182) (lf 7449862223) (lf 7449862223)) (node (lf 2089087) (lf 1044936279760633894) (lf 2089087) (lf 2089087)) (lf 13691347020))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 7822284277342989189172) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 137998104625160) (lf 44535523156041) (lf 44535523156041)) (node (lf 140204310388927) (lf 11140841510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112711552835717) (lf 981883680853491736) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 112162400469046) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224209946) (lf 1130494776941264932) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309863)) (node (node (lf 954862087519248516) (lf 8412490002516081475612) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814629402) (lf 15435874362) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003056068993060733092) (lf 16846274670) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457387)) (node (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 9150566957436944203852) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007251) (lf 6494019607249497178132) (lf 2007251) (lf 2007251)) (lf 10469212171))) (node (node (node (lf 1335443) (lf 14630469639) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 954862084163272756) (lf 3020251173) (lf 3020251173)) (node (lf 6107619411) (lf 1130488178260787212) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 12752191550) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 116553870163992) (lf 1187857) (lf 1187857)) (node (lf 169328347856932) (lf 125356540198966) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 1103509463195516966) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 153933305774088) (lf 8412535038512355262492) (lf 153933305774088) (lf 153933305774088)) (node (lf 35738356211743) (lf 8412679173491640680512) (lf 35738356211743) (lf 35738356211743)) (node (lf 1071984270166999206) (lf 1071938082556772360) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 1144008871808286764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 14227947604) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007221) (lf 114359142055956) (lf 2007221) (lf 2007221)) (lf 954862086109429812))) (node (node (node (lf 13221666949) (lf 1138794) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 12080463924) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 1130507970007253012) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162383) (lf 127556100358206) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 13690830872) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1035933474257109050) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658228184424395685918) (lf 16845766704) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359043)) (node (node (lf 156132597514252) (lf 9371810766343270563868) (lf 156132597514252) (lf 156132597514252)) (node (lf 1144019871287656622) (lf 1144019866924957760) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181262891) (lf 130854232637448) (lf 7181262891) (lf 7181262891)) (lf 98965106622488)) (node (node (lf 125905692565637) (lf 117659287601196) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 139652339056726) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114783975) (lf 101165136855062) (lf 17114783975) (lf 17114783975)) (lf 12214255627))) (node (node (node (lf 614411) (lf 1035913683047514136) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1144014369366425654) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 137998776385558) (lf 14430134423) (lf 14430134423)) (lf 3195163)) (node (node (lf 46731190542357) (lf 1144034160575987736) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1026938369496236090) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 16845881406) (lf 15504023779) (lf 15504023779)) (lf 3490135)) (node (node (lf 2080595991) (lf 8412697168098940895260) (lf 2080595991) (lf 2080595991)) (node (lf 12953559225) (lf 1117012562409111624) (lf 12953559225) (lf 12953559225)) (node (lf 140203773452463) (lf 7010528436916257636364) (lf 140203773452463) (lf 140203773452463)) (lf 1105944)) (node (node (lf 11879637157) (lf 7084369478396991160372) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989769924) (lf 136354475212896) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2089211) (lf 1071957876719599642) (lf 2089211) (lf 2089211)) (lf 12886007872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902372551442443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 864790091615698996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 137999849668616) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153061709118554302) (lf 936849888971980842) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 7527046280383705464964) (lf 1116991671687872536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 9371900852629469298742) (lf 3557187619) (lf 3557187619)) (node (lf 1126020867820241050) (lf 16443015204) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178801)) (node (node (lf 47830836387863) (lf 6715425576528734748700) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559221) (lf 139646433312826) (lf 12953559221) (lf 12953559221)) (node (lf 61029942616103) (lf 138002668699728) (lf 61029942616103) (lf 61029942616103)) (lf 3391859)) (node (node (lf 12013838499) (lf 7527091331768779194412) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 13691076684) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023635) (lf 882806691967041556) (lf 2023635) (lf 2023635)) (lf 810742494416699403))) (node (node (node (lf 1089541) (lf 15033171979) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 138001058463756) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 13154844740) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 139646432919576) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 9371981917422762115126) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034719) (lf 138001058709546) (lf 53332690034719) (lf 53332690034719)) (lf 3506491)) (node (node (lf 85231410240267290920763402) (lf 864776894657544220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 9371909865326282195008) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 10334978056) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 15369281699) (lf 105564659515436) (lf 15369281699) (lf 15369281699)) (node (lf 1477237857751474244) (lf 8412697199984778100822) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 8121147479) (lf 936830092662407188) (lf 8121147479) (lf 8121147479)) (lf 981883680853491723))) (node (node (node (lf 73735) (lf 139646433312779) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 139650057355316) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 137998642167828) (lf 14295916741) (lf 14295916741)) (node (lf 3293455) (lf 13959413840) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 116555346771992) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1144019866924613690) (lf 101717107957911) (lf 101717107957911)) (node (lf 23623114832) (lf 138000521216048) (lf 23623114832) (lf 23623114832)) (lf 3457357)) (node (node (lf 10537361549) (lf 918820093004709916) (lf 10537361549) (lf 10537361549)) (node (lf 175926223028272) (lf 112157300195400) (lf 175926223028272) (lf 175926223028272)) (node (lf 876645) (lf 770056) (lf 876645) (lf 876645)) (lf 3892510731)) (node (node (lf 56628540137507) (lf 9371927868729675431980) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 125358956118106) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 107762206408726) (lf 16577781943) (lf 16577781943)) (lf 116553870163979))) (node (node (node (lf 1663115) (lf 1144000075715018776) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8043645207327418089526) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 1130494776270176282) (lf 16711950551) (lf 16711950551)) (lf 3326235)) (node (node (lf 83417800140907063963435012) (lf 15301640216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 1035947767908483130) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504007331) (lf 1130531062570352702) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 17248559281) (lf 1035953265466703944) (lf 17248559281) (lf 17248559281)) (node (lf 139654017433774) (lf 12349177868) (lf 139654017433774) (lf 139654017433774)) (lf 810733703893778460)) (node (node (lf 15637815463) (lf 8412535051706494795828) (lf 15637815463) (lf 15637815463)) (node (lf 990906280989720716) (lf 1117018059967381604) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056381) (lf 7010528450110397169700) (lf 2056381) (lf 2056381)) (lf 117657073008712)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 95669055742090) (lf 1026919677798449204) (lf 95669055742090) (lf 95669055742090)) (node (lf 123159329751244) (lf 138001460477960) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018081) (lf 8781695107665167712298) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433745) (lf 954863182198259736) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 9371909859828724056118) (lf 3959840787) (lf 3959840787)) (node (lf 15101305051) (lf 1130500274633703462) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 118209782145171) (lf 8486313007608072929308) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 12885491776) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777123) (lf 1103512766159634536) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)) (node (node (lf 15235080355) (lf 9371765739143089799212) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8043744303011894837332) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056371) (lf 1044936278552674324) (lf 2056371) (lf 2056371)) (lf 94567328989228))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 9150566944242804670516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 1130517865075179532) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 15570763880) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 1035933474257109016) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 136351656640566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909938767) (lf 1130517867088445482) (lf 52232909938767) (lf 52232909938767)) (lf 3309887)) (node (node (lf 85772310036618) (lf 10469457948) (lf 85772310036618) (lf 85772310036618)) (node (lf 96114251522628260181950494) (lf 1026926275271098432) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66527500738633) (lf 101166478606344) (lf 66527500738633) (lf 66527500738633)) (lf 9059893259)) (node (node (lf 12148121765) (lf 94565114118188) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1026938369899003990) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 90170020102166) (lf 8523800631) (lf 8523800631)) (lf 1116991671687872523))) (node (node (node (lf 1368199) (lf 17046683659) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 963870381587251254) (lf 7449600047) (lf 7449600047)) (node (lf 14832803989) (lf 1130494776001740822) (lf 14832803989) (lf 14832803989)) (node (lf 3227927) (lf 130857453863016) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 981902372551442456) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 981896874993221690) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843409) (lf 2007224) (lf 1843409) (lf 1843409)) (lf 3391829)) (node (node (lf 121506572230797) (lf 954848890023739420) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 981902372551442504) (lf 106115691421873) (lf 106115691421873)) (node (lf 827437) (lf 1044949469739221000) (lf 827437) (lf 827437)) (lf 112159246352408)) (node (node (lf 10847144912193109417990) (lf 9150611975841031946284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167947789) (lf 14630600794) (lf 5167947789) (lf 5167947789)) (node (lf 206716307161192) (lf 10067099670) (lf 206716307161192) (lf 206716307161192)) (lf 9060565050))) (node (node (node (lf 81000834017446539126980612) (lf 94565113888792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 864791191127326774) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16644751572) (lf 1130507970409906202) (lf 16644751572) (lf 16644751572)) (lf 3490077)) (node (node (lf 99516339626117) (lf 868376) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 1144034160575987770) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 16443326538) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 15101075613) (lf 10469851164) (lf 15101075613) (lf 15101075613)) (node (lf 13624713411) (lf 15435874376) (lf 13624713411) (lf 13624713411)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899)) (lf 864776894657298443)) (node (node (lf 15637880997) (lf 9371765743541136310324) (lf 15637880997) (lf 15637880997)) (node (lf 7449747535) (lf 15435907174) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 127554355527716) (lf 2007229) (lf 2007229)) (lf 981896874993221643)))) (node (node (node (node (lf 1597575) (lf 1144031961552699403) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 918833287144243252) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329734800) (lf 138002668584968) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162371) (lf 114361021104176) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 100062672109592) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 16845684774) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 117659959222406) (lf 9371756723147742019612) (lf 117659959222406) (lf 117659959222406)) (node (lf 35738356244535) (lf 8412670166292385923136) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526567) (lf 855765297221763080) (lf 131407143526567) (lf 131407143526567)) (lf 3473785)) (node (node (lf 29140078338053) (lf 1035922479140782124) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878448541828) (lf 9371927890719907987540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224480056518695862450) (lf 8781505944386189901844) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 864790088797028363))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 125356405981236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043744303020015894674) (lf 1130488178797658132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 1071984267011932264) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 1144019866924613656) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 954868679756480570) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 1130534359763107882) (lf 69825364418639) (lf 69825364418639)) (lf 3440961)) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 126456722931776) (lf 140200551833775) (lf 140200551833775)) (node (lf 16712016101) (lf 1507336) (lf 16712016101) (lf 16712016101)) (lf 85763786211339)) (node (node (lf 15369412773) (lf 112161729380396) (lf 15369412773) (lf 15369412773)) (node (lf 113813212455107) (lf 9371981935014948159574) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114800375) (lf 96767089967126) (lf 17114800375) (lf 17114800375)) (lf 963870381587218443))) (node (node (node (lf 1138699) (lf 864776894657298456) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 1035927976698921014) (lf 16040468655) (lf 16040468655)) (node (lf 1540295950055694418) (lf 1130507970141470742) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3408153)) (node (node (lf 29138736029715) (lf 1008926169741606936) (lf 29138736029715) (lf 29138736029715)) (node (lf 7010591510958326464662) (lf 981901273039798330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 16845832286) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 12684861581) (lf 8486466129995403804700) (lf 12684861581) (lf 12684861581)) (node (lf 141300197744825) (lf 1144031961552699464) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076833871) (lf 828752500785184780) (lf 61030076833871) (lf 61030076833871)) (lf 117653515730955)) (node (node (lf 12282355879) (lf 1144008871808679980) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 9372063002007264231514) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018089) (lf 7453250302382673575962) (lf 17249018089) (lf 17249018089)) (lf 475147))) (node (node (node (lf 112710479126669) (lf 98959939239960) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460911) (lf 1116992771199664182) (lf 12953460911) (lf 12953460911)) (node (lf 52232909905947) (lf 1130517866014703642) (lf 52232909905947) (lf 52232909905947)) (lf 3162407)) (node (node (lf 810733704834072708) (lf 17046683672) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 125351439925306) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 125909316706469) (lf 2007134) (lf 125909316706469) (lf 125909316706469)) (lf 3440993)) (node (node (lf 15033958556) (lf 139648446742556) (lf 15033958556) (lf 15033958556)) (node (lf 15235375299) (lf 8412670172889455689804) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 6272631656766815633428) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963856087935844363)) (node (node (lf 127555161342116) (lf 98963160514612) (lf 127555161342116) (lf 127555161342116)) (node (lf 14027448523) (lf 16643981418) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 104464745218086) (lf 69826438225983) (lf 69826438225983)) (lf 1117004865827602443))))) (node (node (node (node (node (lf 286739) (lf 14228217940) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 8043645206227906461748) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412361) (lf 134700106678280) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153061709118619886) (lf 127554489745446) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 112711552966797) (lf 1026919677798285336) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 1130496975964553252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 1237015) (lf 774704904928591900) (lf 1237015) (lf 1237015)) (node (lf 1414164371814563866) (lf 1144040757645852730) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1099004218327990436) (lf 1130517869235929162) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1026932872340865100) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007219) (lf 7010555462912068419604) (lf 2007219) (lf 2007219)) (lf 10470121500))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 116560312827956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1130494775330652172) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 936853188446388286) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 7114014744) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856916) (lf 9371972910223507357750) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (lf 3391803)) (node (node (lf 1269787) (lf 8486322014807327686684) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 8486466149786613104704) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108013067185963174) (lf 10066509832) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 7896071249239915102252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 1144030862041235540) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 9932881940) (lf 2023543) (lf 2023543)) (lf 954862082686615563))) (node (node (node (lf 13221798021) (lf 136347495776267) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1116991671688314932) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 16442884116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 114362363281476) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 1117004865827602456) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 105560230330426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658223678075989245982) (lf 1130514568956166192) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457353)) (node (node (lf 1279038238836817932) (lf 85769021095964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139650796011694) (lf 136352327729216) (lf 139650796011694) (lf 139650796011694)) (node (lf 61030076801067) (lf 12751192072) (lf 61030076801067) (lf 61030076801067)) (lf 98965375057944)) (node (node (lf 125906229436549) (lf 9371909854331165917228) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300426) (lf 123159932829786) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114783959) (lf 1044936278686892054) (lf 17114783959) (lf 17114783959)) (lf 12214951990))) (node (node (node (lf 1155211) (lf 85769020735512) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 7527136373262611120182) (lf 16040452263) (lf 16040452263)) (node (lf 135254360342678) (lf 1130531059885998102) (lf 135254360342678) (lf 135254360342678)) (lf 3244315)) (node (node (lf 29138736029701) (lf 15033171992) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 14362001466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 12953559217) (lf 1144034160575987784) (lf 12953559217) (lf 12953559217)) (node (lf 139654017630414) (lf 7453250294686092181516) (lf 139654017630414) (lf 139654017630414)) (lf 196619)) (node (node (lf 12416508069) (lf 7822239241346715402292) (lf 12416508069) (lf 12416508069)) (node (lf 936861435992506508) (lf 139653010145376) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056411) (lf 107762474844186) (lf 2056411) (lf 2056411)) (lf 12885426187)))) (node (node (node (node (lf 1106053) (lf 1008923970718318603) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 105565196386356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502292496) (lf 138000118136840) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249067257) (lf 1044936280029069354) (lf 17249067257) (lf 17249067257))) (node (node (lf 81605370723245044590002182) (lf 1144013269854748696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 8043744286519220420662) (lf 3557187603) (lf 3557187603)) (node (lf 1126020867820175514) (lf 16845668388) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211569)) (node (node (lf 47832447000599) (lf 7084360458003596869660) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559213) (lf 16643981370) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012188368994) (lf 1130534362313244752) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424627)) (node (node (lf 15235063971) (lf 8412535047308448284716) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1117004865827848268) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023603) (lf 12349243412) (lf 2023603) (lf 2023603)) (lf 94561892663307))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 9150548929844295155764) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130507969470382092) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 13557497930) (lf 3416479) (lf 3416479))) (node (node (lf 5435957257) (lf 954868679756480536) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447573) (lf 12214681654) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001999) (lf 1130507971483648042) (lf 53332690001999) (lf 53332690001999)) (lf 3522875)) (node (node (lf 85232590831888008332066826) (lf 954848888547131420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 119859653066816) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 11006148616) (lf 66527500755045) (lf 66527500755045)) (lf 3441023)) (node (node (lf 99517413499043) (lf 9371810775139363586092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477237857281671176) (lf 119861129461846) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8121147447) (lf 8560226080294565445652) (lf 8121147447) (lf 8121147447)) (lf 1026919677798285323))) (node (node (node (lf 188423) (lf 139647305891946) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 864791188308705334) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 1130534358286712852) (lf 14295916693) (lf 14295916693)) (node (lf 3326223) (lf 127557308317776) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 14227767320) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 125351037042746) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305041) (lf 1130534360165761072) (lf 15101305041) (lf 15101305041)) (lf 3178833)) (node (node (lf 12684861595) (lf 112160655638556) (lf 12684861595) (lf 12684861595)) (node (lf 21475369022) (lf 13690830920) (lf 21475369022) (lf 21475369022)) (node (lf 876621) (lf 15570108424) (lf 876621) (lf 876621)) (lf 105562176487448)) (node (node (lf 56628540203047) (lf 8486529189186280128556) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 9150612001129799385178) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577650871) (lf 8560172038198548529174) (lf 16577650871) (lf 16577650871)) (lf 117653516009483))) (node (node (node (lf 1155085) (lf 810742494416699416) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 8265006136212335362102) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950549) (lf 1130496975293464602) (lf 16711950549) (lf 16711950549)) (lf 3375389)) (node (node (lf 99516339626131) (lf 1117018059967332376) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 119853881704506) (lf 12953526455) (lf 12953526455)) (node (lf 1035953273856082082) (lf 1130534361105285182) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490139)) (node (node (lf 6375858207) (lf 9371972895929856196636) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 125351439925320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144045712428351662) (lf 114358605185036) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 810733698323546123)) (node (node (lf 15637880999) (lf 8486322028001467220020) (lf 15637880999) (lf 15637880999)) (node (lf 1695823) (lf 1144039658134257764) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 7010555471708161441828) (lf 2105589) (lf 2105589)) (lf 119852807815179)))) (node (node (node (node (lf 1597573) (lf 14362001419) (lf 1597573) (lf 1597573)) (node (lf 94569476931722) (lf 12080185396) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322190992) (lf 2007048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 12349472816) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695889) (lf 981884780365135896) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 8265123229802647207990) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 138001058676774) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 100065692762246) (lf 810733701947621404) (lf 100065692762246) (lf 100065692762246)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643239) (lf 1130534363923857512) (lf 128108608643239) (lf 128108608643239)) (lf 3408249)) (node (node (lf 12013887651) (lf 864785690750566444) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 117661971955796) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 1071957876316946452) (lf 1859795) (lf 1859795)) (lf 11543830572))) (node (node (node (lf 1409392645) (lf 1117018059967332363) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123812) (lf 9371927873127721943092) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134419) (lf 137998105296908) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 15973417070) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 105560230330392) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 139650191573046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 138000118562858) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 119857237680266) (lf 1116978477548388380) (lf 119857237680266) (lf 119857237680266)) (node (lf 106115691372719) (lf 125357211287616) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904835916005) (lf 11408850952) (lf 136904835916005) (lf 136904835916005)) (lf 100064618266635)) (node (node (lf 11611185285) (lf 11543314476) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 125358687682646) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798679) (lf 91269531746326) (lf 7986798679) (lf 7986798679)) (lf 1144013269854748683))) (node (node (node (lf 40133852209157) (lf 774704900767711256) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702699) (lf 981884780365168694) (lf 11879702699) (lf 11879702699)) (node (lf 14295802005) (lf 1130496975025029142) (lf 14295802005) (lf 14295802005)) (node (lf 3277079) (lf 8781695128555888640080) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 1008923970718318616) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 112157300195386) (lf 105015642841239) (lf 105015642841239)) (node (lf 2105569) (lf 2056376) (lf 2105569) (lf 2105569)) (lf 3424597)) (node (node (lf 10537312397) (lf 116558702215196) (lf 10537312397) (lf 10537312397)) (node (lf 12953575613) (lf 1008923970718318664) (lf 12953575613) (lf 12953575613)) (node (lf 630829) (lf 81373255860236) (lf 630829) (lf 630829)) (lf 116557292929048)) (node (node (lf 11745419427) (lf 126455380754476) (lf 11745419427) (lf 11745419427)) (node (lf 12248998395249496195084) (lf 1117012562409242714) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 25233924214) (lf 127553416003606) (lf 25233924214) (lf 25233924214)) (lf 7114014731))) (node (node (node (lf 81000834017453136398098442) (lf 11543085080) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1369129474381430800) (lf 105565330604086) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16644833494) (lf 1130511268944838682) (lf 16644833494) (lf 16644833494)) (lf 3522845)) (node (node (lf 117108525670533) (lf 136347495776280) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184565) (lf 123152416636986) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778560549) (lf 16845979722) (lf 6778560549) (lf 6778560549)) (lf 3342687)) (node (node (lf 15101075601) (lf 1116978477548781596) (lf 15101075601) (lf 15101075601)) (node (lf 14161584323) (lf 868424) (lf 14161584323) (lf 14161584323)) (node (lf 811091) (lf 7010438369321756573716) (lf 811091) (lf 811091)) (lf 954848891969896476)) (node (node (lf 15637881009) (lf 864790088797077556) (lf 15637881009) (lf 15637881009)) (node (lf 6375989323) (lf 136354877866086) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 96768163708966) (lf 1810621) (lf 1810621)) (lf 13691314252)))) (node (node (node (node (lf 1204363) (lf 1008926169741606923) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 16845094920) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 11811930160) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 12214255640) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 13745439023113) (lf 7084369465202851627036) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 116561118134336) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805726941351) (lf 9932275720) (lf 135805726941351) (lf 135805726941351)) (lf 3506553)) (node (node (lf 55528894341157) (lf 94565114003500) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 123159530176596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040053) (lf 107762072190996) (lf 2040053) (lf 2040053)) (lf 98960878764043))) (node (node (node (lf 11074117765) (lf 15436177510) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 9150611980239078457396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 1130496974890811412) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 107764890763326) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 589848) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 963875879145439290) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825364418591) (lf 138001058758704) (lf 69825364418591) (lf 69825364418591)) (lf 3506497)) (node (node (lf 15944730714125) (lf 864776897476165660) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 9371981922920320254016) (lf 105565935550638) (lf 105565935550638)) (node (lf 136355080093924) (lf 114361557975048) (lf 136355080093924) (lf 136355080093924)) (lf 85771235328024)) (node (node (lf 15369281669) (lf 9150503889449974857772) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 14362165334) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130791) (lf 855785094336987158) (lf 16712130791) (lf 16712130791)) (lf 100064618692662))) (node (node (node (lf 106507) (lf 954848888546885656) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 100062672142390) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 16442900502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490073)) (node (node (lf 29139004465171) (lf 1026940568519524376) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 14227767354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 134705745166440) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 14832345229) (lf 963856089278496796) (lf 14832345229) (lf 14832345229)) (node (lf 12953575601) (lf 1008926169741606984) (lf 12953575601) (lf 12953575601)) (node (lf 61030076833839) (lf 7010501415318493364236) (lf 61030076833839) (lf 61030076833839)) (lf 119852807421963)) (node (node (lf 15503581351) (lf 136350985551916) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 125359358771296) (lf 121510062301381) (lf 121510062301381)) (node (lf 17249018041) (lf 12349292570) (lf 17249018041) (lf 17249018041)) (lf 1138746))) (node (node (node (lf 112711552868493) (lf 864790088797028376) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460909) (lf 1144014369366540342) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 137999044821018) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 1144050653250650136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115755) (lf 15301640250) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474179749) (lf 2056286) (lf 128108474179749) (lf 128108474179749)) (lf 3490145)) (node (node (lf 15033958544) (lf 7527082324569524437036) (lf 15033958544) (lf 15033958544)) (node (lf 1017928978064244931) (lf 116561923440716) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2023669) (lf 6493992585651732906004) (lf 2023669) (lf 2023669)) (lf 981870486713761803)) (node (node (lf 127555698213028) (lf 12080070708) (lf 127555698213028) (lf 127555698213028)) (node (lf 16040730831) (lf 17046683754) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640414) (lf 107763280150566) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 981901273039798283))))))
set_option maxRecDepth 524288 in
private def p26518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaec1a0834904e530de0318051030e3dbc613c20d0cfe1c943444c1b9e961a0219bccc51f0a088419b44bb825612ec63f499d9ed62fd219bc3371f0a018c1278f770b1216442958f0f1a0a3314124899d18da061c7b7867d0cfe187c311868d0d1208342a48c7b1e3231f40588f78933b3e144ce833700c6093c7bb85890b2214ac6828cc5184e306c61b80670492179c2f28f8317ea2f4c5828bf9010e15847a683c701423dd261bc0630bce341c7c08c9f0162061c7a08bd302562c12613cf85066e093c7bb85890b2214ac6828cc504923c644e48c1b8a922fd24e4cc9f18363dbc0568e96933b093c2c485910a563d846824337998a34144ce833707f633fa4cec0ad0152301219bcf371f0a018c1278f770b1216442958f0f1a0a33141248337012a267410f89c8866f3cdc7c2824f0b1216442958f0f198a341465080631eee3c3c12489c9043e0cdc4ce49c980c6309c6128c371efe3dba4cec2490bce27247ba899c9f0b093c7bd8cb0866f3c3c02985ed0bd613540bf817b066e3c840b14f7b80d6098410a8f7b1e6d3e0e2f38bd3160a04a44b94f1987fa3c627c0c3f919ed18b6047862d0c9d3dfe34081690c4e3df6324808e9ef7019c2f28261042a0d1c11882d103f13dd678785e506860d1c1a482bb04ee1a3430f86450cfa023c0ea8f7499433ddc2c485910a5609246508f6f0cfa187c3468f7997ea2c1410482749943018c1248ca118da328c1fa816917ea2c1404782090c9a18ac13a4f7780a232727bac12b18d93dce0e98f71830208627b7c18703a53c6603385e71e313db60ab81789ed708245824f6988fe2f527b3c2ef03f13d9601282189ebf02ec26a817e9e1f01a4787424f9a0a1794132824f1e6e3d7c1a1834705de078465f8c2d043e3d862f289d71ec227627b1c8f311fa156c47a4f618ab627827a8c063043e02a47a84f5f849e3cdc78982650bca32b416783469ebb02fc0628efd18dd000602d800102213d6e03882710c821a3e392868e9eb30ff40514f4594c2264c1048aae849f3d140f3824e8d271a4c0474f578e2619527aac5e516922d042ad8b3c9ea719547a5c7130c911a4e3258e8d0221093e13280b31e8a019c7a180551a0a17941a1834701460d2416d8f3b1e96086c127462b8c561a4a7a8c2491e1a013c6304f4f80c2018c6374f4d816202b460e4f4b831200fc03385ed0b2a164c2c88581011a3c1c15980d903923a2c0f4838d0a013d1613280671e86015468285e506860d1c1a482cf05b602cc0518f3b1e8a093e6568c5b197e31cc127816500c20fbc0278f0d1e9302b46094f4798de059462b4f45997e3d146444f0780ce055c7834f45843a32b2329c7230ca53c2602d808f1e1218da334c7070cd13d0e0c882189e83091402885e5011e3c3432483490c4e0d0434082bb03a13cfe788834905760d0278dcf1b0cf93cf60b281109e7705347954f398e4619f279bc5ed1e6708ec11f806b04c23cca79ac23f1e67062c10c4f318cca1c943234f2f8bca3cb612d835f06853cae2f38f2980d204da782c5950b12014c02a82e31e093c9e30f863700b53c962f28f2386b60d0a790c0c7022d1a0e32b87070d053c7e088805b1e3b194c78dc7230c6d3c4e0358f129e330f641e34f178cb2061c0e8862b0d093c56342808f0c561932787c5e71e1d3c4e13082149e23061c0e84f0f819e04ea786c2711e17023c3468f098e461912783c03d01113c162f2809d068d3c0e2f28f01812a0d1a77fc1bd1d353bf62f38efb80d204ea738c5a91ce13b1e15381959d8e1a920c9c193032a167277cc4450e531b6c2eb86338c661c7a31ac6350e513bde182857b090501f603e83ec9deb0e041f64ef38b5614cc2e94ef18252050a777c6db051618cc34d82a69ddb16a43014ebb9d761a92775c2a71dd31c5c773c7270d2d3b9638b85d69dbf169476f46358c6a1c542eb4ee388421112770c5b708b93b7e14b82b29dbb036c1534edb8af60a9a76cc5a90bad3b5e0c7802a9dab18d435c4ed38dae1112768c6ff0c661afc1a74ecf8b6a180a766c6350d720d3a765c6b90d3f1cac34f46998daa1c9c37d46318d320d3c31886bc9d931ca4763c72b0d293b1614482a69d87043c162470f8e1e15f2760c6730daf1c6c36b4ebf8bca16f4304465f8c66197a75ec6d30dcf1cac3734ebb8e561c5275cc6310d460b1275bc45d0da61b7e39586de9d6b3abc2ce4eb38ce63ac638d86989d5f009401384ee9d5b16ec087845e9d57097c10946fd89460e441f2441d8e321c6c37e4415882a025c20e4ea98b421402753c60f0bc53a9621084429d47004c013839a9d4309841094e9f893e05ea74ec2ad019603f274dc5a505ea0c341584e99818e03f274bc2750cfa3a56391868c9d2717943098e91861e17e2747c09702f53a3638386569d17026c04f802a831f06340c7859c9d13178423c4e87893e0fa2742c0c701fd3a0e24f83ec961b179458644d981720a12269c4d909a617e2740c5a5037a142273fc1c7036600aa73ec5930b0a39ee25383170bf139e625385f89cef098c10a4e75893e17e2739c3b5090d39c62ea8e6f8c0239b638a8e6b8e561ca2734c5ad0bad399e2d785d69ccb10bc218802a9cc7175c2ba82a49cc339842a881bd148939860dc81bd1309397e148831d060539760c8825f03c5396e25484250901) (q (ReplayFast.packedGroup 6 0x1a1404686f5079a193436583bb06e231dc1f08c7d0162023c1988bfe8443081c17f85011e820c8c7a58c7303ce07c46058c6d18e201340568f11044219f27a5cc6b043a31c46398f498b0216440fb85031e8e29d4551819f1dd53d1e17782eb141a067c59a450185fe086c2c085910bca0aec197831d109e212c5a28f4718e6079c0fa81f105ea31b46388a4911f20af410f8c51184a045c059803f197600940468c3d039203a42808391174d3d1e2c085950b2217946358e9b043a2924638819f17de140c0fb8c7285ff0bfc7a2c32f1e8317945ff4f238336179417d82f518022924152869d0d861c8473342ff9e1e0bfc18d85950b123c0c1918f2303363d040f382e714ea3bac17d8ab1054a16a479f4f419e1e086c2ca85891e813c8e787821b0b2a16247918f4185c23d12791c5951e460bac74d8a749e473c3c78185810b223c8c4f88a7505f62ac42d48f41043a067c1118aa30a0607dc79d8c2a9e830a9479fc69d0d861c842eb4f238b0216542c8858905ce0bbc0f785030aaa2cd2781c5810b2a16442c485e515660b8417381e703de140c2aa8bee852b0c14183829505220a2c10386518ca2305474b8c0a8ca3179c7818c7500d23c3c62e813b1e7603246178c45014e047c785804d00b618dc31c87230e4a19f43288f11193203b46178223043e322c0f28cc081db01a42f38f07188a03b409e81369e0f01a42f38f069e1701a42f3802f006230bc6228f078192054409c4f038bca342c74b834318e63bae17782f513e13a5e6858c851e4a3cbc65f4d0b84d2096c0954c859e1e16542c485e504da04ac1348f25068e32141714d0785220cbc1824cbb81663c1a650c6510e4a18e2644cc6f0a9231ea25dc3ef08020ffc25d8f0d01623434683847f18f930b613685e5025609a41a38f13185a321c136812b04d216542c485e505760b8c1a183491942322465183ff1e99328e2f2856c9943090c1228c9299133c3c13886910e261a047bb8f4f0bca32240ea8c8f8a1615a2644cf770bca31b42b683ef1e1a05a46514c8784da04ac13485e5068e32160f08568985b30b4633c2691e49306e0298c1a985b09b40954c1b85a2045a606c28b18cd27260358261042a086410d81811e8126762f383c707b20f3401780728d1f023c31dcc1b1e2118be38986808c47047c088461f8e2618ea2b0c051181909ce027808f1ea6044a095c24f02563272110c61f0d1a09da095ccd700a209cc1108d05198a092412785910b1218bc0fa85230256342c2868f2504c232cc4ce89c8825707d40cd80510492179c2f2831b0c4630b43478f61036a2fe441e8bd3160a290c2b08337051604ac633c2a518ab065418249cd8e561a92347cc2d0d1e2732616c50d1a0527364ce8cb08d1f17941308f228c5f323c6828cc5049e16242c8852b0bda3c941308237196208747b04623815a02a47a68f19180909ce1398c61049e327412785890b22341466285e50c5e0d0415d859504e60b8c347804f0a56018c12481871e2219fc3118689041a08744e681f5191d27366168d028d1f1a3c1308cb08d1f17941a1462f86b6335a1ecc5e700da0f1c61983d919f508864e6835b0c5e1a3c0c38d050a9201440328cc5049217941a082bb1e2219fc311868904420832629c18700a2179410686870d12187c311868d0cfe3cfc1384c099dd21752347cd05198a09cc03283f90c5e27346048c5318aa1a3c7898f5d00a2092412785910b123c941ad809502f204f46338f3b029630a461f8227190e07d42918cbb181e143408f88f298cf01947a38c6f011e191c3118665025e11fc65b4c559e2602b4607468f9e2631543478f4698ab014412483368d1f3c4c77e80c9187e3cac09e82491e7630a401b80710d1e1902629c62f00a234141fc806504e63314124821b1e6e314c60780ad066e3cec7a34c5384e6093c6504c09939a18bc6828273198a093c6048ca118ad302603282490a92061c62a81f51812314c056821d041a1a24347c68f04e931562c885890a46319c616c50d17e927361398c5b139a05b466e49cd849e09cc4e68261013217942c4859505c60d041a48f030c5e34141fc8065198a09246568f51185a3cec63980c519ba11fc7a4818700a23d04047821b043a191c6448623007e1994044813d025d18be127862f192d3036018805a8c5f34141278cc504e63284649854918aa17b42f2831b06b60d0417982eb0c5e14b40fa8c0d046e321410e89dd13b6267c43a89830b52047c653c28b0d2f3bac2ea462f8b2216242c08523194e2fd45848bfd148a3d54297828b069e2fac35d85030c5e066c34b82a4994309844e6c5e50b2a162479282e3068d09ce1278f7b049e09cc64e46278e4a190219bcf0b04e909ce7878337194231e46588f4f1a0a061c0288cc50492179467b862704e6341466285e70bca15742ad8f4b1e323cdc61989cd134a02a474b4f4b998a179c2f28cfb17b62c440588e9782563d02313cd05198a09242f2821f18663c6467d8f4d07ea189c2ad82091621189e0c380510bce17945ea8b091d2e04ac30f808f0d1a192413b862706921a041a082bb1e2132867878c791a0a32c42a4824f1942328c2f38f68994334146588f0f1e9e33141108ca09d2f1914343808f02560842650c18700a2152412485e504e7083434386890c3e188c346867f1e22) (ReplayFast.packedGroup 6 0x219a319c7070c9518a62118ef889eb18cc36d44bb883a132a1d9c5a90ba90dc639386e886633b34352432d8e361c62190c64d011d083e37287010e61060639386d4826f0a2c15340ed81da13d436581810642083c7878c5d009e33042f3813b026e3cec0128027019204f46178c4500be02a401b80710c8218fc39287230c8e1a1c19682190142090413183cb19de339c1fc808f02da33aa196cc2f00be33046578243041a061c0c28c991916079c668420f9e1e0c842f685e70b2216242f285e9065a0cc4107837106de0bec17a813b026e3cec0128175047608fc10c81e703ea06e41318523076612ec5248ab305163c8a25dc3b3065e2aba1d9c5e7161a2bbc5858af715fa2c0c255852f1a210cc619085ed0b2a162417382e103ba3d0c0f382ef046e18a2196c3210bda16542c483490c520cb417382e103ba3d0c35c41818d9631d41d98181065b0d244f886511619060607686cb18ea0ecc27a8c71048e06046378f4f097631b40c38c0b041a02b43438e9504e106062f485ed09ea1b2c63a83b306e20dbc17a818118e2091c07685e5040a097c1318c6d190601443ca8331109a292447c8ab305160cb415e83090d4a1cac32d8c7f07f63c3405681228767060404a84f518e21b2c63a824701da16542c482bb03ba31b416f82ef05e60bac1d9820504c6320c2f2817f0f2a19f41988b448f2b320c1988b0c8cfb17941918a4911f2300414583090d4a1cac34a8715054e39a40748bc108d22e9a314c5e5133e277419189aa876701446378f4f030e309c78841818d9613d407683b3030231b21d9cc75064217b42f285e91e8612ec1d9899f13ba0c8c4d582ef06dd0ece2f683b2897731d42f6820f076708dc0f38c7286e327c4563420f8bca28344cf418181da13d419086cb0bda17a40e5818106920dbc17782fb041d0c862f6806b00ce08ec3ca420f80a213d463886cb18ea091c07685e70bca083c19087bf15661f0454d8b430cfa1c8c3468271014a028c25d83708643083c27a8c710d9631d412380ed0bda179419782bd13ba212c6008c51022e009410c8c6f046e30dc0fa81b9190214bc5f7420f89ea31c43658c75048e03b42f6899f0faa297c58582bd18a2045c012821918de08dc61b81f5037232042978afc830331b402884f518e21b2c63a824701da17b42f38321161a2bbc4cf87d90fae2b1c1938a5f168631cc342868105d61bd438989fd114e18a4345820f18de08640148181031608fc059817902ae021c61e83c915ae039c06e8c7b07660032190c6cb1562014c63684f518e231d40768321015a302a190c9f10576014412385e50fc60c8c190884f16861a1437a864d184a21340474c258bca0fbc051856d0176320c1fa8c7c968701445a147e380a21f8c13886910e261a045a1cf1103a23dc46374ab198da31d42ca858918a20b9c15e89f114bd1b2e2f28d0b068613d4076820718e2321c636824500a230b479b80670256342c2f2834918ce3c14059834701460aec20083ff18f631f403280b118a609c4637869104321c4c0c0868103a11ae60f3823689eb03b47978b090bca13d463a86cb06462ffa27acb090b2a16242f28f0f0d7207ac17384f513e209fc506c9dd065e26424f8c5e513e20c741978b4493e31794559832314e913d62c885810d7207c40fb85031e1e16542c481eb05ce322c67686cb13e213d455149f1961209b414889f106091b2e3658b4093e30d3476a86a48d9709fc4ec46b99e1e2c242ca85890bca0b8435c827f13ba1b2c4c846b98b2a16241708b090bca1ae453a8b450d970cbc66846b98b2a16241708b090bca3344191831d156519461938a5e8a03079416f40ed81da2c221ddcee905490dc664183318bfa31fa14ac50b0acd081e6858c851e4a32fa076c0ed1d2e081c63942218b6612c4301420781da342c79240ed81da088414a86a50e561ae41038cc1066207c4645834d1e910cc61108cd0840f03b41108c751e1e317410d8293195e081c14a86a50e561a5410e821f185e3c1c62280c10ca20bfe14582a481db088414a86a50e561a5410d82bb05220cc417f8293195e03b464c8cd103ce07ac645821d198103b615d82ff04360a4c65780ed04463cec617429380d20a4a076ccd100d2086c64582a503e2305466080ed185e087c657818b042d03b60568f0b1e1e31747838c450182047c2b08ca101d90bfe2f282fe86630aec11085e518ea0bfe685834684433d141104293842e009477e422184420c6c14a86a50e561c5434a821b0bda16542c485e905260eec191833105fe01a478782e114ea0dbc13e821519590bfe10d8c6f05fe01ac1b843bb84420c6c10d85e5109e3c0c7878c6f05fe0dc60c08216866316042c885e506620bbc17982eb168a2d0c50685a90baa0a94296819b0a063d1a198c5810b2217945598a751dd60bec1528ab10336067c2d485d5154614b4281429384420c6c2ca858905260cc214ac5950b120a5418d822106120a4c148833185160bfc7878f0306460cc41b881e71dd60b9c53a43719e1e01a42f685810bce16542c482e113e20acc064813a866316542c483311dd63a6c17089f0866317b42c08595141a29d417582b085ff086c2f385e518de01ac10b8215002a00a40c58191012a0284120825704c60f2c6358c6d18e2320c63d822700a2074403283f9184a))) (q (q (ReplayFast.packedGroup 6 0x16442c48bd28773332c6748d0f15fa2b1c68642cf800a02b416783ff0dca3312167c005015e029c0568077199633a457e8301059e07ac66d42cf84ba179c2c885890d922bb429381f719b5001600283b902560ee416783ef14910ee66728cff00ee00141dc82cf07de18ec613864706021a3410285ed0bce0f6478c821f04762662346c2cf07ee33da323c3b919f518ee167895507721ba44ee8cb08773191c167c005059e04ac4ce83b919ca0b3c4538061009a023c32287230d1a18ec03b85e70bca2f6c578832304ed2676672825f059e2f02004c5e70bca002231dc005059e01dc2f385e51982333c0048ccc859f17944ce8269068e18ec1678cd68c77001466285e504d20d1c15d8061009a327467f824502d22724047863b1961267603b85e7133a097c5a18a9a933b0ee46138c2b00c217944ce8c9913ba09145598cae933b309c12380770bce2fbc2f28c2b0ace142c030804d011e19243898681133930ae030804d0bca02841dc8c9d19ca094404786490e261a046478c9d009a3dbc4ce4c27800a3312559c18715652f4e2958bd2984b339c2a48bd497a7179c2f28bdb17aa156c5e94c0199822b1c66748298bce179465e8caf196a17f405e882901452e9e658879519ca33fc563c5e70bca0c042fe8af48f2b1ba468240059e5e33fc5638ce5174e001412c825f00aa01dc09385e70bca02e405187d3105217f43ca4ac7974e2b1c0024ba79e5e3394002825f174e2f0603b85e71a0a2f0465b8bef86022bc25e0c25f0bce17942fe8af5060232c25d3c00504be01dc2f38b43880233946588b4319ed0ee60b3816919d5001679780048417092c788400599ca082c00283b896870c042a28aee800b0014374c3ff19f51b262f28c8e8d1301ac12b80a28ccb01b41e34005800a3392323c3f319fd0016002820b80ee1b9410543d18172028a1e7c0b902f500166728077009a00141dcc0770417179c2f28cff1a0a00262fe8bda800b059c1f780a1013601842008cf7193a094404786450c8e1c8c392863f0cca1a24364820b077200140048cb10dd20854619821b00e9082e1288097013601841e683cf07a233cc61986e9008232c4105808c949317945244b0d80da0f2a585cf0501452c0e02a825901452bf661a86e919692bde65e86e918751b962f286e49537179454d4ac784b2328a559c56713e301344f848cd82ce01844664a9b84ce15b2506c2bd0005267e1238251192926760268c9d196201ac1318f72919b031415e827280ef01dc67f46e984ae1ba214ac1ed0a4101de14a8077119a04ac67248cd80ee2332127c06d0bce093a466cf2f19c901de14a80770bca0c044668d0486b30dd405a83ec849f0ff405e821795660f2a03bc29500ee085c12f824f195d085e03b8cb1042e0984672421799620a546828ac70bca267c10b88a70492094c1a18c9506b2325a10bc5e700da086401483c9079a0f2c1fe821504361f540b48061009a023c32287230c7e1b3c4fe8c3307ba2834255840f19f501de563806d0bce01dc05083cb005209046588257042e267405680af15ae3c64665499d852a179c563806d07960dd41e387d502d2179468285fd141a100c5888061009a023c32287230c7e01b4094899c941b17ac2f283ed010e28342f2897c80ef2b1c4cf807704be32c24cfc06d014a02b405380af133e086400d80a307fa332c3748c3480ef0a5418d88a70bce2b1c03687d502d201842f28d050bfa32c410a821900520f2403b8a0d82522c424fec02f00e901de1e6821b009a023c32287230c7e179403b8c33010e25f2127cf2f049d23362fe8b10852b33fc14a8a9b04c6099c12e8241014211fc0b48a0d00c227f478c8cb115ae01344668c9c95af02b40538c2a93fb098c133825d048202840268cb3198e327c05688cd830e17942b3850b109e12e458842959536099c12080a10bca27f414a8cfb02d2018402680af07e6233464e4a9b95362b1e23f8cf693fb11fc4fe4a0d941a33fa559c01d014528365068ab304d23392559ca9b141a11fc67382691e4a3362347c24b0d1d2ac6200856c953710046514a4984d215b2512c0b30145283623f830113fb32c467b806b04c6086401485e708020f2a4f8c50b109d27762f282630ad9267e65b8c29196a11fc78c8cb28c9f193c04749558faa33fa3ebc5fd06690ede22b8478842303b46448c82801709343eb4009849a0c04004800b02620edc10849178c8a023a47cc7e3048e32ba466c187109d229e453825304aa3262453cca904a233ba427cf1503a51ace359808e8e1b1c9c386857c8417061c180821b0415213626a841a90970134425433386020cca425c03300b51f8e126824319811f0602687c08fb3152468447d784aa32f2001c04d00021bd434281d1000e000c78f4001809a18f432c80008fab0fec68246b38c961c1c35947c19e4e19123cac795190508b60c5822c8f7f028420d4795860232f236ac16700c21b5238cc18b04751ba6033822f04291b9612e856c8dab0ccc09686b50dea19aa368c647011d1b2e180808f1e6204b212fc06b04bd1ae63288350845b01ac11682168d4f2aac1978bf88d4b109425484828d0f096c1a1467d86460d3232dc7270d4d194619686bc8c5b18b4368425f8322097c10c464d8c82222451280e5122d190632080e301d22552320c8cd01d6) (ReplayFast.packedGroup 6 0x446027811080e7017c03946b18e361c3a357c71b0dc51a8e38d86a28ce31c9c338400d8e26003233dc7130cf51a9e39189168c3b1c8c30e469d8d861b02346c6c30d5d1a16361869c8cef1b0c33b46618d861982340c7010dfd19e638086ee8ceb1c0436d46638e0219d232cc7090e09195e38487028cab1c24366464b8e121b1a312c72b0c490dce39583728c931adc37b46478e0e1bca310c7250c41191639286788afb1c442be46258e1615f21b9c6c506e50036312800c8c431884006461d8c3a0032105c05104150316062804f1e7918ee0358eaa8c6701ac75046238b3e3a9a306c0431d390f0e03683c2811b019c04645038b42140a15ac5a505690ade2d282b6878b01b41e243c980da0f220f1c05503c508660358218842701ac109460b8bca1832304c5e50c11181e2f286068bc71794305448d8bce1232247c5e7091d12462f384908917179c245411d80a60472045c0670115022603380888237014c08d411980a60462284c5a10a1114162d085048a0f168428344598b461162159c5a505650ae62d282b88563169415845818b3e178a09ac069026904e603481388927179c249456180aa39722a4c001183d14ae0008c1c8973000460244b58002308a1ecc0531e410f2e0568560822f014c08b43c7862608da1dcc36b0bf10d661ac8273022612e432c829506690d6625b84b50d660cd2199c4d502f90b3e05d8418852b1bd435a429384a201440b383331e221a0438986b0849f1c8c33142158002304a108c06b1ced081e3538b0483a701440e9418780d617b479a8214811f023c31986f28277000460840bf8c96023a03bc0011815002e0008c148013000460c4005981e00060008581040e3cbc000cce5049e0014000800b04be0a5405f80770bce01b4002804d0b1217942c98d05198a31e465880ad1e1e04ec031802707960f241f783fd079a023c67d8cff08ce191400485fd0e462f1436784a9081d02fe2008a9a8017001403b824f133e179c000806d000a331463c8c9d015a3c3c09d80c9078d000600280ed000202fc12f82111e1e1a3400080bf04be08442f380690276032412783591e1e002c026818718c6312c6598031023e018c3e0808f0faa34220c3c001017e097c10885e700d204ec064824f06b23c3c005804d00ca0a4c0c3808e85270014076825f059e013432287230c6e0a4c2a483d9187d0a4e32287230c6e01341ec8c4e817f001403b824f0002229c2c085e700d204ec06483591e1e18ec00088a7049e16041dc80bf030f0fdc1fc8d12817f0a4c03285e700d204ec06480bf06b23c3c026808f0c921c4c32a852b00ca061a295c04d18b231043118c948773179c034813b019202fc78786570d910b3e3238c68830f086c026833680030b3c54d83b9193a093c16786e500d23c3c1ac85e7027603246518263133e1ba40c380010a55061e2f285668003061c031804d0a1627c47b783f70d0a319462686f5057a047c00043c798c20f1c62446e9987e0f1c62b46e5800a31ec00289dd18de1514076463b993e14ae6318c4b078f0af408f80028773001403b43599e762b5a167c24f000a01342f3809b01420fbc1ff852b00ee1604787813b004a032410c829519ee318462480650062047c78442958fc623e4655424f99ca0b3c2f585e7052a18ec12f82590772093c108840300da0f1c1e58359160518ee14a80050bce18ec03683cb18f2009c09d463b859e229c14a85950b12160478783b905ce18ea364c04d18d232f4654816b057a3c5c364463b84ae3c3c00285e500ee18ec32b8cff193e318c2fe82bd156d195e2f380690276032405f8f0f000a03b4026806507f215246498c3f18ae047c15e81110cae1c1c325808f014e3cec614463b800a01dc2f380690276032405f8f0f009a32f468986c900c61f5432b87070c96023c053863a8773179c1dc4211800a0842127c00501da31f4641824f19110a5600282950142026c07685e70f2a31e409d8025043232c42a48cf7049e33ea14ac0a1013e026c16785e70b22162437285811e1e04ec01282948dcb001403b82cf114e02bc1f780a1013601342f385811e1e04ec01280bf019208646588c9d18c2312403182bd023e1a4a364c04d18d2313c3118ca88b03001463c4295852a1602346c16b18d2318c323c54918ad188e15e86228c773cec61d45818b2a16240f181eb05c10b3e1678ce4877301a409d801907a10b3e2f2825d077214ac167856c8a57001405380af186a3cec63e42cf800a01dc1f7809b059e0934031804d011e19143918637000a01342f38c791e1e04ec63080c918920f66018811f00b50ee61ff86e4859f1b9412e809b000a179c63c8cb11eca04ea03bc16b02de31947878c7e800b001405280ad015e01dc1678ad71996019c095826907fe3c9458542cf9e5e01de00280ad00ee0b3c1ec83b9180233321dccce500ee001405680a7015e0b3c1dc852b04b2093c1ec85e706022bbc2c08ac70fb1160603b82cf0a56179c2c085910b1217a40f281eb03da140c68b85210bc62bac576852f15e514ae1ec8077000a02b405380af059e0ee42f3852b185e341478c8c248a57179c03b83d906020b3c2f28af515de16442c4852b15da156c68243d9800a02b46628077000a02bc16783d900aa097c12c8cb7174e20a21ecc005014e0b3c57b8077059e)) (q (ReplayFast.packedGroup 6 0x254c389831b0b5616bc2ba8573122603944658445181e1fa24a9c54f1189232e4658c629227153c4a748cb8ae60604222854f01ca253a3cbc4d50b4e3a1c4cf80b300a61e5c0bc8e7d08cd221e0368b0d0cca00740518413133e26723f2c8150e261b1c1348559063616bc2ba85730ae2125463d8c3d105211a409383b108020c1435486ab0cb61b5c32c86bb110e15442a5854f040a232c19c84d5069e1f9458f89ad162e028c221807f1de9232e19f87c313262a1462980a2910f16bc4438b411a0a2aba443c81515661c4a40cc40106fa0f1240ac6110b5616b42d785a71526205440c8bbb110e2ebc2f18607067a158c0518bbf092a16b42e88551138a15342a78bb71702104c03f83ed072211d2443c5ab0b5a2eec2d78a9311960cf440c88150c22169c3038563110d232e2d38710910f028c5df854f1702104c5df847b0aa2271403f899d1d0d1fa6389831b0fd2221c6828a9d14c2125461e81270609221e389831b165e125461e8127060a2b223f4c7130d8e09a418d88870fca2cf43f4856315920c140948af71281221e38986c704d2341455587c70f86158c431c17701451e963d2888710c603a44a9488781c603ac46547a5910e244c0728a228eef1cec3ab80eb0e891db63d2876d01d21dda3d2c0e501c61e92686c5c50c0d342e21585cf0b39342630c8e90993b15cc2ba8c9c9a0b172419c8c8899ff10cc2334cfb85f633aa67bc29b01e60ada679c317010e08ea677c327069d33b62df8ceb8c2e1602673cce7190933a6033806b038608f2673c06700d609fc0da823899cb06d415c4cdb8ab6372266cc06d199f019c7434ccd81ca3b8a665c30d0561331e12586a6998b043c6e24c7d81360244036806718f915f62be86750885330625383e8997f04a41824cbd892a1dea65bc7171dce04da65ac0e919673cfc1534cb1837208e2657c28901c60a9a655c32f1ce132a6111821d1ad1324e38b8ee705fd1ea66af821f1bdd1dee0368069091d1dc629685028eb7108c222474780da01a424b8c928e7f1cfc3b8874701d61d6a3b8c0e501c61ea239fc73f0ee203a43bd4ca38b763b0a650c69b0cea3b8a64fc42301d232762228c99854e325e34286dc992b019c035823a992710b42484c8f80ce01ac11e4c8b884a39ca644c6130bc5321e28a859c99030c4c6404c85908a15443cc4c8384fe08ea41ac8350a9a2112640c1b5047931fe75c872e9833169460c4c7d88360fa2241c4ab090531ee036806908661242358c6b10e5d06662b8857708b9065e0cb81990b3931e637d84ca8c3b01440c1861c98ef126461e4c7584a205bc7be41a38306068a639c5b10c0131c670b8e2518df096c1af833e98db0d3c35d86bd1dce0cb47314c6b8a6a2dd2634c9e10aaa2fca633c5330a5e2dc2364c6c902fd0b2657e8e6685830b042ba82c898cb18542fc461f8c3e190a631c6bb069d3186023802a98bb18443034c5989d6315e2e6859c98a70a0c187807f0475314614b83150565313e75886bc989b39ac2ff4c4b84421cc626586810e6131260da82b0988b185c2fc4c41893a17e261fc5a90c5130f6219848c820b032409a4101820a004c08043a3810e08fa1ccc399002e0e8a61dc04107ba0dd41cd4c378b16140a61ac5990a0d30ce25584ca985f10b422c4c2b86460c1a614c1c3056d309e1c88458984b173c2334c238962132a60fc30d037a0ae260ec289064e0b1260cc30d0bf10ad614b82b4982b0c341594c138722141a608c6a91d6204da607c6d70d51302e274802a890b12ac2424c0580c201944e48c0188462fbe76986ea97a72d0c1534bc181ee11625d3c4e909ce00aa5a1c5750bad2c2e216848a960716842fc4afd8ca20d3a57bc17301452bd607c82b695db09a42b54ad78cc62b1e075814695670c6c1a74a9b939a19ba524c28b0611289613f836e93fb018402f814493e30cb42eb49dd880215aa4e4c423090d267e0338a24933b199458683751d05266605780a7015a35aa4aac0cf022d245e067813491f3025c04a856c919b035409a48a782d60af4088484f89fe0e72414c433092a122a3f1c0c9029604d206bc1351e52035c24547d989a21bca3eac4ef0b39057e0af815d0de51f0625285f88f2b096c142472b8b92181a365c063049a1b2a341c3150561082e15e80c104161a0c088436786da0d9c2fc47278306212c78d81d08e4b162c2c04723852e0ac238dc63707e61a9a389c5c70e2318442f1470f84ba0a12385c05301451a2e0508416841b128c2fc412d8602059c0964185830a083434581a48e1303fc08280cb05611c1e367839e8e0b0a2c1814703816605e211ac2350bf10d761ae85f88e0300a41ce46ff81de06ac01546e98dd20cfa37bc2bb067d1bd60c781c88de7135c2fc46ef86820cfc2e386e984d2181a372c03f016608d40ae8088818b082c34180c48c3f187c02d46e39e3a016a36dc69d069d1b3e1bc83770b3905a60b486a68d9b016c78e80c48d930cfc1a082690d8f18442e386068d1719ec34546c5848a1b0e0548039044e1b0a172c0bb082d0b7616e858f05c90d660b783588d87017c7ad46c180a2213a35bc25111991ad62538e9e8d67017c4fe405b809a016a096c0610259074602881d080eb017c03a420d80c60832097c061025d04c6030813080e3017c03841d580a20752089c04f0225) (ReplayFast.packedGroup 6 0x35341b4835b09aa34e46a38d4b01620fcc35b8e62818b301c6a583b900a6349c69e8c1700120314087810d09a2135c6a683f302bb17e4055c0551a660274049804b00360d940bc815d062e3464109805f01561a3c69b40379a9635341f984d709a201546998c1700120274049804b003a003c00d85e108de1bcc1cd85f9079a0d940bc813d02ba0c5c68c821300be00dc05580731a6e331c31f40c5980e352c1dc84c908b6015469980531a4e34f404e80930096006c39a84d109ae35340b683f3018a11bc3ab8d11079a0d940bc815d062e346410980ab1a6e092c20740c580aa34cc0298d271a7a305c004809d0126006c2fc836502f20c5418b814f05fa084c69682bb018a34da688cc17001211d43ab86151ce9301e26a83b88eaf1d5c00e800f0eaa0e6c1c28d48967b3aa4427c59708b10ee669e845b01262cf423b4159813e024c0ac841b07711fa623c84770d8b128c260c42b08b10ee61dc8d3d09820ee436286f39a92352c1d28d4e8d8b0ee426087e902b2024c0bf817b02ae04f41b4834903ea01546998d391a321b1469741598772130460386f3109e00240ac8d1e980f0ee469e484f8032003c267849d094203fc3f4cd111a411bce00c800f0b4a168c0818c0687730ee426a87e907730ee41d483a70982014c7188da5141a393c2f081f5109e1bcc23c8477089e39cc23385070b9614fa379c00102b30564379484f8032003c22a80ff094211e23b2c63700b5152611380748773000426083b91c5a367c678884d0a9205643ec45499c8e0eac72585e107e602bc23b845b00aa37fc0298dcd012605fc0bd835b02961522316c4e51d51103e316840e898335846d383b9012600244268d531b4a347c1d58da9098213240bf8e8917160dac22985f88983347c1d58da91b1217840298d7902da0fcc05780551b06012c2608e7d1efa19ec31787650a7e142c0fa81d3030636023b2c4f109fe36040198183034e074415182bb057a0bf41ad8d98898311ec68f83ab1b5236242f080531af205b41f980af0012369c049804b1af63df4327862f0c92130422d847508ee127422684d7091a1d9473a8365029e05e23b2cd1f075636a40298d7900aa360c00e800f0eca213c0878d811b47060c0e84d7b8126003c02f806500c2355c6d18d7b029a0f740454d8980aa360c12281f71b1139f604f805f00ca355c1e18da29cef082472f4e7380a637ae2cb858b08cd354e6b08009003a003c22b839b1bd6135c6a94deb876e177c6a94d619ac2213604f80931099358668782151b1e34f471883ab1c6a0074007839b1aa6135c2ee8478941b33e41d38cf08c3f02b402a8deb1ac200cc113861f0d650abe0b58a0c82b3006400782af02b203f2731c1351a5939762d78e3f98123b126d3c01d001e168c2d0839e9aa7115c6a943b99a9a0ee46d383a709aa39326d3c3b91c7e369a724cf3f026d38fe000801d001e392422b839b09ae354a6f7c7171dce3b126f3c1810895318e2e986250e290ee6631809f0126106c1dc4dad89ca140a6a9c019001e040c07f8ceb8b4a1dda1dcc3b91aa5318e1dc8ceb1b5a318c6f3809f0126015420d8e0303ee345c0bd81571c3a0d2409e86c51add379e6758c63077207d404f8093083637ca631cdad0772379c1d48c63013e024c1db841b1c8d379e04f80930836393a294cee705511496294858b0a4936b61dc87e91b5933ae1dc87e91c610ee663183b91a7a33ac6f383b71b1d379e1dc8d3d00a6370408f876489eb13d475245758af615d422e45499c7e1adc6f343b998c611e42d18549012605ec5c583b8984f10ac2518c269b8b16a42ff4d6b810e0fb21dcc17f094a0ee26b4c3231dd932de65b85d89abf33ac69e4d418c6204da631cc631a2f024c0bf46238b7a188a689c3a71b99344668f83a71b3d343e22b8d8e99d70e9c7164cbf8b860bc46754c6385f638ca626c0e9089530d618d82e69717024c0bf831102f52cf617d817e959335046e2811f1b251be662686f892a715b42944887864e3b3c431c34d108b1a7439948419dce0a9a3bbc3151cf11db63b68776902b126c2fc480783861fee61a82b08fef139429347e9813e024c20d47e581d23b8a3efcecb069d1f6e04b817e87870f741ba83c28faf172430447c782de09543eb47c3809e05b4190457386fa16720a8c15102090f4e57e85d8876316ac2d78573102a1c4c363831b04d20ec41e98469160a1f7c3ed8ac915be158c57b8935115203941a784450dae1af23c3c54f150919e656c854f16110f4e6828a60876316ac3c38bf5102a1c4c36387870fca0c6c2ba85730ac62f543e1897502520c1435486ad0dae19e424383b10e261b1c1348841108a028c2b98469174a0f4c5c68413133e3a1a1e9c3d308851f0e38986c704d2158c420884515ed1e665c6855713b11e1e40a87130d8e09a42d585af0f0e2aac3e387c30ac6218c19f47878f0e127424f84a10fd2232a3cbc54f17151e1e40a87130672154436385ab0f0e025c1ff85630802275c2a781791716021c7434787902a11a43898575063615443f286c704d218442f28573110e1e5c008802300ce1e6441388070a9e1fec1f58381073e16842fc8443062e1b4c3c389cd197d1e5e30888150e261b1c13487e5110e11a419c85510f2e232c3fb8af70fd11fde2a787f69197153c5bf47e9902a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9e29e86a68c5b14dc316468f84fe1a3a408c5bf0a41201e2ad8b748faf156c5f047a98ab62e8a3bbc0eb01d221b23b4c55b14851d9629487168eaf10dc2ce47558846272475e84428e9f10dc08a8c248e9303ac074885c8e8b0d4432885d48e83153458e473b81ca18a2394c57f0bf11bce21086f2813b1ca4225401b8036027410c47398b3e31120caca49032a0bfa39bc4df0ab6152a39ac32315cd1cae258832318951c9e13f823e8e371b6c36e46ff8a72140a37bc54d17e11bce2d68ef88d97011c1f646c99bde399a361c1c50a0d1ade6c58d970bfa364a359c39507d91a9e0dc85088d2706e4281468f837208fa33dc8ef0a9a23da329c93d0a9a24fa327c639168119162a68bb68c87025410c8025026918f62de85e28c7718cc4ba46398a9a2cda31ac281047d18ce2a6896c8c5715345d0461f9486156c526461d9db611122b4ca3f0a9a291a2b3ca3d0a931534522452f83761bfa0b3c1670d95138665487a8898b014463a420b82d6082a260c40302b9105e01c8548880b168c68543f58a5e31aa1e8c25b07a10f2e2538d6a87870c9c76743b985ea307a053c0a70d65092e309824a86b70c4c67443458c1e3afa192c665078a10b41ba8458855f01840318a4884eb14f417d862284970ce43eb41d1834e2fac2a98b8c834f153c2a68b88834b16dc2d685b317f5068e5b98c6716d90646216848c82bf1674367815989da00aa097c1910c7504b60598f6c82230d0c395833e818b0c4c40340ab8312078a04fc567014215a2049c17b1a1205e2038c6430cf6069202dc4a308b1014e0a6808a8097108c2214007800e1c7a01bc6350bfd00762d08d08801f10f42ce40078d021332001c15900a6000c6e0801d023e00c44268e31015e1d94001801d02b2014c6e0811f0182213471880af1c6605b41f980070636194c08882bb18e201546fc804b003609b412286a700c6017c7058d6d03f208c4319400780a6370402a8df900960b747128251057a1cdc3494003818a369c0ac801d006e00c40048053109a000c2f081f5000e047c02c8dd31b7a36d40388dcb00b63564055800f029a030c6d9405b80a6015408f8db70062012c02f822700b6038c0d18dd50cf60fcc63a405b844e060c12286c300b60d24321867b0c5e068c0e882a305760bf2007c05300aa36dc12280091b4e21346e980930096003c055814d013e36cc335866900c2059c31580bf07e209d46e8821b07ba0232055c093001e05e40bd808909a2342204fc05300aa36dc1228009013e0274025801b027a05346d9806102ce04b40978dbb08f60f0c1098dd104360fc47868349015501c602980551b6e00240fa8db5030609146d3809306b6092c0bc82bb027a074433f862700b602ac6ac405b844e01c2003c01d02b200dc062884d00061784018805302be02bc02d86370ca6069c0038dbd0182229c70d824b0576387c13bc16d0221069e426800303ea00dc018805500a636dc6fb80c100a601546db80af0e6a012c02d86370ca6069c6fe824702d61a9c20283f10eaa187c1ee8e00834f014c02a8db704960aec088816d1c09001e05787690a5a00c412283cb0c6e18e431e86531e72191431581f5000e0aec2d785d30e3a1c8432b869d04960abc0d3834f04ed069e79c82450306074c39a805300960af4192850f09c2137430e81a5034e030c11380df1b6635640a6873a864b09dc1fa83250d4d0abe0298db51be20304453424b813a0d6c19f400780a61d2439381d105de0bac6da80070e9e1d144538c6c82bf056400e80c5109a000c2f087690a5a0e0401b80551c0638741d68245015a192c38e81f50ba637cc2d78726800700dc04e805502be047c39a824b06b60abc1d58e031c3a393412280ad02da1bdc00142af823e01540258e071c9e38847288245015e0f2c0b6871a8497057c02a824b1c0e393c7108e45048a02bc157424b80aa0eac7018e1d1c82091405682ae82bf014c6e983ab1bad031600e80c5109a0572062c15901b6024c2f080c51d1205ec23b84a50981031600e8159109a031408f8a0d0012024c26884d70bf20d940bc80ab062e3a0c3a085570ea903160298d131ba500de06281f7006d05760ae83a70752393a0aece470756392a062c1f706d2345c26880c506d2002404e809300a6006c68b817909aa135c2fc8317042607c40af83ab1ba637cc6b7815d1c21057e0298dd71bea384c6b8815d823e088c3a040c586d200240fb80370157024c68b815f02f100de6d38d01075233c200ec1591a7a03140298d270182305c004809f0126092c00e8d1717160dac01b8d4b1cf2105a01bcd1700a6349c1ad8d4702d6015469983691a72091415e824b016200dc13986b700be34b40a68d18806f101c415401d80a6349c060824b099205d426a8d4b1a9a05b401b801d0e72206c0558d3903ee353c29a85331022204c0f88dac8157014c693816d07e60154699809d0096091405882730c9e0aec15e86491a8e13142fd8344803b13540298d271a9a05b401b8d4b07e6135c060824b02ea128402a8d33012611a41dc8d2d00c2057400e86f303ee34e405886b704e6351c15d86c8803b305c004801d001e0e6c3bb85f905fa0aec055415d9a9601546998c170012024c1288d470d920aec0ae43b9982e00240a785f88497015469980531a4e024c00c817902f6) (ReplayFast.packedGroup 6 0x98410c418988b211a42c6859b086239940c4847d82320b8a152c63105490c0632d870d08fa0c12126c24d0601059e18a816686030c0436a4c1d8b6a30727bbcb13063a2ae279dc323069d39fe21d849b1e7612341e281331d15059e73f8f6902cd3d6e2e68f610b393d2e7a58f5a82cf03bc15940c38186059a7bac2e301a7034c2ce4f73812a0d0a7b8c3ab1a793dbe2e787569edb140c2cc84e709d20adc7b5c0ef00553da614c829b00553d7618a838f1eb93d8614e8f609ecb025404b856e9ec30a7c0154e6f8b5239ba01bc5a9006d3d7607c8f529eb72b2c1978a789eab10242664f5399ee0adc14c802a9ea303e415c44378b9e10dc14f859c94ab021c66048d786460c9c52a46cd823e1b32456c31d1159235646a88dd096e235a472c8e50952236a7a7c2a10b393d3655e832f14d13d2e193832314c53d265bd840917253d1e351872e9e8b170c79f4f4389422f827a0c0cb019a167279fc29f05bd3cf625383ea9e77126c2454f3585160a2452c4f31887612325dec5ab17793cbe4f2832f13ed3c9e0dc823c9e2310e41e2401f803e3c42792c5cb0a453c8e53a88b7021e2ca2790c5a90b5a2f1278fc5a90b5e2ada10bc401042d3c762988bf688bf16cc22f4f1b9cfa174a78cc61918313c5e78182b09e2b0c9c1a64f118022040c7094f0f83d20b8a785c8450c01104e36d8b8a8823104c20880a28dab030c36a4c358b9616740acc4eb02b12636276898c88bf1b7c7358425096e117c301810718693c261c584589e0f16cc08783c3041f083c22f4f058b96057a781c1ab037600aa77ec43509d636ca5f6c43518b12cd62a88b3493ab27542a88bec93b315542a689d893b715542a689da9af716bc6bd421780da085a3ebc7d717cd3be614480e9054d3bd639886029be70bec6f94dd39ba615442a689d28df31be42654eed895612c45d74eeb87863b242b949e98b6616d44f448d5895612c446a4ee98712012a76ec34f189f313c1534edb9dce197276ac015004a040a21ec02908793b4e06d844a993303a464c4ecd8512327a75fc0e91add39be73785d69d7b098c309860a9d73034c08d4ead886a1672755c0f5038e0ada753c5810b8211c2046c08d1d4301040b14e9f884a12a47564e9d8a7a33ea5c7c0e9171d3a5e1c28ea4950703a43ad498d83b6149a4c1c9830aae153c4c84983950615444c6497f92fe260a046c1630166023274ac01500520e6a748c56b18af16842728c568907108c2414e89974a15444e046b3894e020c3594e83894e005c0418395195101f605d807c9cfb16a42d785ab155939ce08c82dc9cc713a40d685069c4310044e84e1f8a4e14840ef856c9c3b10ac6894e1b812205fa709c06900ce058a708c163016605fa654cca907d5381e1bf802a9c0b0e441ba83c49c0716a465949bd83ce16023ccc7990a9e15444de4a1d97aa15444e549df97fa15444ef49bf937e2872700c551132537fe2e681e109ca14e42914df7883e15ec6fb486390c618026fecb8b064e218a6fbcedd08b137d629d85809be714ec6764df18b8a057a6f7c53d0c45375e07182a893a3183c4e84dd597d614d45bb4dd397d615544ec4ce999d20aa26e8c52d1d51354e08b846691d71c5c7738d5311d6155443ac991195e21d2475caa3195e23aa4d5c5551355373619382209b97038c40d4dbd8b9a36ee276859c9b6f00f405a80889b6b13a40d685028ecb175c0cd87649b67172c2ce4da7821e3702540c54f1501367e24b842d008e364e02184589b1309b41a8407d894e01f26c1c0e908893606023839e9af70a243868ee4938f03a449e4879932a271c08788789ae303944474d6f9932112a6b5c5c305e20b7a287c5330bae1c7432b850e9ac30a242dc86249817137c2ad850e92ef142428183951815242e4bb8551121535662e682e29a73153469c4d53920e15544b543bb8776399a69cc555120d24162a68551120934de0378148971f32643f24b8785e616024e8c5bd0c0d15ce14482a486f70dec2b949bf8a9e15444df497f8aa2153c4bf49bb8802028a4dcc9b913a215542a989ba93a327442ab8b86943b276c2ab8b8e9373153c2a685511371260e4c18557143934be075893c9a5b00fc0454b7d8a9e15345be4d2184da08da49ecc9d1279206e193881a94770df427744499db6112250dca1b1476154c50e4a1b8a9e153450d4c738ab631ca36dc6db0e65347e0dc823687770a241dd4d1995360aba68bc54d1065344e2f285c70b390ff61fe841a9a2304dc153828914b51c9e187872694bf176438b8ee7026e0a9c1448a5e9a1b1d942eb4d0b81e200aa678c7691ce133a677485d8998f14d450b4ca9961a0ff41f6441d899610742e94bc189460e4c5e049f18d5216a44f84c7585de0b72638c30f0e7131b606480fc98d72ddc2a68b708def1bdc5fe4c67863a0b22632c60f0c79318e19382c898970094013821901422c32622c1271491307e013801702052f262ad8bc8980f15345f94bfb862e021c34746298b5218a25f0c59f18c92e3621a802a8d731ae42eb462981d218a25c5c5b5064e18025bac37d16192dce3088d0c96db184c3034b1d89be16ac6314a4786460ecc75d8704947f04dc77483b2927b175c477c7171dce060430e48a78af61112436c0bb083521360cd882b8776176240dc6311d89204e29b84e51021)) (q (ReplayFast.packedGroup 6 0x2dc04441618b32162c16f40cb8bee332c15c80cb007a058404584a301fd29c60dc86fe915b09a40514891912222b4193832f11450fd61868fe68347068c1fa8b78935f010436a49a5934a342420d49a58832127c20d451f961a0f1424c848c8a3b147428f40d3893a1162068c0d101a5265e3678c60932b30447e545198a32321a4c5c2b11dbe010c07f498994e62c1c18e8aac93032a9c59c831d1601247648e8a71065e2b0a48ec3270646296a481ca73064e0c8c52e48bd917a262c4cb832f135d22f64c48995063a2692456c891115a22f2450c0ab0405224644888a092033d2c70448d394de0cbc56048739642250c0758a1090df1ddc469485790ae21bc48180e9120121be07180e51301215e439885701d621ba1d0c0410b42168c1ba83a09127135423c48919122224a3bbc7771ae224725f7c42317de120252cc323064e2962105c11f04152a365468ae3063a2c8a596cae9152a0c745964d7f802a00a41cf4d33885636ca41fc0f91a65026641a809919091fce0f0820081331fcc04c852d0a663ecc41f4d33862a12947094c81837a1bfa627c42301ca1112035ce671d76397a033c06700d632023f6c4a307223e2a3f5c19b0dfd1cd62508f9c87871cd41e147cb80da019c1f4468f80ce01ac2f9823c8447088c10f8d7e81330264033806b1902321204cc0990d1e214a3d0c11f1b151a3e641868e8ea70a2c627468f80460044048817f08da11bc7af8cd9073605743a987cb0f421fac64c87ec82bb14b40ae409b812205e204cd01d013614b404c8cbf10a5026641a809b0a5a214c04c809100ce01ac5c385f31e4e0a1204dc8350a5a026c27286931909026e0488099013640746418284813720d404d809900ce01ac296868f0d2606e42c5823d0ad617cc19f86091a6620fa80ec835203a3212699c099013615bc01081e31a654076033806b1961254e0f58952a037173480d4c8380ce01ac642830f190528961878a24a03707846a8c5270b320b7a424c9cd1f9520e6424854d107134ce6a8850d1a6536ee01480270541213e2518391109e304a344c5e50b8a36ea00dc23d047e006c34446c3872e1b0a80cc23d016a022a80bc4e90362304a785c3231e163cea06fc28f01be0a9a44ac1cb03f1216643d889501d621627cfc59f0b4611d2664c0af015a3322604c5af181215ca122c183048a074a1d0c3dd074123a62d78f9e91cb2564074891a91ab235447288e8a02b17341734d2185f628921a6c31d1cbe0d341028d208f83168c18b87c0a027036c65b4701802a1c027b7cf6f00552e1e2e18b869a4f01340278d269d6f17841db420f8b66083c3014ea59d4a108475b5011865e0a44181500f81920334246500d894a116259fc2eb0e452b162e5898d1fda00aa539cb3f158a0cbc539500b8bc6027a804c263043133be3098f910bc521162bd84608e6b2114677407196561cd45e240398072089c0388416a00f11ec09c40779e5601da802c54d16ed3ffe0098ffea0070a441825001930a04dc4d04d5b80c601846ad4fff804e0e727fec029004e0a8436742bd9bf20af47124ffb89ca14dc28140cf819e046237fc4e50dfd3fe60278051058d3fde24a848c9feb031c08d484181d221027f9c49718791d963b285089fe3011c0e4472585f206f47f882b10be61c942814ff18b32140a7f7c0e508953fb627585269fd703e462846b18d62180a25cc5a509713f961868fe49fd30c340de8fe49fcf0ba476f4fe585d21c8a786c0b107e63c327f1c0470da913d627a8ed89fc3143471a4c7f8b6a31fc7674f5980d202ec7ac4fdf829a04d400c899e86c70d8c1ab85f89fbb3f4c35d4191892e06427edc61319430c442d187c08a87328409b44bb8636178a112c4bb1cd106162a1822509e606127ecc5b318fe08827ebc28b1c053f562e884769fa7196c7e54fd18ba211ca7e7c0eb1d893f361448f989f970a2c182445d884211727e4c1271a0d3f1e24d87389f8b196c1814ef389763bca7e1c0eb08953f062cc858b05c53efe14586249f7b022c11f4fbb909e141a7dcc19704311a3e187868e9e7b021c79e4eab862a3aaa20bc0a9082d18f6307863c9f6f125461e4f3189363cc27dac0c702310d66027835899331f941458c989d47011475180fe8c7b16f430382690c793ece0dc8dac98930c4c6244fb18b8a15943044faf81d604da7d6c3130bf13eae14d82b29dcb16b47724fa98dd21c427d3c269067d3e967788fa39d6604da7d0c1771f213e7e57e85d49f3b18442f285f89f370a2c7ccc0e319653e5e1df848a9f2b108c0728f93888a3b047784f918676028a627cc4f1e753e3e5fe854f172109ee11f823d04f608627c6c4ab1d9d3e2e033806d07d51246034806d09213e2608a82e29edf3d847b74f8787223aa27c2c4e7071e3aa27c1c5090a06139c1cd4f818b32162c170451f8a3e1672448c32311213dfe2e685269ebb0e5c7ae4f7789d206c42814f05812a05fa081c04502053ab614f8efa9c133ddc5a54bbd8b9e3ab20d2c1a51779059e0e3816689730a5c62c413b88563c12002c13b000a12e26f6c38f085e11623abc5cb0ead35967b9817e89c313847048d65044e37b236ac06d0da92626193832313113df619183049ef70c744fa4f798b1a149a798c1331e6130b60238ea8800b3c4c616821f00091b561ba802a8c63) (ReplayFast.packedGroup 6 0x25a443089311d762224724487f90fe32cc49b487f90ba2124435485d9dde1d6a424c93d01d221a2314c46908da0afc18b8313061e18a442489391286243c4e3885c909311a42f9887f109234bc58d88af16462af407185c70bc60a2c09481370636315243fc469140e284c50289f710fe108c2e385e30252313c18d86d30dce273424383070a8a2912424c46908da17cc5988b2110d62d2c565875b0b8e178c09486d306362122314c30f06260c5c31488a3140e2814508887f1163039461f48a38c52228c5988b2115963e5445d48a38c5216a447288b1115e228c49dc42301d63e4a472c0e31c9224f455e4629927624e44a1890f0c522172435c86b11ca03940718a2890d7234443580eb1119278e193832313c527c67bd8a0293cb038c43749459b8623ea495c31d2005247e4668eb50269246e1c48c6090f7174423c487393e2416a15fc2bf08660c5c2fb8c3d122e3092164c54d16110afe18785f320da419418b8313061e0afc43982c910f60c74191892b151a03ac49e8ab914fe31841c083890d4e247243dc30f06260c5c83282bf059221cc21985f7069e1aec32d905d1f950b26439830f06260c5c83282bf06820b244fa832302fa24344f3846d02020bf448f887a859321cc1878313062e419415f831d059221cc1878313062e419415f831d06820404837846d111a246c4a28a2890e70c3c189831710e627946ba8a1093cb0c4c187887313ca284c18b9065057e16d42fb85d70e2e30f432d8fc8928b0bf448fc0e51b1521ce1878313062e419415f84330bee247c1878313062e419415f906f08da2d2c7a58872925b3e8c81c4873861e419418b831310e629e414585f7187a049c7639002923f24b448f8d2f14d124b62d785d71c921c5c4a2865b20ba341a15fc5f713020afc5668a4f0b6a27dc496828911463e645658d7588da05f215fc2bf02f9298e34d865f0d0204941d584cc857f0d0423682fd057e278c5298a631967216c49e42bf857e280c6318a00857f0404144885b1aea362c15f832719662c4a42dd075125e03a442d507581d6038c4524c07980e2ffa839caa50a9a2aba838c8ed0a9a23d2837c317061e05f2836c5c70dd141ae0f6825f047141a612f81fca0cf190c11c5065861e0c5c831c46902f9206640c848aa0c3171c4c08cfea0bf25b451e8ba11a5e2fc24c0c9171879247648e8980a0bb049c2464ff388663fcc2e3891708cd416e1918fca8b0f163c2c385950b363ee2291c5990b1e16542cd819704be40242914cb39966280a82cc32f0441415e1978ece9fdb0e5c0e84d338b4634ca690c30f1a412d9e0128b669ef3165c7bc4f37817a40d2290c5cb0a41070618981c09e13128c78440059e6e00127bac4951f2d3db62e58fec834b17440d245638c22158a585c49716153b6e0ab8eda9ab7017c6ad47258a7a1c9276bc5e50b121644293809e8277168c09d4189893a06226f8c5e51be13af618a8f6c9cff0a7c7ba427b861e09ea6dec5ad0a1d2d9e0098e7e86770cec75e41a58b5206925afc29d1b792d565aa8b6709622d7a450c8a10401014e059805286c3010c76b435586aa0d842fc4d5f9abe38c282ac0f701e2056276ccf3b0ca23b626e6c31d2091342e1c88f851d52165c274900d1782342a63bc12718ed1a8e35182c28e6312c43988dcca0a7043c7725051821e412a827c18b201141362df8dad03ce1fda825c32f05223f62824c2911945411e0ee81e10ad5411624f8f9ca08713946094ed387023b4a63ac1e118e926f62df84e50a6e3fec4de8526a083168473a503f8e2622b436346f381ca1bca282c1ad0a0940f673486511e75347e187827f1a3d40ee29b8cbea07303ac0a14bf797ee156c5fe503789320f041c683eaa06b0ffc20d49ab8a9a26aa4a2cb2301d62512819c4ed043140c68048238a05f115c8114db389ca36ca816c0b902fd20562f3881483f7072c13681fa9797043c5e5502b8a7a32fa391c1f904cb09940f142ed85da1c8a54dc129063a3bc454d9002a0530ce41744ecb9d960b0a091c04f009a048a813c69d1e75324e6498ed89f8b15047e24e0781ee115c703502581c603a449c4ef7937613bc757801501f9158e2e285630c0d1cb6396865b06e23bda811c045183e0e7a810c09502f1407e01280291d2a25dc1cf501d8a762e1a1f3c3ed09322c341f34fe78b8a178a374c6e90bc52e360668b8c9f672e9c0e185069e3b0c4c0e18f529db702cc5e8c03d01152f2e07181211db63b125c9c54f172529ae46b8a6a95733d2c55c46f989561be20d1c1a3179614d42998be897973c745f84505974e14125e4cbd117922f2a474c31d11d13b262b98ec917153eb61898f69056d3c9e1c9805a9dcb1764090865f0e3d148627585209d773aec2d48bda9dbf3f947b94c29862630a2280c313036a2cfa174c30d052e3f94174850106dd0dd61f683e906ea2c3275dc3b1178d26ee013801701f9244648880e501d22462488c95701c6289a444c0e501d2244202ac06d00aa099c4dd46418c8222226e1c97b01c6292a69fcdc31b22047c69f4e1389522f12704cbc71dda2f6a6b8c2091c15321e06784770b860b82630c0eb1dde112a583c313053603bc6144af58b4a3eb2561c31515e92b06104901089eb0e0427a48418512210477241c1838203ec15b4aad805639941c5900c94e7))) (q (q (ReplayFast.packedGroup 6 0x26a2531ca630c6625aa531caff17be399451e828b16e223b40718a63054d39962808dd29c0f0a5c1fa8e07018e0b8a72fce7f08f938f625880369c0f2e6c7f24435886a30ba396c32f1f1a12ac094872c96af2d5425584b716ad221641f88849bab0cbc4e68dd49c07043c7ec4dd59baa400a6f8c69d19c931fe08784b718fd375609381909b9709fc0fc4b5985ea23fa4d9cdcd1cbe26cc1048b589b8b0c6c8244dc3a01618226dcc42b185d36b6793802a9b17099c0fe4d89812e05e26b4c5e51fb5350677d81629a1715cc0cd8ce492b70cf44ad4cef863a1f7c824470585161c1209dc4770fd210ac7b68393173a04ec08a80d905ce049c18d85fe99cb36241d14ae3862e2b8a4eac0cf1c21000e00189d493cb000c4f2443b800610ea21cc003087125a6001896886c3000c1b048858006221215fc003057d32ce001903e9963000c82a4c978006342a62ac0031c0d31460018f1c989f000c7d64c3f80063eca61ac003203d2e360018b8c82b3000c0ac4c2f800630d24d7c003135d265e0018996984b000c7f148ad800622b2556c0031559303e0018f5a974f000c5d34ac580062b125fbc0031f212fbe0018fa097bb000c7ac413b800604ea5ebc0031d791b5600186d48313000c0c441678006059a5e9c0031ed12f3e0018f5c8823000c2084bbd80063d4a5cec0031ec12e6e0018f02970b000c6f84977800625da0afc00302bd0f4600183d0933f000c4cf4af780062bda297c0030a5d028e00180a28057000c0154b65800639925aec08504792d2e7fb8f11091d2d0e0718d40914732f44514b3d936e2cc62a88b7696470c442f28fc681af035c24748a3800612642de817719de3884451817501ad2c860cd872696370c6c7e54261843240241308608962704a46278c0f20052bf617a827f036a080a579c5c920512b8e043823c887b009421e4ae1969e154c5b840b5816a0a12569c5cb08ed2b360018f16959711d42e38c3d12aa33fa561ced1099914160018504957b000c07a8f6a8fe3009477d40d181a20462001c0030fe12ae60e1823e94ff03a47244a35946a0ada53cc0f91586166c8064a698b6a0cbc77a4a4f892e30ba523c56b0c0d28de39a8478946b166c22c4a2b836a2b0a514c289171d284630787c087470c5c1d14a0781f20c548068a058b360aca501c0451d41066635781988983393c2608d4e94031ae4056812493f30e442518b3c8033009c00c88890a5e2cfa4fbc25f046d27d66ea8bfc93cb01a405149db84e608fa4eace6508b125a65de8f6e8877179c21d495b8c223ec221dc59d087310ec21c802a9227244c4ba495981720d7c14249438a7a2e1a496c92d162924f64a28b0f168e292c3a98c029273025449bc1110c1524be57f8b371ad22fca496cb7916f6285c5238ad0925705b478647a18f4234ea47fc31319c91f5e3eb8be291cb04bc78982de91a310ec06c416980c205a2465c4ab09522d72106c5a3041922ee7338e6d1715013e02780511b7122c616d8264915f38f47f08dfa914b244443480eb1115088e1118d5691471254247488f817a106a446cbf7180522261758c50910b166c21784311e062b0a441c087195122064ed89d490ff0c5c4bd487d8b921c42437c33d1f61217e5eb854f1709216e765834e8eef038c7d2476d854e325c3ad473f944e3e5444543758bee0dd2198c31d066224aa38dc31d069d1c1618e8edc84e70c3c139831702f9198681288ae88870c8c221465191962e9225dc6bb09760d3a320c4e50a0d18a625d83d28bff3f741a7454589b6141a240c941141e038c45c4443869e19441d943f98a9e287a1b8c77710de256c0718a2a86b3153c56c434b833636b2195c0eb12590c160dc81d0857f06a40db802a84e70afc18b831308da11a4314830504e62464195896910d6256442e893686573b64659892e84e70c14314846d062611a415f845b062e09cc195887d1db22232195c32b0696280445889fa86973e5476c8a34865728a476c89f884e70d2c07187530886372c194832b0a8a2b843e68add0b52175c70186b90e2e1c5438f857b051e19c41b88e6b0cbe052409080a906b209cc6e283f90901151619583291b96038c3a9893d193a1f845698af30eb61b4c36e8e6b0cc21a14092812101be01641ac82730bfe0fe45f7444381c6110c196834f15e61aec0c0875a86970d2c43580eb10b621cc09488c886970d2c4688fd711490d2e49e88e311561d6c14581290da627347be43058c5211a423682bf062e0c4c18785f70be6217c182854501d624f432085c70bc60c6c075893d057e1c6c5b28af318c204dc1c486950d363b9c5e789cd0cc61aec382814906960814037826d19611c6e075871b0eb5190647f8b131f2a2f722a2c54506361c4c4f28ae31f4a2e722a2c8cf0887038c1968ae11f4a2e6a196c34f0d761af4773832d17a50c1651383050eda1ddc072873f0b8e181c2f1888510fa2204134831b025221fc21184430eaa1b4c4e683070a8a190243fc381070a220c208870307d90c161828a0310fa27ec2e385e3189e0c6c38d4305899221fc2e385e306360c1451a8f95111921fe51b8f95111d0c161828ebb15fa175a182c75b02521b4c33a89cd0e3e2d0c182485f862e0c4c48c831308da0c5c23482bf10fe256c49789591112244442f48898762392243fc4c910fe) (ReplayFast.packedGroup 6 0x2b0629a8019154a16bc296835d15822fcc57e8a3d0c2617944768fcd0f8225b2560c53500322a94733871515fe39ac1978f8d1baa2f324fac5a31b7105760ae8d49074a352a21bcf711c610d7621b8a7106b921062d0904486bb0d740cd8437003239843b2c3bb1c022aba1aec35d086d1c360258a32886f00642e88c6b0a6a27d45d08aa5086e2cdc73387170e42196c34e8dd3034e28f418981b50e1910de635853500322a945d08437176e14b46e98afd0ec920665f78c888ecb28f442088ec80d70824035443798d614d400c852d1ba609cc5d08aa5086e06d457e8e670e2e1c8432d869d166e2a94386c34d15fd10de55285af147a1c3447641a79cce34bc1dd872112da066c34e8ce5034d00de2d7803685a32a944e98ac115fd00de1448cb480333c5c01b85c90bca0064296876514e206e434985091e1a165c2cc8391086e12743088e4910321f0479482d108ae03623b2c0371bfe10dc6e883390ec9374601b84370c223e8c6e8476580323c5c3b28037093a06b404c81bf16ca17242f285a10a5a3e147ce8f7b173a0c640788f1d08b137fe00c8f1706ba1d9401b852d086e392419c831b1bfe127473785a1013236d42818f0d1f3a3d6c5b2859905a20c6407880d9024e175c38b865b1f962c142998ad0886f10dc7ea4f1d8b4213f478e48198b2e206462e4f21862e2c0a78bc4371dbf174423a4e498c22374271ec16101a137fe1d8803689eb3d0407f4437803200dc2f28dff09ea10dc3b28e6e89eb10ac2d0809909ca13d261bc3f9148910de00c84371bfe30dc4fcc39113f21e5e3cb8bf49ba317246e14c37803237fc01b82a30b9230dc0dc87990d8a0d8478b8e64986f3dbc00c42d185a20b6c0ff44f596be37441c78f60886f00642d080370bca139421b852d03c23db47bc4037806e13d400c852d0eca3df4737476585d606f415a8457037a3dba01bc4f5003200dc1c8876513f314cc7d64765806e13d47d18bf51dbe006201bce4909ea00643b2853316ee2d6c5bd855b1c7a00dc5b484b7093a2d8c527900f1eb11d967248f21186e3e8c27a80190a5a2fd43b289730f2e0d86252852d13f2142407883609c9330dc27a80191f4214cc2d58b771c920e447d84fad9f622dda724c4f50856006429687651292403406d8e4915a13e867d184f500322fd476f8c371f462fe42d484f508560064296876512e6403406d8e4916091d960718764986f3e8c61b4edf87221e5a61bc8f30a6622fa27ac0190a5a13d417582971fd206f428082b50d06140c61b8e81008a03fc0638f8105c63b7c0ee8285040513d600c84f51f4239be5218533142d1ade2a8898489eb3eb47d1809f09ea0a8c6ff8bab174a1ea45cb8e3d173e39bc18d86b7163e0c8c56f46b785de05d408089110d6d3eb64e384f59f4637fc27a8ba30a662d4a27ac8fd1f5a14cc5ad84f516ed3ec62a78b4e89eb0064296855109ea26da7d6cbbb003214b47b484f5837213d428444398872122a7d1c0191f4314b47bec5cd03c21fda59fc1bd167d37fe00c8fa11bfe3e8c2998b77142e14047be4fa3948614047b44fa180323e8400c8dff0a5a14241c08fa30a6616ac45f85d70e2e06046268b529f472e8c4e388f29f4306e47c9ce89138e3e4647a855110ed3df62a889b69bff168429684e503c237fc7b68ed7086e3de27bdc1bf035a00aa7bcc0990a5a1bfc6da81bf00553dbe29685089ed7139c27488d09ed32fd42a889d68ee32e4c5ff435d89ca1dc21a9c35306b93d862728397192523e647c90349ebb23446284f5b80260e5c7accf0d06c314b47c285a101323aa42cb85910b160d827a9c0f120193d2e5d38ea89e3b11342ce4f17818e03f40218f0c9e2334b411d4f0d813214b428485031e070e5c5d34eef90ae15443264ed9871a3aa24bbc509071a25da768c4211f7d273e2a889ce9d97065c11b4ec7892a17e2732c42b08cd381e7da82dc94c7298c1714cb18b46179c216859c9927168c5b28c0e966b09cc11e4a63852e0b4408c80c70565234607d88d09357165c233492f81e605621b0c36108b112e64d58b34841f15345d24019803214d4635413b8a9a2efa00cc5d10346083c09d80190ba211a4732905e8033083c09d801908d228f45d088ed01d212e45f985a90e1b29fc57f44b98762392457f420f94c624bc1078d0517e5083e4978bb711da17342d6870d12da026429681e105de2bfc7cd8a3d052e381c10784b9179924be5db85cd02762cdc73487210d3a0d3c18d8711166e2edc5f9903d15fd2346079802a8973179c7bc84b890e729044788f9b1601083e25b842505be0b8c18d8107041d1c362e881a310e62edc2d6852d03c2006451e88d1179a10947348aff0e2e0a2c38684db1efd234609d85cd0a5a1c447bc831b15fe39a47fb87171113049c7e94873827605d400c8a3d03c22edc09d84a10a5a39a438a8889179a3de443948899cd62fcc25b892e90e72cdc5f98aff20ba21ca09dce65027514be09988d08033173418a8297013214b4444801905d62cfc0f0852f05c63db408c413b8276298e2e881a28277078451e852d02760bbc6828bf315fe324c0cd81fe827707842e68a630ba202642968b3711da3f547b68ec717e617944e38ba10b4610ac0e88bc1181e32c409d8afe9d8f3b6457f4ebd97823a86078802a9cdb03c40014b35966a)) (q (ReplayFast.packedGroup 6 0x253251acbcf0ba228d423b41c1862633dc0b385070b32070251ac1b9093a28d461fc38f072e115c61f4a35862633dc0b380fb146932d61ad8f851eee14241cb8f5c979f17441a5853f179e0bf404e8e34979f41cc2e884770626168c24e8bcf0a9a3e745a08c63180d2f3e65a8b368c43166c3104af3997a3d4a55ec021157906ce5e7883f036525663098af284b7096c4ac4d218c2e34825b3c02716cd37462738ed89a2310bc7844c978bda08f262ac44f18a9262e14b898a98a314dc8264c3f86b6314261ac5af1f992af600a8c3494bf0eac68046338fda325a0b3c35b187d03d60b380f486970d2c839853914e237421a5c2ab14be18cc1a58f6e94bf159c52283f9120f14e46ea434b8a720d2c1dd40dd99ca066c55e403b80761a7c1448ff901b918ce3198ede8c9b1e942a6864c91d7027447585d88c6718cc6e985391ba121d643a89068c67027453885d90e2e3b9c74d8a5f0a9a344483880e30c65297e1558a5f20e2038c31d4e9b855629c42b34a5f813a297c5224e6781c641c253aca450d921ae453a4c2f808a1c2260acff502360a6c60a4bcf907e2f3a31ac07f0c692b6e00b8085008a32a2155cf510a460aaa447c03d20d607e2291c27f05ea3b5a155c5231ea229c456d82ab036a0ef40fb83a30a020c4c73343bd836a0c4c47f8c49053211443848085047b08fc1de823c88a32b8c1d183bd84f20862155cf5115b6019c53885d118d606d41898cf71d3610ac61785e508d2114436280fb02b227d4155862106fe0ef476b888f1abd3b5e0da83c704be3b5a617c313185e31242ca820d08d2186a617c42b0b960c4c0da8cf700ce169442281c102b230ba74dcadb1ea2174418985a51d36411423b4e9b9ea20c4c0da850115b6019c53885d1013a3c9442282b701b641c43278e9b20e53c961898c490b2a083426b861a908b166c15588449daf06d40fc4c2f80121672239d04508e52e1628f83e4919b166c4668ff696bb40242924523970a3d440da83130b4a2b6c0338c2f11fe31242918b5d15c6005c3844c2f94e23b7c2e88c6b013a06d47c18a711eda30bc23c83130b4a3de25aec3130b4a148c5ae8bd2985f0c4c2d2839f010a011411e8523056d2e167a88313036a29c42e88c6b0b4a027456d8067185e23fc62480fb0b2a148c5e983c707163dc423b85211e6e1302228c31319ee16941c5839317a62e142288c4e985f3e0c03384a3062606d453885d118d633dc2d2809d1e4a28d407d82ab02b23e1c2158ed7185d3e1e7bc84769f0706d412f81eb078d3de625a8f7189a61302792c067036a0e2c1c98457189d3b5e76b8f2495b72b6c7a8cc811ba52d2647e8b49178a37345884e9b87a60c9c8298bc498f70c547a84bed8bce31ec2198c2e96730f4c59c4b9b852e173417581e105c6169408a8bed173524be0dd80450571211678486208c4b23445cd82b88c430a644688f2717a5138e087884519450b1e3088fa884a30ef470f41d38b8a17940e982f50b4a3a6c60a859d037624ba0e9c2f5061a166c218842f1599069e5f58b371742069c51e40dd81ba1a7c0878ca3058e060c12881d30cfe188427184270c493dbe6e981d1010e16bc2eb83bb0e42066c34e872719ca193a7b0c27f0f3129e62f98236838f153c58b41b381f229e480681c703653d6e2a688ec9eb32fac5f48bf31177156c45d4f538ac62dcc2b28af68c3f187c5224f17821e3072786c5e51d57184c737c20d03a120662e285631031399e838864f0c7641cc2d78d3701ca18ae3158ba49a6f175c35c871704da19c469b823e9bff2e0c2a78bd49bcf29c43cc4aed8e262bb43634b819702153c5df4b4d813214b42c6898d16c92c661448a6095b729c40e84abd85fe15cc52d49f793ee07f24c4c01503523ef2481c90313112a462d58a9093f3165c7a98ba69323233408282b2931f2c6418e8ada8a6703d40dd81ab0a6503d618a8683057203d45e94533862a2af45e982b286bb0d744c7854d13210d762a88555154502762e880990a5a0d744fc81a30a662d342d78f0d1eee1a4c740859909ce0e0461480db11a202745a9453386ba17440d189f9003202642968533155637fc7bb86931d02166427383811852399c06d88d10e2e379c5d14c4d97ae140c2cc8eaa952316b42d78a9093f30d742968c4d1cde31ac78b81b913f2142278bce6f16790d861c883609cdf0d74299853517d231342968dff037214241c88796989b0d742968f0d189a31ac7378b53037214241c08f5912923c5c136827f162a2d342d786b89e2f0c5c78b4f59969a0a2478e4f119e2208da626cf0d06ba14b429a853317d2290c0dc85090702313278ec0eb1add313600c8aab0b5e2e8c2eb8717030231344794f17874608fc0408f829e1b2cf46ffc53306ba3da25a6c01914f50d766ff8a7106b92b06059823a86bb0d7463541b383662d924d8cac11362153c4da4ac18aa2155c5a6435d9bfe29c46ff835d158214d400c8aa51e1a2cdc4768469176e399c38a869f1b9a2bfa65accb515493c3600c8aa5076214b44768afd147a3f340ba896c9cc329144c28a0f00d627fa724cbeb154a274c57f806b166d0ec61d88f1e9bff1e64296835d1ba637562728f8695832b04538852d15820d746e8c4e51f0e1e626dcc38f05322342560c53500322a945ef8dd315822cdc65acc6715fd) (ReplayFast.packedGroup 6 0x2444467434d813a037401b81a7007606e413985af0ba61c5c773854f039a24641fc8d3701b6309a0e6cec501b6309c4a780e31189069e04e85af0ba61c5c7738037141e12047624037813a037401b81a7039a02742a888e9134107360de83150b5e174c390869d0e2e196c2e8834d06ba318c58841a7806e07340d38358883f2eac45d8ba2881715447448f911df226121acc09d0b5e174c390869d0aa222f41a741a7839a02742d785d30e2e3b9c0d38e891f223be473041a7839a037401d81a70f3107362e882fd006e02742d785d30e421a7438a8e6b0e2e3b9c06e803b037229c413987c304da07341ac8d0b1e2a2e4a1acc61f171629320e6c5d104e606e42d785d30e421a7438b865b069a168439a8479034e0d6201bc09d01ba00ec01b81c7036606f418a85af0ba61c5c0c085d1039a0f1c58f840b03ee1fec76982b888172c1c0d98315157202040b383811876012c4148b2e878f06cc23c435d83660c542d08a36806f00dc0e3c5511359069e21585a10fda309c5e0839101e2398c5d382a11a2500de0d38b1f117200dc50741a78ba20bf406e81b9042a1f04347819d0722071a06ecdd30c7215340d382ab1eb2037421f803b0ba211e41a5c7130c221bba0d3c54d01ba10fc0d340dd81ba374c2d7809d0ba61c8434e86390556174429f81b506a209b41e3856103f90af64be88bb12e5037606e84b9013a16bc2e987210d3a153438d85511335037604e85af0ba61c8434e87171dce03743a0854d144615cc762819b0f4a33945be40dd8076418c31c809d0b5e174c390869d0e2e3b9c2a681d101ba28f20e6c35b189900ee01d8ede80b709640f1405181ca34da01dc03b14f600ec0e682bd0ba2016c02882fd20e6380426f84a50ba20c5c5498dbd0ab6335c55b887516050af601d8aae839b00ec1a58aaa833b06e4035c4a50a0e3eec73184e701ee3a82028c05b036641ca01dc051162a0d2c02d803b00a20674548809d0ba6073456887150d3e1c5c32d806b136621c20e6ca91013a174c38b8ee7136a29142aa83bb1d8a2dbc0cd80db109e26c20cec1b318d5014601d805b094a0d2c548809d0ba61c5415e835d083e1f1c2af886509be174c38e86570a260734028850f0aba1c5436f869f0c96283c45c87e7135a358408784e30776067448a8429084e118c0068381072213141d6840b162d219631c835c8abf15444d3441f836618e215ec5d1112a0bf42af886509be00ec1a58a91013a174c38a869f0e3a195c38b8ee7113a36f428985590ab6072c35b8573033611dc20f8b4903f20af430889390f292276548809d0ba61c5c32d89c51cee2b9a44ac55f0076016c0d9854d1c9121962af803b00b60d2c5488865107a02742e987151776290c4a388f290cb06cc2a689ce8abf00ec02d85d10abe374c0d9c1bd036500ee01d8b150076016c1a58a91013a174c18b87210d3a1c5c32d8c6b03720d3456847c7907a2194505403b8ba202741a5805b00760d743e382fd141e0a2444a8b1d1656109445c8b2f021e3cc408c8dc0912b0d2c548809d0ba6016c01d835d0f8e283c38a883d10cb22d44a38b268f8f06d40d9863886bb2a4404e85d30e2a1b7c34f85d1116e3c8c5948b3b09c61184231831b0aee143c2ac85fd168a21d4305403b8ba2016c18b84a50b4600ec23b8c631f3a23f201dc03b0ba202741a58a910ba61c5434f86df00b60d743e382fd09be1294548809d0ba61c7432b85d110ca22546de85131fc214fc0dc901708a1225626f8a2d0a9a24541c88bb690cb02742e987150d3e2e046e6835880770d2c4798865069620f404e8a910ba61c5434f86df00b60d743e3803b148521d6308847680771c5c77387150ae600ec762486586962eea3e3c1b5036615345db8aff11da0c7427147c3846e1b262b081f886bb016c2e8835d0abf0bf45df841f021e23d220fc11d1b810d7641f80f9145606d447f81b3108a074202dc34b152202742e9855f124e016c4948717083e3b9c38a89f31556137c1ae898309460e446fb8fbf14c1107e2e882fd152202742e9871d0cae1c5c7738a45155222740718f99055229d42bc8513033609b444a405b8ba211dc24e87c30f8e157c493834b152202742e987171dce1b2404e85d30a9e016c7b484df11163c2448a405b8ba61c5436f87171dce32bc4328391145a043c82980db08c2107c02d48658e2e3b9c6578a1e8d93291443a88eb07761b240cd80db109e155c46147c78ba211dc24e890506962a4404e85d30e2a249c3e3886509be24fc1c88919122b1c5c77387151bee3582432c83d122a25744328947877600ec364493f8abe1e62482c34b152202742e987150f8e157c48247c78ba2251c3e3847690cf304c3f68866924f157c3e181bd113732143cc8c1310cf3dac42747c78dbe1a7c49f886712e2257c087846109c615dc18d83271b7a25e42ac86110c151f0e6e9855f8ba211dc51a8bcf06962a4404e85d30e3e197c38a86df1baa3a6c44d84df14f629dc4f989291526227c3e2850f07a63e6c7cc80e30aea15743e3855f0242280414a87c2913727bc44d89271f36297274dc49d013a174c38a869f0e2e3b9c74d82891dae2c7476c8caf0a9e37dc784c39111893b664b0894110d2373449a4ed791e630d44b94e9b941e23a44ff4dd5948a253655788f5186a25d2461c8c3186a))))) (q (q (q (ReplayFast.packedGroup 6 0x37424e8005025e332a0e9c11f1b810016062800501ba12741868457056604be2ca8f18800b0374062849d08de00140de821f061a03140d580dd093a21c407d812f19ce1584002844f055a074c0ef820104fa0dfa0efc619061a07940ef834706dd087e0d184b51e3104be00280c5061a037424e88710a4632ec44781bd08de0c3424e887101e625640ae812f0e82068c04f87c71ca904be1a481e5025e07840d1809f0f8e04643f18e571ae638547118e591a4e376c6ad8243043e24aa447c4d501b9001606280dd061a148c24e88711976127418686190b4a07cc002836e85a3357c63540dd88ee1744062834905a203723e3c7c716ed15865e9856090eb10244624871940a1162434c6ef18d5219624e8d088a1b37e42868e368c3f185c6f9861e9053057463544f5808a13d2403c045073d03160628474858b1c946e940c5858a03123fdc44b1d111d2604a817a86ff13ac2928ab106fd1d0618682970b9a1cb616f82970b9a298a384cb5716aa232c5b54005800a0d8a330c031005e355a260c20104ca0dba0aec15d0981187e391836e871700141b7434b88ae0e2c1a543b9861a0ee40de861f0ff516ee1c8841485a311bc2dd82d089bf1d043a442d18e4a191430b82f7061a0b441e7836e85a3148c17b87091e260c344c88c1503220b4426f886911fa239c454872d11c116ee18682f70c2e1982276c59909d613b42b0c8d10565137e6d382d194c235c44c942c588e211d416282d10e4a1912168c56105ee30542dd82d11252043c6f9897d013e336c4b942d18ac2137c2dd8ccd0da6273436c86571be61c94403852d15fa15341688bf2900f15345f98be90b66302a2ddc7251eb50b16162872518d5137e5cb8bab119e0bdc60a8a8b021e37cc04f87a91b910b1617b830d0b7a158441482c512c223645498ae719120c6c4c88b13100e2eba162c2f70c4615842de830d09be21944948935021e16ec644829106360b1435081810a9a3a5c4b68841129d21962b08ccd0a9a1b4c34f85bd0e4a2bfc5528dc51911137e21088a9113e0a442dd854d11da14dc42088f309be2312414c2f70ac230541868957119e2a2c5cb8adf021e26446d881291732201e24a88a301ae38845a547c7900e2dea26fc4df070a15f23e1c40917211d265d98be7096e38223a0ceed1c26382239dc0a1068d1cd615882b300863a1230fc4ff1b72332a06ecb4117fa031617b861701ba23d45f180c51d4e188c65f846b17fe30545578bbf09623312062c61f08d61c2417b861708d62efc47a830d182a0314557461f85ee187a38dce8f10d903160878c5b01891c2665f85c3052e3f9430b82f7061a0ba40f48a628ddf10dc71a46618bca031673780c5041a1e62062cc3f018918e606281c30c4330bc15c461f8e4a374c186827f16b206d4447870881bb11b42378561155e23d45d28bbf01ba10842dd810f088a1b4c36f84608ac30bdc1868fe507ea0a5c2e1898b197e031c787455f8b7e0be46fa455d8bce126c5814513974e2e74202450f8fda0e444fc403f909e1fb41c884a31bda32a401f8003202e022404b80b7161a1bf2271c5c9092a317406b8401078a2d2c01381348883172462e443f98b20564607442987462b8c12b8fb883170e8c67983cb14aa062c6128f311895099e1338608884f04a419a441f909e0e4480b81c50005102e3ad8a3286bb136c2208d7a86b741740a141af835e313a1a6c391149d0d2e31082b2857b153454041cd8362141a07aca07107e0e3c07a41c18e9219820d3c0f701e22e9a028c58d0e2100ee1e586d514a900de01b8aaf006e380402881cd006e00ec13982bd036a069c53b854f113e24a41d88a8510ce34dc0728a8a80a3014401b8e0080a300dc0e6803b04e60af415581b5034e29dc0e08929113e2aac54585ab00a107061ad81b504e633dc65a81c1072e0e3c5e98acd1d6e313a15ec037057a29c483942bd813a073401d8273006e176438b8ee7057a29dc4f9889f12522aac07185ab1a6d0af60cd81b90a9a24944f68dd71131073601d81cd057a0aac01b809d06963c6c38a8e6b14ee29845558ab7064631ca15ec037039a17441e39072839b00dc7008037039a27cc44f89c7151507360e68469007507362e884791c36027401b85d90e3e1a040d3819d072229ec5428f55153d069e01b907282cf362457640dd91ea03944ba403781ba00dc6338b0881bb2d0401bc5af0076027401b85d30e2e19c40b380dd0b5e15447448f910f32242439d80e5143a31dc0a140dd81ba069c0de889b02cf02742d785d301ba069c0de803b04e60d3438b8037039a0604155854f18c60d7443d82bd018a141c0fb8599157230a401e80db02ce03247db840b0eb62f6c4208b828817107c4208650857b00ec0d382ab013a16bc2e987170302073401b834d10f6318c1c0834b057a107c7f788fc86bb06f43498e810b320e0461480db089634dc4ab42bd85560d2c15e434d839a00ec06e809d0b5e069c0de803710f6174c38b8181128222e458f873b01ca2cbc2258fb707022554283858b19fd073606e81a700ce00ec13981bd03820e5c1c784571779069e01b80dd0076069c04e85af0ba61c5c773840b013a16bc2e987171dce15442a781cd1309069e0d3809d0b5e174c38b8ee7006e037401d81b904e60d342d783591d8a34dc48c4359914a) (q (ReplayFast.packedGroup 6 0x99e29f805a84cb078c132826685571c0436784ee84230844789860881ff0cfc6e140cd961e23ec5a38ab519de2f0a062c97b161e2d1c55a8a9b17b1011600280450a0200da04dc0c5117d01161558dd3037a00141f582eb167e0a5c15a86830bee1e6404d80450a0e165c2c584e701120b7c0ee834305c2245c24640459ba606f41f582eb056a1e644338045052e1a0c07f80c70136001406684f91f023dcc3ca8202819b374c0de83eb05d60ad43cc8867008a0a5c34180ff019a0e0406d8b3f0bda00642d2859d0b4e174c38b81810ff5026e6e981bd0f32219c1f58b3f0bee17cc14b82eb0d060ad400285c9082613b42838e630136370c0fc88b10ba226ac23a4089995200f4539808907ca025c5ba44ed9ba60fac2e88799037a0bac15a8045052e17244338b3f0bda1a0c2d284f501fe13b40de852190ce11d2276c5970b92031c23344eb844635f221dc557129d003e367800e85bf0a5c16f80050d0e07e2209c5c9067a077416f437986f213ba1fec87d0882125419e89dd01ad093e127813087eb2bfc2aa89a087d7001401b43c788762964469400b878e002c17c8005006e2d1c6018ab5064e223420943c79902001401b800b05f21bda15cc55513c10ace12f8b5c853700dc37b41df8b9611d20d5c1b5110103ee587897b156a23ec5d48b1317b103ce36a8e868017002c39280fa80170014005831301e5046e08d832f064e2aea08dca510646299a07dc00b0626374a077c3fd07d5026e6db8285017a0fb2005c0ef0e4a002c6248dd28017002c04d80ef0b2a3d0a077c0ef013e001401b834101f503be08d809b01de002c0dd81ab0565046e0ef82b9037a002c0dd80ef0235077e077800b037606ac04d41bb8c2a157a08dc005006e240414d811b0682037433d41ab81f211d2077c00b013611b400283c70d060acc0d581bb01de077c1fa853283bf008c0ef43f5806e214a1e3c59b0b96119c14d81168017026c00283f50052026c2768251001637446e9400b813613b4014825100160b141e3445197561ea45d24251836a1142005c00b0a46148423b84eb04a1148e002809b09da14ec30d800919d50f1e1e3853e89db13b400283b9806e3e3a128c53b1021002e04d800507ea026c1dc800b04a2027c29d85bf0a4624bc4c68725004e23e401d8dd28a47027c2538f8b07ca14cc1ff84eb1c3d0946002800901360ee430d8cea80170ee404d800500da14cc01b809f001614ec2df8250801700141a089010c36002c67543b9877213b639281d088772bec599831d15410fd670d85328773026c1dc81b518f611e21dcc09f190226e2186c30d16590e2e00b802900da10ec332434b8b6a1804351872e861b29ac19788d7157d0bd672683ab1a990ba680c823685a32a347a68323064e294a128c4eb04a1016e101805b03fd0ab6065887681e700dc4ef409b800a026c15685a501e631242ca87d881e70b1407942b18bce3b1a079c0f3000a0d046e981bd0c42190404f803701f724044468e2a81e703cc6248595055a127426b8af481e70ab424e80f3057221c40de834b03a103ce22b80fb01e6374c0de8ba70a0d0ab6002817c83e716fc56941e583d2381a0efcb8d0b96354a0adcb910aa62fc207ac97b17522f645878f9511f5032e2aa88ec800b032c0ba80f501960bd47f583f51fca001423c8cbf03e617a418681570715001607a80050b9e032c17a8feb0b4a0fd423c861705d2056c1b140f5819605d467380f501960bd41868533036a09fc0148c7b03bd03d66e9872501960bd46e980f508f1077e30f847881bb1e846df40cb81ba3fa406e8fe5000a173c17a82970196077c17181e909aa21a20efc30d000a0a5c234873481bb03740da82f5000a0c3436381df0566166c2c7846683bf032c0ef8c8501ba010c18682f50c321b1c002846d037a06ac5c681e50a7e13020f2c5cb08cd077e0ef800505ea0c34159858f0b360c34363846683bf03740f980cb037a010c002846901fe009c1cf81df18d5037617a80051996163c2cd830d04fa0ae2065c2f5042a079439282f503ca03746e9830d18e206d439386350195087e29f86ee83cb11e406e82f519ce0c341a587e90a461c6c2518cbb07d9037617a8005061a03747f282970b9e07942358cbf0e6a3c3a0f2c0dd061a2cfc10f853f01ba0fd41868b3f082a0794635421f861a2cfc7f2800517360aac41c40dd85ea0374002846b082a1c9410f427d87b2119a06ec0dd08f107962b0815c81bb0bd406e827d03ca0ab415881bd082a21a2158cccb03fe0a640f142ad99ce0ee429f41e5882a07941568c81073220a2156c41505ea14e410fc39905a1079667380dd05ea001418684ed1a660a6c14c8625002e087c0f281f31589087e18682f5082a0ae422b864105a1037623c82f5000a037418682b30536045c10f40dd85ea037414c82ad03f20ac43a481e28563037417a82ad0406105429c8c6b08ae357a06ec0f301f6339c17a8005061a0ac477f89f5035614fc06e46c787b23eac08b456188ae3a8a21ac3dd189608ea097c12f1a510dfe36383ff15d90bde3ab84350055090e013839e843f163c7324005800a05d4002821f0c2e0bdc1868471094a03e415985951831087e002817508ed001617a800483bf13540ae412f9bb20e9c6e740dd8982228430c8748818b21d44734005818a) (ReplayFast.packedGroup 6 0x27c6e9827f0d6a05dc26884d50732170c2cf80d10202022c3418413091a357c5bb854d0f41022e04f82bb076a022c6af8013005a1f1c09a8dc91a8a365c70c8de5015a1b323d0cb510f4a2d8450a885d159d1e5630b847119421e52384c09f0f8e1c2471d479585de170c23e8df3013e374c18786b50f2914de29b85808f2f186c3e042e185c227423cac749079e08643b8435f861e0d7c3b847879eee00ac0e28976839b13a40e6477195823c423abc5e7093231c234ccc330d321d6a08cc5cf02311cd62cf87348e8306e468f825f1b951cd62f2860f1cf50c5618a897c8e5b170c30a85808e5318544a147278c32250c4ef41698c2605a2241c0eb1802120a17ac2f51ca114e629c8f7c834f3c0c0d3472589f2069a0e3c1c716811c362e1846b08fa1a0c0e48ff11b250e561c68395173906ae2e681aa8deb3acc0a44227824e2c6a077c0ef0829088e6ab8223044e361236ac53b20351ad6187827f1a4204ac6388f3300fe1ad208cc29f1f1103460688eaf02311b2e4dd8d1087930dec1e446c7894a03dc501900c8d4709fc440468f9e8a39ca341c5c30b3e165c2cd8e5e8cf7033c0c84679884216dc2be46519eca1c3a320cbe50f862de231cc19705d118d602181c8835706ac6ac4625a066097c7bf41bb8b9206ea310c01100460e7c7c5461f89e2193a248c49f09223dd405146098352309466782be88fb009414e81d908f909ee13d82368107129c04186ca8c0f148c01b459d835206dc73682be8a47002c076c09d0bb21c5c2a6865b08e613dc25385230b4627640438311148a16740b1812701da0d9c679820514922c222cec0db010e291459085288b1f3d9481a45238ba2148c23c4561983e040c654455f8b121ca2291c17508e514860e5852489ef13c40e844838252120a239c037013a002c2a6847309ee148429184a30b463a4c299c4f1180d148e52284f10c7634bc5d245218a02155469c84f5132616bc7cc88768a0b270415a89088a0315544c244738a9a002c52283b30e2e3b9c23944f789e2002c50d855309da066c1dd8a8489eb0a2c58c426184c208f2224c0eb055213dc22444ed856e0742239c8f512ea10e66578aae86bb13c41ae4021802a0082214c5a31c39104e795891e881703c462a43eb84ba362a1dec00b0de900860108504876b07a483543b18b8e2db21c3c3b514890d761c38c6a869b36ec1bd433b8622205215bcde7000d01ee2f38747085a303a035c6d50871001e0038267056e0d7419d8799069a0c5c70d85e500d60e5c1c78b9d0b921684226859d09d208f403d817e86bb0cec15b82670ba2186c1a682ed0f310d362e8847906770adc3cc84a109ae002479042b78f2e16ac0058c370676153c15b433b922619e47cd88c484c300f41304315949a23f47cd8b10862710947df42f98ca230dc15a8912834f165c0d3900c84cf3d8413342ed80121f0213dc25f03f1099e0038799061e08dc12f8f6682d30ce4805824a810305a431f4007800e1e1c5574007800e02742d08799006e02042528e931a3e08142d785d50e2e196c33c90110ee1020604085af001602742ea8717030230dc71f800b186e194417c838106ba141a040c799006e02040c88127013a16bc2ea87170cb6002c68f820504ce19e2040c799000e2d9c01b83170aba1a3c176850709363a5413d89af010210e2095c27f02550c26005897e85f319440258dfe85db13a45d3808104f50bae2a78bfe858b1c3451342b581d6327447785d2856327047e78908800f17440038479000e00dc3cc830f001602742d0825106b20ec42e987171dce06041588ec5054e229c54542b18816289a003c0370f321c9c005809d0562001c15a8f1f129a1e1c2a78289129e3e6446242b792ea2c247cd88f4856b347c19d827f061e08640598988800f287c51c8a170bb2102400342b18b42002443242999706155c4e5426794920c2414889f284c30ba45e880950431094630c82b08417179428c8828837b1b3c0d94193887a064a0ddc411067a1c420dac8e3076a231a0d9c18f0fa906be2f2819704c103d606d803f869a00fa066c49d1bd9019e3ad8e88808b383c6ca8dc71bf6350c1058e288017019c00280cd008a157c0dd85e90be6183c00582ed1c362e6a022c04500ce03d453886f6819b019c06682f90abe16fc2f9860f00160a5c0f0872c8357031c23e40cd80ce01140d58005019906ae64085011101019e03381ab0a020b120d5c00b00ce00142de860f0dd103ee2088e86818b3b046664067808a031418a81b3035603ec15a80c5094e16942f285c701ea06d41288067074610a400a8029035e0ef40fb843317ae201c44141ab818a0c5402281ab0367002c2808b3f110106ae07d80c5062a0ad42d2847281f7011415a80c5036620fc07c88851e4e0c5468881ab17790316062800b0a0203d2062c0c501ea0ad46248299036a1404133831310ce18e207ac04513bd03162f282b50b4a06f42e383eb018a1264219891f1879031602280f5000a03ec18982b500ce06d41758045108a0adc06d80c487d7169407d8313056a41140da886708f106f600282eb019b011406640fb808a03ec0de888081f703ec022888081f70fac15a886705d6011423c849f0e26418418d80fa87d7148415a42e18c7a15aa10fc21f18d50b7e2008606856b074402287251f1d))) (q (q (ReplayFast.packedGroup 6 0xdbe1e684ec84f3168473c424d9e660dba095cdf31a42027c095420582c6081462241df8516176441586830e4106c60dc82b682e70e8c8278cf281b337447bd8976817716fc0ef407d9b1240844f2870b01b101c66c483748053002400d85a1001629c40dc807d1eee1a4c284872709b6162c1c080bb02e609cc0808029128606c4126834106b23664481807105a216dc75286791b5613d42fe8a4c849b0934132827903f906c604f83eb049900a6393802882e7168400481b900fa14247bb85f907c608f205dc30f04fe02ea03ec0090a7a01f418781b080fb006c03e859709ce13e40b981b90a7a00242d08e750052213c24f8d8909aa1f8c5c241738a7a05cc139847682e714f40048172836341040b9c20d08f102ee2fc83e3047d01f60dc8c130a7a00242d084791cea00a61398474803701f400d8029004e005c26a803a8037002c03e83170b42006c00484d2803706e400d8025010e01f42d08317192e135c73c401b810e330403e86b3094e1f2c00d83bf07960e4418b8e8b0ac21fc40b1401b82e60c5c4ce8f310362006a03ecbfb094e31f43ed80bb08361cd403e8b0d083e11e203ec087094e00a40138017071a00ec03e80ee88372fec2d0841b0c36002473d441b97f61f6c05d853d1ba21a1a05dca550176106a343c4a718fa1a1c5fd87db1e622c32343c53d0f0d106e20d8a548d07066c6f8467d81c61bd465745f59202181c48e4491893e18442c285f50afe123462e85e304d2124403f8643017208ea31ac00b148913ae22b8102873f11341cf4223844613aa076cab501da2a921eaca711a3e09fc0dc86c884cf0c442d085e50c2639e20fdc19b03f5087610e83d5013a2de210ec3d516f2002c50b8ad1051621341ea821d162a31ac31a894916f20adc59e85d91be21c82114c22906a1087610e8b7b18d616841ea800b142e179431a894916f2184c1888e7904ce066c341821d1a0a2dea10ecc6b043a2c540028a1707aa2de41d987171dce1a1c0cd867c8d0f087458a8005142e0f545bc85a9056e2b4451f80db109e2d4c53f88be843b0f545bc83b30e2e3b9c635800b142e087433ec2ff15a108761a483d516f20ecc390869d0bf618d44a4819b056e2b44496867d040a087457189b68c6b18d41ea8b790d0e13b45a785530aae2dc40dc89b68d0f40145b8813d07aa2de404e8687007e036c65b8ad08d0f0f545bc809d056a2d4a341cc0914f50f561ea88be8a6f16fc29b43d58c6a0f54568467b8b6a0b0c7a38ece87ab19ec145859f16d21a1c58a86170d062d4c0748d6f193e04dc5b1869b0676198c5988949136e1d5c0a483d5169d1a0e145868b16f61a0c2358a7b16b60cbc70146878d162dec14583231dba03a43438b528d171a2c568468f81d212ec29ccee7030214e2345c00b142e0a2c2de860f18d6250c29e8a7b19f622fc58a8cef063a2d6c76e846b01d22d4a341c68316f609dc63546838d0619ec5b48687162a40ac6e946838cf62da43418c6b0d1e2dec4a186170d151a3e2f28a108d172c54343c72b08d62d6a341c94901c63e9409b8b630d36198c216849706b6252233dc46d16b619ec2378b528cf7002c50b8c99117d18d60058a168893060477384488a730a9c2bd8d8284ef183c4a14187830e33ca0e2c56312b6028a0d8c1c5036200aa060c0c104ed13fe60688aa816702cc696441f810e40dc216841f202e3af2209c43d031d0ffe7b2817e86ab04d47fb42e38756351a121c0130485096e04a868a849b183c2de80fe8467013469e41ff87f638ca0ecc60f203906260ec818908ee11c4209860f000e12940ff87c10e1907fe81681f883bb096c0fc41d9831211dc0ec86d50a76001c343820083b3001c0c4847708e2104c0ec902f03ba07fc33d8d6505b907fe25287c10bba08040ff8281046603bc377870883b312942e1847d0d06167c80681d9062e275416e8fc105c639fc70886871d5a2c2c61281f883b3129438681d883bb170c23e863503b307e4343868e8313077400384771ba6062431181ed03d21f6c0be8317133e08fa0c4c1e103b2062420a86ef013e1f1c71b41d9800e06240f681e902fa076418b8edb047d07662388317094a27540ec823f029a06420ecc24d09be2b220c4c1e108ee170c0ee81d9000e0d542c0841308e2062407b80f11ebe00ea0c4c08708e217cc2f881631a220ffc75681888827001c0be43ff88ee170c2cf842d03ca36b21aac00703da07a41d1817c862b0ffc4e8424d882a026c46a8e3883cb0a7c75a41898686321a003c08b205611d417786b50826022c682824d0a72001c0c48201093a16841b34007893a001a0c4c1a500320bbc0cd81bf09fe05d40c480db03ca174c18d87171dce0aa45228cf10629001e2d082ef03f2001c609835502c10936126808a8d6b022c815847505de022c20980190d6a1b3471a4795800e1c9e1c885088d9b0bbc81581e108ee12742d081e9000e3ed460983631f011ad6045902b08ea078404582ef0826006430c81e91c69186642780068827022c177824d0e821c9a126d02b08ed056e276815a815b0aec7148e0f1b2a09346f1408b9a0a022c1ab80ad0c3213447cf85f8876b0aec6988d3b1a560a4c69a408b811611d42d182ef076a17340f08e3d18e90ed6177808b01a314fc0d18e34815b11dc045c2ef197e37cc3ca817508de) (ReplayFast.packedGroup 6 0x1f62d18431053e3a4414f8fff04160792028c5f30bda1f0418790211b1201440c885f30bda1f04187817d09aa01f20c5c53104390296834823880fb0c3c2f985ed0f8201f46c4902100a205f44ce807108de17cc2f684ed0bee2bd4139887f161e217c09480a51bd206d407183871441029609481431f4a19bc5108a2f148a1b9c645408f88de115c09f887e80fb17cc2f687c1061e1c0a028c9e51fbe02e4833404f84e60f1468885f30bda1f041b28d890ba20bf400c90210782127457a84c9035206dc37281f503ce0afc5b28b9d00fa3d7c0528e8706ea147c23d80130686033c2b69015009e0694028854d0a9241c431d8f9b16110146635818b1caa0bd40b783fb04aa17f4028883b011d0f160e883c18be609a2044c6cb01110ef60058a388773011c1de40a9933202c40548d1a873f0dac0be42fd80160bf21c6c2f3001611ac0c4437786ee0e7a012c4991f2d0086012802086730384525406b8ef601aa03dc5a300f50cae071814285c3380c2bd8f0685bf00642ec42c785fe04dc14dc19b01b61bfc30c4269837200a415b4263856a2e7a12ec4530731087e08f8dd8825f0ce46b540d7825e047c6d783a71b41011608f8d42804f300c1918b468027179c3088cbd008a009c2e28b730ac63f9c2b2831b043e002c12e8263119a09a400985a3085a06445858a4f08361464344812707ba39d4051831901721ba4818819b01ae36a400c86f681af002c06b80191289035e005831901ae21fc2b480e309fd035e1e984808027098c0058359043e12540098c3d08e9004e0098045004e00dc00c826304d22dcc24a80d7119a09742f3848918ae374c24885191b51004e134826304ba087c005802716e615943088fe70ac6011465e85e705363fdc09380a30172267c43582c706aa0c647898025002641040e4890b0446268c4c3832b13850b1e13484950536122c1e08611004e2dcc2b28cbd0822158c4cf83e704c6011446685c50bce0d5437484910026315c383429b843e10cc23a426984c6087c02284e30771098e579802684bb002c0138af30fc60644080421f843e0764013421f804e171402282c680a3130c1fd8e54804f32f43088495004e01440a58ff7091e163416f83ea80a3125412e85c70b16009c1fe80510016403c02284d505fa040427583f91abe087c2138b5b14fa28644608bcb12950976022826918ba36242b5405188de0e32013c027088218442e48cbd092a01441f58401091e122c0a78585102901461fe8027804e0144632804505350146013805104ba025404b82e1008a002c17e853f114109760228fa7008a31742c68ff702f2053c3088c5d0afe2052028cc6f0172184424a87110c16163412e848b08020142013c0450c221254013848b0b1a1ba2013c0270c2201141e282630837381452743c5814224da131c02713a2125456540278802009c2b540558382243a028ccbd13ca22b40288ff6804f100430884950bce09a42c68ff700aa3c8409a802700520f1202ac40104d216347fb8055078a009c2d08611026a053c40a405580160114420814f0631011665e8611092a179c682844302ea2fbc40c81771966106c06b80a318ca1c44305805504c616342bf8ff70fc604d401383c502ea11d401f8e75034614fc1b280448887184424a85e702ea035c20082df0c1615fc1b1442798260ada1fcc42d091a293c6cf8c6c836b06d447b4361985a140a1adc34116b60c340c543218b62218a09fcd6d1bbe04fc6c742e38a1a22ba162c5a11b6508ae00589f28363039407189e6831739141718e4081c329141fc8403123227fc0708a3300de1cfa0a2c01b036103862b380e1028a0ada070c9ff01c227cc1488037013a29140c58a4d07660cbc38b8fc51ce1062e52284990ace168474986b681c3027452284990ace168435b818b149a03842e48e930c52283a0c5c18b147201bc04e85d90e2e100c48c871f0d0219c424c8c23145a30f409383590285062e52289ff013a176435b87210d3a12642b385e70b423424507818b088629320c5cab310f905160dc897e80df30dc2b38403007e036c1c8809d1232128c36585d90e2e19c40a18149024e01bc0c88ca881c30f343d887b30bf617c430886131472283c1628361057600642ec87170e3e1c8433886810d3a062c48c84cb07a613341a8816f048e0fcc0588321017e1b4414a86470c4e0cd407084a9146610b41ad80f50acd03862638ef10252222c0708145045601d20c5c18b058b0b14201ca450ace006c35b42c58c22289c3098a0f14721ec43d98919058a28b42d686f31cd2108411286b90e2e1c5438f8721095e12cc0c086df0d021a7422284cd069e02c412380bf006e3a3415d8460858b17ec2f886130c2228e41628919086602742ec87170ce20d641ad42c5941e24643d887b3146600dc15d80190bb20f4c38b871f0e4219c40c086810d3a0b1426684cb06a20e0420183f3016212b412383ed064201bc14a842702890d8630980368317183c525818b198e0d8451e418b8c1e292c3088a390c26283c2ec871f0d02133420187210d3a0d441368a4503161ada269c501147911860608460840b129c18b8087040a2b8a20fc1291a0d106e4aa8eb909190fae57b826998ba09a438843e38812087207ec00b01f904b601e8157025a001474c43bf875608721c6c00b0201)) (q (ReplayFast.packedGroup 6 0x34cc150818d1d9502b604380ef0795028e235803d002a0bf401b89011c49028600a842b0b1209f203cc19d0a7d00ee0a5842b201a00ec1c78d1100f211ac234801512aa00f4050895503e63992050c53f034631ac6d480a10a463c6c38f868117be3d545c440a1882a19046aa8dd9023e23ea01dc0790856403401d827f01420e740dc814d13b5028601d842b1fda403201dc07904fe01e42158bc1010e01a4139803b005604cc0048273010e00ec67981710b46086462580a1134a295203cc015006e11ac17e803d06822404668805388d611a43cb803d88d600542f28273007a00dc309820d09da06e400a803d006e17941398eaa807b03242f2827320c6184c10684690b8e10ac2d181af04e60f3c3b8403b8e3208fa00ac03d08d6014c00a82ef01a1005600a807903ea014c00a803d08d600ec2e7842b0b4602b405181bc815b01e403584a5002a00f401d85cf0856168c234900d1c363c143ed81570b3a07c4056837b06fa061c1c540ad9e7a02b203cc06b00a6005401e803b0b9e10ac2d18215080a063c0de8a3b08d23cf403c87db015b0b940ae8ae080f300f4029846b0a7d01ae8318053000a01ac177821480d7005401e803b0b9e10ac2d18405037a3bdc00a82730856116436285f100d5014e00a81b703c210ac01d85a300a6173c00a818f00f2128c056811502320b9c1a980b30b46173c01d811505ce128c08c835320c502ce08a84a3007603c42978110815b014c03c84a3007627d42348c7c80f300f40e8406b85de09fc059824c80a7005421585910b9e085402982d308cd014e0fa8526802b0054029846b0d8a13b47c7405388a609cc03589f704e6323c2d1807900a600242fc405380a6010401d85cf0856168c2f4815f022a00ec2f48deb080901e60358053166a095c312406b8012014c1398015007a11ac647806b046e056c01d84050a2e173c21585a30d8a3c9c0af81f7023101ae1398c8f00a600ec20285170856168c5af803d08d6005403589f51e4e056a035c5cf022a18c41734053807a11ac29f803d18d6014c00a86c50856168c2e7806b1a2200f401d840509de065c59a83e115c609cc1068469073e1bba035c03d08d6028a029c27300760054234803d0b9e10ac2d18079201a11642f58c6b080a014c035801704b63ee41744079807a11ac01d80790147068c25a40798b9e168c155840480d700f401d85cf0b461014155815c802b04fc22b803d08d601ac00a8591042a12d41698f7f0345005603c81150b9e09cc21585a3002a128c4c080a301f9005600a826080f301ac234803d00f202b479e8415105102b6234803b0b9e168c056808700120f22056c5cf04e610ac2d18b35047e095c7dc821506d240b203cc0f7094a045401e803b0b9e10ac2d185e719622fb42458191147605440cb8b3480d701ac07b807903ee09cc096823e80f304541398c8f007a11ac01d842b0b46085421f853e80d700f4235806b00f2056c051c4a315b501e608a80fc80d7125c4c0403d8076002420281b904e6323c01e811509ce144c23481a709d208f403c817a807b00ec2158009058a06e401e8619184e11ac7c7403d807600242348273037200f423585cf0856168c22a83b7160614240f782ef03ee0b9c30d8a79067a3ee201ec03b001210142748273085606e403583970146116401e823c814711ac2f884a304d23e3a035c03b08560024162840509ce09cc0dc8c8f0a2611a408a811908d601ac0f685090f2a1c9c22b8641082a34fc47d406b837209ea029c4ef0366005600a863880770a7401d805304e610ac0428f27008608f2029c03b0b321b0c0e8403b8b2a09cc2d1803b1882014c2ca803b0f8205f2029c59504e600ec10682ef0f821d242c3835f144900ee234827300762e7464a836d1c3500ee2f882970b2a09cc2d180cd06ce00ec36587490b0e1dc201dc5950be2168c066836306ce3a4c235834900460694139842b027a05c401d84591a2237b403582dd04be29e411d805318ea07a40d180ac80d708cc20a813d069217c414f829d057609cc10d810705b237e40358d411d5a06c410083b50a5a06d4320809b015e3b940ea80a307de38946ef80c31c1507560578df9048209ac04f850b03aa18bc34882711c2d06d615d8e0d1bc20a4c71341b18462372a01dc5a30be216540668367053a008c14f85990b9e09cc21581570fc608ec7dc80a110da00ec61e866508150336139817d0362055c06641b18be205f41398d111c22014c066c17f205a025406641a5859a04fe2e78e64822310ac22c846904e6021c70d8aad1ebe40b421a83e881a716841ca84fd12d103362c3823a81931bdc7c7801b13bd024e04a87be812321640d8892101d22432047c553174101f65dc8ae506462c92038cb0106262902028c3d10bc5013e2f985ed0f820c3c6c4817d04e60144237807d00e210b4009835503222c2c06480cf0836013c0fa81e905ba17d4712404f8be617b43e0830f02fa01c4216835500a206440648d891616106c009874708de13548108ab110d2079c0278525111a068c72a40718be617b43e0805103720c3c0be84d50dca01c40e8407d861e17cc2f687c102fa014426a86e5204236242fb8af50b460c6c1a181110c0a024c19f80131e520244038807d057e26ec21780cd01a631ac36782cb011e10dc09f83d30ca5) (ReplayFast.packedGroup 6 0x2c0ad41638ba22a442e987170e2a3b9c0b1838102b63a2419c8f6902e2066c2a2816882e315441588e0082d32c240a98bbe82c7174c38b818102bf1744744833902be3f0c2a8897482bf174474483391f8624220adc5d10eca0ce20abc1570ba2004c23c41578c26168419d85d100263fcc23b41558fb61c2a0a9c5b71da1054618f8114829b349468e85fd1a45052e2f282f308de06220a3c7950e4a109a09fc1e1019e4052099c5511611007624f8009003900f601e840e825b00f426240bf807a02fa006c03d0019046601e86c0822b00f419b411188ee005423c40e58bf6039207ec5e11abd03e67dc843d043103c65ed85bd01ca03c407bce9d11bd03c65ed846d01ca03c45d682fb1a0a2a6407ac11d1b4d03be0778a9d17b6002c4708a3301ca2f3430785bd0bca03d4597868f09762e647738caf1d8a15cc4b380db03361f04427829881eb03945e680f184ea2f6a077cbdb01ca09dc5e640e5801628cc10e80e517320e244708ebf05162bc2072c4f117b61794413846f071a11ac5d788e1153a2f6c0058a331796259c30785e50f822872068c967019b34bc5cc40c5939615545e640c38a9a2f52059c5d50e2e3b9c06182a901ea02ca061c5d50e2e3b9c17f89311a5e2b72059c09d0baa1c5c77382ff15de153c56a40ad812a025c57b4079856e3a0c287842680cb03a429c4063997e33b430b830f04fe228426081d7040101861dd898280bb036c102403d80ba00f42ec809d0079017e005833880bb1f7400587170cb60abc070803d807a1f9c031805f00ba002c3c6405d80ba00f40be805f00c6214402e846f08da01e43c8405f8ece002c3d9806500c2017c07181410ce6198c75886bf04520aa2032c05d0f09018e032885510a2183c2de80ad00c600f43e489fd0ce212ea056c06300ba1dca031c05d00ca02b4031878b00161dbc157865b10a2183c2de84ba80c70194428806100c627f433789cd055e0c1c18d8c6500161eda056c05d007a01843ba800b0f3a0abc356866306561d42032c843007a019403080630fba30ac3f3406580ca018c35586590a9a1cdc41e80ad0f6602cc3ee40ad90a202b441940b39066214403080631ff6066c0ca40ad83863fea02ec851007a0172051c0e9103502860748b9e80bb1f9c02e87dd0646018403183070cb61aec79d405d90aa01742de860f01423884051863d0422267c6ad40a38c1e16f402e82110146017c0318c650c7a0cfc1798d628143017430785bd00c2019403180a104223772050c05d0142028e30785e50b3e054c0aa85f88143183c2de806500be018c1088d6680bb0174421801b1a2d01763fc854f108500f601e805d10a101e6030805f0ed61d0c3c980c5158d0176002846f00ba1e9c3ac81750ef2038c05187cc80bb0014236805d00f205d43b7407988da001402e807902ea1cf203cc46d000a017407480a302ea1dca02ec05d0ce63ac436b807901d6187203cc88b199a1eaa02ec06100be2b1c0a3805381ca222a01ec053007a21440058061014202b403c875908d61d7421284a90d4a1bac3578ee100b901e605687b300ca018405984870aee396c242805f018611c440e8d691a0a01e43be40c380ca018c235880b07621f342ac82af0d5619642a5880081671bac37886af0d1a0abc6f9883d01661f3c23587cc816710942548ee0815b0184032806313921d5460286ed07021964056888b01ca1dbc18880b30f46129c39c8a450bca15343db87af0e6e18b441e40b380ca01843aa83850f3d02b6032806113921bc434686eb0dae2a0c157874c81431eb43af80a1101a11ac3ff80e90fa2028e60882ae81431d7c3d6861700c2018c05087ff0fde1f4415781950d521aac356819b1d62195433181370656036c3bf80a3109e208c2a6882081471294032805f0fea10241eb83811942164c22c40a199321f42029c03d105e207c029880f084a0184032800b090e28e4378868d055e2be2029c00508d628e45cf876101d2301201ec03d00a6214203cc67d0f7901766f9883c80a7185c2cf85e700ba215441687dd00a61f140058079100a11ac003407980c2017c3d982af06761ab456b878480a701840318291065e0c2c354868d1d621ccc1108817000a11ac3d988051df21d9a01ec06100be002c01e87b50fc20abc356866300a61e2456381471012036c52780790b46125c749879a80f3155441b855707221ff2029c053106e153442340538622184c2ae403d80161ecc01e8b2300f2014c68287b880a700f4591805300f216f403082af0d5a198c2aa832b0ec61d2c81d816880f3014c2de805f0cfa155474e876280a716f42aa8e9d0f0500f62cf861306761e142f38061007a125c63887430f1e3464195403d80c2017c0298147007a19ca029c0eb100900f636b8eb11d8a0a9c2bd84451a0a1eea01dc01508d6014c00a807907aa00ec2528273007a058c04381d080f30dac176405385fa0854029403d807a00540508079068102860518079814200ec139842b0d8e03e40788079015a09fc05940ad9906056203cc469094a115c01d8171015a1054139842b0d8e03c42358c8300f2030c5d388288187320c22b80c318d611a4252845702e202b420a846b00f20572061c0a101f203c4235842b04e600ec36380150b460734754802b05423bf403c40b3802a09cc21585a30b96)))) (q (q (q (ReplayFast.packedGroup 6 0x226003800b178e2cbc5198967104a2bc40448bd91a5e2e64059819b09da03340628bcd043611cc16f80150e3e1c845d786810d3a087411284cd069e0d4425984af081a0542066c09d2026213a059c28b05fe0a94342831d0e420b7c54e4089801628cc5788007165e259c077832316862382003ca1d01860344044800717b200945ed80cd00320382044c00717b2022400e84ed033600945ed85a9019a006405940e195d625947338a3e81132f1c04484c9000e2f6401284df019a001c5ec8019004a2f6c2d4841c81a3001c0b18bd88113001c5ec800b01c203340688015018a001c5ec802517b616a40668019001602cc0cd808909d9034600380d117b1001e066861701ee001c4a1821d15e2259c5cc891b179903c603286fa800f0334235800705e2185c4a18d05104e137c66e838c800f002c51980cd08de087407885fb0c2e250c08f901d013e002c080846d05e203946218d97000e2f245cc878112361f4a08fc00b1116237c45488c912362182072c0e301d22542066c0e5019a2f642398bcc819b03945ec80f7153a259c04e80b1019903de0058a3281cb002c51980e508da2ebc47080f714522a7207bc0e508de2e62072c0e508d6170400588e1146603dc74e8bcc81ef087454e8b9905120e2475f40e5975e047c5ed811d01ca16f407b8bdb01ca16f40968e9d153104b608782fb1b81047e005811f025a27ac445810f209627ea096c11f025a2384071892320a224c2096c12d112e3b1434a8e6b20b222a2096c4b10b6604b4491810f1d8a1a5436f8462825b2f2c61186fb1dce04dc52b411f801628e44b18a9711ba0a2465786950d3e057457c40b5824a019432e401f843a305c05a8cf902de326c00f8a5f03ea335200fc19502de02d400f85a10b3e07f40fc853f191a142c00f8cc9048a19fc3178f390c4e18dc4258a0d0b42168c2d283990486408c1e68417188e30c408f83a118be33d460d83f119fa04b4671416f82de34040f78cd4832b007c661416f982e02d410e83ab19f102d62cf85a31125029e1d4821c803f007c0f58cd4803f007c2c1857f0a4e07dc66a401f803e167c2d0853e803f16842cf801f0d46007c053816f0b3e027c05a416f8b3e16840d140b5911a3452053c59f0b46007c2bf85ef0b4a2ea419c8b470d1e23ea00fc5a3003e16842d2809d013e34540b7822d04ae32440ca81970c0e0aec66f85530a9a29140cf81eb05de329461082531b4619fc31380a7187208bc05a419797d6156c5f941958b422fa42a68bf482df168c00f809d013e3454228809d197215042d28a45138e23d20aec5b3065e3b0a058cc090536397200fc16905be1c8434e871f0d02057400f8025015a2c7c5cf809d174a2e8c40185510b560d3c3a28247043a3bcc266816f07e602c408a40ad815a002c0ca884901c1065604e800b056a03820c9c2df0e2e3b9c07082ff07e9059e005864c82bb17440058339043a007c012816900c20b7c390869d0e3e1a0404e80ad02ba098c6978b1f09960d3c1a884cd02de091c206840710062e942a8811482bb02744ba855114e21412041c083039104ce4e085551741040e09989a0815b002c01f814500c3002c2e8833920e2271c315401f80c2059c0b485e5094218447908c6b00c2002c0b385e5094218447908013003e0c5c12183990206021c6a0401f8bca0184250861102ce3c842e8800b062e007c05681c50a7e3b7c1bf815c803f128400f4167801601847c9840312fd01860c98611004a059c00585e500c20c64820419382d20b7c38b800b02ce03840c98d390aaa11244e041938ba2417a030c06102ce0c22030c00b02ce13b40cd806105be1c5c7738eef055101860b3806109d9059e012800b02d2006476f82f904e621040bd80fb02cd05ee24f862081f7158c308886f00260714208807f133a03ea030c19b00c105ce308802882d3009401b4163801603820afc5e5032609920abc0ed004a3e3a07ec0fd02b903b62de8e9d03a1025e65f851b0495019e10f8d54804b03b430982691a0a009201fc5d11f260ce2012c1570f3203b401286130bca41041ab8712804b1e64076803f004a168403381570762025c37e887a812f10040bd403f82ae00fc81a83b0807f019c076879904ce174404b803f08f1025e033861301da025c04a84e5148d055e076879904ce00946828157033605a20abc00b0112055a01fc5a100161794213803f035a3d042278f4e82af027400581630fd605a2044d043084e128c30c83910111019e00580250b9202742d385d30e2e06042c580ed02b628740ab819b01b6109c03341578e2e06042e4858b01da002c0ad87990336099c42785070702057a076cdd31a0a06540ab800b013a148c01285d10c26178c2e385d90e2a1b7c5ef80ed11da2f3474f8bb682af055c682819518de065c7e883b102e607420cbc15706223c320cac17502af002c682852302ae17440d180ed12da002c07085d90e2e3b9c65788ec831f148c2e880e101da25b461a88ec82af20d440c8dd30016184c68285230bca0c3c43d820d02ad06362e8853e82f7002c2f2834d1619055e276819b02ad05c6009847682af286c1dd817a804b05c4012815703a1061e04e84ed033630240bdc2bd1545009630984991d261dec2c2857f004a12342f18b6d17ee0a0c62981730c8505c60ab8dd282d3) (ReplayFast.packedGroup 6 0x582027c1e9003601742e8860d035614fa00bc03f003601bc00b80790032174429f8049896a013c1064017807e01bc00d805d001620d400b80490d962e72024c03f0036005c2cd806f00323c9c06d80ac802f006c03788350ba201c40428111007e128c1c9801700ba32a4024842d020a3fda038c03f00361744088800b00ba1b2c037806100fe07842e682df0e2a01ac072815900f6001c09c80fb00e202742b8807d08be03e2072c03f00361744088800b00ba01bc030807f03c2173403580fb01e604fc04e807d0b5a039407cc87312dd039601f801b0ba2044402e843101f601ac030806f00fe17340f080f3027e027403e82df0e2a117c7fb8006813b01fc16f8715003200fc04e8191000e117c07240f380ba01847b98178813b018403f8b3880e301fc07282df0e2a002c03f85ad08be01c203cc4d7007e006c02e806b1fa901be01f801b00ba01ac2e8826909ae11da02ec0f30aa201e404e801b05be1c5c32d8ee700c2002c03f80f900de282402e89a880df01e407c8dd3013a00fc00d80190016077c03740f980f201fc57f40f380f201fc5f540e58c8a2ed206bc19717d10346216800680f3027401f801b0032002c03c8391033606b40df800301b633a403740ad80fe00fc0058aff196e01ba04ec1d1028a1e62045c03f0016174406b406180360b7c38b8ee700c200fc00585d1020603446e9406180360184177803f002a002c10a808a80c30bbc3a0403f815a02740b1803f196e2b7a01fc03f00c2051406fc00b06b1035e08180d1858e0ce203cc079056e410c3a3814680ff13dc0b1860705be1c5c32d8ee713b2153403f805d161101fe03f84f10c7501fe2a681630c0e0b7c38b89d900fe00542248ba480ff15345df860701ae0b7c03f854d0e3e1a0439089d91612409c30f830f01a2308c5f140d788b601fc2e881710a6501fe0b1860705be1c5c7738715000e0b2417f80d709e601fa06bc0d70c0e276400a813a81af181c16f8717000e060410e8ee9041d000e2518f8b000502fe06b8006816f122c00340898322001a03fc5ad062501de15d811b131d011e1c2821c804716544728cac803f03ac4ca4013893e0222007c0130b7a3a7400786151f51004e00785bd0e2211b423780230026002c2f28615008e0bec6f9801f00ee02fc6c081dc80ef134431e89d109aa05dc009821707ca03b2023c6150b7a3ea4007c2f313a2003c311851508da16f426a821d0c2a250c23e837901f9003e23685bd0e22185423780230026002c2f2804705e6250c23e82431fe2003c16a81dc808f135407e821c8047135401185e5002611b42de846f01be087430a84d100ee03f40dc80298732011c12180f2804701fc140807f09a2008c2de86150bc602dc1ab83171b11008e10e846f0c2a0394008802300520e6c20c80fc805300a40bd40e58b7a1854028407f80fe16f411c846d08de18f400985e501c902de2f28be080ff087403f84cf08da127c24e810901f101fe03f846f08da042405b81068213004c2de86150a7a1ca4538801f03f9041e10e80f9873203f203fc3a300fe01d40bc40f788de193205bc0b7062a106202ec2ff026e066c02e40ef8026001a00fc01f02bd039600f80f881c3007c1dc40df803e104a06bc01f0675034600f8250801f007c00740cd803e0bda062c01f132d030e00f851c817f007c7fe40b3803e39ea058c01f1e81022600f8d0880ef007c11a4075803e3a4a012c01f0bf1006e00d800b004a066c0dc815a8037009415b80750036109c39387ed0e49006e01282b700ea006c01fc00b007d01d601282b700ea02742e8800b067203340588a6080eb002c03a85d10672255c5458c35119d01d60058025013a1bfc0b48e7d0ba61c7432b85d106720ad44ba8973181625f202cc499000d009601b80251ba500ee0948994804b0094002818e804b00942e88479007611da012c17500b2148c012809d00ea2a9c4b782890b5e1a5c07188f080eb007c04e830f00b201d4128800700ee0ecc72e871701c6196c20f88a880ef007c02c8075061e02241288007093e34242918a5b025201da044c523030d01d604e8523124a25ac14483b30e2e1c54735801f0cb616a418782511266001c6559057065e40442a3830080b3148c0028a3c80af357c10e40078186001a01cc289064e0a92003cbcd000e00e44e5801b1bfd00e610d8a1c801b0e2410e400791c20874003800d17b1001e4b380f701c602242648ebb00ae001c686832d0d72175c61a8f9b1f32066c12387170e2a1c7c146828f06de19c436f865f02460494090803900b205ac0a081310cce19ac3348f57052a02fc0898335097a15d2003c007165d015e04484c91d76259c07b80e308e614d416f8ca70e2e1c7c3388ee70aaa14a432f80df033606841b78125024201640a4814300ea0594127863e801b03dc044846f01ca002c080846d000e363c2f0800d172a019432e8121024a041c1798a8f051235bc1c083a90666035a006c00700160224237810101ee03946c784c9018a013402b805905e602cc32e86bb0dc204840878109021a29b4544892319321f945c78c9d08421b4c36e8579051a19dc0a181310cce19b4334800d0c920e0c1b9845d07ee130c05f8329069d0316005808908de040407b80e51b1e178430a81250cba2e1c059c0e51dce3b140c087e51511)) (q (ReplayFast.packedGroup 6 0x1a6c32f867500de01c46c6844b0aaa0e64025801f138101c6002800d02060494467406f80be00145d088ed18c201ae081801a80b3000c81580050046059a023c4d500461c6a01dc0030c4614f40ab8047000a00ec099404b80be00143bb88ce808f000c02f804b0c4614b40758c9d008e15e42bd8287051613d4222824b025e1b642ac81cb012e195c2888b04808f000c02f804b01d6188c78e82a7001a1a5434d89cd0cea1d6c77180590a7a000c2de805f0c2e2bfc03f8bb68077000c01d83cd01d900ee0018047000616f4644831b0076017c68284f500d61db201dc06b0096001402f8adf16fe00ec03a406b800a008c06f406380be002c002893512da255c145800d06b235ba025c04b004618ea025cdef0005011e03a80ec8047000c188802301da1cd430b85e504f2374a013c5b10b662eea011c00500c601bc023807b15be01bc0318027008e001403d802316fe023c81580028047000c2e180050622185c0358ba51382155410480231741011e0018063004e170c0ba83110c2e22a4023806b11ea21dc2aa820911da008e0118278808f231400288cf0136011c26686fb0302012a037c8fd162200145d5800300de017a031c17515f205d4031817511cd018e001805f000a2e7c30b801b00e2018a03dc00300be185c074801b0d32018a037c61701d2006c42e8063800201ea013c06311fa018c00280271756017c03780e9001a35ba037c28b05122992013c00300c6009c29e8003000a017c30b8aa717423b3405f4063804e05d4002806300fa02145d0805f00ca1bec5ef84cb095601ba042c063000a05d402f855500de13d40458071193e0214545408b9342154c0358ad880fb14f400140638006009c29e9070804f000c013831100c61ce4253879880e3017c0058005007e21745cf4021957a0082037c0030c2e02fa035c0030c2e002405940619be6000a02fc05f000a0074238405f8006002c2e08e9d0acd012e001800b000a185c225804b017e0d6202ec4ab019d012600185c108cd00fe0508a38804f000c2c48cfa800b000c17d8003007e114c22b802708de185c002830f009208345818fff1d1e0c940099007008501260458002800b000c002802708de1c6a002c027000a01240308877130a038c48440498006009c00280492056018402f805d01950186687803e80bf34e44b64049807e115c01380050092017c1c88d8f12fe038c21d405f8092001400a802700be08ac07a8a2c80bf1554552896d17962eda02ec0e30aaa28f2024c03f00920e4406540498006009c6f9803f089a11bc3a4809b0a5601242ed853d01c21c040f183cf03f10126001802708de1d246f983cf114100fe001802708de1c6c001803f0bc2015a01fc003004e11bc1e78003004e11bc3a48df305f632fc4504037814e352a015c02b077e03f46a4402b9a9e040c7254027800612941888739004e178410a40278006129418886170abe33ea00fc05918e1006e07480b48033000c015862c802f14ec001c00b000617ec19c8017007d000e001801508ee006401b806102e6006a00bc01d0006005423b401381a2036a003c05901f1000e00d805f002e01bc024800312760172001c0710006005c02c805d019e01bc024808d004e044400f4003806e002c19c808d00c20024009806b00160ce400b806f009201c402e8faf09061a6c02c80cf0cc6001c093832b000501c602e801700e20124005833900fa150a046c4790006012402e80e910ba03ba03fc10d044e178a03dc31101ca009203ac05900e901e60e98d8e808738cc6ef847f1c5d00fe00b807a802b11ac00c846b002a309c00d4015802a010c01f87ed072201e47a58ea9018e026203cc01500fe1834235842b09f610a40fa8215058a027c03c8e36807f11ac01f81b9002b00540468c130133162c732408d88d6006a03fc46b002d00561ec846b002a00da03dc2a300fd007603d8037003a01ee0ba846f0016040417d8d8f02ea002c1ac800508de05d403d402b805637cc0be402b94e212942df8391071e0e5c04c852d10261fdc4c68b4d0056115c06180d5011a17cc4de40c3818617a44de40db81b602da08fc4b1064e0b82089c7d71c6d02ee23a861508ea02ec2c04111824e001a086c0cf000d04261d7821c820f0eb410e4105881a0872081c3a7043903f61d2821c81f711ec77d4007891a001a07cc48f000d03ce249800681cb126c00340db892e001a067c433000d03262f38006815b3c140aa40a9880630da04ec26d0151022e2f2812a810b12ac5344003800623ea013c003004d01fe001893c80fb000c435407b8006251203cc003111901c60018bc280df000c4bd406b80062f92030c003180501760018b0e8093000c5d4401d8006006c00e86f6807f000c4df40378006277a00dc0031f1d006600186f6802f0324001c061006e005c16f87171dce000c045401780c201fc16f87210d3a000c00584b9032608a44e9400380060c142764003807e017400d806b1faa135c01f801b002e006400181f50091000e02e80610666000c027c6ef0439000e001801703720632001c03f0036005c0db800b00ba1b2c251806f0f962e7403581b91faa06a402780030c1207a42e68d591e7e03ec067831b013901be01f8017035206dc02e801b00d606e40f482151faa002c36585d10a7e20d464981bb01e6) (ReplayFast.packedGroup 6 0x9bc1a84033805a002400080c7024231a2016c0090002031c090800b005a03dc018c001008e002c029402d804a002400080c7024200bc006803119a600b2018c047018e0e6410a80b2805f0004063800901fa027c09080d71c6d00960008047004a00ec00080c7001203f40238121013e1144670802d81660742012c001018e0024023812102650006004800103c2005c3f98f2d0012030c6a840019a7a000402d800b004a00c4016804f00ae012c6c7402d801200bc01a8033005a000400a800b082a38b41f083df0cc2357463e8ed501a640ba012c02500b600243a780eb00aa1054022402580b6018c71b80df001207fc3a78e330002013400a800b1c62013c02b805d015e01ec8178d7f073201b402489af00be0f340128d6d003601bc09e814f1c2e01cc6ef82490101018e02d858f00ba10040a3856e80bb00243a78e33002a002c7188057205e0e6402f846500b9017e0048d8f015e0aec6e080790dc6030202ec021122e03ec25380b680b7085402e84f10012002c0c4805b00d201b4021405d88e2017402f80a70722008a02fc05f00c612c47194063813e044a02fcbc5177602e40138bbf0ab63c2c573405d8012002c02d80eb031233740aa807080b711c4004800b01920224034818880930f6c12e4021808603ca004c009023a0084011c0df00ad008600480150032090c08b401980fa037c02740098032116c011807d001200842728ea9009216ec23840498046011603e804e8043008c01081b900fa0024027809300890086011807d0dfe36d402d40198046006405c80210dfe0192022c0911141008601181b902620066011807d0042139475480090092241c00c845700be371c0228d948093008c01086ff035a01f409c84e506c217a405f800900ba03ac066859b08cd008600580211776005402488f317462aac0518a428093008c03e80db17f10086011807d01b601245e2802300fa002400a802100c6019404181470155020e06d8201026e0b8a032c02300fa0054010805a80c7008c03e81b900b501262d880830016008c00a800900c6227c54589f3153e01940248c7880c701f4193809b011e018a04dc00b013628e2047c07d01b6023c02487d68107008c03e800b152628b4031855b177d018e14483271bfa3b240fd834a8047018c050806300460024041889f11ce01241e1409b80923bd2041c00908e2008c004801500c6227c05088e70e622362031c0230bf6020c004800b00c6037c04d902f00ad026e2fd807902822b2406e85fd1a89008e01180cb0176020c004814701fd008e47e80231b4e2ada011cbf30012029c5e280230572005404d40a797ce10547a48e308137020c00484a7010e037c0a383ed198235fc1218c2503c604bc0fc408f85120c9c775888703f619ea041c1d1002e00240478083012b0364159812f19e5020e06f8017012a020c05380d104b2149204ac0950246020e00b800b0402080c0ed8082812302f4053408f8012006a02ec00908e1012602e804880bf105404d8e3080130024001805f1c4a3c040a8405f8016000c0238009000a014e0808d8e800b0dc404883270252001402980b48013002c063800309aa046c03e805f011e002402580471afe0e640598ff119b2055c71280f500f234f20abc73b07a21c8a08dc4d5009d023e26a805680bf011c02f40639e02018a030c06113e2023a03bc07702362a1a0aac4a9096e2f9a010c07d035a008206cc0bf002e263202ac07d01b100de72380371c9d003e4e980b31711001600280548007003c00140f781ee000a03bc00500ed052e0a5800282a300140bc4149800a0cca0a3c0051e0905166288002828700141ad4141800a0ffa07fc00501fd04fe39680028277076400141398a6e000a09bc0050ca104c600281c6825f0014816412d800a0f1a095c0050619046e002811a825300140e04125800a3622091c00509b104864a1800282230014327410d800a4082081c0050dd103f680e800281f3001448e40f5800a2242078c005117903be00282d081db388400140eb800a386a072c9d10005038e353800281c3319400140df800a3d7a06dc6230005035600287da81a3001438740cf868a000a065c60f0005031e30a80028187170c00140bf8b7e000a05dc5bd000502e60028b2a816b001458f40b1800a0d02056c005166d029e00282848143001445c4099800a22ca04bc005141d023e0028a12811b00145a0408b800a29da042c5e1000501fe0028a6e80f7177400140758bbe000a038cbb909562ec2037c005017202b2031c00502fd018600289e31e5d017e001846d0a7602ea02cc14f0049012e275902f0006176c27c80b0808f11bc001403b800a2c7c005803b144e0d643a98ade8077000c01d800f175500ee01d845b08e100ee5cb8023800a35d4001401f88da000a00ec2f30005006e0be800580060bec0018047000a0074030803b0046017c005861702023a9c29e83590036255c4b68973125225f42aa800d0b6213741448909188636342be83990846007a00dc0030c2e00740028ea70a7a011c02f805911da2e845ef8aa500960a2400d81031e390166002820f001a153447a80050016008c1ac844b0dba1a1402f80470871012e02f80f10999011e001902b008e0b2457f40478006002c01180050202011c02c8d912056018c621805f026e))) (q (q (ReplayFast.packedGroup 5 0x1f946b78007001e007c00880a317cd004603584cc801f001c0518bc4800b0014003c0bb000e0024081400580120054058800f099200140a380110002390c25884ab0112004c5ee81428023003c264801b094a001405880070022390c25480c900b20222008c00f00160054002800301722eec46d8a9515d228c41a782910b720cc442d87050d761afc1528127039e039c32d868101120c0c2658185060100160018207000a00340078015025612c42db84c901aa051c37c808913ca3d947294005801e132400280f9003601f431982eb00ed0016001800f0992004403b82070316006c00380011a0602cc00240118006081c00784c9002a0f3400880d5023a03d400082cf08ae062c1f180671b4900461e6800f09920f8c1ae84151c8d003e00780470259003e02380151766011c1de80471e6a2be45f3800f002216cc21281550d62180c0cc872e80232be404481270bfd003e03f809918fe328c04488890d41003600680090ab62aba006c00d0ab618d2006c00d0ab60232006c55b0a1617ec006800f11ea047c77c87d7008e1142006ceb10019003e47a8bbf1df20054228400d864e1af41a74001810a0002003c075000100162aa80f08007005c000801d001e043400d8003068e052405f8047001a001c1cc8cd90486049400f80d9023a004470f800500820562002c0290009004600080bf001e006c0928003021a254a002c00100060074005856d014a349c0808213002200141118da51af221e40a683bf1b51004608084e110ae36746cd8d871aee0fec124816d013a0452003c00f0292001a007c011001e1354003400f8002004426a8047001a01d40078d7f073202cc0438029192d00460078095001a0742007cdd3001b05140004009803a0002003c001010a00ac01b40018002036c03e800d00220004004800703f20b6c070400d8002002406180110046003c1218d7f001a179406282d701c1001e00080cb0012030c003800d00a1004600080e500120004008813b067a001c2b540118002002400380cf208e0b72003c00101da0044011800f0732001c00080ed00850046011800f04860e6400080cb0bca04d40598dd2801f00340008009001600540a5400d804601a4008806d00320ddc0104001805a002400080c7024226e400580010012011c0638121001a1934018400d804a003c006802e801f08540198001018e002407e802d004a048400584d3079a007c063800b004e003c43b89c513ae137407489a12002054c34a4027803e009c1e682ad001204fc296801f099203a42aa8831015a2edc21084470db21b4c36e864b0dbe1a74083810908ba0fcc05784bf007a) (ReplayFast.packedGroup 3 0x4454582890db62e2c2da8ecf001a0fec0098c1d1e2e0b0c0858b9704a600e400f8183007e04640828ac280270014007800301d21f7c05a4011800a000c00780e9000e03ba001c011000e000c5268097148616d40068f0b13fd004600489f2801f003c004800b13e60014005800f144e004400f800b0012003c0038a4500c229344f48013021e3b8c3698e6b0d3e180416085590a421da2009c011003e002c0078a2c8023003c00580a90035003e008800f0012022a008c0110ea6003c0048a608023003c0038009156d003e002800f016a0a246b783810262038c088400f903600140038bab1d8a1a6c33a86810512)) (q (ReplayFast.packedGroup 1 0x2444f8a7103720a2419388f31ec60c841a5826d039607f2006c00301410016838800380160024002800f000603a40038bab000a000c00780e9016a) (ReplayFast.packedGroup 0 0x400280031f210016001800711fa002c445800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26518 : (runProg 6 (evenMask 217) (s26518,get4 s26518 0) p26518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h35 h46 h54 h56 h64 h68 h76 h79 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26518 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4575 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5338 u93 93),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u71 Z2019 71),(R Z5871 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7612 u35 35) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4787 u76 76) u100 100),Z290,Z290⟩,⟨(R u84 Z1220 84),Z5458,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6288,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R Z489 u76 76),Z4921,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,(R Z5576 u93 93),Z1461,Z1461⟩,⟨(R Z2607 u118 118),(R (R Z6646 u35 35) u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3763⟩,⟨⟨Z811,Z5198,Z811,Z811⟩,⟨Z1712,(R (R Z5722 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2950 121),(R (R Z7088 u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4627,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u54 Z1080 54),Z5371,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2086 57),(R Z6022 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R (R Z7716 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R Z4812 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u93 93),Z5493,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2390 126),Z6432,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3574⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4956,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1556,Z5615,Z1556,Z1556⟩,⟨(R Z2660 u99 99),(R Z6743 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3864⟩,⟨⟨Z884,(R (R (R Z5232 u56 56) u93 93) u120 120),Z884,Z884⟩,⟨Z1763,(R (R Z5776 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7150,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5407,Z1129,Z1129⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨Z3373,(R (R Z7777 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4847 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R Z5514 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2423,Z6500,Z2423,Z2423⟩,Z3619⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4988 u56 56) u120 120),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u54 Z2723 54),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z3982 u76 76)⟩,⟨⟨Z907,(R (R Z5274 u56 56) u120 120),Z907,Z907⟩,⟨Z1902,(R Z5813 u117 117),Z1902,Z1902⟩,⟨(R u121 Z3047 121),(R (R (R Z7250 u28 28) u35 35) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R Z6208 u35 35) u99 99),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3439⟩,⟨⟨Z451,(R (R (R Z4880 u56 56) u76 76) u120 120),Z451,Z451⟩,⟨Z1390,(R Z5549 u93 93),Z1390,Z1390⟩,⟨(R u57 Z2521 57),(R Z6568 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3718⟩,⟨⟨Z696,(R (R Z5026 u56 56) u120 120),Z696,Z696⟩,⟨Z1641,(R Z5681 u100 100),Z1641,Z1641⟩,⟨Z2839,(R (R Z6964 u35 35) u99 99),Z2839,Z2839⟩,(R Z4023 u76 76)⟩,⟨⟨(R u84 Z952 84),(R (R Z5311 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,(R (R Z5844 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u108 Z3117 108),(R Z7357 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4583,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z5346,Z1032,Z1032⟩,⟨Z2041,(R Z5964 u68 68),Z2041,Z2041⟩,⟨Z3259,Z7634,Z3259,Z3259⟩⟩,⟨⟨Z294,(R (R Z4795 u76 76) u117 117),Z294,Z294⟩,⟨(R u57 Z1239 57),Z5465,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z6364 u28 28),Z2339,Z2339⟩,Z3519⟩,⟨⟨Z497,(R (R Z4934 u56 56) u120 120),Z497,Z497⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u118 118),(R Z6664 u111 111),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),(R Z5208 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R Z5740 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2954 121),(R (R Z7121 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4648,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1089 54),Z5380,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2099 57),Z6056,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,(R Z7739 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5499 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,Z3593⟩,⟨⟨Z609,(R (R Z4963 u56 56) u120 120),Z609,Z609⟩,⟨Z1562,(R Z5621 u117 117),Z1562,Z1562⟩,⟨(R Z2664 u99 99),(R Z6762 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3880⟩,⟨⟨(R u84 Z891 84),Z5241,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R (R Z5786 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u57 Z3019 57),(R (R Z7156 u35 35) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4276⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4716 u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1139 7),(R Z5414 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6144 u35 35) u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,(R (R (R Z7800 u35 35) u99 99) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R Z4860 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5518 u56 56) u93 93) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,Z3663⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z4999 u56 56) u100 100) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1606,(R (R Z5651 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2735,(R (R (R Z6856 u35 35) u68 68) u99 99),Z2735,Z2735⟩,(R Z3990 u76 76)⟩,⟨⟨Z915,Z5287,Z915,Z915⟩,⟨(R Z1922 u117 117),Z5823,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3057 121),(R Z7256 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5433,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2269 108),Z6232,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3446⟩,⟨⟨Z456,(R Z4888 u76 76),Z456,Z456⟩,⟨Z1421,(R Z5558 u93 93),Z1421,Z1421⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R u7 Z720 7),Z5034,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6983,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u84 Z1000 84),Z5318,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1974 u118 118),(R (R Z5854 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3195 126),(R (R Z7377 u35 35) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4598,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,Z5350,Z1049,Z1049⟩,⟨Z2058,(R Z5988 u68 68),Z2058,Z2058⟩,⟨(R u126 Z3293 126),(R (R Z7668 u35 35) u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4799 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5476,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,Z6394,Z2346,Z2346⟩,Z3547⟩,⟨⟨Z514,Z4944,Z514,Z514⟩,⟨(R u126 Z1542 126),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2635,(R Z6704 u111 111),Z2635,Z2635⟩,Z3840⟩,⟨⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z5750 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u121 Z2958 121),(R Z7132 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4681 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z5389,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R Z6074 u35 35) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R (R (R Z7749 u28 28) u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z344 7),(R Z4830 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1336,(R Z5504 u117 117),Z1336,Z1336⟩,⟨Z2407,(R (R Z6468 u35 35) u99 99),Z2407,Z2407⟩,Z3609⟩,⟨⟨Z625,(R Z4971 u93 93),Z625,Z625⟩,⟨Z1569,Z5630,Z1569,Z1569⟩,⟨Z2669,(R (R Z6808 u28 28) u68 68),Z2669,Z2669⟩,Z3885⟩,⟨⟨Z897,(R Z5247 u100 100),Z897,Z897⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨(R u57 Z3029 57),(R Z7178 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5420 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6172,Z2171,Z2171⟩,⟨Z3413,(R (R (R Z7830 u35 35) u99 99) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),(R Z4866 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1373,Z1373⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6536 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3696⟩,⟨⟨Z683,Z5013,Z683,Z683⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5666 u100 100),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R (R Z6868 u35 35) u68 68) u99 99),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z3999 u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5299 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z5827,Z1928,Z1928⟩,⟨Z3071,(R (R Z7272 u35 35) u99 99),Z3071,Z3071⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z268,(R (R Z4772 u76 76) u100 100),Z268,Z268⟩,⟨(R Z1203 u20 20),Z5437,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6252,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3452⟩,⟨⟨Z473,(R Z4893 u76 76),Z473,Z473⟩,⟨Z1427,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1427,Z1427⟩,⟨Z2560,(R (R Z6602 u35 35) u99 99),Z2560,Z2560⟩,Z3741⟩,⟨⟨(R u80 Z798 80),(R Z5047 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R (R Z7020 u35 35) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4060⟩,⟨⟨(R u84 Z1007 84),(R Z5323 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1981 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3202 126),(R (R Z7532 u35 35) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4612 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5361 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z6004 u35 35) u68 68) u99 99),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),(R Z7696 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4807 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),Z5482,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z6416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4949 u56 56) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1547 u93 93),Z5607,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2644,(R (R (R Z6724 u35 35) u68 68) u99 99),Z2644,Z2644⟩,Z3860⟩,⟨⟨(R u65 Z856 65),(R Z5227 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R (R Z5765 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2962 121),(R (R Z7138 u35 35) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),(R (R Z5400 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R (R Z7760 u28 28) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1340,Z5508,Z1340,Z1340⟩,⟨Z2415,Z6486,Z2415,Z2415⟩,Z3614⟩,⟨⟨(R Z650 u93 93),Z4981,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1586,Z5642,Z1586,Z1586⟩,⟨(R u84 Z2696 84),(R (R (R Z6832 u35 35) u68 68) u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3939⟩,⟨⟨(R u84 Z903 84),Z5262,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z5806,Z1893,Z1893⟩,⟨(R u57 Z3033 57),Z7225,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4736 u76 76),Z159,Z159⟩,⟨(R u71 Z1161 71),(R Z5424 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,Z6192,Z2187,Z2187⟩,⟨Z3428,(R Z7852 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z436,(R (R (R Z4873 u56 56) u76 76) u120 120),Z436,Z436⟩,⟨Z1381,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1381,Z1381⟩,⟨(R u80 Z2500 80),(R Z6548 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3712⟩,⟨⟨(R u80 Z690 80),Z5019,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1637,(R (R Z5676 u100 100) u117 117),Z1637,Z1637⟩,⟨Z2825,(R (R Z6910 u35 35) u99 99),Z2825,Z2825⟩,(R Z4011 u76 76)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1954,(R (R Z5835 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7285,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨Z285,(R Z4783 u76 76),Z285,Z285⟩,⟨(R u84 Z1209 84),Z5441,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6268 u35 35) u99 99),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3489⟩,⟨⟨Z485,(R (R Z4900 u76 76) u117 117),Z485,Z485⟩,⟨(R u84 Z1435 84),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2589,(R (R Z6634 u35 35) u99 99),Z2589,Z2589⟩,Z3758⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z5053 u117 117),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),(R (R Z7046 u35 35) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4083⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z5330 u93 93),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u7 Z1993 7),(R (R Z5867 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z7590 u28 28) u35 35) u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4577 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5339 u93 93),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z2030,(R (R Z5872 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7613 u35 35) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z291,(R Z4788 u76 76),Z291,Z291⟩,⟨Z1222,(R Z5460 u117 117),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z6292,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R Z490 u76 76),Z4927,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u118 118),(R (R Z6648 u35 35) u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3789⟩,⟨⟨(R u1 Z814 1),(R Z5204 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R (R Z5729 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u121 Z2951 121),(R (R Z7100 u35 35) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4635 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5376,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z6024 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z7732,Z3320,Z3320⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4813 u76 76) u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1288,(R Z5495 u117 117),Z1288,Z1288⟩,⟨(R u126 Z2391 126),(R Z6440 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3575⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4958,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1557,Z5616,Z1557,Z1557⟩,⟨Z2661,(R (R Z6745 u68 68) u111 111),Z2661,Z2661⟩,Z3866⟩,⟨⟨(R Z885 u20 20),(R Z5233 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1764 u100 100),(R (R Z5780 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7152 u35 35) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5409 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6132 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R (R (R Z7779 u35 35) u99 99) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4855 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5515 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2425,(R (R Z6506 u35 35) u99 99),Z2425,Z2425⟩,Z3620⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4989,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5648 u117 117),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u54 Z2726 54),(R (R Z6846 u28 28) u68 68),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z3983 u76 76)⟩,⟨⟨Z908,Z5275,Z908,Z908⟩,⟨Z1919,(R (R Z5814 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u121 Z3048 121),(R Z7252 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5429 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6212,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3441⟩,⟨⟨Z452,(R Z4881 u76 76),Z452,Z452⟩,⟨Z1391,(R Z5550 u93 93),Z1391,Z1391⟩,⟨(R u57 Z2524 57),(R (R Z6574 u35 35) u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3719⟩,⟨⟨Z703,Z5029,Z703,Z703⟩,⟨(R u80 Z1642 80),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2868,(R Z6972 u28 28),Z2868,Z2868⟩,(R Z4027 u76 76)⟩,⟨⟨Z969,(R Z5313 u93 93),Z969,Z969⟩,⟨Z1968,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1968,Z1968⟩,⟨Z3119,(R Z7360 u28 28),Z3119,Z3119⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4587,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,Z5347,Z1044,Z1044⟩,⟨Z2043,(R Z5968 u68 68),Z2043,Z2043⟩,⟨(R Z3260 u111 111),(R (R (R Z7645 u28 28) u35 35) u99 99),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z295,(R (R (R Z4796 u56 56) u76 76) u120 120),Z295,Z295⟩,⟨(R u57 Z1242 57),(R (R Z5470 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u111 111),Z6368,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3521⟩,⟨⟨Z499,Z4935,Z499,Z499⟩,⟨(R Z1473 u61 61),(R (R Z5582 u93 93) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2613,Z6668,Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u65 Z843 65),Z5209,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5744 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4662 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 Z1092 54),Z5381,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2112 121),Z6060,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,(R Z7740 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4824 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1317,(R (R Z5500 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,Z3594⟩,⟨⟨Z615,Z4965,Z615,Z615⟩,⟨Z1563,(R (R Z5622 u56 56) u120 120),Z1563,Z1563⟩,⟨(R Z2665 u99 99),(R (R Z6769 u28 28) u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3881⟩,⟨⟨(R u84 Z892 84),(R Z5243 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1837,(R (R Z5787 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u57 Z3020 57),(R (R Z7157 u35 35) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4279⟩⟩,⟨⟨⟨Z88,(R Z4718 u117 117),Z88,Z88⟩,⟨(R u7 Z1141 7),(R (R Z5415 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6148,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3386,(R (R Z7801 u35 35) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R Z4862 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z5519 u93 93),Z1368,Z1368⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6516,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3668⟩,⟨⟨(R u80 Z679 80),(R Z5000 u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5652,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2745 u61 61),(R (R (R Z6864 u35 35) u68 68) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3991 u76 76)⟩,⟨⟨Z917,(R (R Z5289 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1923 u117 117),(R Z5824 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3058 121),(R (R Z7258 u35 35) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z5434,Z1177,Z1177⟩,⟨(R u108 Z2271 108),Z6240,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3447⟩,⟨⟨Z459,(R (R Z4890 u76 76) u117 117),Z459,Z459⟩,⟨(R u84 Z1422 84),(R Z5560 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),(R Z6592 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u7 Z722 7),(R Z5043 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1651 80),(R Z5692 u100 100),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6987,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4055⟩,⟨⟨(R u84 Z1001 84),Z5319,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1975 u118 118),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3198 126),(R (R Z7494 u35 35) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4602,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),Z5351,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2071,(R (R Z5992 u28 28) u68 68),Z2071,Z2071⟩,⟨(R u126 Z3294 126),(R (R Z7671 u35 35) u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4800 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),(R (R Z5478 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2347 u111 111),Z6404,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3550⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨(R u126 Z1544 126),(R Z5586 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2637 u35 35),(R Z6708 u111 111),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3854⟩,⟨⟨(R u65 Z851 65),(R (R Z5219 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R (R Z5751 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2959 121),(R (R Z7134 u28 28) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4683 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z5394 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R (R Z6076 u35 35) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,(R (R (R (R Z7751 u28 28) u35 35) u99 99) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4831 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1337,(R Z5505 u117 117),Z1337,Z1337⟩,⟨Z2408,Z6472,Z2408,Z2408⟩,Z3610⟩,⟨⟨Z632,(R Z4973 u93 93),Z632,Z632⟩,⟨Z1574,Z5637,Z1574,Z1574⟩,⟨Z2674,(R (R (R Z6811 u35 35) u68 68) u99 99),Z2674,Z2674⟩,Z3886⟩,⟨⟨Z899,(R Z5249 u100 100),Z899,Z899⟩,⟨Z1876,(R (R Z5799 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u57 Z3030 57),(R (R Z7181 u35 35) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4724 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5421 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2173 108),Z6180,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3422,(R (R (R Z7831 u35 35) u99 99) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R Z4867 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5530 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u80 Z2495 80),(R Z6540 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3707⟩,⟨⟨Z686,Z5015,Z686,Z686⟩,⟨Z1633,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1633,Z1633⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6875 u68 68) u111 111),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z940 u20 20),(R (R Z5300 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1930 54),(R (R Z5829 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7273 u35 35) u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨Z269,(R Z4774 u76 76),Z269,Z269⟩,⟨(R (R Z1204 u20 20) u56 56),Z5438,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6256 u28 28),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3454⟩,⟨⟨Z476,(R (R (R Z4895 u56 56) u76 76) u120 120),Z476,Z476⟩,⟨(R u84 Z1429 84),(R Z5564 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u54 Z2567 54),(R (R Z6604 u35 35) u99 99),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3754⟩,⟨⟨(R u80 Z799 80),(R (R Z5048 u56 56) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1680 u35 35),(R Z5696 u100 100),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u57 Z2940 57),Z7036,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u84 Z1009 84),(R (R Z5324 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1986 7),(R (R Z5861 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3203 126),(R (R Z7547 u35 35) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4504 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5367,Z1076,Z1076⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6008 u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3315 u120 120),(R (R Z7698 u35 35) u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4808 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5484 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),(R (R Z6422 u35 35) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3569⟩,⟨⟨(R Z543 u76 76),Z4950,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,Z5609,Z1553,Z1553⟩,⟨Z2646,(R Z6726 u68 68),Z2646,Z2646⟩,Z3861⟩,⟨⟨Z864,(R Z5229 u93 93),Z864,Z864⟩,⟨(R Z1760 u100 100),Z5766,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2963 121),(R Z7142 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u118 118),(R Z5404 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),Z6100,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R (R Z7767 u28 28) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4836 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1341,(R Z5510 u93 93),Z1341,Z1341⟩,⟨Z2417,Z6488,Z2417,Z2417⟩,Z3615⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4983,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1588,(R Z5643 u117 117),Z1588,Z1588⟩,⟨(R u84 Z2701 84),(R (R Z6839 u28 28) u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u84 Z904 84),(R Z5264 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,(R (R Z5808 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u57 Z3034 57),(R (R Z7231 u35 35) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4331⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4737 u76 76) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5425 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z6196 u28 28),Z2189,Z2189⟩,Z3432⟩,⟨⟨Z440,(R Z4875 u76 76),Z440,Z440⟩,⟨Z1384,(R Z5541 u93 93),Z1384,Z1384⟩,⟨Z2507,(R Z6552 u28 28),Z2507,Z2507⟩,Z3713⟩,⟨⟨(R u80 Z691 80),Z5020,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2836,Z6920,Z2836,Z2836⟩,(R Z4012 u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5308 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1955,(R (R Z5836 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u108 Z3105 108),Z7292,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z287,(R Z4784 u76 76),Z287,Z287⟩,⟨Z1210,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1210,Z1210⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,Z3491⟩,⟨⟨Z486,(R (R (R Z4901 u56 56) u76 76) u120 120),Z486,Z486⟩,⟨(R u84 Z1438 84),(R Z5571 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2590,(R (R Z6636 u35 35) u99 99),Z2590,Z2590⟩,Z3759⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z5054 u56 56) u120 120),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),(R (R Z7061 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4084⟩,⟨⟨(R u84 Z1018 84),(R Z5332 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1997 7),Z5868,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3211,(R Z7595 u28 28),Z3211,Z3211⟩,(R (R Z4544 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4579 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5342,Z1023,Z1023⟩,⟨Z2031,(R Z5956 u68 68),Z2031,Z2031⟩,⟨Z3255,(R (R (R Z7615 u35 35) u99 99) u111 111),Z3255,Z3255⟩⟩,⟨⟨Z292,(R Z4791 u76 76),Z292,Z292⟩,⟨(R Z1232 u120 120),(R (R Z5461 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6352,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R Z492 u76 76),Z4931,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2610,(R (R Z6652 u35 35) u99 99),Z2610,Z2610⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R (R Z5205 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5730,Z1723,Z1723⟩,⟨(R u121 Z2952 121),Z7107,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4637 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1083 54),(R Z5378 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2095 57),Z6040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R (R (R Z7734 u28 28) u35 35) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z334,(R (R Z4816 u76 76) u93 93),Z334,Z334⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5496 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z6442,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4960,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1559,Z5619,Z1559,Z1559⟩,⟨(R Z2662 u99 99),(R Z6747 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3868⟩,⟨⟨(R Z887 u20 20),(R Z5234 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7153 u35 35) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6136,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3382,(R (R Z7780 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5516 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2426,(R (R Z6508 u35 35) u99 99),Z2426,Z2426⟩,Z3621⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4990,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1604 u79 79),(R Z5649 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u54 Z2729 54),(R (R Z6847 u28 28) u68 68),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z3986 u76 76)⟩,⟨⟨Z909,(R (R Z5282 u56 56) u120 120),Z909,Z909⟩,⟨(R Z1920 u117 117),(R (R Z5815 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3055 121),(R (R Z7254 u28 28) u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5430 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2219 108),(R Z6224 u111 111),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3443⟩,⟨⟨Z453,(R Z4882 u76 76),Z453,Z453⟩,⟨Z1392,(R Z5553 u93 93),Z1392,Z1392⟩,⟨(R u121 Z2535 121),(R (R Z6576 u35 35) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩,⟨⟨(R u7 Z716 7),Z5030,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1644 80),(R Z5685 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2869,Z6973,Z2869,Z2869⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z997 84),Z5314,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1971 u118 118),(R (R Z5850 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7361 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5348 u117 117),Z1046,Z1046⟩,⟨Z2048,(R Z5980 u68 68),Z2048,Z2048⟩,⟨(R Z3261 u111 111),(R Z7647 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z296,(R Z4797 u76 76),Z296,Z296⟩,⟨(R u57 Z1244 57),Z5472,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u111 111),(R (R Z6374 u35 35) u99 99),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3545⟩,⟨⟨Z500,Z4937,Z500,Z500⟩,⟨(R u126 Z1539 126),(R (R Z5583 u93 93) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2620,(R Z6680 u111 111),Z2620,Z2620⟩,Z3835⟩,⟨⟨(R u65 Z845 65),Z5211,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2956 121),(R Z7129 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4191⟩⟩,⟨⟨⟨Z35,(R (R Z4663 u56 56) u120 120),Z35,Z35⟩,⟨Z1103,(R (R Z5387 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z6064 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R (R (R Z7741 u28 28) u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4825 u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,Z5502,Z1322,Z1322⟩,⟨Z2405,(R Z6456 u28 28),Z2405,Z2405⟩,Z3595⟩,⟨⟨Z620,(R Z4966 u93 93),Z620,Z620⟩,⟨Z1565,Z5624,Z1565,Z1565⟩,⟨Z2666,(R (R (R Z6772 u35 35) u68 68) u99 99),Z2666,Z2666⟩,Z3882⟩,⟨⟨(R u84 Z894 84),(R (R Z5244 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5790,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u57 Z3021 57),(R Z7164 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4719 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5416 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2164 108),(R Z6160 u111 111),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3388,(R (R (R Z7824 u35 35) u99 99) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4864 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R Z5520 u93 93),Z1370,Z1370⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6524 u111 111),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u80 Z680 80),(R Z5008 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5659 u100 100) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R (R Z6866 u35 35) u68 68) u99 99) u111 111),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z932,Z5291,Z932,Z932⟩,⟨Z1924,(R (R Z5825 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u121 Z3059 121),(R (R Z7265 u35 35) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4750 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5435,Z1182,Z1182⟩,⟨(R u108 Z2274 108),Z6244,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3449⟩,⟨⟨Z461,(R (R (R Z4891 u56 56) u76 76) u120 120),Z461,Z461⟩,⟨Z1424,(R Z5561 u93 93),Z1424,Z1424⟩,⟨(R u121 Z2548 121),Z6596,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R u7 Z723 7),(R (R Z5044 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1652 80),(R Z5693 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R (R Z6994 u28 28) u35 35) u99 99),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4058⟩,⟨⟨(R u84 Z1003 84),Z5321,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1976 u118 118),(R Z5858 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3199 126),Z7503,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4480 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4610 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5357 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5996 u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3302 126),Z7687,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4803 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),Z5480,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2377 126),Z6408,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3563⟩,⟨⟨Z535,Z4947,Z535,Z535⟩,⟨(R u126 Z1545 126),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2640,Z6710,Z2640,Z2640⟩,Z3858⟩,⟨⟨(R u65 Z853 65),Z5221,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5753,Z1757,Z1757⟩,⟨(R u121 Z2960 121),(R Z7135 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4684 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5395,Z1119,Z1119⟩,⟨(R u121 Z2123 121),Z6084,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R (R (R Z7752 u28 28) u35 35) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R Z4833 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1338,(R (R Z5506 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2412,Z6476,Z2412,Z2412⟩,Z3611⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z4976 u56 56) u93 93) u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1579,(R Z5639 u117 117),Z1579,Z1579⟩,⟨Z2680,(R (R Z6819 u28 28) u68 68),Z2680,Z2680⟩,(R Z3895 u76 76)⟩,⟨⟨(R u84 Z901 84),(R (R Z5254 u100 100) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,(R Z5803 u117 117),Z1879,Z1879⟩,⟨(R u57 Z3031 57),(R (R Z7208 u35 35) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4727 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5422 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2175 108),Z6184,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3425,(R (R Z7832 u35 35) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z4868 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5534 u93 93),Z1378,Z1378⟩,⟨(R u108 (R u80 Z2498 80) 108),(R (R (R Z6542 u28 28) u35 35) u99 99),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3708⟩,⟨⟨Z687,(R Z5017 u117 117),Z687,Z687⟩,⟨Z1634,(R Z5672 u100 100),Z1634,Z1634⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6876 u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4006 u76 76)⟩,⟨⟨(R Z942 u20 20),Z5301,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u54 Z1943 54),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7275 u35 35) u99 99) u111 111),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z4780 u76 76) u117 117),Z270,Z270⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5439 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6260,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3456⟩,⟨⟨Z483,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z483,Z483⟩,⟨(R u84 Z1431 84),(R Z5565 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u54 Z2573 54),(R (R Z6630 u35 35) u99 99),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3756⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4071⟩,⟨⟨(R u84 Z1011 84),Z5326,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R (R Z7550 u35 35) u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R Z5369 u117 117),Z1077,Z1077⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6012 u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3317,(R (R Z7713 u35 35) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4809 u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5485 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R (R Z6424 u35 35) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4951,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1554,Z5611,Z1554,Z1554⟩,⟨Z2652,(R Z6739 u68 68),Z2652,Z2652⟩,Z3862⟩,⟨⟨Z881,(R Z5230 u93 93),Z881,Z881⟩,⟨(R Z1761 u100 100),Z5767,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2964 121),Z7144,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4699 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5405 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2131,Z6108,Z2131,Z2131⟩,⟨Z3357,(R Z7768 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),(R Z4837 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z5511 u93 93),Z1358,Z1358⟩,⟨Z2418,Z6492,Z2418,Z2418⟩,Z3616⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨Z1597,(R (R Z5644 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u84 Z2707 84),(R (R (R (R Z6841 u28 28) u35 35) u68 68) u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u84 Z905 84),(R (R Z5265 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1898,Z5810,Z1898,Z1898⟩,⟨(R u121 Z3045 121),(R (R Z7241 u35 35) u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4335⟩⟩,⟨⟨⟨Z194,(R Z4738 u76 76),Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5426 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6200,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3433⟩,⟨⟨Z443,(R Z4876 u76 76),Z443,Z443⟩,⟨Z1388,(R Z5543 u93 93),Z1388,Z1388⟩,⟨(R u57 Z2509 57),(R (R Z6560 u28 28) u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨(R u80 Z692 80),Z5024,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1639,(R Z5679 u100 100),Z1639,Z1639⟩,⟨Z2837,(R Z6949 u28 28),Z2837,Z2837⟩,(R Z4015 u76 76)⟩,⟨⟨(R u84 Z948 84),(R Z5309 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,Z5837,Z1957,Z1957⟩,⟨(R u108 Z3114 108),Z7337,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z288,(R (R Z4785 u76 76) u93 93),Z288,Z288⟩,⟨(R u84 Z1213 84),(R Z5452 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2308,Z6276,Z2308,Z2308⟩,Z3498⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z5573 u93 93) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2596,(R (R (R Z6642 u35 35) u99 99) u111 111),Z2596,Z2596⟩,Z3760⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5055 u56 56) u120 120),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u65 Z1704 65),Z5711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7083,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4087⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5336 u93 93) u117 117),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,(R (R Z7598 u35 35) u99 99),Z3231,Z3231⟩,Z4547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4580 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z5344,Z1025,Z1025⟩,⟨Z2035,(R Z5958 u68 68),Z2035,Z2035⟩,⟨(R Z3258 u111 111),(R (R Z7616 u35 35) u99 99),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z293,(R Z4793 u76 76),Z293,Z293⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6356,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z493,(R Z4933 u117 117),Z493,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5580 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2611 u118 118),Z6656,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5739 u117 117),Z1724,Z1724⟩,⟨(R u121 Z2953 121),Z7119,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4640 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5379 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z6052,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,(R Z7736 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5498,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6444,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3591⟩,⟨⟨Z599,Z4961,Z599,Z599⟩,⟨Z1560,Z5620,Z1560,Z1560⟩,⟨(R Z2663 u99 99),(R (R (R Z6757 u35 35) u68 68) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3875⟩,⟨⟨(R Z888 u20 20),Z5238,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1831,(R Z5785 u117 117),Z1831,Z1831⟩,⟨Z3018,(R (R (R Z7155 u35 35) u99 99) u111 111),Z3018,Z3018⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4715 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5413 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6142 u35 35) u99 99),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3384,(R (R Z7798 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R Z4857 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5517 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2427,Z6512,Z2427,Z2427⟩,Z3656⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4998 u100 100) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5650 u56 56) u120 120),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2732,(R (R (R Z6849 u35 35) u68 68) u99 99),Z2732,Z2732⟩,(R Z3988 u76 76)⟩,⟨⟨Z910,Z5284,Z910,Z910⟩,⟨(R Z1921 u117 117),(R (R Z5820 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3056 121),(R Z7255 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5432,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6228,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3445⟩,⟨⟨Z454,(R (R (R Z4886 u56 56) u76 76) u120 120),Z454,Z454⟩,⟨Z1393,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R u7 Z719 7),(R (R Z5033 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),(R Z5686 u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6976,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z998 84),Z5317,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1973 u118 118),(R (R Z5851 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7370 u35 35) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,(R (R Z5349 u56 56) u120 120),Z1047,Z1047⟩,⟨(R Z2054 u56 56),(R Z5984 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3291 126),(R Z7650 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4798 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),Z5473,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u111 111),(R (R Z6376 u35 35) u99 99),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3546⟩,⟨⟨Z503,Z4939,Z503,Z503⟩,⟨(R u126 Z1541 126),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2634 u35 35),Z6688,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3837⟩,⟨⟨(R u65 Z847 65),Z5216,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5748 u117 117),Z1746,Z1746⟩,⟨(R u121 Z2957 121),(R (R (R Z7130 u28 28) u35 35) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5388,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,(R (R (R Z7748 u28 28) u35 35) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z341 7),(R Z4828 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1326,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1326,Z1326⟩,⟨Z2406,Z6460,Z2406,Z2406⟩,Z3596⟩,⟨⟨Z621,(R Z4969 u93 93),Z621,Z621⟩,⟨Z1566,(R (R Z5629 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2668,(R (R (R Z6799 u35 35) u68 68) u99 99),Z2668,Z2668⟩,Z3883⟩,⟨⟨Z895,Z5246,Z895,Z895⟩,⟨(R (R Z1842 u35 35) u44 44),(R (R Z5793 u56 56) u120 120),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u57 Z3022 57),Z7165,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4720 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5418 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2166 108),Z6168,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3390,(R (R Z7825 u35 35) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5526 u93 93) u100 100),Z1372,Z1372⟩,⟨(R u108 Z2491 108),Z6532,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3689⟩,⟨⟨(R u80 Z681 80),(R (R Z5009 u56 56) u120 120),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R (R Z6867 u35 35) u68 68) u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z3998 u76 76)⟩,⟨⟨Z935,Z5298,Z935,Z935⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨(R u121 Z3060 121),Z7270,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4768 u76 76),Z247,Z247⟩,⟨Z1184,Z5436,Z1184,Z1184⟩,⟨(R u108 Z2280 108),Z6248,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3451⟩,⟨⟨Z472,(R Z4892 u76 76),Z472,Z472⟩,⟨(R u84 Z1425 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2556 u117 117),Z6600,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3739⟩,⟨⟨(R u7 Z725 7),Z5046,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,(R (R Z5694 u100 100) u117 117),Z1654,Z1654⟩,⟨(R Z2877 u117 117),(R (R Z7017 u35 35) u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4059⟩,⟨⟨(R u84 Z1005 84),Z5322,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1977,(R Z5859 u117 117),Z1977,Z1977⟩,⟨(R u126 Z3200 126),Z7513,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4483 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4611 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5360 u56 56) u100 100) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2078 u100 100),(R (R (R Z6002 u35 35) u68 68) u99 99),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3303 126),(R (R (R Z7690 u28 28) u35 35) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4805 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5481,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z6412 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4948 u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1546 126),(R (R Z5605 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2643,Z6712,Z2643,Z2643⟩,Z3859⟩,⟨⟨(R u65 Z854 65),(R Z5222 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R (R Z5758 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2961 121),(R Z7136 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u118 118),Z5396,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2125 121),(R Z6092 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R (R (R Z7753 u28 28) u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4834 u76 76) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1339,(R (R Z5507 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2413,(R Z6484 u111 111),Z2413,Z2413⟩,Z3613⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4977 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1584,(R (R Z5640 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2694,(R (R (R Z6822 u35 35) u68 68) u99 99),Z2694,Z2694⟩,Z3915⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,(R (R Z5804 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u57 Z3032 57),(R (R Z7220 u35 35) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4311⟩⟩,⟨⟨⟨Z156,(R Z4734 u76 76),Z156,Z156⟩,⟨(R u71 Z1158 71),(R Z5423 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2177 108),Z6188,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3427,Z7848,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R Z4869 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5538 u93 93) u117 117),Z1379,Z1379⟩,⟨(R u108 (R u80 Z2499 80) 108),(R (R (R Z6544 u28 28) u35 35) u99 99),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3710⟩,⟨⟨(R u80 Z689 80),(R (R Z5018 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1635 80),(R Z5673 u100 100),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6894 u35 35) u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u84 Z944 84),(R (R Z5304 u56 56) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1946 u46 46),(R Z5833 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7276 u35 35) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨Z271,(R (R (R Z4781 u56 56) u76 76) u120 120),Z271,Z271⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5440 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6264,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3458⟩,⟨⟨Z484,(R (R Z4899 u76 76) u117 117),Z484,Z484⟩,⟨Z1433,(R (R Z5568 u93 93) u117 117),Z1433,Z1433⟩,⟨(R u54 Z2579 54),(R (R Z6632 u35 35) u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3757⟩,⟨⟨(R u80 Z804 80),(R Z5052 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2945 57),Z7044,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4082⟩,⟨⟨(R u84 Z1014 84),(R Z5327 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1992 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R (R Z7581 u35 35) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4542 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4623,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5370 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2083,(R (R Z6020 u68 68) u111 111),Z2083,Z2083⟩,⟨Z3318,(R (R (R Z7715 u35 35) u99 99) u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R Z5491 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3572⟩,⟨⟨Z548,Z4953,Z548,Z548⟩,⟨Z1555,(R (R Z5614 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2657,(R (R (R Z6741 u35 35) u68 68) u99 99),Z2657,Z2657⟩,Z3863⟩,⟨⟨Z882,(R (R Z5231 u93 93) u117 117),Z882,Z882⟩,⟨(R Z1762 u100 100),(R (R Z5771 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7145 u35 35) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4700 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),Z5406,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,Z6124,Z2136,Z2136⟩,⟨Z3372,(R (R Z7769 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z387,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z387,Z387⟩,⟨Z1360,(R Z5512 u93 93),Z1360,Z1360⟩,⟨Z2420,(R Z6496 u28 28),Z2420,Z2420⟩,Z3618⟩,⟨⟨Z657,(R Z4987 u117 117),Z657,Z657⟩,⟨(R (R Z1600 u79 79) u93 93),Z5646,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6843 u28 28) u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u84 Z906 84),Z5266,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1899,Z1899⟩,⟨(R u121 Z3046 121),(R Z7248 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),(R (R Z6206 u35 35) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3437⟩,⟨⟨Z446,(R Z4877 u76 76),Z446,Z446⟩,⟨Z1389,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R Z6562 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u80 Z693 80),(R Z5025 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1640 80),(R Z5680 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2838,Z6950,Z2838,Z2838⟩,(R Z4019 u76 76)⟩,⟨⟨(R u84 Z950 84),(R (R Z5310 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1961,(R (R Z5840 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u108 Z3116 108),(R (R (R Z7355 u28 28) u35 35) u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z289,(R Z4786 u76 76),Z289,Z289⟩,⟨(R u84 Z1219 84),(R Z5453 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R Z6284 u111 111),Z2310,Z2310⟩,Z3500⟩,⟨⟨(R Z488 u76 76),(R Z4903 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1458,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1458,Z1458⟩,⟨Z2602,(R (R (R Z6644 u35 35) u99 99) u111 111),Z2602,Z2602⟩,Z3762⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z5197,(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R Z1706 u99 99),(R (R Z5714 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2949 121),Z7084,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4091⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u71 Z2013 71),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7605 u35 35) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26518 ok26518)
