import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008926172627337306) (lf 57349) (lf 57349)) (node (lf 101166882275464) (lf 8265060178308352278580) (lf 101166882275464) (lf 101166882275464)) (node (lf 14295916739) (lf 112158642618444) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 112711552835717) (lf 954848888547131420) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 1116992771199664182) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956382669815962) (lf 1130485978969063432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391821)) (node (node (lf 810733704834072708) (lf 1116978477951549468) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356244535) (lf 1008926169741606970) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 1130525562596212762) (lf 61029808365607) (lf 61029808365607)) (lf 85771235688476)) (node (node (lf 6510092317) (lf 954857686116761644) (lf 6510092317) (lf 6510092317)) (node (lf 99740291233317385855918090) (lf 126450951569472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 5682263782215928414216) (lf 1859763) (lf 1859763)) (lf 4295442443))) (node (node (node (lf 1335435) (lf 123153758814219) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 963869284760207412) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 1035944470984310868) (lf 14295916693) (lf 14295916693)) (node (lf 3440925) (lf 882806691967041556) (lf 3440925) (lf 3440925))) (node (node (lf 1695889) (lf 85770363207708) (lf 1695889) (lf 1695889)) (node (lf 819754100241744018) (lf 981884782781349942) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701855) (lf 1103463281961631756) (lf 69825498701855) (lf 69825498701855)) (lf 3539291)) (node (node (lf 188437) (lf 819749695013699628) (lf 188437) (lf 188437)) (node (lf 1614019) (lf 136347495776314) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1130525563401519142) (lf 7181262891) (lf 7181262891)) (lf 819749699509993516)) (node (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12248998395249496195084) (lf 1117009263874179144) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798647) (lf 936849886690279432) (lf 7986798647) (lf 7986798647)) (lf 8456192011))) (node (node (node (lf 10000375941) (lf 7527046286976412385308) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 1116991671688314932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16577716439) (lf 1117010363385987158) (lf 16577716439) (lf 16577716439)) (node (lf 3211569) (lf 8191210135125922136086) (lf 3211569) (lf 3211569))) (node (node (lf 9731940489) (lf 9150503880653881835548) (lf 9731940489) (lf 9731940489)) (node (lf 11437260579116744491030) (lf 119852807749690) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (lf 3342703)) (node (node (lf 119857170497674) (lf 94565114003500) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311491) (lf 1035940071326974016) (lf 125907840311491) (lf 125907840311491)) (node (lf 13503516619794991923246) (lf 1130525564072607792) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98959939239947)) (node (node (lf 15369281669) (lf 8412535051706494795828) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 125351439925320) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 6124985642184786214924) (lf 2056411) (lf 2056411)) (lf 116553870278663))) (node (node (node (lf 221195) (lf 9150395794262824747036) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 918834384642506806) (lf 11745452199) (lf 11745452199)) (node (lf 16644833492) (lf 1026943868799320160) (lf 16644833492) (lf 16644833492)) (node (lf 3473723) (lf 936859785516154954) (lf 3473723) (lf 3473723))) (node (node (lf 12013756563) (lf 8486484144393913319452) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 981896874993221690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 1130500273559961622) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 253975) (lf 94565114118188) (lf 253975) (lf 253975)) (node (lf 15436792014) (lf 1117010363385823296) (lf 15436792014) (lf 15436792014)) (node (lf 974899) (lf 1103492972534120516) (lf 974899) (lf 974899)) (lf 98963160465419)) (node (node (lf 127005875364007) (lf 1008905279020466228) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396644407632502259728) (lf 963882477557563468) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105593) (lf 7010456379322219577356) (lf 2105593) (lf 2105593)) (lf 1117004865827602443)))) (node (node (node (node (lf 286727) (lf 119856096428122) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 918833288486420532) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 8412697198885266473044) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 7453160227091591118868) (lf 3244303) (lf 3244303))) (node (node (lf 7527046280383705464964) (lf 85769020981276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 918834387998048310) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 1130496974085505032) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 7822230220957683957892) (lf 810742495758942252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823216705583) (lf 119855223881786) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911075) (lf 1130500274499485732) (lf 16040911075) (lf 16040911075)) (lf 981870486713761803)) (node (node (lf 1335331) (lf 8486466138791496826924) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 8456585280) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 7674512142180183867400) (lf 2007269) (lf 2007269)) (lf 116553870163979))) (node (node (node (lf 1597603) (lf 125352782102539) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 8412724202890844700724) (lf 3020251173) (lf 3020251173)) (node (lf 14295802005) (lf 8412697199984778100822) (lf 14295802005) (lf 14295802005)) (node (lf 3227941) (lf 7674728321559367811092) (lf 3227941) (lf 3227941))) (node (node (lf 113261375783050) (lf 981870486714122268) (lf 113261375783050) (lf 113261375783050)) (node (lf 1387137825643986964) (lf 1008906380545622070) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364418591) (lf 1130496974353940492) (lf 69825364418591) (lf 69825364418591)) (lf 3375457)) (node (node (lf 1269787) (lf 8043600165833586163756) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 116553870278720) (lf 1663171) (lf 1663171)) (node (lf 876621) (lf 138001058709546) (lf 876621) (lf 876621)) (lf 94567328645164)) (node (node (lf 10773132750418740527108) (lf 1035922479409578028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 117654858416200) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 7674701293364533772296) (lf 16712130743) (lf 16712130743)) (lf 119852807749643))) (node (node (node (lf 13221666949) (lf 774704904928591900) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 100060390441014) (lf 4228259887) (lf 4228259887)) (node (lf 16577650839) (lf 8486529214475047567450) (lf 16577650839) (lf 16577650839)) (node (lf 3391797) (lf 882790196339834906) (lf 3391797) (lf 3391797))) (node (node (lf 14026940553) (lf 8412670146501176623132) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 7114063930) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305041) (lf 1130507970007253012) (lf 15101305041) (lf 15101305041)) (lf 3424627)) (node (node (lf 1946329101) (lf 954857684640202796) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311429) (lf 963886874261880896) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911023) (lf 138002266783818) (lf 16040911023) (lf 16040911023)) (lf 918833289358835764)) (node (node (lf 1368103) (lf 98960341942324) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1117019159478976584) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 7010429357724455305228) (lf 2105589) (lf 2105589)) (lf 123154631229512))) (node (node (node (lf 1269899) (lf 819740898920677404) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1008906378532094006) (lf 16040452263) (lf 16040452263)) (node (lf 50033349713947) (lf 123153758896224) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 936853183077679166) (lf 3350935) (lf 3350935))) (node (node (lf 3556941843) (lf 8486511165991677591580) (lf 3556941843) (lf 3556941843)) (node (lf 16711622837) (lf 112157300195386) (lf 16711622837) (lf 16711622837)) (node (lf 7047258181) (lf 1130525562327777302) (lf 7047258181) (lf 7047258181)) (lf 3408255)) (node (node (lf 4228112411) (lf 7896125292435443646508) (lf 4228112411) (lf 4228112411)) (node (lf 57729259970569) (lf 119853881704512) (lf 57729259970569) (lf 57729259970569)) (node (lf 1666396739890462770) (lf 1103512763743715396) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100059450884103)) (node (node (lf 11208532105) (lf 1116991671687970868) (lf 11208532105) (lf 11208532105)) (node (lf 15101206733) (lf 9150566957436944203852) (lf 15101206733) (lf 15101206733)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075)) (lf 1008922871206674439)))) (node (node (node (node (lf 548883) (lf 1026943867054456843) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 8486457135990288580660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 1008922871877861460) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 6272586620770541846548) (lf 3211543) (lf 3211543))) (node (node (lf 139271) (lf 954848888547180572) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 954863183674900534) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 1103489669972656136) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 3691241495) (lf 8043591158634331406380) (lf 3691241495) (lf 3691241495)) (node (lf 1564846) (lf 1117015860944044090) (lf 1564846) (lf 1564846)) (node (lf 16577781927) (lf 1130525563267301412) (lf 16577781927) (lf 16577781927)) (lf 1035913683047514123)) (node (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 1035940071326974024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 7674521149379438624776) (lf 8523817079) (lf 8523817079)) (lf 123154631229498))) (node (node (node (lf 4630585349) (lf 136347495776267) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 1008905281033994292) (lf 103915728511147) (lf 103915728511147)) (node (lf 1540295950055694418) (lf 1008923972731666518) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3260711) (lf 936830093333495828) (lf 3260711) (lf 3260711))) (node (node (lf 3288473613) (lf 85769021095964) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 1035927976967716918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195735) (lf 1130517865075179532) (lf 123710025195735) (lf 123710025195735)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 819749698637578284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 125351037042752) (lf 15235375299) (lf 15235375299)) (node (lf 630829) (lf 1130525563669954602) (lf 630829) (lf 630829)) (lf 1035922479140667399)) (node (node (lf 15369281699) (lf 1116987274044571692) (lf 15369281699) (lf 15369281699)) (node (lf 990906280989769868) (lf 1026940568519524424) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117028512710705334) (lf 8191237149027105013768) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 126450682822667))) (node (node (node (lf 319495) (lf 810733699665920028) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 981884780365168694) (lf 7449468971) (lf 7449468971)) (node (lf 15101255893) (lf 9150621008329054142554) (lf 15101255893) (lf 15101255893)) (node (lf 3359031) (lf 101166479114282) (lf 3359031) (lf 3359031))) (node (node (lf 1812127763) (lf 954848891365916700) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 116553870278714) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 1130525562193559572) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 121506572230797) (lf 94565114052652) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 1035944469373550656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17248690353) (lf 1103489673596534846) (lf 17248690353) (lf 17248690353)) (lf 981883684142137396)) (node (node (lf 10847144912193109417990) (lf 1026919677798334516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714443) (lf 8265096220299510841420) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 8191020978444014092300) (lf 2007229) (lf 2007229)) (lf 7114129415))) (node (node (node (lf 24740152582149) (lf 8264961085922410414108) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416605713) (lf 1116992771199598646) (lf 35737416605713) (lf 35737416605713)) (node (lf 1558295504352788506) (lf 1117018059967381604) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522881) (lf 999906876395864132) (lf 3522881) (lf 3522881))) (node (node (lf 46732801187861) (lf 8486529180390187106332) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 1008922871206674490) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13134550210374361710628) (lf 1130494776270176282) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 774704900767711243)) (node (node (lf 6375858207) (lf 8486421102795223040044) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1035951066443415616) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439)) (lf 100064886784054)) (node (node (lf 12416589989) (lf 963869282075738164) (lf 12416589989) (lf 12416589989)) (node (lf 1008921229322190992) (lf 1008918475173527628) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 936849886958714892) (lf 3318163) (lf 3318163)) (lf 116555346771979)))) (node (node (node (node (lf 1204357) (lf 123152416636939) (lf 1204357) (lf 1204357)) (node (lf 95669055742090) (lf 8265105214304626065460) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531270608053633044) (lf 1026937270387376212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 7674584206371291693076) (lf 3195163) (lf 3195163))) (node (node (lf 647179) (lf 1026906483658850332) (lf 647179) (lf 647179)) (node (lf 12148170915) (lf 963870382929657910) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (lf 3359067)) (node (node (lf 12215050386) (lf 810742498040643628) (lf 12215050386) (lf 12215050386)) (node (lf 175926223028272) (lf 125352782102586) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500755017) (lf 1130500274633703462) (lf 66527500755017) (lf 66527500755017)) (lf 1116978477548142603)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1008922871206674504) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 7674539163777948139528) (lf 8523800679) (lf 8523800679)) (lf 7114014727))) (node (node (node (lf 9463472261) (lf 6641602571436743295004) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580123812) (lf 1026919679543509044) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12618104422856248672278) (lf 1026938371241181270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244331) (lf 882806692101259286) (lf 3244331) (lf 3244331))) (node (node (lf 5435957257) (lf 8043699236229295472668) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 4832362554) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123160269373654) (lf 1130534357749841932) (lf 123160269373654) (lf 123160269373654)) (lf 3441003)) (node (node (lf 120407060603027) (lf 981879282807029804) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 8456306752) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 1130507971886301232) (lf 69826438324303) (lf 69826438324303)) (lf 1116987273641295883)) (node (node (lf 11611185285) (lf 7822239241346715402292) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 123152416637000) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 999873891047030792) (lf 25233924214) (lf 25233924214)) (lf 136347495432203))) (node (node (node (lf 9731907717) (lf 8264952078723155656732) (lf 9731907717) (lf 9731907717)) (node (lf 11879702699) (lf 100062672142390) (lf 11879702699) (lf 11879702699)) (node (lf 136354475983060) (lf 1117012562812010586) (lf 136354475983060) (lf 136354475983060)) (node (lf 3522871) (lf 882809992917844030) (lf 3522871) (lf 3522871))) (node (node (lf 14161191059) (lf 963856089278496796) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 125351037042746) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 1130488178931875862) (lf 15504023779) (lf 15504023779)) (lf 3473785)) (node (node (lf 990895282651873420) (lf 963864884029227052) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503909071) (lf 981902372551442496) (lf 15503909071) (lf 15503909071)) (node (lf 140753461969072) (lf 1130525565012131902) (lf 140753461969072) (lf 140753461969072)) (lf 1026919677798285323)) (node (node (lf 12282355879) (lf 918833285130879028) (lf 12282355879) (lf 12282355879)) (node (lf 1712209) (lf 9150539935839179931724) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 7453160222693544607756) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026932871938015243))) (node (node (node (lf 95118293082253) (lf 819740902544556060) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430800) (lf 963870381587365942) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9224371956933029675210) (lf 1117019159881777254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424585)) (node (node (lf 99516339626117) (lf 9150620974244193681436) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 981902372551442490) (lf 12685058205) (lf 12685058205)) (node (lf 1099004218327990436) (lf 1130507970409906202) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85765799510027)) (node (node (lf 237585) (lf 8043735273822407524396) (lf 237585) (lf 237585)) (node (lf 58829979639883) (lf 1035953265466703936) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419)) (lf 1026920779927552054)) (node (node (lf 828759099600830600) (lf 98963160629300) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107619411) (lf 1026932873683042380) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 7453367388276404027404) (lf 3383707) (lf 3383707)) (lf 117654858416139))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524363) (lf 155653) (lf 155653)) (node (lf 101166882259080) (lf 8412634130898297126964) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295916691) (lf 8486466160781729382484) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 6272568606372032331796) (lf 3293453) (lf 3293453))) (node (node (lf 112711552966797) (lf 981870486714007580) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450157) (lf 100064014434358) (lf 1450157) (lf 1450157)) (node (lf 15101305051) (lf 1130488177992351752) (lf 15101305051) (lf 15101305051)) (lf 3178833)) (node (node (lf 954848892909928580) (lf 6715425585324827770924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1026940568519524410) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012188368994) (lf 1130534358689366042) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 918820095219302428)) (node (node (lf 532497) (lf 954857687458938924) (lf 532497) (lf 532497)) (node (lf 99740291233317385788735498) (lf 1117019159478976576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 828743704423596040) (lf 1728691) (lf 1728691)) (lf 9328656442))) (node (node (node (lf 1597579) (lf 1035953265466703879) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 8412697181293080428596) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 1117009263874359380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490077) (lf 936849887495585812) (lf 3490077) (lf 3490077))) (node (node (lf 1433739) (lf 918820090991411228) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 8412724203990356328502) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1130484879725854732) (lf 69825364451415) (lf 69825364451415)) (lf 3211615)) (node (node (lf 1543675913) (lf 7527091331768779194412) (lf 1543675913) (lf 1543675913)) (node (lf 13624713411) (lf 8456585274) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 137999850209318) (lf 61030076604459) (lf 61030076604459)) (lf 94561892663307)) (node (node (lf 1351717) (lf 1026915280154820652) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 116556688949320) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 999900281473581064) (lf 7986667575) (lf 7986667575)) (lf 9329164346))) (node (node (node (lf 11074117765) (lf 7822194192156302082076) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 98964503085108) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 8412724223781565628506) (lf 14967038103) (lf 14967038103)) (node (lf 3244337) (lf 8191291199919214952470) (lf 3244337) (lf 3244337))) (node (node (lf 11879456909) (lf 918820094346887196) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 123151745286202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 1130496974890811412) (lf 6510338129) (lf 6510338129)) (lf 3482023)) (node (node (lf 1286173) (lf 94566456180780) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 112157300195392) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538449985582) (lf 1130534360165761072) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 98960341893131)) (node (node (lf 125906229502117) (lf 8486322028001467220020) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 1117018059967332424) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 6272559594774731063308) (lf 2105595) (lf 2105595)) (lf 116553870278667))) (node (node (node (lf 352267) (lf 810733703289798684) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 954863182198341686) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 999913478834339920) (lf 3506491) (lf 3506491))) (node (node (lf 14161240211) (lf 9150566931048665137180) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1008918473160097850) (lf 12416639157) (lf 12416639157)) (node (lf 1035953273856082082) (lf 1130507970141470742) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3416479)) (node (node (lf 516127) (lf 1116987273641525292) (lf 516127) (lf 516127)) (node (lf 126458200178882) (lf 117656200593472) (lf 126458200178882) (lf 126458200178882)) (node (lf 811091) (lf 1130514570298343492) (lf 811091) (lf 811091)) (lf 98965375500340)) (node (node (lf 1035927981531652258) (lf 1026919677798383668) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 123709085573325) (lf 8265123241897275113548) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081)) (lf 1117004867103031372)))) (node (node (node (node (lf 155659) (lf 119855223881739) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 8043735278220454035508) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 981901275455766612) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 7674521155976508391444) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980976582794) (lf 1116978477548388380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 954862087519248516) (lf 7527082324569524437036) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96114251522628260181950494) (lf 1026943867054456890) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007335) (lf 1130507971080994852) (lf 15504007335) (lf 15504007335)) (lf 1008892087766876188)) (node (node (lf 2617548835) (lf 963864885371519020) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 136347898544192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 8191020976244990836744) (lf 2007253) (lf 2007253)) (lf 117653516009483))) (node (node (node (lf 873787397950750852) (lf 126450951569419) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 981902374967394390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162407) (lf 882786897804951572) (lf 3162407) (lf 3162407))) (node (node (lf 1187857) (lf 1008892084880998428) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 8486529194683838267446) (lf 169328347742228) (lf 169328347742228)) (node (lf 105784551419033653416149022) (lf 1130500272888872972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408225)) (node (node (lf 50029725442067) (lf 8412535047308448284716) (lf 50029725442067) (lf 50029725442067)) (node (lf 1728707) (lf 117653516124224) (lf 1728707) (lf 1728707)) (node (lf 876589) (lf 1130507971483648042) (lf 876589) (lf 876589)) (lf 918828891312324652)) (node (node (lf 10773348923200854310916) (lf 9150620983040286703660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 1117010363385823304) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 8191210127429340741640) (lf 16577781975) (lf 16577781975)) (lf 123151745286155))) (node (node (node (lf 13221798021) (lf 6715425576528734748700) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 918834384642457654) (lf 7449485359) (lf 7449485359)) (node (lf 14967038163) (lf 1026940568922259546) (lf 14967038163) (lf 14967038163)) (node (lf 3424565) (lf 936833391868379162) (lf 3424565) (lf 3424565))) (node (node (lf 14027202705) (lf 8486457122796149047324) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 136347495432250) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821457) (lf 1103489670777962516) (lf 17248821457) (lf 17248821457)) (lf 3506547)) (node (node (lf 1279038238836817932) (lf 981879282807078956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 981901273039798336) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 16443179112) (lf 131407076245678) (lf 131407076245678)) (lf 954862082686615563)) (node (node (lf 56628540137507) (lf 98960878813236) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730831) (lf 126452293746760) (lf 16040730831) (lf 16040730831)) (node (lf 2105565) (lf 7231790286609372577804) (lf 2105565) (lf 2105565)) (lf 125351037042695))) (node (node (node (lf 1400971) (lf 7527091322972686172188) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1026920777310011446) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 1035953265735155812) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375425) (lf 7674755369545411149892) (lf 3375425) (lf 3375425))) (node (node (lf 3557007381) (lf 1008892085552283676) (lf 3557007381) (lf 3557007381)) (node (lf 136351858475188) (lf 1117004865827602490) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258149) (lf 134700241584150) (lf 7047258149) (lf 7047258149)) (lf 3441023)) (node (node (lf 6375596059) (lf 8043699245025388494892) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 1117012562409111616) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056437) (lf 1130517869235929162) (lf 2056437) (lf 2056437)) (lf 100059450884107)) (node (node (lf 12416589991) (lf 98964502741044) (lf 12416589991) (lf 12416589991)) (node (lf 123709085556881) (lf 981896877409255500) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139)) (lf 1008922871206674443)))) (node (node (node (node (lf 548899) (lf 1026943869671735392) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 954862084163272756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 186922681647172) (lf 9150593983432754987092) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927))) (node (node (lf 385041) (lf 963856087936139292) (lf 385041) (lf 385041)) (node (lf 3959840803) (lf 954863185017077814) (lf 3959840803) (lf 3959840803)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997)) (lf 3408215)) (node (node (lf 5838921751) (lf 8264952087519248678956) (lf 5838921751) (lf 5838921751)) (node (lf 12819284142) (lf 123153758814266) (lf 12819284142) (lf 12819284142)) (node (lf 1108016365720846502) (lf 134701181108260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85769020735495)) (node (node (lf 12013838499) (lf 981879283881033772) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 112157300195400) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 8191029983444245594120) (lf 8121147495) (lf 8121147495)) (lf 125351036928011))) (node (node (node (lf 2483134469) (lf 136348770959466) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672278) (lf 8486529212276024311894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309863) (lf 8781587009179482718228) (lf 3309863) (lf 3309863))) (node (node (lf 5435957261) (lf 1116978477548503068) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 1035927978309894198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195727) (lf 1130525561656688652) (lf 123710025195727) (lf 123710025195727)) (lf 3391845)) (node (node (lf 85232590831888008332066826) (lf 94562295431212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 126450682888256) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 134701583761450) (lf 1957999) (lf 1957999)) (lf 1035922479140667403)) (node (node (lf 125905692565667) (lf 819754092120686644) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 119855223881800) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 7674755336560062316552) (lf 2039929) (lf 2039929)) (lf 7114063883))) (node (node (node (lf 1122313) (lf 7527082315773431414812) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1008906378532044854) (lf 4228243495) (lf 4228243495)) (node (lf 16711868629) (lf 1035947769519194202) (lf 16711868629) (lf 16711868629)) (node (lf 3408183) (lf 855777394668585002) (lf 3408183) (lf 3408183))) (node (node (lf 10134659219) (lf 8043744272225569259548) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 117653516124218) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181475939) (lf 134700107366420) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 846763051944411276) (lf 94566456229932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 116555346772032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17181819088) (lf 1130511271360757822) (lf 17181819088) (lf 17181819088)) (lf 1008905279020367879)) (node (node (lf 88859811120685952352403462) (lf 98963160514612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 8412670172889455689804) (lf 1827023) (lf 1827023)) (node (lf 1810621) (lf 666609717644263436) (lf 1810621) (lf 1810621)) (lf 981896874993221643))) (node (node (node (lf 42334217805837) (lf 8412535038512355262492) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 100064014368822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287405265141786) (lf 125352782151780) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 936859780147445834) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 1026906484061798428) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814563866) (lf 1026937269984591930) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 1130496975293464602) (lf 125909316706469) (lf 125909316706469)) (lf 774704907143184412)) (node (node (lf 253981) (lf 918828889097732140) (lf 253981) (lf 253981)) (node (lf 50032947060803) (lf 123152416636992) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 1130525566220091472) (lf 2023651) (lf 2023651)) (lf 918834388870463542)) (node (node (lf 11879620745) (lf 1008905279020531764) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251)) (lf 116557561544788)))) (node (node (node (node (lf 1335429) (lf 123154631311456) (lf 1335429) (lf 1335429)) (node (lf 94569476931722) (lf 8412679166894570913844) (lf 94569476931722) (lf 94569476931722)) (node (lf 186922681532436) (lf 9150611997831264501844) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244315) (lf 7674593213570546450452) (lf 3244315) (lf 3244315))) (node (node (lf 81605370723245044590002182) (lf 1035913683047809052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 963870384271835190) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 134699302060040) (lf 69825498701915) (lf 69825498701915)) (lf 3391835)) (node (node (lf 14362534034) (lf 810742499382820908) (lf 14362534034) (lf 14362534034)) (node (lf 1597507) (lf 126450951569466) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633)) (lf 1116978478823964700)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1026937269984591944) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 693629116385280008) (lf 8523800663) (lf 8523800663)) (lf 7114014731))) (node (node (node (lf 10000343173) (lf 6715389547731715719196) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 1035926877456089140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761491) (lf 1035945569153761366) (lf 1761491) (lf 1761491)) (node (lf 3260715) (lf 936849887629803542) (lf 3260715) (lf 3260715))) (node (node (lf 401425) (lf 8265060165114212745244) (lf 401425) (lf 401425)) (node (lf 1499191) (lf 112155286831162) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 1103472078591655956) (lf 123160269373646) (lf 123160269373646)) (lf 3457387)) (node (node (lf 85772310036618) (lf 1008900880973905964) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042086981) (lf 954875276826345536) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324271) (lf 1103489672657010736) (lf 69826438324271) (lf 69826438324271)) (lf 1116987274916986924)) (node (node (lf 15369347237) (lf 7896026217641687826484) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 1117015860944044104) (lf 6376005711) (lf 6376005711)) (node (lf 25233924200) (lf 5534689831825006821388) (lf 25233924200) (lf 25233924200)) (lf 136348770959424))) (node (node (node (lf 9664798852) (lf 8412526031313100505116) (lf 9664798852) (lf 9664798852)) (node (lf 11879702695) (lf 1116992771199549494) (lf 11879702695) (lf 11879702695)) (node (lf 15034138836) (lf 8486529217773582450784) (lf 15034138836) (lf 15034138836)) (node (lf 3359035) (lf 936853188446388286) (lf 3359035) (lf 3359035))) (node (node (lf 10403111059) (lf 9150548916650155622428) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 7114129466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (lf 3506553)) (node (node (lf 8117414155484147122316) (lf 1008900880974020652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14362984642) (lf 1026938369496236096) (lf 14362984642) (lf 14362984642)) (node (lf 17181573296) (lf 134702925938750) (lf 17181573296) (lf 17181573296)) (lf 1026919680415924276)) (node (node (lf 15503581351) (lf 954862082686713908) (lf 15503581351) (lf 15503581351)) (node (lf 53331750395977) (lf 954875279644983372) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563640382) (lf 6125012663782550487052) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035940071326973963))) (node (node (node (lf 112710479126669) (lf 85766202408988) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 1008906378532159542) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675162) (lf 136347898544234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457353)) (node (node (lf 117108525670533) (lf 1035913684658733084) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 1026938369496236090) (lf 12684992669) (lf 12684992669)) (node (lf 134155788124324) (lf 1130511268944838682) (lf 134155788124324) (lf 134155788124324)) (lf 85771235573788)) (node (node (lf 532509) (lf 8265096202707324796972) (lf 532509) (lf 532509)) (node (lf 58829979607107) (lf 125351439925312) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 134706147213416) (lf 2056403) (lf 2056403)) (lf 100064887128118)) (node (node (lf 101166882275492) (lf 98964502806580) (lf 101166882275492) (lf 101166882275492)) (node (lf 5839151171) (lf 1035940071595622476) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 8191264172823892541452) (lf 3178761) (lf 3178761)) (lf 117656200593419))))) (node (node (node (node (node (lf 286725) (lf 1035947767908483083) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 918833287144243252) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 963886876946251860) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 828744804740546580) (lf 3162383) (lf 3162383))) (node (node (lf 6346382602072256233604) (lf 1008892084880883740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 8412634131997808754742) (lf 11879686289) (lf 11879686289)) (node (lf 14832853205) (lf 1130493675550572552) (lf 14832853205) (lf 14832853205)) (lf 3342673)) (node (node (lf 954862087519248530) (lf 810742494819418156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823350956087) (lf 119853881704506) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798886) (lf 1130494776941264932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 954848888546885639)) (node (node (lf 794689) (lf 8043744281021662281772) (lf 794689) (lf 794689)) (node (lf 113813212455107) (lf 126452293746752) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 7010429355525432049672) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112155286781963))) (node (node (node (lf 1335443) (lf 1035953265466703883) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 981883681927544884) (lf 3288703019) (lf 3288703019)) (node (lf 14832804037) (lf 116556689129556) (lf 14832804037) (lf 14832804037)) (node (lf 3522845) (lf 101165002719252) (lf 3522845) (lf 3522845))) (node (node (lf 1695883) (lf 954848888547246108) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 8486511180285328752694) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451407) (lf 1130488178260787212) (lf 69825364451407) (lf 69825364451407)) (lf 3277151)) (node (node (lf 188425) (lf 7822239236948668891180) (lf 188425) (lf 188425)) (node (lf 14161584323) (lf 136347898544186) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164155175485482) (lf 1130534359494672422) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94567328596012)) (node (node (lf 55528894275619) (lf 9150611975841031946284) (lf 55528894275619) (lf 55528894275619)) (node (lf 121510062301387) (lf 1026938369496236104) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130791) (lf 101164197412872) (lf 16712130791) (lf 16712130791)) (lf 116553870213131))) (node (node (node (lf 13221601413) (lf 8043555121041219354652) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 1116991672091082804) (lf 3288719403) (lf 3288719403)) (node (lf 2023639) (lf 1008926170412744794) (lf 2023639) (lf 2023639)) (node (lf 3309873) (lf 936849887898239002) (lf 3309873) (lf 3309873))) (node (node (lf 14026940557) (lf 8043735265026314502172) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 125351036977210) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 1103478675661520916) (lf 193520556818512) (lf 193520556818512)) (lf 3359091)) (node (node (lf 1946378261) (lf 94562832351276) (lf 1946378261) (lf 1946378261)) (node (lf 125908377247941) (lf 1117004865827602496) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584176538181550126) (lf 138001461477438) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 98965375156276)) (node (node (lf 125906229436549) (lf 819754095341912116) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448523) (lf 125352782102600) (lf 14027448523) (lf 14027448523)) (node (lf 2056413) (lf 6493920523659648335884) (lf 2056413) (lf 2056413)) (lf 123151745351687))) (node (node (node (lf 614411) (lf 819740897981153308) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 963870381587300406) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905947) (lf 1035951068054077536) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522875) (lf 7674728344649111994430) (lf 3522875) (lf 3522875))) (node (node (lf 7748434236364146507923) (lf 981870489130188828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 1026932871938015290) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 1130514567211335702) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 778271) (lf 94566456295468) (lf 778271) (lf 778271)) (node (lf 57729796874309) (lf 1008926169741606976) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 1130525565414785092) (lf 811059) (lf 811059)) (lf 1116991671687872523)) (node (node (lf 11879637157) (lf 1035926877187342388) (lf 11879637157) (lf 11879637157)) (node (lf 14027448525) (lf 8412697194487219961932) (lf 14027448525) (lf 14027448525)) (node (lf 2105569) (lf 8191048000041778364428) (lf 2105569) (lf 2105569)) (lf 112158642372619)))) (node (node (node (node (lf 286731) (lf 119856096591962) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 8412724220483030745172) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 675621314945531924) (lf 3293455) (lf 3293455))) (node (node (lf 7527046286980775231620) (lf 85770363158556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 8412670160794827784246) (lf 3959857203) (lf 3959857203)) (node (lf 15101305037) (lf 138001058430984) (lf 15101305037) (lf 15101305037)) (lf 3490133)) (node (node (lf 1237015) (lf 7822230229749414133804) (lf 1237015) (lf 1237015)) (node (lf 12819284142) (lf 1035951066443415610) (lf 12819284142) (lf 12819284142)) (node (lf 16577847527) (lf 1130514568150859812) (lf 16577847527) (lf 16577847527)) (lf 1026906483658555403)) (node (node (lf 2885984291) (lf 9150548925446248644652) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 963882476215304264) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 666607518621007880) (lf 2007221) (lf 2007221)) (lf 119852807700491))) (node (node (node (lf 1089541) (lf 1117019159478976523) (lf 1089541) (lf 1089541)) (node (lf 3288703013) (lf 1008905279691817012) (lf 3288703013) (lf 3288703013)) (node (lf 1761367) (lf 8412724221582542372950) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559))) (node (node (lf 1140957193) (lf 1026906483658915868) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 1026920777712959542) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658228184424664121374) (lf 1130507969470382092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440993)) (node (node (lf 50031738724379) (lf 8486322023603420708908) (lf 50031738724379) (lf 50031738724379)) (node (lf 1859779) (lf 119852807815232) (lf 1859779) (lf 1859779)) (node (lf 827469) (lf 1130514568553513002) (lf 827469) (lf 827469)) (lf 981879282806915079)) (node (node (lf 11611185315) (lf 1116987273641803820) (lf 11611185315) (lf 11611185315)) (node (lf 990906280989769924) (lf 117656200593480) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781943) (lf 855758702970912776) (lf 16577781943) (lf 16577781943)) (lf 125351036977163))) (node (node (node (lf 73735) (lf 810733698726395932) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 954863182198292534) (lf 3154468903) (lf 3154468903)) (node (lf 14430134423) (lf 9150612001129799385178) (lf 14430134423) (lf 14430134423)) (node (lf 3506485) (lf 855774096133701668) (lf 3506485) (lf 3506485))) (node (node (lf 1204243) (lf 954848890023739420) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8456241210) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564942032) (lf 1130514567077117972) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539315)) (node (node (lf 86322065875085) (lf 1008900880973955116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 1008922871206674496) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17248936113) (lf 16845832296) (lf 17248936113) (lf 17248936113)) (lf 954862086377865268)) (node (node (lf 10846928735012479320070) (lf 981883680853540916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695947) (lf 136347495776328) (lf 1695947) (lf 1695947)) (node (lf 2105533) (lf 7453151215494289850380) (lf 2105533) (lf 2105533)) (lf 125351037042699))) (node (node (node (lf 1663115) (lf 7822239228152575868956) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1035927976698970166) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 9150621013826612281444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408193) (lf 909834883848290372) (lf 3408193) (lf 3408193))) (node (node (lf 5704491029) (lf 9150593952646429409308) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 112158642372666) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 1130534358420930582) (lf 57731139018789) (lf 57731139018789)) (lf 3506559)) (node (node (lf 4228112407) (lf 8265060173910305767468) (lf 4228112407) (lf 4228112407)) (node (lf 1477224663142137864) (lf 119855223881792) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267)) (lf 100064886734902)) (node (node (lf 11879637129) (lf 918833285130944564) (lf 11879637129) (lf 11879637129)) (node (lf 14027432081) (lf 1008918473831350348) (lf 14027432081) (lf 14027432081)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675)) (lf 1026937269984591883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 9150539922645040398388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 186922681647124) (lf 1008922873220038740) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277079) (lf 7453178241490100633620) (lf 3277079) (lf 3277079))) (node (node (lf 253963) (lf 981870486714056732) (lf 253963) (lf 253963)) (node (lf 3959840787) (lf 8412679167994082541622) (lf 3959840787) (lf 3959840787)) (node (lf 14832738461) (lf 1130514566271811592) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 84023517546408279781031942) (lf 8412526040109193527340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284142) (lf 125351439925306) (lf 12819284142) (lf 12819284142)) (node (lf 66527500755045) (lf 1130534359360454692) (lf 66527500755045) (lf 66527500755045)) (lf 85769020735499)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1117004865827602504) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 675614717875765256) (lf 8121147479) (lf 8121147479)) (lf 125353654517818))) (node (node (node (lf 2483200005) (lf 8456585227) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1026919678201331764) (lf 97318390243469) (lf 97318390243469)) (node (lf 1540295949585891350) (lf 1026938369899003990) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3162411) (lf 999880488116797460) (lf 3162411) (lf 3162411))) (node (node (lf 139273) (lf 85770363273244) (lf 139273) (lf 139273)) (node (lf 9002839869819446395028) (lf 100064014712886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025162959) (lf 134699570495500) (lf 123710025162959) (lf 123710025162959)) (lf 3457383)) (node (node (lf 85232590957989897477251082) (lf 94562832302124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 7114129472) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324327) (lf 138000118644778) (lf 69826438324327) (lf 69826438324327)) (lf 1035922481624170540)) (node (node (lf 125906229436579) (lf 819754092523339828) (lf 125906229436579) (lf 125906229436579)) (node (lf 990906280989720716) (lf 1026943867054456904) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 909801898499457032) (lf 206716307161192) (lf 206716307161192)) (lf 9329000512))) (node (node (node (lf 4899086345) (lf 7822230220953321111580) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 1026920777309962294) (lf 7449468967) (lf 7449468967)) (node (lf 16711950551) (lf 1117012562409242714) (lf 16711950551) (lf 16711950551)) (node (lf 3424567) (lf 909820590197129258) (lf 3424567) (lf 3424567))) (node (node (lf 10403094675) (lf 8412679153700431380508) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 119852807815226) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 137998642249748) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 990878240020267148) (lf 918828887084433452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276964839556) (lf 1117009263874179136) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17181819056) (lf 1130514569895690302) (lf 17181819056) (lf 17181819056)) (lf 1008905279020367883)) (node (node (lf 12282290339) (lf 98964502691892) (lf 12282290339) (lf 12282290339)) (node (lf 1958095) (lf 8486457149184428113996) (lf 1958095) (lf 1958095)) (node (lf 1153058959936684220) (lf 8781316788803793485836) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 981896878281670732))) (node (node (node (lf 80999653353768227677749252) (lf 8486322014807327686684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227842879504) (lf 918834384642572342) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610245066955) (lf 1117018060370149476) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178821) (lf 999913473465630800) (lf 3178821) (lf 3178821))) (node (node (lf 117108525670547) (lf 9150611967044938924060) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 116555346772026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 134155788370116) (lf 1130500273828397082) (lf 134155788370116) (lf 134155788370116)) (lf 810733698323546123)) (node (node (lf 6509813789) (lf 9150503889449974857772) (lf 6509813789) (lf 6509813789)) (node (lf 58829979623499) (lf 1117015860944044096) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130534362313244752) (lf 2023635) (lf 2023635)) (lf 954863182198259723)) (node (node (lf 12416491657) (lf 1026919677798449204) (lf 12416491657) (lf 12416491657)) (node (lf 5839167571) (lf 1026932872340865100) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7453340366678639755276) (lf 3514795) (lf 3514795)) (lf 116556688949259)))) (node (node (node (node (lf 1597573) (lf 1117015860944044043) (lf 1597573) (lf 1597573)) (node (lf 95668988559498) (lf 8486466143189543338036) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832804051) (lf 1026937271729553492) (lf 14832804051) (lf 14832804051)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083))) (node (node (lf 1187979) (lf 85769021030428) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 8265123229802647207990) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 137997836943368) (lf 69825498701911) (lf 69825498701911)) (lf 3440987)) (node (node (lf 117659959222418) (lf 819749694074175532) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033730115) (lf 1117019159478976570) (lf 5033730115) (lf 5033730115)) (node (lf 7449960491) (lf 1130514568285077542) (lf 7449960491) (lf 7449960491)) (lf 85770362912779)) (node (node (lf 12013887651) (lf 1008900881645305900) (lf 12013887651) (lf 12013887651)) (node (lf 5167996941) (lf 1035944469373550664) (lf 5167996941) (lf 5167996941)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631)) (lf 9329000506))) (node (node (node (lf 11074084997) (lf 774704902110019612) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123788) (lf 9150620987438333214772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134423) (lf 9150621006130030886998) (lf 14430134423) (lf 14430134423)) (node (lf 3309867) (lf 999900282413105174) (lf 3309867) (lf 3309867))) (node (node (lf 663569) (lf 8412634117704157593628) (lf 663569) (lf 663569)) (node (lf 34638307581975) (lf 116553870213178) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 1130493676355878932) (lf 123160269340878) (lf 123160269340878)) (lf 3285391)) (node (node (lf 119857237680266) (lf 1026915279751823404) (lf 119857237680266) (lf 119857237680266)) (node (lf 97926681079912863791333380) (lf 1008918473160097856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438291535) (lf 1130514568956166192) (lf 69826438291535) (lf 69826438291535)) (lf 94566456066059)) (node (node (lf 12148056197) (lf 8043600170231632674868) (lf 12148056197) (lf 12148056197)) (node (lf 7449747535) (lf 123153758814280) (lf 7449747535) (lf 7449747535)) (node (lf 16712130745) (lf 5682263784414951669772) (lf 16712130745) (lf 16712130745)) (lf 8456241163))) (node (node (node (lf 1138699) (lf 8486313007608072929308) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 100064014319670) (lf 12819243183) (lf 12819243183)) (node (lf 16644751572) (lf 1026943867457142880) (lf 16644751572) (lf 16644751572)) (node (lf 3391803) (lf 104465953521726) (lf 3391803) (lf 3391803))) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8456306746) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (lf 3539321)) (node (node (lf 990895282651824268) (lf 1026915279751938092) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15436726466) (lf 1035945568885194816) (lf 15436726466) (lf 15436726466)) (node (lf 974947) (lf 138001460822078) (lf 974947) (lf 974947)) (lf 1035926877187244043)) (node (node (lf 15503646887) (lf 963869282075672628) (lf 15503646887) (lf 15503646887)) (node (lf 12396576851988690042896) (lf 8412679180088710447180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1720444884563509310) (lf 6272586616372495335436) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 112157300195335))) (node (node (node (lf 112711552868493) (lf 85766739279900) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 1026920777310076982) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029609626) (lf 1130480481410842632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195211)) (node (node (lf 117110136348821) (lf 1116978477548781596) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915929829532) (lf 117654858416186) (lf 103915929829532) (lf 103915929829532)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (lf 85766202163211)) (node (node (lf 794653) (lf 8412670155297269645356) (lf 794653) (lf 794653)) (node (lf 99739700883462732043010058) (lf 1117018059967332416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 5460866824533992112136) (lf 2056371) (lf 2056371)) (lf 100064014286859)) (node (node (lf 96768164659336) (lf 7822338320538517733428) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430150867) (lf 9150621000632472748108) (lf 14430150867) (lf 14430150867)) (node (lf 3178765) (lf 909804097522712588) (lf 3178765) (lf 3178765)) (lf 1008926169741606919))))) (node (node (node (node (node (lf 548869) (lf 119853881704459) (lf 548869) (lf 548869)) (node (lf 32438747504683) (lf 9150503893848021368884) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134467) (lf 8265123246295321624660) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 7010438369321756573716) (lf 3211535) (lf 3211535))) (node (node (lf 7526974222789667537028) (lf 1026906483658801180) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450129) (lf 918834386655871030) (lf 1450129) (lf 1450129)) (node (lf 14832853197) (lf 1130494775062216712) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 954862087049461892) (lf 810742495222071340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705591) (lf 1117012562409111610) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400238713586335782) (lf 1130496975964553252) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 954848892238331932)) (node (node (lf 6510092305) (lf 8412679162496524402732) (lf 6510092305) (lf 6510092305)) (node (lf 120410416455883) (lf 136347495776320) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 7453151213295266594824) (lf 2040053) (lf 2040053)) (lf 112159514787898))) (node (node (node (lf 1597587) (lf 1117018059967332363) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 981883683269722164) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 8265123247394833252438) (lf 14832803989) (lf 14832803989)) (node (lf 3178789) (lf 7453367392674450538516) (lf 3178789) (lf 3178789))) (node (node (lf 1695919) (lf 963856087936204828) (lf 1695919) (lf 1695919)) (node (lf 169328347856916) (lf 1008906379203444790) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418639) (lf 1130494775330652172) (lf 69825364418639) (lf 69825364418639)) (lf 3318163)) (node (node (lf 172041) (lf 7896026213243641315372) (lf 172041) (lf 172041)) (node (lf 15235326147) (lf 112155286896704) (lf 15235326147) (lf 15235326147)) (node (lf 876645) (lf 1130500274902138922) (lf 876645) (lf 876645)) (lf 94562295316491)) (node (node (lf 55528894341157) (lf 1026915281496997932) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 1035945568885194824) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130775) (lf 7231979435594699227144) (lf 16712130775) (lf 16712130775)) (lf 117653516058635))) (node (node (node (lf 11074183301) (lf 8412490002516081475612) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 100059853570102) (lf 3288719399) (lf 3288719399)) (node (lf 1761431) (lf 1008926171754922074) (lf 1761431) (lf 1761431)) (node (lf 3375413) (lf 7674728324857902694426) (lf 3375413) (lf 3375413))) (node (node (lf 11879456905) (lf 8265096193911231774748) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 126450682822714) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321425) (lf 1130500273425743892) (lf 15101321425) (lf 15101321425)) (lf 3391859)) (node (node (lf 1946378253) (lf 918828887084367916) (lf 1946378253) (lf 1946378253)) (node (lf 117111747289221) (lf 112158642372672) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911055) (lf 134703329247300) (lf 16040911055) (lf 16040911055)) (lf 98965375221812)) (node (node (lf 8412526040113556504708) (lf 819754096684089396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712335) (lf 126450951569480) (lf 1712335) (lf 1712335)) (node (lf 2056381) (lf 828743704692031500) (lf 2056381) (lf 2056381)) (lf 123151745351691))) (node (node (node (lf 1155211) (lf 819740898383806492) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 981884780365217846) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1117015860944126048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 882809987549134910) (lf 3277119) (lf 3277119))) (node (node (lf 1220629) (lf 8412724189696705167388) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1035940071326974010) (lf 16711622839) (lf 16711622839)) (node (lf 6778806309) (lf 1103503964563554326) (lf 6778806309) (lf 6778806309)) (lf 3383707)) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 1026940568519524416) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 134703328591940) (lf 679987) (lf 679987)) (lf 98964502642699)) (node (node (lf 12416508069) (lf 98963160563764) (lf 12416508069) (lf 12416508069)) (node (lf 15101206735) (lf 981896876067078220) (lf 15101206735) (lf 15101206735)) (node (lf 3162371) (lf 8781343810401557757964) (lf 3162371) (lf 3162371)) (lf 963886874261880843)))) (node (node (node (node (lf 286739) (lf 1026943867054456839) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8412670159695316156468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 6125012668180596998164) (lf 3326223) (lf 3326223))) (node (node (lf 139275) (lf 85766739329052) (lf 139275) (lf 139275)) (node (lf 3557187619) (lf 8486457137089800208438) (lf 3557187619) (lf 3557187619)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (lf 3539285)) (node (node (lf 3691175955) (lf 7896017206044386557996) (lf 3691175955) (lf 3691175955)) (node (lf 1564854) (lf 123152416636986) (lf 1564854) (lf 1564854)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015)) (lf 1026906486276390940)) (node (node (lf 2886000675) (lf 8265123224305089069100) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 1026932871938015304) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 828744803935240200) (lf 2023543) (lf 2023543)) (lf 119856096297018))) (node (node (node (lf 872488965) (lf 126452293746699) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 9150593965840568942644) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470487) (lf 1008923971389489238) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227943) (lf 909808495569223700) (lf 3227943) (lf 3227943))) (node (node (lf 139277) (lf 1035913683047874588) (lf 139277) (lf 139277)) (node (lf 103915996881045) (lf 1026920779055136822) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658223678075989245982) (lf 1130514566540247052) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490145)) (node (node (lf 50031738740763) (lf 819749697295401004) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 123151745351744) (lf 14161633475) (lf 14161633475)) (node (lf 827437) (lf 1130517867088445482) (lf 827437) (lf 827437)) (lf 1008900880973791243)) (node (node (lf 12148056227) (lf 94566456573996) (lf 12148056227) (lf 12148056227)) (node (lf 936861435992506508) (lf 1008926169741606984) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871)) (lf 125353654517824))) (node (node (node (lf 188423) (lf 810733699129049116) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 963870381587251254) (lf 4228243499) (lf 4228243499)) (node (lf 14967038103) (lf 1026940570264436826) (lf 14967038103) (lf 14967038103)) (node (lf 3522869) (lf 936849888971980842) (lf 3522869) (lf 3522869))) (node (node (lf 5570207763) (lf 9150539909450900865052) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091735) (lf 112155286896698) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 103914386186389) (lf 1026915279751872556) (lf 103914386186389) (lf 103914386186389)) (node (lf 954875284410613892) (lf 1026937269984591936) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040730801) (lf 138004682702958) (lf 16040730801) (lf 16040730801)) (lf 981883680853491723)) (node (node (lf 10847144907794593103878) (lf 1008905279020417076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 8456585288) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 7674512144379207122956) (lf 2007261) (lf 2007261)) (lf 126450682888203))) (node (node (node (lf 1155085) (lf 8043600157037493141532) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 100062672191542) (lf 35737416622125) (lf 35737416622125)) (node (lf 1558297154224209946) (lf 1035953267077333092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440961) (lf 8191291225207982391364) (lf 3440961) (lf 3440961))) (node (node (lf 5704687637) (lf 1008892086894460956) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629418) (lf 981901273039798330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778560549) (lf 1130493676758532122) (lf 6778560549) (lf 6778560549)) (lf 3539327)) (node (node (lf 6375596055) (lf 8412634126500250615852) (lf 6375596055) (lf 6375596055)) (node (lf 1477237857281671176) (lf 1026943867054456896) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 2007219) (lf 138002266128458) (lf 2007219) (lf 2007219)) (lf 100059853537291)) (node (node (lf 12416508041) (lf 954862082686779444) (lf 12416508041) (lf 12416508041)) (node (lf 15101206673) (lf 9150593979034708475980) (lf 15101206673) (lf 15101206673)) (node (lf 3293443) (lf 7453277316283856453644) (lf 3293443) (lf 3293443)) (lf 1035944469373550603)))) (node (node (node (node (lf 1138821) (lf 1035951068926492768) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 954862085505450036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531270608053633044) (lf 8486529211176512684116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293463) (lf 693635713455046676) (lf 3293463) (lf 3293463))) (node (node (lf 385035) (lf 1008892084880932892) (lf 385035) (lf 385035)) (node (lf 12282405043) (lf 8486466144289054965814) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 1130517864806744072) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 118209782145171) (lf 8486313016404165951532) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592305) (lf 1117018059967332410) (lf 4362592305) (lf 4362592305)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697)) (lf 85771235967004)) (node (node (lf 11476983971) (lf 981879285223211052) (lf 11476983971) (lf 11476983971)) (node (lf 5436448843) (lf 112158642372680) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 7231817306008113594376) (lf 8121147447) (lf 8121147447)) (lf 126450682773515))) (node (node (node (lf 4630814725) (lf 9329164394) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 9150611980239078457396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1540295950055694358) (lf 9150611998930776129622) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3195179) (lf 855785094336987158) (lf 3195179) (lf 3195179))) (node (node (lf 3288473609) (lf 7822338307344378200092) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 1116992771602710582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245099727) (lf 137998105378828) (lf 122610245099727) (lf 122610245099727)) (lf 3539303)) (node (node (lf 85232590957989897410068490) (lf 918828887084318764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 136347495497792) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833839) (lf 1130534359763107882) (lf 61030076833839) (lf 61030076833839)) (lf 94567328989228)) (node (node (lf 12148121765) (lf 7527091336166825705524) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 1035951066443415624) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 8191291192222633558024) (lf 206716307161192) (lf 206716307161192)) (lf 136347495432199))) (node (node (node (lf 9740205138888510980100) (lf 8043591149838238384156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 1035927976698921014) (lf 7449600047) (lf 7449600047)) (node (lf 16711950549) (lf 119855224012890) (lf 16711950549) (lf 16711950549)) (node (lf 3473719) (lf 936849889374634032) (lf 3473719) (lf 3473719))) (node (node (lf 12013707411) (lf 8486466129995403804700) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 123151745351738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 1130534358286712852) (lf 7181459523) (lf 7181459523)) (lf 3449251)) (node (node (lf 990895282651873428) (lf 954857684640268332) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503909059) (lf 116556688949312) (lf 15503909059) (lf 15503909059)) (node (lf 15973613744) (lf 1130517868430622782) (lf 15973613744) (lf 15973613744)) (lf 1026919677798285319)) (node (node (lf 15503515811) (lf 98960878862388) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 954875278302806092) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 5682272791614206427148) (lf 69826438225983) (lf 69826438225983)) (lf 1008918476045942860))) (node (node (node (lf 81000834017446539126980612) (lf 819740901202378780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 954863182198407222) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 1117019159479009382) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 117110136283283) (lf 1026906485403975708) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 116556688949306) (lf 12685058221) (lf 12685058221)) (node (lf 134155788370084) (lf 138001058578458) (lf 134155788370084) (lf 134155788370084)) (lf 810733704162213916)) (node (node (lf 532511) (lf 918828890439909420) (lf 532511) (lf 532511)) (node (lf 58829174300739) (lf 123153758814272) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023603) (lf 138003608305758) (lf 2023603) (lf 2023603)) (lf 981884783653765174)) (node (node (lf 12416589961) (lf 1035926877187407924) (lf 12416589961) (lf 12416589961)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 855760901994168332) (lf 3547567) (lf 3547567)) (lf 1035945568885194763)))) (node (node (node (node (lf 1204363) (lf 1117015862219309152) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 963869283418030132) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 9150621005030519259220) (lf 14295916741) (lf 14295916741)) (node (lf 3293467) (lf 855785094202769428) (lf 3293467) (lf 3293467))) (node (node (lf 1433745) (lf 1116978477548437532) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 8412697182392592056374) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701903) (lf 1130534357481406472) (lf 69825498701903) (lf 69825498701903)) (lf 3490139)) (node (node (lf 14362787991) (lf 819749694476828716) (lf 14362787991) (lf 14362787991)) (node (lf 5570601027) (lf 126452293746746) (lf 5570601027) (lf 5570601027)) (node (lf 7181459499) (lf 1130517866820010022) (lf 7181459499) (lf 7181459499)) (lf 810742500255236140)) (node (node (lf 15235113123) (lf 1008900882987483180) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 116555346772040) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 882806691161735176) (lf 7986798679) (lf 7986798679)) (lf 136347495383051))) (node (node (node (lf 13221568645) (lf 774704902646890524) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 1035926878798266420) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827031) (lf 1035945570495938646) (lf 1827031) (lf 1827031)) (node (lf 3178801) (lf 101165136936982) (lf 3178801) (lf 3178801))) (node (node (lf 5436219409) (lf 918820093004709916) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161687) (lf 117653516058682) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610177982670) (lf 1103473178103300116) (lf 122610177982670) (lf 122610177982670)) (lf 3309935)) (node (node (lf 981870491076804746) (lf 1035922479140782124) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289283) (lf 1026932871938015296) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438291503) (lf 1130517867491098672) (lf 69826438291503) (lf 69826438291503)) (lf 94567329153068)) (node (node (lf 15369412773) (lf 8264961099116549947444) (lf 15369412773) (lf 15369412773)) (node (lf 6375989323) (lf 1035953265466703944) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 6051198665889813790732) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9329164352))) (node (node (node (lf 106507) (lf 810733701947621404) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 100060390490166) (lf 16040468655) (lf 16040468655)) (node (lf 16644833494) (lf 9150612004428334268512) (lf 16644833494) (lf 16644833494)) (node (lf 3440955) (lf 1071961177267748926) (lf 3440955) (lf 3440955))) (node (node (lf 14161207443) (lf 8412697168098940895260) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 954875276826345530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 253979) (lf 1035922479140896812) (lf 253979) (lf 253979)) (node (lf 15436792002) (lf 117654858416192) (lf 15436792002) (lf 15436792002)) (node (lf 974931) (lf 1130534361105285182) (lf 974931) (lf 974931)) (lf 98963160465415)) (node (node (lf 127005875298467) (lf 981883680853590068) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 8486466156383682871372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884026638398) (lf 828747003226963980) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 112159515033676))) (node (node (node (lf 95118293049477) (lf 918820090991296540) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450159) (lf 100062672257078) (lf 1450159) (lf 1450159)) (node (lf 9224362949183415074970) (lf 1130484879457419272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293515)) (node (node (lf 117110136283269) (lf 85770363551772) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 117656200593466) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 1130517866014703642) (lf 61029942616103) (lf 61029942616103)) (lf 85771235622940)) (node (node (lf 6509797393) (lf 8486457131592242069548) (lf 6509797393) (lf 6509797393)) (node (lf 99740291179273090748661770) (lf 125352782102592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795)) (lf 100064887291958)) (node (node (lf 101166211170440) (lf 8043699249423435006004) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698586323) (lf 1117004865827848268) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 8781559983183671934988) (lf 3195149) (lf 3195149)) (lf 1008926169741606923))))))
set_option maxRecDepth 524288 in
private def p26437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18aa7d8c3690062015a7d7ccef19ee15ac2bc84f714de3eb617189e7034e2dea7d5c56b0af22ad47d68cef1f5e0b8c7d54faf8b8e15ac2be857905623eaa7d6ccf703e233d418b8b889f57290c0d384f718e53e867d08fa7860e0c045c44fa19e4e0bfc2be85711f3e0c0c7d08fa71f53079c1708a6e9f4f3c9c2be85711f4b0b6c5374fa38c9e19cc36e85b89f4315ac2bc84f70a5e2dea7cfc56b0afa15e42b88ab505b60b840f384f70a5e31ca7cdc2f31f333e647c68f9a9f3b07dc0fa8cf5044233ba7cdccf9191e3c9c6718f9b195a3e3c0908cc89f37089c1118d0b03e634e27ccc5c11f1a3e5e67c80691e4e338c7cac14101aa3e4e0918cc89f2304946714f8f80d2170406a814d027d3e361888f8b84d609747944f8985220c1c17846e58dce1b947834f8799e6148c67e4ea39d46320a7c2c3cb01510b3e16783149f0703547864cbd997a048466d4f819e323dfe1368f289ee30a347b84f7d80a2182c318809b0a7a074a78dc20f01363c6c31b4f7b8b823ae46964f798d9e18ba7bbc5c11d7232527a0c04f01363d0408a4f758c0a17a62f4863f04f13dce05f809a9ee30a940cd82f09edf1b9c32d4f6d9e0616da7b5c20f1ed318dc7a282749ecf0a34782cf050b6d3d9605d8f489ec703147b0c04301093d7e1258f489ebb083c31686e10c6d1916322862e9e9f0f4c7a74f5b874e15627acc6050dbe17f27abc0b1045609d21d3c3c5074d3d56304809a9ea7063c0e743a780ce17041d34f4f8b823d3a7a8c02504393d3e22784be9e9b17041e08f4b9d7234f2793c0691e4d3d2604d86050bd218fc13a4f479d7233f22ffc5ff1e8b1b843204f4380da0f140544f418c26191636786088be317c43224f3f82ce05ac6744f3d80c2018c679461d8d7a1872794c5c30aa93ad60cb821c8be73ad4139426784ce3a2c6a142678be6099c2e3826d0472353e13183108be717cc6a78c9e8be717cc0928f289a9f07d46a74f3b8dc2186279cc09f06213cc60c8821c9e57186478dc6e10c0d3a2e12e831084cf099c6a749b18b822646034813c84cf0c44133830e8be7049c0928cd719da034c08c42679e6634dc133825d1a86088468a82cf19da07d40928c9e89eb185435e863084cf0c3c4c885c109ea265c1888267061e3cac7998d370afa15c417f8ced05ba3c6c173859b132a176c7428e8089eb0c3c4c88f331a6e3cc41888267061e26bc4a18f2b09ea17cc2be857119da0b7478d82e705c60fe44d8891b0b2a3a041468e8b0da21b9c3624f3380d63cca1d3c3a7071d3cc67988f2b0b8233b479d8d790622029c13184bf1a6e10b478dcf39019a034478d4ead80da3ab279dcced1e5617042518f2108ce340c03481411e66033469b8f39809e0c3c18882bb0486099c08a8d250c2e063c0e68f378be218ca790c5c11e413cd6319809b0be21832793c5c11e4d3cce13182189e63353c167830e9e573cac1884f2f80d23c9a796c18f03993cae2e080a3061e3cac681814101b605846764f2b82ce3ca64c88cec89eb13d41874f2781b60502792c273013618fc36f86049e4717041df8f219d7235c278fce850b6913d62bc856b09ea3c742e18e9f0aa53c762bc857103ba144a78dcd031e1b1704744c069028117e62c88e888be70bfc4d385f3134a16442ed86e50bf21b447864991859e353a2f9ceeb0b8226444d382ff1e36177c37286eb0bf217cc343869508aa115c4c3897d0b360fe4219812108293c6e2e08991134e128c22a89869e3309ac18846598aaa156c1e5854a8bef17dc32c4edd854e066e76e865a833306640cd85849e2f105478ac68d0b7217d62fa86da9e273bf47714f118b223c1c77ecefd0dc93c3e178856708d93c3677389a680f701ec1da4f0b8b2614642da4f098d1a0a342fa864d054d3c1e2c885dc9da33b4432d4f05854e3c0e36986498dc61922780c6d30b713bce2c68ef29dff1b542f9866f06313bf62fc86d10b713bee13683189df317a434183dc9def0fd420a4eeb9dd6266277ac59f08613bce14b82b29de3029c25e4eef81ce0a9a776c5870bc216fa775c185129d3ba62b382a69dcf16442dc4ee5832600aa335c5f90cd53b8e2ce85dc8ca31b9c3284ee1898a1a2437186aa9dbf1b9476ec6e70c8d3b6e14582a69db3044c16246c98d9215a276bc6210d171b5c3454ed58d3e1ac43314ed38d0e1a6637386989da31b9c3684ecf8be619541624ecd88621a1c348c6e70d21192e36b864a9d97009401384e29d93168c0898432842b098c10a4ec784c2085a356c4c50daa1b5c3564ec58b1213d2761c59d060a0b0a760c3f508253afe00c8027069d112e227844b01c93af615680d702013aee1948ea49d7301b41e6832907213ade13a8eb58c563ace36f863e9d6302940154193832606542c24eaf879a0d6a756c3cf07213aae2a9855b04be0f5c0544ea9891a0ec21efc3b907bd3a9e24683b49d4b01b41e6838a9d4732542338c989d4316340df84fa9d2f01b41918e969d3f0f1c74ec32106b93a6e1e3835c9d33032402d4e9787460f141c54e95878e0d6a749c1c5036a00aa748c49505f61752359c6e30d653a3e24685d49d1b0dd42384e8b89a615a2744c5b71d0f176c742c6d11d071b9c3724e818b2a16e273fc5970b7139f62008403005539ee148830105dd39e60cb826103c539de24c83f908d5) (q (ReplayFast.packedGroup 6 0x356475c84671aa93ff67bd84671a613fee69582511abd0c2e2eb830a9ff3170c2a94ff7885211827fac13d1f0e340a1c1c52307053f162e085d708ce23921bfc24f1f890846108853106fd004612782ed0022004c09b837b04253fce1108d2a9fe3181404d43a7874e35527f7c31705da24ca7f6c09b1e92181436f863f1f8634ac1108d0a9fd73cf46798fe9831e3cd27f3c5c1077e3d1a7bac09b062e3dd27f2c2ed16013f8e2e083bf1d7235527f0cfe104aa095c68d4fe19a4a094c6af4fdf9d7235b27eec21f04e93f6e28983609fab148c7ea4fd98bae0bb428e8b229faf148c5824f359e6a073a7eac20f0a620e027e9c5231a551b1e37186c70ad13f062e08fc106020c145844fd18b82299c5b6830715813f3e2638d569a2b34dc1178d149f9b018c0328f7a9f97093c1228d389f93143c2a54fc78a4635b27e2c2571a6d3f0e18b82789e47130c1f0464587863c8a0e8c64503a13f062e08aa106062942333c6bd0ccd18f6353863c9e6301ac7984fbf84be152a117c191045d3ef60c8823c9f77096468b423380ce08cc10c4f599eb2026a795c2ed01363cac0984fb984be154a7dbcd2705da34e27dac06b04c108be035822f04353ece176820c9f5f0fe424c846c9f5b12646304fab80c608327d4cf0d01aa05727d3c30306313e963748f9f8dc61972301c63d0d4e180a7b0c067018608d47b04261832e098410e4f9d9f3a284c076885e9f3b03ac07788cc8bdf1a9c2f7413f803200e40ae813e9ed70fdc78b45f58bea1a3275ac5910b6d3426374869b8dc61a6a36ac6d70da933be306809a8d1333e47938ce28cd71b8c344465982420a9a103c28d054d04f610386591f1a33bc793866b19c605840278d391f3e171c2e285c1028204f4012802701aa057475a8d2b1a123dac6af8f9d076e0f041c88d549f3b09140318f649ed70f547aec5c3015203142ad4d099a7234ac122806301763e7c2e080a70722355468482691a36063c7b54d099a7234ac1228063017634246af4eb59e4e338c0b080bb009e17042f4821d0106029c1218265071e357c6aa80651a130f047a4466b9e4e19ac7d08f9f0b8e15f42b882e105b6076475a81e7047219fa335cf9f0b8e15f42b8867f138a0b8416d81d91d6a19aa677cf8d19f234247ae89c599de27145914f5d9f1a33e46848fa09d6718d475982729a13342432c8cf51f1a33e412482070afa15c415d81d919e20b847ae82651a060c5c5c485d71f393d760288cf31e7a063c7ae8f2c9a133e3432c82071a1233e47cf8eb51f4a19fe33f89409f4b171c11c81e719ed3e866778ac89f3f171c0358067047a1cda684cf8d1a1233c4028865919ea33e412482070b82058c18b80bb0f662da45c48f25094a3e767a78d009a1333c467c857d0ae2336417082bd19de2962335c1e7047119661038f8d050619ac67c86590cff26bc18189508cd719642be85711e4e19fc0f582e10cd633be7d38ab5060629ba335c5790ad619fc0f884f71e4e15f42b881eb05c2342c6ae8cef0cd613ac556466b8cb209b4148866b05e133be14189508cd70c6432dc66b0cb519fe793857d0ae20b6c32c867f14de2e241838d448cff15f42b882db0cb235141818301156919661418940840f3e3432c8207164615ac2bc867f19f233dc0f88cef09ee2c540d389d305c62b244e2c30514b119fe591857d0ae23c9c7ce8f27164615f42b881eb05c2296456483050cfd19661038b230ad615f42bc85711f1a27147938f9f0cb234e4564830514b20b8417181e713a6342427b81a71629196632c8ac89f273c0c15246599f3e3c9c591857d0ae2170c7c9830514b20b840ee81d90cb13e4e10f85e91e4e338c69582210446342c65681f51f1e3e4c6474f9f9e4e2c8c2be85711f3b0b6c5648a59060a35124e2ccf719ea081c7c68cf90f3a2c8c10f85c11f3a027c05389c519de08841158cf3194a086c132801b1a0602242eb8d010976170c1f48558938b081c7c68cf50f3a087c0f381f5190602dc4e28cf119f233d4124879b0f322c8c7cf8cf29f3b0924103879b0f3a1e64591821f043233cc1108f9d19de320c0f380b719e23e7e0c78641842618e431b86cf0dc218bc3208f999e5a0c1413c4cfb8b3612742ee42079f1a081c67c821f0bd23e646954837851a0a9233fc2bb0cfe087c2f48d2b1a8a33ec11082271a7232b40fb8837191d3e6e6aa83c11abd17a603485e899f73514034821f1a1607d40f88c8f1a7220dc65682231a5627160c8821a906f3c9c6718f8f1f2519fe7c58314840f3e9c10345e984360c760128f0c840f081c17f867f0cb61b9c323857d0ae217a441b8303138a0c747938fa4863b087c679831d00d633ea41bc20705fe087c41b8f9f1e4e33cc18e8cfb8312086a4e2c56b0af229bc17189e7054a068c27b8fac8bd3081c17f857d0ae20a4c2f4467f8afa15c47cd82ff040e0bd414982910bd30a3418e8f271f3e0c0c2f48fa91e4e01a42e3856b0b8215f42b882db138a0acc06a81408bd3171c2b5857d13ce29bc17182b0863b087c2e085c319e601ac10d8219003600a40c88197013e029c121825904ca0e446778cf119ea340c67e822b00a2073403283c1194a18cc04486a7072619fc1bf831d19f60eac2ac4207840e3e847d38fab06063ebc67b8f9d03ce07c46418cf119ea013405b8f2d0bd2) (ReplayFast.packedGroup 6 0x1341298f34a03f0e0c1be8d2b073208cc65650178bae35b280ac3d90b8a170480985d7095a0f6c1be8beb1ef608cc1d850139ada34c41be8233073232ca806c3d51ff30f647fc44af8bae12ba003c6050dbe17ec0034fe587b2170c2e284cd006217046bc8d1109863f92805cf1904cd4026263855aa00b17047f4c06d07213f7615e852314b13f6612d80a8996332c41198d2e8423186431b867d04213d7603685c107220c8c1c7825b074e02a40618ea69e7f0fa42ad4d6584b63f226b1c04d2011024e0b480610125357e026900a800f0134003805684230bb4127816900c208426a4cfdd043500c60188d198b820f4c0954d15898e12ea688c6090d9e18bc69b806b04c2349417f8fe1009a345412c818b043a073401282bb057a0464676463984d23f221b9c24904a6346216ac5c304ca404c2ad42cf8b820f5c095c43f097d024e06882bd1e8100c62e08eb900620b3c6bc80611ada04ac05580b7015a02e46a08cb31ae63a2c0338d59046634c429182ed0126096c109c3c70151024e05b8d41015a32cc1198d31012635e4690818f042618e4367862f05aa13fc6bb42d5812601347a9423384b208ca095c2cf1ada04ac6ac80311ac904ae01882cf1af20f04030804d02d2095c04d86070dc2186431b867d02563ed48028d30825700c41678d79078201840b4804d04ae026c30386e10c6e34840958d310a460bb40c7821282570b3c0188d79078201840b4804d04ae026c0958d4100d6095c7a4821f043606441168d10825701ac30386e10bd6181436f85fd059e018402682590466086410e8cb3043e062401782d500ea0dcc09580148c830aec18a43a780da0e9a306c32301860ed21d3c3c5019602a2133c2671abd0b3e2e08eb9059d0b560178076859f119c1678f5d08ce0e9c696803105a90e9e018864500c205ac1678243009a119c12c8d3d016e1832167c3a70062119c6b882cf0c823cfc69682ed0bae1e8c05480cb204519061e383a6859f00c42338d710c8a05ac0308641059e3522320c0b7015a34f41198cae874f00c423386411ac634b41d38f5d9f1635526b1c64500c205ac6b580b9009a090c306c09b0c1a1a9c35f8d7104c609646aa8d3d0bae150c2958f488c83119c6b580b9006235c4322816b00c219046a48d2d1ac63cfe6aa8d659d163ca26b1cd7105da175c6b585c50b8613342618b129a9301340358261043a3474014818904aa1c9679a84fd06b919062338d6b017200c46b8864502d6018402682cf1a5a094404d86090d9e18bc1d38fff062a0aec3208d1d059a3522320c04d1e590e9e23382d59fb235c2167c0a50062119c6b8864502d601840268261043a3474012818904aa026c30486cf0c5e073415d8119062a400c15e8d548063170475c8031074e01840268d6d0e4a0b3c121825f04d209ac1328d411a42356469880b7031e05a416a83790c822c8a16ac04d01363cd430284fd0dbe3a7c2fd8d651f6235da167c725079600c46b683a700c2014c2a78d41202634c46b181691e7e3564167831505aa08026b1c245016e152c27e804d1f9234840c78f531e6a18bc1bc86cf0c72084a392c0311ada01840268d7301720ee4392824304be09ac1328d411ab234c40b482251e911c960188d7307aa1c946988d6302d240526b1c54b09fa00c46b683b9017201840268fc91a4209347f447258b8601ac10c80a90c6b0a142ad40319eba1c9423383a700c2170475c826504d2097c121804d1a5a34f468e80b7031e15246b78e9f1ac600c41b480570bf61b7c31a822504193d76392826904be090c233816b074e01842e08f5d1d7201346b58d3d1a3a02e41dd818f0136181430386df0dc218fc31b82750a56084a7aec72504ca4032392c4670e4a3d741e59017203d3d762e285c107aa40840368f5ca0431c94810502789861e42812c5c30ab540362338f7a8e4b119c1d385c7201a0f2c2a79013202e34b469e90230152019c657823d04461c92811cd3d1a5a171c062901d995e08f47f7c2231fdd405e2e09016a027171c0358219043a02a40c89010a01b17142e0900d049e404c03683d11ebb3d741c7501388ce05ac030804d1ad602e41dd809b0c121b3c31783d50a9613f47e48f531a394036233816b00c240348078f7aa01b34b40358261043a062480643a7825e0e9c80e826b2026356280ed013202b0c446ac43a7825a04bc030804d202a40741ec90230486097c1358265074e34ac7f18d39015a00bc1118f5900e9408e80e83cb0b82408c80bc06d202e0e3a811d0152043119c80fc3111aa9407680a901d04d63ffa80ed01d00da17041e8838f0b8a3d761c88323076a02a40618f5ca03b40542338f191aa9404e03085c705da34c4035826104ca0864807821d1a4235b40c4819104a640748098d72a03b013405c83b91e6a406e27e901987aa152a80bc3ed01514056233812f00c2171c1768ffd00d609841328219043a06240c8900f201a404e1e380a90a9e40460628240a01f01ac132821d005217041e88390a01b01346b58d1d07aa02e41dd82532017152c804c4fd1e690e9e6ac8d57195a119c1d3500799da357c06882ed026d3f1e2eb8fc68c1f183c04d500585da084629180110421400e674846719c90dfe1bf824f04a23f246af437f9f6a34ac7e4837ea0033dec1e08d369ff70dfc7fd4fff8b82))) (q (q (ReplayFast.packedGroup 6 0xf542a584fd00ae02d4003804d0afa15c468c902900620b3c1708f2719e2094c7f548098b8a1704034806700da32941d8839719f91f561438fd88d0704d466f467d84a6345a02bc057095f001c1efc68919f217040348f9480af153c12f80070b8e17142e083d500ae0f7667f80ad80d226c40a080d5095e02a202bc3d50c72170405a83d51d72097c2a584fd015a093c0318007009a346401884ad0136181436f868307ba34746b7836b00ad0f7605a8007027a0dd41ef83dd06d6130c6bb437f82463332056c54f015a3ed41bf44af818605721bfc00719e63c9c66f85c100d2050406a81358246330a05cc069026902b6056825f000e0f542a584fd20523dec6978d171a6a01941dc825306d634640188056815b02b405c8cb0826b3d440a0403182da05c46748f271a0100be04d8ef90c09001e05a8006802709fc0544007800e3ca478c8135000e00c42e0802f00260dfc257861985da1862257c135002617042574013826a0edc2e080131fc604ac6ac4013805e004c17680310c8b170430cc31715810b3e7e08fd0805f04d41db8007006217042be8571059e19141bf802f07060f04800806b04c217ec75c8f4f05c235542fec3171fa117ee2e08fde8707170468a8d78805f04d401785c11aea0f0475c8d6a86ff3d346a142cf826a001c0e88f7b077e0b3c69841d1876e0b5209ac0071e523c640e88135000e40941e58638826b04d40e8c0071e5104de0c4821b043e3d2209ac15f000e018402683831f96026c30286df0bf617f409a8d1b031e358c74f8d531f62357209ac061009a026c30386e10c6e18640e880310b820bb4584878f026e04d40078143041a087c111822106fe013404d86090d9e18bc30286df0c7e3e622fec02f02be0184026800707063f2c04d86090d9e18bc30286df0c7e07440188d1f1aae3cb415d8fc104f10e0e1ea800707060b54695438382be0744030804d04923dd21bfcca71ec634120e8c0071e52074417f8533201507460038f29002700bc0038d3f079600c42e081d105aa349c7db801286fb0bb415e8a5083a317047a5402f87b24094003c0310b82001c7da825b005e0edc0e88fc90c8a0dfc13383c106fa032c054880d0a7220221bfc64507050df62e08d731ad63d7425d41d1876e0ef41dc86391e4100be74581d1000e096c7da8031005e3f241be85fd0cfa0dfa1becd5704ce032c1d3837d015119f62e0867c86ff170469b8d2b1a5e175c065880d015100be1e983d50faa2b54017837f15f3170417685d716112b561ea83c71ae91f561e38d2e8cfb0bb4584878f0bae02a40658d7483a3057c745900d000e074431c85fd1a3235621bec37d1aa917f67da8383806234641bfc5c11a6235e475c82ed1fae35b20e8c061009a4034003825b06fe026c30386e10cfa3ed401885c10bfa0e0c0e845fda01a359400343838c161af4352849700620e0c7f2439787321f521c0c5c116122c0424e8af883a334ac1338eb91aaa148c1cb8380835305a40b58d58800f3a2c003401183a2026a003c5c1000e00446ab81a90a9e12be75c8f9a835300440d48d591e9e3e420d4c0070022355c0658d1b0062018402685c102d606a42a78fe104ce026c30386e10c6e19f475c8d5506fa02a412c8d2b031e3f521bec5c100d63f4c40441a9800e0044017c3c71aad004600385c100220edc09585c1005e19146bc83c11fbd00be2e08eb90a9e35cc1df8d6a802334640b48007006201842e0802f035200446908d1f1a4a175c0658b09101a02a41768fba802305a4030804d000e00bc0d48fe10136182c35e86a50062170475c801106fa0bb45828fc716110df61be8d731a62032c56a437d80c205a40d480310af215c4257842d1fb5022e0a38fc4802305a4030804d0136181c370867d0c6e186401885c11aea344479080cb05da063c008837d0f1e04d4106839300e6050c10f808b197106a612f854f2052347c6978253031e357a017c169000e00c4030804d0b82029405383d51fc2026c30286df0bfa189c1e38d731aea175c58482ed1a5e32c4117821d043200bc687801b004a062410f81a900ea0a8c07581430202333a009c5211609001e00385c1002604aa56ac06b04b202a2392c06d071d004e1e980078062018402685c1201a12b40038d591a3605ac75c8d550e4a3f84133809b0c0e1b8433e8013203d1c9612f854b205213f46ae8d2b06d6093402b44ad8b820eec1dc8fde800f05a4806803100c2013456a8fe10136182c35e86a5000e348469283838bae130c25640078b823ae40308169009a026c30386e10cfa00c400387251a460bb4584838302d2018401886070dc218641768137019a401c791c4470235348e30586bd0d4a181c370867d02d200c403090151a211c960308169009a004e18d80130e49001e2e08eb90c0e1b8433e803100c2001c69182ed16123f941c1c383202d348e2e08eb90c0e1b8433e803100c2344480985d7176532de12c902895ab00c42e0825f0a963ae427e90291e4632dc6918d1706d60bb456a4cb782d200c4030804d0b82094c04d86070dc219f402b836b1ade34d41be839905da32dc3c780c30151015e026809b0c0a1b7c2fd8057000a3cd2791c16900c201348108d211a460dac68b8f23049e026a814c06b0432408e14280a89e47181436f86831e454086009816900c2) (ReplayFast.packedGroup 6 0x57c0308d39017601441238d59077e026c30586bd0d4a1824367862f08ce14cc2e185c50b82355c266838109862d945808c470956166c2ed86e90dc6197429082ef1cf60a4c0e640ad805a02b4794413780a2073a056c13704ca01ac10c821f005a0dcc0b48061015a347469e8051062e02ec0e88f24815b00b409b85c700d6099410c821d0322090410f837302d2018400381d1015a0f5c05480c10426322a056c37302d201840d48213018202b40544213800e321c05d8051062e3c920d4c0070b8a17042e18c8b1a82030423380a90796133469f84c316ca2c041818c46826f00b409b8007192a06a40608039000e016c64a41a99a5a34f42e3901c826f04dc0d485c107963452106c60b013506a601681a9041a00e474c420d8b8e171411e8159041a0bb4109864508ce3fbc65942138b8232ac6a0814708ce220a106c5c11a4e32a46988147062e119c44a41a9800e17046448c8b1d46186209bc02d204904d61dc8f728117001c2e385c5193e3a8c64c8af9191208cc0ac808b18f904ae2e185c5099a001c2e08ea319320dfc64b4057800e0b52016c057005a01ac12c85c30aa602d606582128127032c038c3c90151015e01683d5196d00c67ac8076805b00b402b803119f1015e0b4816703523d3c671402d9e7a001c05a81351fea04dc16a857d0ae20b8402b85c105da00b468e8ce51ae201440c780d1057a297452c85d70a6a35b40e983d3097e18cc21686a70c2e0452016c2ed0afa15c417080570b820df4063802d012601c458283a70a460af4692407185da0df4063802d0b8204ac03840938afa15c417083d3059e01c62339003057a3482016c2ed0b821da43b68a5114b20de423383a70a460dec0688d251af20f4c0c784bf085a024c08a86150c261af436785ed0c76186c00a820d026200b4038821f0286021465c42d585aa323a1c1c865060a21ea1bec007190e32047ee8c9e826f04d47fa857d0ae202d41708057000e17046448d2b1a2e337c69b805101a20af409b83d3097e10b408a86150d7a18c40f98d070316073209bc5c11a623ff42eb8aa0826b04d42fd8cfc826b02d409a83d51a32153c12f857d0ae20b842e285c1026e031c054806707620df46aa8fff1aae0e5c656437d8b820bb43b6878f0f3a1e1c8018375057a347216ac1f71a8904de2be857105c2001c2e08c871902323c751837c826b153c12f857d0ae20b8400385c50b8232246958d2d1a2e337c06382bd07aa02a4033877b0eee0ec41ba8772816b02d409a8ff505aa111c09b43819ab217142e085c3099a355c2618c4486ff130c58042d5800e17046478c95193e0bb42918b051e9e3a8a09bc57d0ae2047c0fb82d8826b153c12f80070b8a170c09a813d19fa320c67f80c707aa02a47a780671012133468083b106ea130c3eb41358a9e097c05a80571e7a0f542a58f4f09fa04d46908d6d1ae601440c783b9017a3cd209ac54f0b8617147a784cd04be001c09a8ea31ffe119c06382ed1ad6409c05441358a9e170c2e28f4f099a097c00385c1026a0bb46478d57018e130c40080a8826b111c1c040b7800e02f464b40b5800e32240fb8d2880af015c127824d1a35015e33e8d2a800f001c7c58311000f001c1ef85c11d720b5402b8fb5194a1704034814101aa3c9c1bf82d500ae3ed465285c100d2050406a8f27000e04f47da813480af058c02b82d51fc202dc2e0806902820354793837f05aa3f8402b80b700d23c9c2e08141004a03541c78137016a0efc1e083b9070635d205ac5e90b8201a40a080d5016a3c9c1ee806507210f766708123198d04de2e08069028203547938ccf095d02de0038d03194a33d467e8cf100ca0f0405b803182da00c47a78cd8816f02dc0358007009a026c30286090dbe1b3c31f862f07ba336415e813703990f7605b806b1e4600946a44135874e04d429184ac874f1f546764391843e01347a4438f814e329a16ac38f0c72058c02b838f05aa01a479385c1028203541c8838f0b82015c16a80690282009c1ae838f0b820f7425f842d00ae0b540348f27136202d40a080d5074e09940668373009a13f43418f5300c6063c3198d630d4e185c3068ce5057a0452306c57d0ae20b84003813d06f20b3a1eec057071e0b540348f270b82050406a839100ae0e3c16a80691e4e26c405a85c1028203541d38265004e0dcc341835d06fe063c0318d63077e0f721d3c5c30152156c2e385c5074d0b560038cfd000e0b542fdccf30a4204f21d3c0c502b90e4666e812319810e3e02b80ad8796409202bc0070b823e5c02b85c50b822b542fd8fb504b602b41d38ca507b201b41c783910c1a3f622fdc5c11d72015c56a85c10afa15c46588f27015a0b8409582591e4e001c09e8ccd199e3dec2fd8d1d19ca175c15e8a5d041209f44984ccf8b8201a40a080d51e4e001c09e85230d0533362e080690282035479384ae996332dc65240ad8b8e17142e080ac994b001c7fa43a7800e04f467f8d03074e3e1a56ac007194a029c05280570b8232c47938141004a035410e8eb915a932c61e38cfe994f087456a4ca580ae3fe256ac007027a1a0c257852306fd1f562918cde895f33b4256c12319ad0dfe1bf8ce487bb33a40918cd080af12bc2a7825f000e171c2e285c107aa0f741ea80570a9e001c40487d515aa34642564ad584be)) (q (ReplayFast.packedGroup 6 0x17523b4c06100c60bdc3b4486587d2154a415c27d2045209617a8796901311c4402480181fa0ada3ebc0f102951f5603080650906122c3c3479d8fb61e66294882a8f0f20143bbc6df0fdd1dce412852710551db617d87338e6614ac41547698f2e1d74373c28d05e91b8e32f86e18daa16e236fc3f708e11b5e13183148d9f174c1d646cd890e0f72365c32106b51b2602280868d8b1c947f483231d4d1b0e247815c807300e404346c181b6046235fc4b7080a0e9a35ec0db02751aee070813a8d6b16140c9802b09b6071a358c405090612c41d342cb888e04741658e948a1b142428685848d07111c34146af89c61612169c4930ba90b2e16582d306570cb41958584849f018c1278f2a8d4f0be415846a5891a0eb234fc1070926056234bc57307011a5614b82b08a9b15342ea45518aa21752346c0a707e11a2617d823e8d0b012c1a746838236009c1ad4681864e0d4a33fc28d05dd19f615286490cda0c6233dc3c707e119e6190834e8cef00a41a84673848e13fc75b81368ce300940e3466981e606bc01545438ad2150a332c443023d19761ea8e9c8cab09ac054430d84d60c32107c245041d17ee2fd84f689f317dc27c464f818a0eac044415380c608840c68152864f0c9c19285848c8b1944323463b848a08840c6820f9ed2083a16fc60509890b5e16b857705bd022e028808a82a709140a9403180be00c231cc0511e69004602880108c6f09547be46338076016a317c0631f6518ae1248fc28263018409841cd80a2073203bc05f00ed083e031820e82670184099407580be01d20e9c05103a5045602781148c531b5c36446258dae1a52311c6d70cf1186e36b86548c331b8c34046158d9e18a2309c6df1fe112b636f84ac8c1b19cc338460b8ce61992304c6730c9d181e33986248c0b1ac435745fd8d621a7a2fdc6b10d2d17ce358868c8bdf1ac431145ed8d861aea2f5c6c30d6917a6361867a895f1b9c25745e78cd21b022dfc6690d0915a635386be8a471af435240158dc2005227dc6e10ced13e6366856889ef1b2c2b444af8d8a15a200ac5eb002912b62f380148903098c10e447f938a3e8223ec06b1d8d0856035821488f7011c75e438b80da0e2a046c06701190226033808888f3162427b42b58b1a0ad215bc58d056d0e36036838c843b01ac10e421780d6085a10cc06b0431086e035821a8857170423d43df8b8211f21eec5c108fd0e9e2e08478810f019c043408580ce02121cbc58909f50e462c484f8871f162c21542b38b1a0aca15cc58d05710ac62c682b08703161c2df413b80d204ea1bfc5c109010df61b8809a800f001c7bb437b86523aba1bcc00719310dde0038c9486e7001c64942d5800e322a13bc0071911099e0038c8684c3001c6424211800e32020f6c00718f907460038c82839f001c6474155800e32720a9ceb3041d05062f2855a827f05542e98152827b051c0a28dcc8257092405d812a826b3d1431b40938072024a095c31704ed02de25d84bd080a11fa04dce8b0059022e79682090be500b6016808b015a026c03485c70b8a17044d8814101aa0574049c0c100b5022e016808b0126001c64a81ef1a3a07d4686818b1aaa0dcc7938ce5009e0af40e6862b0dbe18fc2be857105c234f4094813d01760c5c52382730412087c2f48d2c812702dc0f781f51e4e024c094812b0d12346c69c8d5d1a16058405d8f0d0316091c0328129027a009c06680d5199200d409a8f35039e0ddc0e8413580ca13f427f826707aa3a6c09a8d5682573c9c2be857105c20194094813d059e0de4793809306e604fc09541d1802a17bc319413f8b8201a40a080d502da0dcc7938093027e02ec18b8f25043e17a40908cbd0442330a09fc121198d04ae7938ce119b6058c05d83171e4a087c11085e919bd02de0328129027a3c9c03480070afa15c46478c8b19020924027816d017602dc18b85e904c2087c1708f2506f217f205bcf27000e320405b812118fd02de0038c891916171c7c78c7d047a088c290867e8117001c04581eb03da3232056c0071919022e00382d5005a022c063805b013700ec03485c70b8a170409f4093809e014466e408b825204f47938069000e321c64a8c8104a6058c15e808b193e148c6448259063a0872045c06500a2001c12f854f192e02dc1dc809b0c121b3c317808b03a606240c7821d1911022e12f901a805b001c016808b190607bc67b408b811604ac794408b805a001c0e8802d000e02b4095808b005a3ed479e81ed02d23ed47fd825b000e327c64483c10a460bb43ce879904221b84303809b012602da095c12b0059022e0168007011607460f68c8e811700b4003808b015b07b464a408b805a02b40f6808a815b00b47da854f03da02b2095c3d50c7102b60038c8905da04aa016c0ad19fa00b467c837319ea074467c8cf1027a15f42b8837b06f217f47a782e086f7019405d816300a23dd20e8c02d015a33e4678837319ea02ec67e806502c601446808fe71ee904d60c580bf0772091c02881351e6a181427e86df0a9618fc1328ff304e906a601f8e98815b02b40168d551e52351468d81a907ae40941ec81d0846709942a541d18b823f3c25d41a982be001c64780611ab20efc0d480c903a201ac132821d0427006c02d41d1800e323c69c80bb00a2091c0fa8fec8353) (ReplayFast.packedGroup 6 0x16743e74669837a19a2127c169049d01de0648632806700cc03b4d198b163462239c3f908e518ae05d862a9a9312546a4482d84d220b277ec3051dc53be603085c100ca3d1a684c2f71a1132de2988cb69db3010c0e34ed780c2018c3734ecf87a610fc3654ec78b3e16542cd8c789d7b27d45cd80f1115900e606080389d670ffc2154eaf8b0a0c9c751c4e100553a762c88f1f0bb111f61908e94832f065c23e433d806e0d94276833c9c9b0f3c23b84ba9c73123c17d8c829c2701140424e1182c60df2707c58b0b0e1182706c491071d382e1fb84128c330fdc30c4df79dfa17626eec1f108f1132e24383b0899313242654ddb9d8a375e2bf838e9b27118422f8d9189220ff41c744cb8996175203bc22b00ed363e2f284cc9af304947064d778cd6105a6bac2091cf535ce3478609055535c68028d6f862200b2680c18f0c711b966808f0a86fb1b9475a4031806600c21bbc37d06ed35b67d182069ad71b4c3248eda8a9f153c0fe4d6589b211e26b1c6490555357e1a284609aaf049471c45f58bea3b0264ec3fd092232726aac5910bb1352604183b49a870c0c7834d418c920a9269fcd010b7519f6145867c9a7b0bfc1704d398242363a69bc125024e381269ac1d309ea0452698cd9102423622697cd930242362a696c2e9020d34ae2d28eec85bf0b7c37647b186220b5a31ec3051dc618be18c86038c1a1bba300c2fb0f610c2e32482a6844704940938e0a826303bc77b40759d620d72002c3d506b9000e1768223000a04c4001800f0c05001630f861d0c7a1804317800500e905c60b882570615180e12286029a53059c06881149a4f013c0b78cee9a4b101c691c3310b091afe24383870d7d33d667a85409a430f44198838c9a3f04a41784d1d9a3a03ac07788c89a3b216c0768a0e9a37164c2da4d1987fa345e2d7858499c3157c2b08ce09a2b123c2664d11880a1dcc1d34d0f89b23b12686c29b01ee0ada235c49b08d5342e17d808304793426033806b038608fa661c0e708291bce66186f29a0f16941c04ced891a33b227bc4f70be6104a682c49507611f7e29887de9a0706fc23c4d018da61924103472b996e1caa67fc0ef19fb3e8c1534cb78a521cda3dfc77f196e0bb43df4cf7851603ac1534cf58ad233ba679cdf7044e39323dfc06700d21efc65b4cf18da6192441b4ced80da019c1f483b08eff1dfc0a3877f00ce01ac0a28dc299d3028c036831500591f7e29587de99cb0fdc20a4cd980da01a42428cd88e9b339407680eb0e99339637b80ef0e0d338e2d18ed899c3105466fc2a719bb1824347469f80ce007c00b80690d3e04fa66dc06700d608f266cc3ff07b9335e033806b047d1efe3df82bd1c0205246eb4cd185ee33423dfc06700d2383c0a48dda8eff019c03580691bba052470847718f7e1dfc18187708f7f0c0418387be998714ac38b472199861c8238fc71f0a561d8a668c1b7047d32de0338069196732cc65b4cc98b2e3322667cf9f0ca5333676786ea998f331c1624cc9858a16e4663c5f70db9330e295877a998301b40348cbd880a0f7265cc01f023118a631486ea996f384c0a48de0996705140a38dc88f1f126c3c74cb1808a0222656c55d0ac610c20cec19d033e1612256c051031612b2655c065077e184a653c5990bb532961ea8360993f00f402d46e58dca1b421ccc399072a372a640c4d109aa2ab2164cd0908d90b0616085610591180e1118602905f011c083460380ea180c7d5482d8a1e078a412c5e30ba9205603582630151202626f82738b5a161209ac24504e604d47d54805887e1fde1e983608ee70f343b947ef852e0be415947db818602223eac64b0cdd1f3e1838f128f631254041815c8f333a0c2ec468b8d161baa3cbc1b705611dde24585d48edb16447b54711880a10aa085c0d502750416085801902090e863bb87ef0eda1c441d0882d00c2017c3cb881508aa1fdc07683f502963b5c20a47978eda05f438847778eda1c441d0882d08ae05f440a476d8eda20143d883a1105a20bc0308065030a205422a84570fee1fbc2cd84a30dbe17f437685dd06061e5a3b6c76d091217041d0882d0ed3161c3b4477386520d721aac08304810d361a6801d06a91da62f085d48ebb031404447338ae611e21d0c3a10ee511ce25184728c3319ac20943a1874220542f2875d19021b4c34d83a1102a1f543cc87db0c32162439985d48c33018403285c10c3220141a287768e6732043698f9f0ed21cca3cec3ff071d1e1e18182f28c330184032857b0b820e3c3c343a18f3a1ccc0328c810da61a6c030875d0c320e843f786df100a121c3358f9f00c61da40be87110106209457c43a1905e0184032805f101211bc4028485071e0ccc1a287cf0fb60f6c1d04c9d868a0e3a64cc5af05b5325e1458305058932562bf84791d8a012c192834e99270a5c15a4c8f868a0e42646c65f0c96081a645c4970855320e2f285d48ebb039c3ae8c830fdd322626d8ec48ebb039c030805f0eba1c440a586210daa32023aec0e7105e164407e875d0b721b4c32482070f2d321e2e6855288df126c237480980c201941f983ff101132162b382f4990701840318c810da63e7c3358415104b159c4124c819dce20ba63fc0fb071d31f626e84db005531161ec84c495f31054073815c95ab0ffc1d349c58b12)))) (q (q (ReplayFast.packedGroup 6 0x69c51e50ff86420d7a87ec201193e07ea219c59b086543ee24b8d14a1f343ac15850f7860a0c621f5c33b07d543d600b8107215d0b262cd84a307f20b242ec43eb86722e521f1c3eb07c602a24ffc52d13fd43ce28d89d69d4716ac2c28d3d89be3a8a219c6911d060fe425184330bba043469e50f1867e0e3a877c0bd005d43b667d86e18dc21baa875c1af037a00aa874c40709be41ca873c52b16f53d7e4d2852b18e126b62978527135902fe05f8f5ea08b14bc82250e599ba1062871c645054d08361068523095543862cd83f909460b242ee50df953a0c1462350dd851603bc15350dba0b631ca86cc12902ad435e07e82b2a1ab157c23650d39dfa3b7c80f50a589364292868c3391c153ebe00d8025020d1a761fc84990d3a3eba867c0ef1e7943360778cdea197028425e4e879d0e16e2848c0df023939de8488e76a1930f1439250c7921214ac4fc50c581f2071415b50c38702169c22d50c1866a0f6c770cee11c1542fe022815a9d930fe424c8ec8a17b12243b450bb8b322e9a098c0ef026142e624a8768a16f0f3c1c650b5866a3b02853c0ef19c9428685085310a5224ba850ca87201714ac49146ad8d5a16e25ebcbd70a6214a44c04bd797ae14ac4b34bf597ea402a4b5c03f03f9186630c896a84e7162426c827292d7429c294852b12d52fb68508beca16707041cb4995932a3152858c28b0b2e0b0a51fceb5147d42be034806702b53f0e7e183b2a15b0c8c1c650ab8b2233f280ed01d0a5214ac4bb501d935e14c46005013a03a404a854c5ad03ba136428950a7932614c45f34eef87e6159c77750a5893a2d62317c62f0bb5428e2518d54a14314ac294896ca13f144c84ec3d506b5426e24e8e9c9ddf3bbc1c75099825211c284bc3311d89425607582aa8d3b1a743128ec8a1270c8c75250918c4a1a72847c5910b2e2ad2781cf030555422e2968a86a0771b4c324903b211614bc846ccf7125d422e67b8aaca11314cc2aa4bed97da14c44ce50878a5e2542842c4dd1d893f0624d8fc0a1070c1467d50818082030c042507f8a56246a83ec3db098941ee2518c2ca0f3039c76d507789ba06c423c4ed38b72068c769507589aa140a839c5ab0b093dd62b08f74a0e30f141e88556a0df12141ff804b008e0e3a77fceff0b6d41b67ca8ea4a0d714cc13685588cfb0c1433e407b892a01ea834c0ef1f91419e2968be6a0bf0f1482f49958a562652832c52913fd418e2948be4a0c303bc7be505f87d21c9282ec52d1469416e29589a6a0b33ee47ec505787a2154a82ac5330aad337e66f841aa0a712742ec45038a3216e436c85eb0a0540d62939034a0a30a2c2d084aea09f1354826c5350a05412e5a990498a562522823d047209214bc60c50498a56411e4be90458a4e26027dccfb90ab53efe7df855aa08720fc29588b0a08320e4295885e9eef0fd47bb8edaa07f1364688503d923614ac5215037920e14ac4f34847908e149c81b4847908e23ca81dc8490a5e23ca81cc1a71fa33f4473f50378a5e212281ac52b129d40ce29388478a56211a818c5e1205904c666f8130a05f0fa42664919922a24642978a3480270a1c0094ffd9ffa27aa816c5a905ce0e0248ac5270a562452815c90d0a56284a814c8cd0a56210a813c5330ab1409629590238a522102810c1a7203f0a2c1524d23865e348a80ec5290a5625d280dc5e10aa5405e0d18d64a01b069c1554bf58a5614a448549a387a202a24b9d00d134614bc29689729347268c2988bf4a02b14c445f5013935a14c45ff500d8a52149c295896ea01724642988a04a00f010c0434fef85163fba800c5292001400e1e18f48a003149c5e94fff81e23df66708f7c9faf0a0c7eb4ffd8a6a27927fdcfe318e13fe6294852717ed3fd629389c09fe70cc42714ff181e233847e44fef83460a927f6cf9507193fae1e2838c9fcf280c2948a349dd33ba420c4fe58506156a7f1c52d17fd3f862948b3e9fb73f6c51a852d14093f7e19483cd07193f76293852911793f6e294852714053f661e8854a9faf06ec11c4fd59ec20e5a7e9c52718bd3f461458f929f9f09ac2ac4fcb825a22b27e4ced30b713f1e07a802a9e073c0c2dd4fc582fa22627e1cfe907ca0ed27e0c49d185131fe248834718fd1b862c886e09f770094013821d014e3fa27dbc1290dcd3ece013801d020d346e04182fb15f32be42dd4a3f9a3628fa7d8c5911f5520962c388249f5703bc7b54fa58a4e313a7d1c28304813e862ce83050bb53e6e073812902b52be624a86d30cd62be27b9c3e90bca3dca0cdc19b0cfd3e661818eb51da219fa76aced50dbd3e5e1038f031d693e2e1e882651f153e5619883231d893e460cf819108f13e2e10e80291fd13e1e76f85da9efb16e47bdc6d31e3f19243358f1e9eef337420a4f759f2616ea7b9c2830ab13b4e6b186d29ae735cc20c446b87ee11ac76984129ee3149c5a74f698a4e2dba7b1c52714513c5e1fa8f169ebb1b9c0cd88369eb3135429a85249ea70c0c58b4f5186723b0278bc5951e2d35ae6b58e7e8dc716443714f4f83760e427a6c3031ee13d2e0dd83969e8f06ec23c4f458376090279ecd7308353cd62938b529e5b149c5d44f2b813e0874012813a9e4f30342938c109e4b28a42938a2c9e433e942ed4f1f9dd21052789c52713c5000e12480028f9f) (q (ReplayFast.packedGroup 6 0xd2485940898b12022417d81bb05063f5c23c82410af201e464191290d1918662d681dd213d0fc626d83431d890b26104867e800702c40014157872e11e426d834e81131864044825907e2343c0ab85e50aaa156c2a3854907de452c214813f04e701a405441578c320fc4687834304b241dc0ab8cd922e5055e1f886b50a8e3fb42a485331a1e1864214841f0b1202246b281a30686136412c907702ae17342e3855b198e1d7404e802b027e0384094827282af1364249858902ae04a4188802d1d120384139c58504e6163c2d59013059240742dc916722a91ad61f88d0f0c3210a4044849304b215542ab85cd0eba05721f8c08907e217942aa853320264074743918121090fc6044907707e217348a943f18b12186424980890d3e454c2e182591cfa0fc41cb8ec5071e16042b980f50d690fc6044861909260964214917502b909661a590b2811302246b281f103ca07cc1438d0f196218641a184d908520964228909f0b5a41c212cc45f0112343c30c84291aca07c40f281f3050e32c413f84470f6241c2044c25901120fc426e81b103aa0a740d043f184fe02244eb8619085209fc04489d707e20a1c658861906960d0c249906d1d62007c05485e5050e0f9c7558d8ea10b45848b84eb19d623fb42a58c87098e04fc8a18e88a0db162464185c120da026a4ebc3971d8a07940f8912c87e3022412c827f050e18641a1834b23060fc434f908501ea44d44eb802aa3070d2c1a1827f014a44d418889d706860d2c05291351d62117c2d78117193245f60f582e0a14b16042b982daa10b0d2c14384932109275e26e81b103aa0682044c61913ae022476284db08a20d7a4ebc9d70362070413f82870c32124c0448ec50afe136c1c780f51d624294015408993ae07c40f981c1050e022430c50a58d3e0fc62a583f1190d0226214808920e14216044815c93af09fc1438619072e11e41a584dd03c60bac02d81fe8c33162464a8619210a42cc68783971d8a15e42c0857309b642944eb917d0bca15542ad83e70a96452405181d905c21ad408b845ca3030c0c8b2d16922c945f630c90b31a1e42948ba839722a6172c2e6882ea2eb02243ae9116a26f0b7416d81d90621275e0d189d70bca15542ad913907ce152c13482eb21f9429630c8ec50af2162464a90852166343c1cb81a309b6275c641848f04fe117474d8c871b1e12d42a55071827e1b0469b4cc19c6e04946ce49d793ae44dc852864f1d6212f2327c4891981186675f91750c3211842f2855b0c9e3afc09f8e89098e41c230cc461050e32c413f8ebf22ea186409f806922f918661998618a2ff16ac22e46198c3240728bec48f01520f9c2598d8e8c33404c77386d30c322f5a8bdcd65038219e24ebd01d20263b9c4eb91670da645a4324883717e934361a58d0c836713740d98478a2f33ed48bb8512a25b16042b9912ca2ef152410e482f82ba056406a882ea2eb01240834cc1998245ce89b802aa1830f5c2a54ab7956e2e2a763c22f043a027c053826507e2155a4ebc9d71dce1b4c324883715862b0424d90c0987f3b1c61f515fa27215627c3c23f048209f410e40f385f205740ac80f322bd360e1818f87106d34e625887109a6f34dc69c8d82a2e325448b7c529128d3e067c082d4a2db088418c516b868610041c751698a6214ac57451679dce1b4474186d30c92459418188371e0e244c24d8910a2cb25042948936a2c7088433f51618a6214ac5a151558da619248aa515f80d200aa8aec5cd02b9445e89c8556a0e3325488b90711fd9455e2e09156a2b70c14181891ca2b30c0c1785157a26a0f7a8aac933106e241a886c301138d345e09c910c84b3096410c43df880a345a05bc0b707bd454e66391390aa945460258ec49f533ea40ac43919d4a136c1918390a29f4014016514d9f3e1b1c23282f0a2970fa43ae514984d6152a8a3c59d192d2ade5928301156d451674d80050aad44de244840d0272429485b83dca14b122488b842b071a04e47584645a03e191464b4cc78ab644dc2aa4a518b22331c77342c98b721b44741914514a242941645145843e40725cacbcd0a522e52897c5ad226a161288ed11d225d29261818a48a2870ffc88b514181be161289fc4790b02136c26e82b7227b03cc015513b85320a6c0154d0d85f20d0c6865135853a44d2327c0450c9d44e604f80a10a9544de1e583f0a26b0a7c015513387920fc2898c5e519063e462aa8f1900593a1e2c88e869bef16446fb4d0d81fa3432346cf910d1a155a897cacb060e29c2346c68d043944b618882d89a1b343415b829900553ff67fe89e6a2572c8429a8b1ca25309947c8821ca24f16bc204829f0b0944961fc84a31de942962ed85d9060e4292528c5db14a21762641c48f190529467d0830314a6126c5284d0581063412891c303060a293a890c30305dd447e6ce81271c3d4476182830314b5446e30d86ea859329941648a66904b123c41240d781ae03642c25119892a0eca88bc489074d445641b83030335444e146828b14a5430655c8ac11576430455e50a5a14a2b0a888ccf11d69443e85c876909120e2a4ebc9e113ae277c4ec89db09364302886c40d085530fe2c98c3ea21726d418389c8a2133aa436283851d5943d600f90f4a20f16ac28951059656044c52f510394de044c5af51019356) (ReplayFast.packedGroup 6 0x52602987c90a32146c40b8d031025041e08380a500460524228835a82931bec00b801f0546050c080814902fa206a0a4c0eb0e1504f6036806700d204f438381491bc51bee083806700d21bec344874d027e1c0c38b474d820e1bec34482a3003e005c0808795049d1bee08382a300ce01a437d813f09261e542148eb1049d1bee38785270e2d041e02982a300ce01a400b801f020e04fc3a686fb00d20a8c0338017003e041c09f874d0ef23df43f947798546005c00f810700ce01a409f874d0e171c1c290877e8e0f01b40338069027a385237dcf7d0e0d1a2624883451d61026e016809b1f011426033806b0d1110ee00b8021015d0c4e17d8cda85db114430c424f8fbe32dc04440b799b2019c011801f002e00840818107091203ca029c0530fc6207c0c287ba815f0a0c0e340a380da019c1d840758b8202940368069016d014e011801f002e008403a85a500a6028c1c08053002e0294011835b00ce01a409f801f08a634b2051c5cb0b9a3fb2029c0a500460d6c22980a500460d6c02982e703ba472422382d680a7007c052802306b616942c3802119d2014c2f0838108760ba42aa850905421612029c0a306261f8c00b801f0206169404e805b1c021d34052802306b617841c0843f03d607c46b283530e16007c08c80af00ce1de48e780a3062201a402982ed0df502be036806700d2361c6c08d7d1afe362c6c283bf015e051c02780d1049d1c2e3bf86ff030a1c2a700c2e91dd91bee0a386fa8fc7029401187e308aa0d6a3f1cced0fc520ce14185548fc71f8c294883285933dbc16447bf8246387a029c053024e3802176ce0305da1efa701c06b024a380a3dfc1251c0d1326264855a8f2b0bec34f477980ce01a409f87790e1e1efc3ca51cf9b7e13b46e551cd897a120c1ee51cb814602942a551c981460c428e3c42906a54716141823aa2ef00a401382a08427077414181fd0126090411d85cd0ab61554064821322ed375e24883451bae323a8e1c027081604ec36651c1847e46fe0618086a37b0bdc0db8238a377161c2c5845ca37317242ad4d418d6635042b284f09edb165c7b6901ea36f13c42b282a4a36b062c1238136a3670eac36447038a521c0a8d8c8cf01de21828d7c0e70b9e17442c5858d215e1d325c6c52d171946b62d682e0a35701e412042d38b160bec1694475887e0dea197c32f08ea3fa28d4c0d70055469e08586cc8cef006c33b51a5838635928d1c2eb03f5355624d8d54a343174c11e519fa29e0c8c0164ecd9d820fd4766519d860e0a441774eb7845602c475b519b8c8609d206cc0d501b210aa8ccc493071d1a5617186948d4b0fa43524ac7970a2b1c1838a6ca32f099410e5195878e0d8286ac49b1d061a6486a85d8a327186c3129191858a159c21a43c587460f12856c9b103a10f161e290aca1c7006487142f185220bc2700ce01024a36028c5c4f3124504d60c682210269054e6e28dbf02a6370a871c02706a1400e8c380c9018e156a6bbc029004e0a841934c9791d2061444d48a9916a22ac24d88a892ef00ec0834975879a0ca41b1496f848a400a4b6c18502fa224a4b4c96916ee05f44504969830a05ec477494787860ef42624937809e0144163490b812607e22d4c0d302390c2e077830a8113462c48585a912ea255428d896f011221044bb8591203a24da491c04b038d16a62d4896908aa25b40c289468b5316a48c5890b1aee259c173892301de168c64b89769aef35dc22b896c992f0a2c4a3811321c6325a6bbc5a91aee0b9c4914d778226462c485828b128e25dc18291808b53462c48589770bc20e042d485a7124625a41458d7712ce115c4b6811323020c1c49b4d778bc20e042d389690b4a25c42d489230b1e15cc8c5890b07ea255408980ef0a2e25bc21a8ec50d260ccc6bb518ba31625d42f0918b12ea1a5c4b782e9070216944b8851712a91a5e17481bf23220ac42e6869708f146462c08478a31f03b420d518d8b5246328c5d18f231625c28c7cd0312e546361728eeca31714644aa518981fa1fba85ec57f08560f7419890b68c5318a42ee4f3b8b8242f2351c4ab02663cec3515187807e016a2fac5f51dcd19162ce8644999b16746668ee29ff73fe47fd5185872a0cf2759c4851d65460e2d9845ea303166c6668cfa9c8346041704dab9b5604947204e3d860245c268fc2911a3d368e71e81251b45460617f8f10a2eb3e7c8b8517385163fda8b8c28d05e1459e0948f88a2ab03c420d5153851a12ba8a5c29106020b0a8a1c19d043944660419118a18b0be48624033816200ca69cc4831a71345e2448d168417034c08d408b8416022a896c283036e080a894c0eb040d1e5e17b8796a16703c4103507185ee1752836c049069d10560768414a03b0a347fbc0eb19f93f3e12e8fce9f7f3efc2a94d0389b2340a25ac49b1dc50ade2c484b505f23a840df84790af216046418ff7056d3fb6034806702b13f6617d808303763e8a25ac089092a3fb47ec834509693f662f283e91f72154c6878fd9075912d60448fed08ba17941f4855b050e3ee467680a9096a34527f6c0890692125483b8461068a0fc4762857f071e03d40158eb180ce01b41d94cb180d201b41ee49d78ee63a6c1d647b1850e07ea3aec11705b90b6e16d81e705c11ad613f85490aad1a361a28ec48693))) (q (q (ReplayFast.packedGroup 6 0x164455082e30b22164c62985470a92165c550880d0b2a30ac2c7829703ba0b741ab8117015243ac3d8425f85ee06dc34a425d804e0074080424d81da03bc42c4249848a23140758a0a848b03b40778856848701b413489a2842b093410a418981e205b6784841a82bf170424381538b1a41c209ac2f91001038e2938b0e81bf0c1c148811314a10376104919c81b7031404240cd83763592065c5cb22b9022e21e84490331004604580111e45022e6dd839910ba210c6e9808b1baa014c0658dcf01920f1c0548dbf01b6374c12180bb09fe062c09b86731ef208843218dc30c56098c6e4408b9ba6014c0658dcf01920f1c05480bb04da0044134826504d637046e18dc9062e210c6df8153026a022c15d82bd1195032e06d801101963c8c6dd40cb82c2091c0288dd30176032c0668cef0be218ac6e48dc7031207d46ea833d1b7d03361dc83bb103d032e0328dcd00c6370c04c8161048e02ec1bd8773085a13f4498800f01bd02f6065825e81570f3c23b8fe8802300446dd804f048a328c65080ab017a13f406680dd1b82143c6ea80e31b7a01840b3815f19de17c42b4816d1b9224cc6e28279060a15120b6c0bd01ba37040ed86410155057e05e80dd1b82076c00f867481c7038407184fa81bb02ac0088dbb022200446dd80ab057a372412280bd09fa033406e864081bf372415d86d681bb09741318dc51b8602ec10a40db82da3702066c0ab057600446dd802512a637544168dc1057a0c346e440bd804e0d7405582bb002236ec01280a703c6370415e830f1b9102ae0088dbb048a033401380ab076e0f4c1e683c71ba237346e7816f00ca02f47a0842d06be02ac1e98dd1002236ec1db816f078e373c05e80cd048a0f346e680651e82013c30785bf19de15a41ea8dd50142006427e805b1afa374c1b583e1093a1512055c0190156373c06d8e991af9036e00881251b7502ae013835b123e02f4013835d09fa0d6c204842d002236ec12280cd194632840b783bb1e8201844988dbd1b82038427d40118022029c341401181ba3754013801107860ef46e88dcf089e3a52008c0db1b7a057c008801f08ea02a405582d11b82091401280de802300446e684fd088e25d206fc215095500462258dc90022045c18a401181ba37541e08371003e11d405480ab089637241688dc101b636f406f8245004e0d8c27e80110492374206ec4750896372406f80dd194632842869148802301840b58641002111d61688dc10a4611d46e1818f076e036c6de8061048a0f4c1ea8dd11baa05ac28586388a4702f429148059fd20e34243842a8897009c06e80df0896328c650850d0009112e00f844b0ceb02ac05e80a90a470f1c6e7444b9baa0b446e0844b0a1713fc6e9444b81b636f40b482d11b820914012821d1b86085406e80db004e0f0c1de8dd11b9e112c74a42d185a2037c06e8025194632840f184fb8a1614442c244ab843a370a122c4ab048a37541258942848b0f54121801f004a02a410e8dc3048a0a1c6e244ab9b8209346e1824308eb009410e4399824a35f219ec24701760f540b0805108ea13f41ae8773100a0c6c1908dcd1ba2372c65583990cea0cf46e94475848e02ec0b0818b026e18b43188f3709f6148c23a8dd10776349c26180651b9a0dec75c842d08c612aa23ac3d5087e11d4767835b1b9a372c18d91851ba5097e12f8f849493007402d4279849609e24a9c3c30782207e40f8dd092873714499c1eb1b8d05b60f78dc6801f05b402782bd12623d547a08f79001e074a498c00b001a34d227ac1d309ea34a248fc43f1ba1243606e9140919704646dd4249a39a12fa0b1c1630492184a42ecdc503ee371a168c2d11b8d0cbe1e7832e842b018c680418989fe0624031800d1b8619cc131821f0431062612380510c723d240c4818f043e08546e1484383ea371a40fc4751b99206e6469170902f0a1c2ad80c90405204e45e817b167d1fce14191bc8fc73d4c5be4795969e0c0c579477f8efe1e5429787ba8f932b1c58f830115651eee5578b7f06022c623cac52f0f071e0c535830715891e0e182830314a91056563830508291dfe3bf891f12660c1c4a9477fa2b624c418089428ef3447455b476394d20c1c561475b96aa227c07889e88ea31d4442180ef10711d4607580ed12190e7e6ab8d9e87370e647144395872a38b41cd8dce872b0e7c1ca8dcc8e9b02ec31d4749a16e3a9409d842a8e8f0c8c1a94745919603bc42e472981de03b4431471f86060c145294717897601d4054470f860a2922385ca9315ee0c045ab470795fe2a6c1808b628def27cc1038ad68de7166c85d468b8d16382a20ac30314ad0c4e1fe9072849f149c2978736829303f417c8493215d041e00b8021038e10ec18940f387ee1052029c1070e06014c00b80670042008c08380f3092a093a083c053020e1e5438f4053820e014c37b817b0e89014e02980b7029205ec37946fb9cfe3b4473d46f38e061bca0a4c6ff0efe1e0c381872904121ed2029c0530df60522381c06700d6334237dc06700d63344127414980a6041c00f8017020204f63a886f70e921d8c1ba813c80a7041c02985b319da052438186fb0eb51c0e08380530a361d1a380c5b308c1052667681490e0605f4380470380a633b40a485b30a361c0c0be870e8e0733b437dc68908c1) (ReplayFast.packedGroup 6 0x7e44d98a4d14b608c62df8f7c83f307e40bd884c83f3041414585bf1c0a387c15f830514862c9206cc3010522190477e403988a600e203ecd4f1f6a0b5a01cc5d3080a00e421f83a6807300e41188405050638342e683a30ab500e617d803908a2039c03e82f70b8e03642938a9b0f7607e415582a703460a24109858f1a3107e630486dd1dce25a206cc2fb01ce00e417b8aff02ee07e430486dd01b224cc63341f9840e222409dc17b159103662dd8ee70a362f3a03ec2f705d608c420282fb0ba601f48d383dd1c1a1af469b80930352132a03ec23105f6174c22184050b9a01f47068263074634dc31a805a81af387c0908e3680fb08c401c82fb0ba60e243bb8b6308a201f438880d9027501f635f84050ba632c4220827b00fa0ed41f685cd0402090c2aa407d85f60bdc2e885c700fa020411b80a9020207e40ed80251fe6035a118c4530e92101417d82f70ba61144118838f01ce0a044b48ee70da619241dd820713b2061450043bb90fe2aec0c08ae2846300e42e982fb07760ea4191835120de00fc8e282310d773ed40fe43bb880a0eec52090e3071d0a064608b4503022fba01ccf4b068a174c17d8453068610142e885c708a2110c2148281096e110401c85850d7642dc65e4039868a0d2c2e9858109b213cc85e8be300720bdc2e985cd1a6e0bac13d82e103b22fc201cc2fb0ba600e402d827b1e5608ea140c5d3207e3d1a13dc27b05021c5a5b1c5d300ee024c1da47498e9214a45b14bf18a9615525f1c2fb1e723a2c40a86c904752d8e17d8451167f24cc5b9817b11d52ade0d18f4c8e932adc7a58393080a0bec2e98ebf14820c8c3a44b1f86660622154ccdd05512c261818f10956f14a417b81770a5a2adc17b82fb163e347422a852916123df460c4b0991ea306c58b8b0917852c7e294852d15fd2c2619a818895ff2dec56ac18518b9110e22186bd0e211eee57f8a288f071e0c3dd4ab785f60bdc2e98ab6958f04a46454ab788a225a422984510a5a2a6c2c88ac7156e125c388812915aa2bfe0c289e295ab14b477386d31f3e2b5457b817d110d2bde181917095ab14b47e24ac79616239c80e8a28956f14b47888ee70db6181455b907d06062cc255bc52d15b241f45854a9b96fa29960c28c5e94a316042bb857d0b0606748bc4a4399fa2752520c13b07b910c61fc84a3086128ee1838ee2946b149c54a4a2d8b2e164454d4a2598860cdc5f145058b3214121b1c49306c5287e2cd90528627162c18943898712470a0b4c1490d3d000e0b4800292a715b44a94a13892243c20cac1952315279e2d989e69423121456a4a0b818a46ca1dec2f9227d06460c88ec6817f0ef405f4a058b2a140a4fcc5c71f510f7e2e083de93cf164461f49d386f611f41d8498d808e3b921d4c04506460ea41a849538ae616042bc8398928703ec07a8d3c926705f40c2889c82ef05dc516818513cd249e180876090bf0d141f88ec50afe13748cc8c7f1f8d21762d982b68ed3044c3b447998322465a3b4c307052246021d5c2fb0ed1077e0dd8397019a06cc14185e10ac2217489c8801075644ca0d0c1df03411d861488ce28c07166c1818fa70c0617723afc0e721b105de4e989e702ee217c3b08a41148628ec2cc8799140a27e422a8a1f08ae284c19a8ecd0ebe2fd23b0c799140a16cc49382b720b905de42f84fd14860c0c3cc8a0513f205dc520845508ae287c509859b216a1a1c7418bf50bba1d7e17d84a31e7628920bbca4306061d7c3b085911e223a1c2dc83c30dba18347d3818302ee092c67a47998f322392498d17b1a1d249e4f3885f82f6217a48fc0ed1e2d0b6e2c582da91cb1794246902e8f33131c2f285530f32290424b85331bee290a465c3451a1d1e6622a84970bca287c2638457142627e44658553148614cc3cc86871ea23b0451a83331a1d1e662cd87989197131c2f2885da0360f5c7df4843869a0d4c0228ea89067149c843450589aa14d4282481f82ca3842406cb5701e22282400d197047508ce0dd8d6504663f5a291c4290a451ec60318f1a8eef01248e3475da2ee0caa3a2c113058d1a0e14682a88d03149c4b04675924e40c44c64641999a1ba43248121040d18e66788ee68c3303ac07788908be320dc15585bf81d603bc440458f84ba138c765801b020115862f088328a8b1ba47cf869b1e1d148e0248fb306a5142e195835a8957006c012810288ef27d419dc9ed067627ba23ac74501da03ac508444b808a1a021f0cad7030a2ae21e6c301060e2ce21e0c52d0a5231ca1ddc10b19790ee60208086876f0b94779439986560d7a1b1c36309160e640be8c6887330d8c248848b0a5205f45f843638922230c29488fe867b10342058e92862f448c532430d8bca3a3a16dc5e50eed0b46296852717cd0b260dc8fa284f30ff4200861884cb407c76f8fa084c70d1c70641b1836216441328a2704c6313c2c98c530b2e2a845d9851b1eea068c0d38213132d09962c88597154209945b6829705c61a9c134c17b11c909962c8858f0b2a30ac2cb8aa10b26314c406829706ae0774171875d21d5098e2c885971542164c8548c52836316542c985970b2215842c78c2b1542314c4068263144e315c1328d651a1e068c02580cd03620d5c4cb802b226a045c15282db0c8e0bfc1648b0884cb16447d242638b2e)) (q (ReplayFast.packedGroup 6 0x5f44274635830a17fe31a89e0894b0bec2e681bb094a3d2a2afc18511b9148647a852711f913ee46382bf81de03ca121c453112104f617d813d0492090c27d82bf0a42157c06688990a3634fa2afc6e51135148601c82bf09f60924121813d0a4234fc28c851b0bfe1aa4096855e8d5303345b345ff85f6173425b8b788abf1734066828316fe156c2aa849b07b214cc26290d50d51148615f84fb0486092409e80310a42146428d8b71019a2dba290cf9716ed0afe01c813d0492090c2ff8181040e191c7b78699006235b42af81b1025a1b9c2388521057d17fe124813d0486081c30486dd09f60bec77385bb1e16146c47d82fb019a23da27dc4fb030a17fa341cf35169d17fe17d84fb02fa223a27dc031165e0924121828d027a00e427d8683025a17fa341c03105f622aa2ffc1b119f913ee124813d0486081c3238f6f15ee00c45de42bf95ee31a2019c0330bfe3d5a121c031057e2b0c17d8242857f0bec15f838382fa21ea15fc2fb0062090a126c70f15b90926124803105ee09340bd89e0849b05f4124c2f705f600c442c8185109d04f609e803905f60bdc12682bf0491093617b82fb00621a0c09e824d030a276a15fc68305ee0bec018813d049a13ec076884f0d7e218a126c24d141904f62e385d305ee0bec01c803101ce0afc341813d02ee149c3dd413d87fa0e3c8b58c9d06961bfc09e83828dff26fc425818113691a0e15f80e700720bec2e985c70d061c1438583fd071e45ac1a586ff070603ac43346ff81d61bfa1c1d1351a3231f44c883828e170bec34186188e0b1a0c17d870501d62262382c2fb0d06149c075889c8dc702ec3d846bf89362c22341c18500620bec07780e70ba603ac46383fd071e1a0c4738345117614a4475468385f600c407380eb01de231c45581270ba60ff41c783330a3616ec36c85e906dd13ee01882fb05ee1a0c27d86bf01d6221235fc2fb05ee061434144fb85ee00c40c289ce857f0bdc17d84fb0d0600c415f818511090afe17b82fb09f61a0c01880eb057d1a0e43d80eb139117c60668b4e89f70bec01884fb060e25a228fc30109f70a44265c121199112de0dd8283072e1554252c1b30ab6282c400446d9f9e0c421cec72911a203ac50b43838b0215fc072c11701c90c26598852716690bbe596851b16cd091629381768463035c1c14173835a06e401540d781ae05cc4504179833213ec0ee82a082e70c1c433412f916a146c47b403180720bec17b821f08aa1144018817302f2091409788e30502233c079888a825f16442dc86d30c9217c40978231110104be2c885b90dba18343698f9f0c920a34181820703f22c247d382ef1d0e03bc124812f03061294125818d0e0a453428f87b0848b215c4308855109a21442c88b090b72125c369866b1c160cd4472885282f305ec0184173806205ec17d82f710c60bdc22a82fb08a200e4468817311c6220c0d882451ad905ce0b98231111505ce0799061050103ce7848ce48063114422a803905f60bdc01880f31122227c830884e81e711444f580f31ffe2d5a079c455171500c617b82fb096e087c01889df13b627a4076876c806312dc2658b6b16aa0a0456587b7025a0fdc07986870d1e05cc0bc86991ede181c304847108da45c43eb8683077e0c241ce8030899712dc2c880eb1ada3df455e44b7912a224444f8fb1109d0a068d880ed01d6285213dc305060626ca11dd10d13a9036618082f081af0c0c180887880fb2cf419a8b2e8073036425b84b105f6035c2d78039080a174c658844304761184173913704f601f20c4c339031108ee11d80d905f612c406b874920620a0211dc0d9096200e4380407d85f60e2489a807d010206e411d42d78a4e30020fcc6e315ed077e514885b0302278a06cc0d7080a174c1d38fdf00721734818846105063cfa06bc03905f60bdc0fc81df05ae035c180830310f21c2c541818906660ce47a5878281af0bdc17d8039061e174c22180d908aa0bac08280d681b30bec4b482d703be0bdc17d803903f2174c0c2828d0996036424b8711025238f4320c65f0c96186c153858f8242451a265c17b10e10b5e0ef82f705f600e40fc830f0996271c425830305ae06044df42d7909626e422a810505ad132e0ef82f705f600e40fc858f099605ec431458f83be0bdc17d803903f20c0418781050b1e115443082d71429163e17b82fb03be163c31ac17b10b1163e0c281df85ee0bec0ef884f0b1e27a422a85bf82fa27822c7c2f703be26d44f582fb007207e4265c59d060e174c78885b9092e1b4c3888f9f22cd0b5e17580ed1c3d077e17b82fb007207e420285d305ae0bec0ef8a7110ce11541ddc17d14d1077e17b82fb007207e40ef84cb08aa2e2c88e83ba8997174c0ef871102520bdc17d8039020a07e422184cb12d20c1c2ce8f890c161bbc2ed85330ac1077e17b82fb007207e425881de89970c3c1758b8b223a035a0efc283092e1734230855b03be0f6422084c50d523a0c51d8b7f0a4e2e22220cf6916e50eee01c82fb05ee1d6c538828d0ba61c440948edd05e10b5e16b88671ffe298a16bc5970b7235b436986d1101a3e7c74183071f122b1c77141f98ba6110c0fc8acd148e16744e4887b05163fdc565845502fa2b0a0fcc1f904850afe0c089ce8487061411bc17b110907e6187845505d6) (ReplayFast.packedGroup 6 0x2ae42998e870adb0c0c285c9cb0a362742097c1dd0b5a22a2086c12f14f6233c8c181dd0b5a3b9c368856d021a14cc121850b08660f9c42c82ee821b3b9c36886911d0629ec2c88e8721460bfc177810d09060dec1d3456d892e37dc29983d30a1504be8c185e50ada04bc43e853315732ae4285487d9d0e0c0c0bd88870a3621f255ec5b308b904be0bd812e8adb460c2f2856d0a8e2ae61f385528adb460c2f280530a1614cc2a4856d1bee125c68a89b387de02a22b6c9b30ada146c567456d9d021b4c3248c73163220dc0d1821320b5142e0ee85ad1e3a090c289856d0a1522a614b82e3115127ce4f9851b145127be4f7851b141d27ee4fd851b147129f62938a1a94f72d6c28d8b2a94eb2dbc28d8b2e94bf2d6c2938b5e936730e428d8bac92cb318428d8bbc92672e8c28d8c1c919f2ce428d8b7e916b20cc3a348a985b23ce474590fc914b3e348a7488f9f563dac51980e708311f5607b802a821b16b41f9858305c2043421a47cf906e1f547d347cd825245d238bc0f50e2d1d1e873894e8def07540d781fe8d47305c5198fff11e115167d0906b21ed147e1f483551a0a35240258746880f101c75143e18666039c8cc43cd860e12d424d812d0a890bc61fb90e5040d043e44b80df87c20934087851f0d46037c7738f110f9a1b4c3688f9f12660bc4454812d165a06045d740df8a3e093477386d30da23e7c37b893305e2037c1e647cd957221f40c08ad6821f0f84230851f0b2e09343518ee70da61b447cf86510dee0a447c482c5021e04a44479105025a34e4596410f82f6043c45246f7957205ec43e46a3916a05ec59c451f849a2a0c53e886914be3c4424b81810a5a29ec4728a7487c30934566851f0d460f843e686f7165e3b9c3e786d1093624cc59642498292092237bc291092639fc66486d3024206143248f9f0dee456417c80fd21b11f3656683e1049a147c35187cd01bf1f3c24b80df11ca11445c647cd81be2af21f0c24d159a147c3518ad907c23c4424b88e513651a8e59c86a3030a2ef2351cadd0522332408984511759147e5668597049a2594467851f0d462cbc3e785b921da125c24d86d316562cb47cf84891a3e1c42351c6a3030a2e62351c143021f0a442cb8e7f0f9e148466486d307860594090818501be043c7cf8f6b0d46456228fc8cf049a2b344b2851f0f9e125c47288ba8a3f2e6c59887cd0f9613045e0859701be1f3c290851f02ca0f0c29d81831ed608324b2cadd178a39fc3698f9f0a5e14b41788965172e04a459ec2fb163f020c24a8158959f149c5e74acd94fa2b2e2938a7e958f044c1488307158e338a499c3071d063dbc4998ee29593044c8c04ac78ca633347cf8933892e24cc1784ac38226128c666493382523aca10ac307052216442908e7f0da61b4436e87cf02ca3e7c328860d078646741618fa701760852387c49512650f367e58bb0849b093452f824d079a2ae2126c24d06021c3c5414897912e2f0a55ec45117492a6e1fe8ea294e33b6c52dc0e70c01291e1ab845e847f0bec11f4a4383fe07ec520c0c700b528b607e8418942f45dc28542798afe09e250ac0930d85237646e89f493d3068c2cfc28306a913de1fa859f09a213da45dc52d1175276e71c8972938f0c64102826d1a1526ce2968ace935b40c453e49918a562f32499c2fb010644640ad83712131243642988fb8a5e1a02475d06113e9237675e8f7c919f2b642938ada876f330c1db423f810608fa448c891171e22ee2938b92912f149c5e648918a5a14a45e043eb9ce239b42338e4887cb2a0c81c8964850b2e841f58bc284fb03e489e402581060d5413e8285092a056c13983e51a0a0e1c7c380251d112236486811a910703bc6b6413581fa04d42c191988f3b12143ce48818a9a07f232cc28b0b3a0c147d086e90dd6192430d8659058904c6145813090ff0c048b68e7a90f30bec11c435585f60d52431c5e502a521862c182b290b3120c6c74855809242fa312c6251959214e5e0852b12b921462968ae0909b2b8c298893a901b0a4414689be8fdf0d142488dda8cd3009c20c86690d291efe62e820916151eee2e485528f6f3ed411c447788ee283c19a8a028007051c00142a9a2aa03c4154475b80be01946f14749825a4382394c59514591c5e73e838e881717042c2840d081600aa385c3ef0ab11c163df8d9c8dff0f441c6423197222f5419c8bf281af08c406b888c8dcf41ec63045219cfe3a147d044fb807646a2252c5e5091a0fa411bc55b0762030c11b441985c61fba124c5830802100c8758134848715dc2c08512846f0ec470983ac831326b47af406f868a3d2a018c03105f604f4037852100fb1734252406f82f601ba01ccc550a522fa2018c06f030a00e401882fb08a601bc124807d11ba301c5808baf03121b9c621407d88a608dc0bd84fa80df092409e803100720bec2e9824315862d9444b8b75025a114c5a690b301e20fdc323864d0d3217bc2f986df0fae10641b8806f06660ecc03e424380720bec124813d04862dac44a8ac108a62d2c37f8b6703122cb237fc24300720bec09e8b6b08a62d2c560889504921b9e58f8f4a894b0a0c252855487072df42938b8684870e0c17d813d02fa090c44f438385f60924853868f0c1203bc10383828dcb337467246a9840a0bca2ffc5ff0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x436a265c9cb09fa132a0edc09f03b643f2265c0191366132c4a782151279132e2958b7b042a2c521f2c4cb13f6436c00c851b07c9272e28d88fa8997272c47d84cb13e9272e28d8919099700642c889b3051633f43a38305099526ce495852b155925f614590aa85bb07a40fa82dc92bf0bec4e2483f80fa3f5a1a0c4d90642427a17fced3072d0bb60df869483d741dc0e0802a810f136c26e844a80b30be4641401983d617941768fe500b20d040f5848b00320bb42d982b707d20fbc043828300fa3d12176c34100b207ac2f282ff0aa60bb43b6c48b07ae363a176c5e51f7e0fc4176401980320d2c440876c85ff01640f585b3056e0d041f482ff12fa068c1f882ed08a2279c02c82ff011214644af8fc901d620fa4bec4790af225ae17e82da811302244b2cbfb0a6226a2176c4d905d9257e484853113d9247e5e3852b12bd22061f8858900a63b142bf85790ae622021a0c5b300b20adc0f585e5096e01640f585e5123e3ee42a985b3056e0d0480c491f80b207ac2d982b706822592044c5290a5602221a0c5ad1a1e13640ee89310682247c84f496587ce0d7474f8c88923f35942f2891f0ab63d84687804b09b20d642c480530d0a455c36284a4923f13640f0835900a626ca447ca0b111d23ae4e7830313c1233e780889b8cd6106c5eb488f8d92030c88b44139e2a104a0f0c5ad0a920784289485390a62822334cb5711423fc44f545d9810a3d8488b41eb80b216cc15b81eb12d10bfe83b805305c60a5c0df8ea108f20ad426d844b20d907ae02c85d90cd241dc02982ff111e1c041f88259226a00ac2d981ea911f2c9c2948b3485ff16cc02c82b70bb241dc029846107e2096489a802b113616cc23083f103d7117c2d78117111e0bfc64c82e103d64512447cee70dba1834447489b8a32226c0be8b70914705ec64b483f907e14c445148af915e2e747ff89f6911f3bec8a248538a5205da342cec50d0a11e23e3ca0b0aad1db6029839708f20d2c63e46e78ea214ac7ce46e186823b12334c5d90b66016423083f1068a12444eb45d98b66117c2d980591a1e359402584d90b12014c1ac85d908c20fc41fe9157071644bc2e1919f1e72331c02d83768bb3357c68740598dce19a42c5896b00b215b62f282831c720bec2e0855b20be44c202cc0590dce19a4467896b145a15b42ec89650dc214644fa895d15b218e677386dd0c1a1b4c7cf83030c72458c7d346e18f8e2682358c97d0a622f4a2ecc6e10bb119a646786690a322e6c475825f10a519a63348059119e1b9c6378bbf182e30cc3588e810da61b443358e83216a17645f946b1982e247c4784669919e1b9c02985af12d6223c28c8bc5173623ac2c682e3052e106417c866901ce43e43b686b1176123ae28c88ea911f25ac2d78059119e1b9c0298c6f182e16444e5858d05c60a5c17c86690d4e43ac4478c490d63170469286b09397418451945d98b22179408683e90a6643ec2ec496b80b2233c4b2896b0a3205ec456496b80b2233c4b2817b11e125965bc85191661233e28d80590a2a22ae2938bc69153179408683e920b21292432c52b134121662948bf2901f26842958c6a8fab3b2c89346e78dce1f5428c8bb5030a1f5428c86e7166118ee77386dd0c1a1b4c7cf83030c723e9c33f8e87030e147431d47d58dce01645bc818518b51f1e2988bf28dcf016428a851b166606145db46b5890617522b6cbc50a3231ba2a6c6e7188514362c585c107fe1612226c3c117f1112e07f87d485df38ec0928da084e70eb422583b0821b17944324059825e016408689f3030a21f2086c059025e21f44fd85911dce1b44741850d0a6615b42ed4059821a0a8c1ab8059119e1644226827306b2153435882ee8a9b1794432838c84e70a8c02c844d021a233c2c8835704e60bbe1778fab08a2113e594851b169d09ce2a485470bca34e4358838d1e7e0a1c139444d919e04342d681dd0b66014c53a844d220e090c2278461088e0b8417f8f1109360bbc7598a1106223f7c35a83a31b26250c085444d94ea043477386d11d060d5c2d985331bee355424b82ef080a118442c854c80b30164226850c8f8b09b42aa450d821a0d642f2805300261552226c059021a14cc2268e870606418422887950a362b4227dc3ef0ab5113622890611265016608682a30b5a07740298059220e090c2bf84e109f63b9c36e860d0e02111c17082ff1e223a1c18c83c302ca09b405d824b030a05ec286851b11561f1c3e2844c8a1b09b4270857f00a6204440788e7089b3d242498943043e0e3c491844c889f125c2278e4089f706144b2444d8aae06a40fe4059821a07741ab85ad0b66014c29985470a9213ec74382ff229e22a48d681170152004c22684610b163a8c02c81fd131a05cc28648a9821a3b9c36986490b220d5c2d980530b060a2489a8cfd054a039c0d1821308c21436131897289f704341ab8547114a418449984fb07fa162c2864881931a0e3a2a6c3fd0b16170428644fb821a418449983fd03ba0d5c2d680530afa160414f829d226a0d8c2c580530a9a22041c7898d09f607f2440c04b12d515362c582a30506153417e8c7f12e52166029913503ba0a742c0857d0b1616b4508906f090a3f7c1098c7f04c60bf427d8880821b0434097885910fb43cc4f14859821a04bc4fd91830bca) (q (ReplayFast.packedGroup 6 0xfec25741b58b9a08e209ac0fd026a46640e281b48a4314d42904235846a1f6a351c079015115367e0854c8d1b20dc80f8a548cd3468c73c82388beb149c2fa407f85f601fc16445d98f6e07f220ac4150f9114ee60c8fff11e50bfe2c982fe8997014c0df83bc87cb1bec55743a38086176213ecb4706022bb2071c27d037a06bc071427d85f21a9c15c80f92275038e17c827d22760aca070c0e316150226044892b0a4e24ba044c52b0a5e2ab2037c0190112132c070806f074602240eb80e100de0e8c454806f011203841d183e50a56256c0c2894487cb2ee40c28b348113038403783a300a602241f2850b837e113e1de84790b0243121f2c0e100de142c1d1c01906270bdc3f981b7050639e4100c20104810bfe2ca8597152d022607085190032113c044806f0a1612441a287ef072e03dc440413d8a6214a44d4408981c204f428c8088827b1c0407088a880df0c4c09e80e100de27dc28a89f505fe3d2c1a2853b0d090bfe18990c700df0c4c00c85b301be04f407082ff00de0c4c4e542ff8626075c1f283a30b260bfa1d1c31301c2247a189c13d01c216cc28d8519074628cc15b851b0a3228cc037851906250e8e28c851b01c216cc33483a3056e31ac28c851b003216cc15b8aab0b2e16e4369864910b2146428d801914e22aaa227c44f12ca14a44b88b4104122b9a334c13d07460384334806f80de1a16141807d1e9606ec44782408cd3146428d80191556104c47845ab8bca0fa41a28f3f1faa3a9a1d1c50b01c214641d1859701120bfe09e83450fde039c17f43a38a320e8a285c5190a36038440741e585f61a1209ec13d0a16079229dc5b313ee145415b89f483cb079409e821f003216ac53b8b9f0f821f0c5d1853b165116ae0f2813d01c200642d988af0a2a0a0c46e807d0b5504f60f285190a36038409e82fb0d4619a43468a328d470bec28c851b182e1a3614181bb0d0b0d54120807f02ad19a62d982b705f6146428d80e100322aac63585970b721b4c3248f7d203e14a407381a3004a2fca09ec1e501c200642d9813d00fa0a0c2d5c1bb1fae39e48d14231866a08c21d1c019089d07960f290c703ca0e8c285c019099716cc06fc2b701bd11d653f852b12410e8e0f283a31ad6410c07886cc8747006453b8fff10d1079607081e510ba0e8a227cab10a5624b21d1c5190a36203a0f2c51901c20794189c1770a56245a0f2c0e10a3200640f284751ad507965478fff10e904f628c851b0d45038607080cd027a272a0dac1b51cf90386265813d01c2232c0ebc1d712aa14a44b041d78a5614c45c9413d83ca0334070858b03ca04f424585e50a3600642d9830f0f060a0c2aa855b0a660fbc0fd81d7193e0bac74380ad155e27ec71c84130745075e070848b0bca006418782830aaa07ec2d981d683f7054c3f9900f0059075e0ed82eb1002075c0fd413d83ca03340f2813d036e0c4a202c58b15350c4e0f2813d05ee1aea100c09303f9076e1758093040504f62d9813d08bd03160629006827b146c0f282830b660064070813d07fa16ac18787830b160bac2fa8d4503b6165c8a185b9047a1b4404986510402072485882c30522142a0f2c0e1089e35940f281bf07e2343c00c85b3056e179422884050a8e0c3c17e914f05b507962278d65037e16cc22782b701c2117c00c830f09b21a346b281a307e20d648a78313051207944b443cd89b21a341e6444f8a36113c00c89b30b2e16e436e860d0e8e436c2f2852121ee14cc3e2444f8a3613f400c85f50b2e1bec2dc86d31f3e113c10ac185042917d65358185154508565b782151615113e4a78b7b01ba2b12209c59722e50e8e47b8887060e3a1a154cd1703d5038622780cd01c10a8632386511d8503862278d65037e113c6b280e1034600648158fd114c629344928639152503862278d0301c107967738f9317e903862279077107217942d982b71aca068c687833300320aa4334853301c21ca41508fd102ee104c2fa852b121d03866b28d0f009613642d58357220e038434281e50746155a334c2a11fa205dc481866913aa082448d48398b66113c15b80191aca068c687833310721ca420285330542240c209c4131fa20fd451049038a423f4481b483b8a5605da41cc5b3056e0bf41878d650346343c19984d90b1216ac1ac919f138a35dc342830d090e0aa2366cb9f0a56255a202c47d0aa50f367e88bf485530a841548fd102ed0aa62958fd11236244c4888905079a20e2150c2a914b205dc1508876855314ac48e890310760a8614682a881c3162402985c1080a102c6bb82a10d0a0384366453b860a148429d8f109107179479f444f889e2af237dcb7f18e6269c58c820984121bea29dc53b1105113e22784cb027a24ce0db86bb85061fcc12080930d75220e73f86dd0c1a14841e190f710fb05947b2444f889e24cc4fd8883003221f455748838032146c541887d8b2e0a2c67f444f899621f4441897d1dce1b4c32486d10ca2283c2c7844e92fb220c141897d13c6148429985550bca06144f949ed8c924372441c0190b222704546888314a921f6265851b1dce1b4c36886490ca227b443e89ef1652163e2c78eda90fb27b42d9828310fa148429985550bca118243ec87d12fb03bc4be49ed8a36006456549d78a4e15024e5c5b30032037a265c4cb1396) (ReplayFast.packedGroup 6 0xbfc0d182ce85ff09641cb8a43068a0724282870a85b704143a88e24859f407c2df41db838a01cc2d981bb019a076a147c85d038909d60dd80cd02e2076e01881e2838b076c0e2812f0a4e22d429589a10a42269a12dc8eb1461071603785970b6a1b4c32481db038a437448a41db8492149c12d8e7f0da619240e2840f04ea347476d81da84eb071403785b305d6103c6a58d4d1c72118212dc1c50b2e01bc29385b50db217ac12d812f16f213548268b7e84b701bc2cb85b50da6192486e89e283c70a0c33441c5838a078c0978f710a4e305c2908c1c83c7071412d824903c601ca12dc8b5049304bc18942098a522b920e2c1c5208e071403988b503c7149c228885f041206144cc41c580de165c2da86d30c9207142938a0f1db6039c68e86012001076e0bd885a838b01bc03981c50a4e00c42d981cd03463db40c284511451071603785970b6a1b4c32481c500e600c42d981cd8506076c12041c58346149c34689e280e701cc55e4183a0c227020b8cd09089d04d612d81e281d343141de40598b1a016206fc17b0e5101ce2d585b301be01cc2d580e90b6604d40e28249056e022426a82ff00de16d47fa90ff02e2140c29a8a7282e3087c26a84930da21a4436c85eb0da6192477786c722a60a3c51a8a051dea141c29b81cd0c623de4333864302e23bfc0c18274849307142d980e9026a16ac0398177056e1dec17f806f0b6a1b4c32486b30fb63204556852d150e01fc1418355034606b415584f11cfa0f820e2c0e90b5601cc42e81c4826b16ac2d981350f8602220e2caab0a4e2ac2074c5b30b56037c2d5807305fe01bc2da86d101d20b3c0e282db059e135417f850300de3ff426a82ff0b6a124c87f8868838b04d42938b7909aa140c29a8b7e81d316ac2d982b7049210dc07484d5038a16ac249807305fe01bc2da86d10ca21b642f486d30c921bdc29386fb1db621a4199812706dd1bee49389d08def149c31642498b5601cc12480fd21fe4662316c52b130d03a621b81c50b5601cc17f85b30c5a0adc03785b50da21bec29383a101d228ca316c1350a4e219221bc1c50b5601cc17f806f0b6a16cc31682b70da2194461a8927162904d60df813485b70e844f280e916b90b3e17f806f0b6a1b44348865122062d7c21b8b80838b16ac17d807305fe01bc2da86d10b1616cc37b87c305d60a0c15b82db14fa1a4432885b3022610d40e283f9059e320c22f42db8da6192480f81a305b6117a37dc52718651bde2d582fb00e60bfc03785b50da619242d982830f860bac0bb901f034608e41208e7912151a261a283968b571c3c34485b3011242842d5845e8d131c3c344807305fe01bc2da86d30c921bec37b874708261d8629589068e8f05ec37d46f782ee1d1c3b08fd11ad6068c0738dd70a621bda37dc5b308be1c3c37d904290d31b4c32486d11dde4142074cfd101d235aa42cc52920151a2642c81bf00e6254c23c4087991e1a2404346fb8e1e216437d85ab20491bee03982ff00de16d436886910ca221a437d8b5f220610de0e28437086a158c28185d717111bee03986fa90e345a44a04087810e375a434cc3b1702249c58d48598e1e02243878859206a05ec819485f8a5624f242cc70f00e622d437dc2ff00de16d40bd86d10ca21bea387c0730b660a0c387807d0376090418981da8e1f16cc387845e8e531ca4433470f90b20a0c03982ff0b66043c387886910e2217c29485e505fe40747fb8a571496293c2b283e9204e281242fc5e51382270c4dd84d30a5a281442f89b690e3149c439486982ee21dc80e8a588e1f216403982ff00de16d436886510e1e21a4209817b1e250b6e12082db012602b2434c52711aa226449388868e1f01bc2da86d10ca205dc3878d6a90bf0fa481348598b661f0e22f81fb836e0a0c17b82410bca122c16d830f005a07ec7ad470b914614a45a046f7882622fa14cc583053116ae3e185aa8d9b0b8c37b402585f600922b7c5e50e1510c62cd8430829315bc52841358d9a052409a484787d23a9a41cc5c513f11b8626d86e08eb701843ad480f8802284a119c07d0465094e2d1919282c702ec0b1400f84a6003a400d005221d1f0e344885e8c5b01bc2dd86d10ca214bc3e1895080e701cc2c5812f0b660bac0378d4d08be38e415b862c8fb72ab4297892e8f93405c7e840e9806a1944145893701d11f0e497898b124e25023a8c52b0ea101ce0398abc8f832cfc29384418f8205ec7e284408f8322640c288e68e53061443845bf8b7e213a039c5b308be04bc39485b305d601bc24580731a9a17943dbc2fd138901ce3948073011235ac075884680e704bc3948915025e1ca42d982eb00de05dc2dd87610da6232c6b282590c92068c0468747203e37cc43b8073150d1d86037903b0b751d1e84688488e5316cc22f812f0b660bac14185e50ab615541f7850f21f91c3e07586fb91b2227449388888d9b052468646bb803a02040248fc2842b23fc0bd8b88825f04bc17b8932825f340c09782148807160c201840121d60ad2316c30f00de1dfc72e4215842a17944b9810d19da3cfc26bc5470025085627e88b50112085429383fb8a5e0f960c2899c842b08541f242998532112c131913a858f0c1c3b041c58226464209bc3330e1d03a607486510226338c163818b04a604dc316801509ae))) (q (q (ReplayFast.packedGroup 6 0x1a4033877919661c6a08eccf31ca5022e045804900ea0abc14c82f90b9a04740e2c429059d047683b881700b604d2045c07505f2022c25582af0532173440b86330269022e03a82af0532171c2e6858d01fe022c22b84510b62205c521805b026a10840cc408b80e601d42e682af102e03fc07b839705320c3c2e3858d1486016c09a808b08a604740e2408b861e1de422f808b19810a6603a85cd05320bdc68180c6855b100c1c74149866e0ce459d817b116d038e0718307060a2aea071ca4b0606298203ac0750292163407182ad061a15c42be8eed056603f422e42ad855a06fc0db897281c701d40a4858d00e611543bc830f0bca0ac41868ced07d206f401681cf01c60e1404986c48563052422a82ad037e043c039877908a20c3c1a681191cb10ab603a81490b1a0ac42be8c8282930ab43cb87f302920c4a156c075055a0adc06342ad9dda140c2bb90d6853744ac592424d8a4e315211ccb1316ee0c0455441ff83fe1c1a101c01d005201b4205872483ff0c5c1839123157d07ee28c851b182d07b6358852d0a5e259a0a0d1c10471046608c8141183504d6101813503fd051e3ef872a82830cd419c8bf682330cdc19c8bd8818f01cc0c440b788560dfc1d29057100902360be817b16e901d603a808d08fe031c0648140811b04643818119011a005c00f80b7020504660a382b30536046469b4147828e01d42f1829908aa16a434b830f038b093418784f0837b170435a4147828e0c3c0d780730ef233020d7c44708b9051e03a81fb00ea122c05b82b907c206fc0e28972816f10a403a845708a2122c18785e500e61de405b81cf138902de03a83e512e501d603a809d239211fc04680b71972029425d8cc11b461dc43c8878f0f45023665c8d3680eb142c281840f035e06fc0de82ff00ea203c4b94075881e06bc0de82ff004e10a42138147011a021403a83ed1d720eb20a3c40f055a06bc0de82ff037e163429b8077028e07b4290840708be3bb42d29194880f009c187840709e313c466041ed804e04620a3c30f039e42b40f6814701ad14de2138429081e06fc29b44f189e21292207c2b90852109c1cb840f08fe024c0648536881f0ac415c8429072e15f4213858d081e14dc84082028a6f0ed44b94521861e09361268cc08a1706dc896847f0126141606382408a07116c23085a71dd913c620a85170f0501d61c4848700ea00aa26acfad189d12966d281251c7d11fe64f805b00760ae2227cfd318cd112e3828e36886f119c6da439b824e35e21cac3950736389a20dc7730759103e2a8820287f704846ca43e586f61a9217fd13b05fd0f86430838e879b12441d943a5874a3faa1dec027003a040a1ddc1e7213d0c5661b8c4d094631d20e2c429067e071217fc44b05650b6e0538314859f01243bb802702050a662d282e907010a3e63e91351a3109d63528ead11c908062ca907483c70a0c0ee8200828b2bdc0a28206826f339470580e7026d02a6284882b235602a20edc0cd0d09055e03f8156839b40047ff8fdc838b0a6415941838b82120c43140df861e3512039c1c501be29bc0e68183038a037c3bd850b038a037c0c185b300e6076c52c9077043624bc03785bb0da6192417581771ca208a441b41db806206ec066831303c5060e0e280df155a02240e280df14de060c0e6c17b10ed060e14181c501be060c0db83552115060e0398031038a037c53785b302ee060c55381cd08a2423c0d190691521060e55a863b14b1037e0c180df03b609240e28858849317941f48ced094a220c0868fb9050e268a0edc2490b6601cc0188183038a01bc2dd86d30c92076c0e64215837e021c23040df838a060c39480df0775076e0d181bb0a4e21cc84a89c0830707140c181db042a06fc23c85810e4203a210ac1c50112076e12481838b660adc0c181c50111060e0e280730b6609d40ed84510a4e060c54641db8b6609d42fa41c580de165c0e285b50dba183436886511d061b4c0ed828f059e0b6c1de82ff079a3a841998215113621c4148830102420b121e6c06f0b2e16d436e860d0da23a0c4b982158bca0fa42a28214877b01cc22882ff838a2cfc16dc5b3056e07140ed828f059e0b6c17c858d00de25cc186830f08fe357216dc3fb15a90b3e14781db00de165c0e285b50da619ac4a882cf113a0b6c5a980ed08360ccc2978ea116f50b6e0ed81c512a20a3c45a81bf072e0d148b042cf851e07140ed87b50a1622d2147c1db00de165c0e285b50dba18343698f9f0c9201cc0bb828b054a0a3c16782db10fe437457a42dba1ba2602167c45107ca21fc0c28b0e851f05dc76d80e712a243748108b5316f632748b041db849201cc018806f0b2e07142da86d30c9216cc0bb901f034607320e2c597051e076c0e281bf072e0ccc0978313059e0b6c2d9852b0a520bfc454846085ff2f5c46780ed10810b6e0df80870a5614a40bd8840859f0a3c0ed81c5037e0e5c199812f0626165c167806f0b6a1b4c295866b1292463c41e42cf825e0c4c0df80870a5645ba0edc28f03b601bc2d982eb038a0b3c6b281a3079a0b6a167c28f03b60b3c2d982eb00e601bc16d8451114614844b442cf83b601bc2cb85b50da619240e282cf1aca068c80f8760859f16cc175806f038a0a3c0ed85970b6a1b642f586d300e60b6c324845112d2) (ReplayFast.packedGroup 6 0x139404e8107820e14244b9409d8afe124c4a1838f09be13941a884e500ff01fc4b9407b80e6124c27285b300f615fc04e8eb102d3250c8cc409d8b661394039807b013a071c0b482fb049d071e2bf8c7f09c216040ee80211a7a071c0418ed903fa0a1c22f84d70219071e24981c705c60a1e1ac8012838f31fc0ee8021110607f422f81c7022e0bec1bf91ac813b15fc63f84930352024c02d80a3050e250c065855a80f70774249858b03c201ec2898347067e0f5413c809d225e0c448cf409d80420274051810700b6153a03dc27918fe0ca403d8154865331fc2498eb10b1644bc19486a5148d0dc61b8854d18710ece0028e9b0aa50eb60968cf8874b0c3c01643a3942e0d6a1b8c54d09a9001e187802d06e2001a1cdc36106be0284524411d8d1204721c4cdd702390e1624584cc870700642fc437f9a9e3a2c11e40e5853e0392193c53502ed0c5e2d68d0f03ba0d02189c8fd01e2308a186cd491a0a0ccc1b8846a85ff0bec79d411b911a3b2c08d425d84ba203a17cc49301f621548cc42f7867227f2176c1a713350ba62f9841685c70dec4e983b2828306740a042cf808e071a072c40901c906b63248f9f057105ce0d681b90e2e05ca03dc05b019201ea15cc2070ebe45c2158c4d1140909d602386710201097e01081c504ea073450182b1039a071413a8019117a097c57242b1839a071413a88bd1406104c54241cd8042071413a852900e62c540e680191fce30d4479828d0b2a03ac782428f8da619247cf8144839b008414781cd04ea071429488f308a2060462e41cd84ea07140e68fe6851f00840e2827513c62264075841314d6006469f8ac4827b04f47c3428583ba138a13ac02104ea14b416b42758a5a01cc00c8eb50da619247cf852702ee2d0c45f814515d109ce07882ab09de3ba212fc0eb1a7d0926329864909d6407a0e1c4e50571068627081a082e3070c0b84179804205e211ac021234507360e6853a83f345dc69141c59aca04720dfc2830bb1055e1698156823b217408e413d808206fa08ec13d023a008403789e70b6a1b4c32481c515da282489488c2838b279c429852911fe4074591413d83b60084037811d13ce071484284790b6a1b4434886d90bd61b4c7cf813d090a42f409481f922c904f609e8249046904f609e85290a62262c8928992849314ac8278970846b2fec5f3912517c104760ed81c508a204748424223828a231a0fcc30303f21e1c2fc851d02ed08561fc9152838b076c010806f17ae2fd40ea81c50a5640520fdc34b06860a3a0d0c29d034107a60108bf483ab03c46708f7b0b6907168118848837f05041dc809f043906f62f281bc836f150c30b407980f205620a3c327018d04be2e590bc823b06145f6410395d60dd458340f9968a2e1c1ba8b6a818f064c35740878b46021a021c0430469021e2fd8ec8809313e44934045808a3e1a010c0212062031a010c02100920be4063825f05da0622024c087018e0b8c12f80490492140a043c0c70092021c12f80f8810f06fc04340ffa00607f207cc0210311036e349843480eb07a40e2805a8093036c03a903101b601d412f804881ef046414240e98fc631d206dc2e3018d01661118d308093008480940238cee0c9c27140218042097c0394021825e008401181bf00e60b8c04382970d4e22a4281402380423a8401081bf00e60b8c6498049052e1a9c011810301a61ccc89b4023804206fc03982e31926012407b8479028e31f2010c12f00e6006414b80e912e6085402c80db0042008c05284e3114a346206dd189092216bc14b858d01f203fc07b811d00ee036c0db833f0766055469241b78d9a00aa08ec0f901ee03fc24891890b5e0a5c0db8029067e04741da83a30d29071679c82d8836f16bc14b802b21f207542e6846d05b103e640782b080b301cc10a8973003203a416781b70832016407c81fb00b605520dbcced091a0fa414b858d04e607141de84ab036e09d2167c0e90a0509ce2d782970b1a3bcc15885c71a4a09ca158c58d1de6324c2e387d521d508564b98abd230601cc0749189115108066398c6f040230e208ec58d01fe03dc08e41fb850e0b3a0dbc38909c60f7a08ec5d30b8e0474271802b0b0a108c758411d867e348c1e680db0d9d03a61718072818f03a40638d03062503a603a82e9018e06fc039877908f2160483b8d03061e086c07481b71152404a074c1bf01d243142658067023a1cea0dbc07505d201cc809807505d20854063c0c700ea0ba40fd40c785620c3c03a82e90b1a01cc06381b705ee0a0c1208093039e0c347fd42b180ea0ba4039844f030a0ac2063c07505d2031a158c07505d20ac211cc2390e3e1d8a159d0df16c9023604682b3030a23b2167d1390add0ae67fc8fe2856b3fe463842b3811a227a158c07307050ab61eb84be82930e6c1fd8d8c811732948ca855280eb01d404582ad02920c3c17b85cd20061dfc88f42ad837e11e42c082b483f701cc3bc41499d42022c03a82f70ba617340a48eed0b4e15d42bb838f056a430c3bf823103f50a667b0888283f70c3c0fd4231993e07cc27d41fb823e112a0a4c07505f20bdc14c82ad0a06174c0a483e908350526087877f061e052472c81ed823207ec28c823082931dfc1878e67021e05240f6833510250ab60458075061e0be42e982ad00e6)) (q (ReplayFast.packedGroup 6 0x21604e8483010a030c05783a7096632c42f28013201103e60d48c9f072d02be7ca80ae81870ffc64a40af813a120c04290b71fd6363a04ec09d010a02bc22b8930815f027422a85e50115027604281070bca030c04e8d15015e0084266848b050203e42948a0717d2040c5ec40f9850205dc62a80f9184502be04280210bca02742a9855b015e030c68a8107099a122c140810504620ab45ca40af8722424c05742ad9c5e38b41b58d86813b0adc04e410381e6040a07cc0f316410276083808501f2021404e8107004208c415682af08a204141408d86855b0214010809d024e049415682af88ba0fc474a42ad88a204142238e0881f30ab40bd80f8855b23f447183751181041e04281c503760adc118806f02aa0084083896b0209041e01082b70bca02140e2823100de05543db85890bca174c24584c903e2041c7124299a2a211e2118c0c3010a17941188479072e136c01f81a9070a0d3a083c0210dcd030e04285e5098e154c1eb80c308a224c47df40c38bca131c1568552815705dc29a8a44810b23941f485e5010a115480d8fb907ae103c2a54085856e02ac6b283e90bca041c061843506920212083c0ab0bca0fa44728d65091a0ec41e78fbe8157239424b83e919da12342c485e5089e171c14c83b1108e4424191832f01560f3c279804b0846220c7558fbf04da08b479c912f05fa01cc3bc82af1966041a227c8e507d216242f281bd22123d842ad44358bca08b2211c48309621332061c0c322bd106e07680eb137101fe049807e871b3f641c6441982521e1a209c04101aa0534080440f89b21b2c762440b8afe13cc1c7413787ee04da1ddd061183908fe24a82fb01060eec11f41c7881e1784205897b038e303c0668f26838f102c4bd82830ab6103c205897b0ac20f2c205897b081e158411981c71819103e609807308132bc42048b4d1822304c00c8c151f321474206c3030705102e2958c10881300845064223924e333c6ba41c7982a00845068b4d038e40c42b082231515071e0108a0d169a16643f487eb1826071c57842238a663e84374852d0c923e7c5e88af114e2088a203c3050c5d100e246848f04bd0fee2b4854087db111c84e41638c56058c31f43e188c63a5a1efc02102010a8614582a11db50f360898866878b111c10543bd99aa334c2ea43bb82b608147db43b985f63ad418186d30dba3e7c3068b1f063209b409486a91a150eb652d8d3e871b06ec0e2438b86aa1e64685437d8b4a45fa116cfd9096d04b60968b1c82a7180407382070c8e19247b7866d138e19fa096cc7906fa2e0c1c6812d106e4454324866d02a60e2c631412d85460eec0969101056e31b2096cb83060608b433f8f9f0cda054c0968c62845b068c116438d97060c0c18c87cf0cda068c7cf867f045b081411489ab071a08fc1dd415397063e9c0c088f9075a44541168152875b2e0c7d3822502a726ac17d815307190e2e112812d135507b6181808302a619b43248f9f040e3e6c8b841539f4e09b458f835502522ada096c12d17062c741818c78825b17940a98c1f025a0a0c58e855907d200845fe8a3d1e520ef447c848f12be0e2a096cf190259054e0968f190b160a0c7948e39077504b62f283b903da23e41e28c1f09162c740968a3d0306054c1d68c50825b2c7447c8533025a191c894412d9d063dbc8b88129025a314475984970bbe31e21e2c1ed11f2008451e8b1d077b03c485986470c9a3dbc2f99171025204b46288d391dee30f21d6c9b1075907b615b8bc90ada162c1418d5b0a3e0d340f68d5087772e0c0bd88f887730a0c2f2855907d20e361c68bfc876b1a2c25a438d8a5231da1c5c52d18d90df60108a3c815f0f44690838b1d8a00a400e80ae85bf127416f8a1e86a700840bb432993ca061451542a9883e0d4a143c463097102f605e83d7099909e68b18efe84e742a4039419b8336081a127c59d0586446c77141f3860e2b220e4c4d90b4a0eea0a2c66b0c9209ca06ec14516562eb456980dd0de60a3418181c91b06176c0d186e90dde3e7c306810b22423e9c453820504da088443c8958839303745d385351751071e18185151f3214bc2fc837d1dfe02ec0b2896e828b00844f840dd81ba3cb45d240dd862e13647a38a79028a2eb42ce8ba90a66256456980dd060e3c820a2c02113e205145d5806f038e3cb45d290a91eda29e20e3cba9034635940e34145975205140e3c527174905165d68b2b0b4a00844f884d9019a42a4289895914f207241458ec30ca6192480f81a3034e35945d2410b8c12182c0a240b78b6e3ad42c98bca80db3e547528f95013a01b437f855680db093c05b81c71c9a3e5403682a9049e02dc08586bd03e607c469b424f9f2a027423c8397038a1374690838d2036321c05082b70d923e1c809412f8ae616048be90a4816f02dc1278478816f3e542bf90b7025e02da127c24f1f2a1bfa127cf95013a01b42a9838d0b960f3c215840d03d5071e04e806d0bca156c2a983d10025041e44588db1202180c44f409d9fd60f1484b407f82ba056406a897680f701cc2d6807a808b012c022407b80f601cc27285b303ba02740f0851307aa041c03f81c7233203ec1278a471fbe162c6b789da849f07842c58d71225d071e13c807280ff01ec272807f06420d42083c07b00421394083409d8042) (ReplayFast.packedGroup 6 0xa40f8803d0b86006c00c812d0aaa0e2c01b403d8052124c2d78047000a00c4010869f02e6162c1954023800a04bc1fe858b0b5e011c01180151a320cb40634037856a145c5ca4023807a02b200dcd4d03ea055200ac0050372005400d80230053114409787c0804703d4300401b803600c400a8491008e162c20280a30aa2336a00ac3fd008e162c00d88090b5e0014097803106a200541c78023131a3fb41ef4023825e114407a87c0802b124c2e58005002a010c0624015806200141fe80470b16006c40481dd0b5e064c01181f119b6468400a802a8047011c0ee85af00620dfc16c401b800a170475c80470b5e111c16e809a800b001401881e2802b16bc08b848105c1001600283fd002a098c14d4015800a0ff400d838f0b8a005200dc12f006219dc0228100802b001409780470b5e00c41fe858b1a32008c8cc832b02810016020812f008e16bc1fe858b000a346400a801b03320a1200dc01b0b5e011c17080051a320054018812f07fa162c21385d50052067401b402983c6138a00ac047000a006c01885af0b1600a421385d5002a0b8424080379d1606d200ac58b000a109c01885d51f6a0a0c0da4005803600c41628429057610b41308373042200dc027800500520c6c7c38f8f1df2074469480d10c2200540c5818d04ce3ed413b4005810217040028eb91efe0ddc16a4081842202b42e082bb085a13f475c802d059a3e0c133837703a2062c16a824709e9006e01882eb010217042e2810100361aec09e408185d6045c2d7803107fa162c0408491088606fc1ef4081810204f20dfc4910d7504be0df81bb0062335c097811703f60e5a097c047037e346426e812f090220fa097c031008e06fc68c81bb1e960d2c162812f0bb106fe2bc8f468283138c063808180360502023c58101023d3c22981bf01ce0a7c14e82970062011c34f849301f600ac17e81a306ae0c1c21f8d10860f3a2459e830700323fea183cffb1e063f6a17ec1bf008e0bae07d829b8062040614182c50bb1011e0df8297053e0a74080847b008e097c7fd41bf8102114414e803107fa46646c8838f0b9606fc0dc82eb237e0316062855a837f3e1c04981be81030a7c17e806701020a74190802a815704b414d8f5d01550bf6228829d01020a5c01884291f0e0bf464e880f226a10ec66d42fd80620a747c382eb85060642040c29d00620112023c03107fa020413180471f0d06460c8823c85932cdc0c28bba8083010401882c8858b024c282805a855f081c76d891c855b106c43680ef10950aa62938c3a84f3008450e425b810a224212cc20701c1093e01080d881870ffc3ce83a907b9021e34e80c308d2021a119c96d02fa0f32118c5e11fc9083e19c90ce83d7008417541e78a663dca0f2cee901ce00940d191b683b700642db41d7803216ea0eac28311050736293810e839316542da86db0c0a426c24e881f0a7e14f487784c483671b9476d4079864a0aa203ac2fb00f100f601e807482f314440bc418f9fb2147a054c2fb0151059e1e5876c823b021408740b7823a043c81882b700fa059c6878397034602dc0c78962816f01bc05b86d30c9220dc56d852b1269063e818899082cf40c415b807d010a075c1a2903108c101f683b81bb1e9620fc03e82831f0e465c3e3411d821e11d47a38579023a01cc54041578bc206ec11681cc821f043c56c413780323ad2087c137021e26b45988bc5060e167414687cb02ae176c77e83c30366191c32486511ede19b416282c31cf645647d38167031e091c112851d0dc506ce0878157178a3bf486e8b9b08a603742518ac71761055e5e282bb03661ba437786491f3e18343468e7b1f4e068c43f8156836722b40bd8b30821f2f145e1810f00323e5c0d980eb115906ce5988bc51786164408780190b6e1b7430686d31f3e44440d183031f323e9c13c8157840a09b443c895c826f00844fa411d8bc212dc0dd822d02ad041e0d98561232e20fa072c66b0d3604da06cc1771ec6036451580cd01c9036608380d9003240c451740d994622784070811d137e20347d086eb0c361ba47cf80d9025239ec18285a101ca087c67184072296286405d81cb0c6a00c458f820f0a52280208ec0e1101a27844df8a31060a168408380e50ea61d5429e853f09fe093c10f914b0c3605943378f651f4d041e0838a2f00e613f40838a2f147e1b7430686d11d0628c44f080e5043e1d4c3aa825b07063c1c18c853d0a7e21f2083c5e101ca1584141855b079608cc79240f9819203e2072c83b12250386070810701ca071c01089cf01de3cf41998f4b0391041e08e81a3020e072649d852b161d041e07080e5020d04760ed80e5038e221407881a3023a2c442f080e5038e03841cb833319be40b4889411d81ca071c010806f03aa273a072c1c91622038456b8021139e03945298597023a2c3428c85b50da619247f790790711047601087c9139d039607080e511960384066884c81cb072422f80e1161a072458880190b2616d43698649023a068c01089cf0556039c3f78ae3054a159c3c883f103d641dc12c869b01ca2c3c0948e8d01d62c0432788848393038422981c883b700844e741c98bc20fc40458d07039235920e6c1db020f0a0c0f241038c32213a061ce771d9102be1c981cc813b13642d284791a1e17841a081e71a0d)))) (q (q (ReplayFast.packedGroup 6 0x17602f8c2b00ba302c0108a27206204c4550405d96da115c02e405f88aa2db402ec185188d011e0778f1e808b14b45f54043887a4242020c449023d00fe22383ed004e46ec165403d81ce08fa016c0e5061a1aac622400b8016149c01686d3007d00b60108f9f0081002e005802d00e6010c0308063106a04dc3698f9f0079010e005806f00861ae436a85ba808701141d080470086002c03984d91aca0784005806f00ca018c798806d1ca9011e0058073008a0e842d9805d00c20194031805f099e15742b1856503b61b4c3248f9f0d3601a42c482b71aca011c0d182990dc211c489782f5054a01d419e874080eb00843a74069805a018c41491210f25017e0058073008a0e8403280630a4a14cc02f882900d21b4c09b4069805a01840318f9f0f0e1e4a02fc27300150116016806500c63d64414852b0a52021439e87e510423f640c0871c808714a43ec404182ee3b5c3cd402d807e00b4369403f801600de03785ba805b3e7c0108042801700dc0108743001600b401f86210c9633dc818876e807f00dc010874300be002c0758061029500de0bd800a801f196c7d3400b80160104007800b0e3a05ec3de400f806e003c01f817b0f55010e3a18ed70f01003e01f802d001e010c0348085008901a60308065100e1b7c23987f108a21fe2022c06100ca149c40186df08ae1fb2021c02d0016018402f86a10c0e182c04280430a4e052c22b80211a39010e03080630f6600f63c3879a806f003c005806100ca05f438e870908de1a84305803c801f003c3d0800b001e1c74007802d008a00dc22b8820806f003c030805f0fea010c33185ef0fae00da021c00f0085011600781810f79010e76b803780421d9a007c03f001e05ec3d9400f805a018403180370086178402287810e860bcc8ce918d001d011603080630f0e1d04294815f0f09010e01b8ed70086149c3c94043806e3b5c3c0803f010a06040704037807e00b4030806500be018c33086630bda17bc2938f59074201a401b87d7008a1e24021879280d346943d681810306204201bc00b0e8600dc3ac808501b10116016806100be1f5c02287ad0fda060422b8810808b01840318d6503463d7201fc00b00c2019403186f90e2a00f433085ed0a4e3d6438683a11aca46940d18f5d0de900f6005806100c61be43c386fc805b002c38c87b9007a060440e400b80161e7c00580210eca00b439c804501ce18043f08529106100b601f800b80ea002a006c0ef038d002e005800d0e5e0614393400d801a14ac0c287b2801f1dbc181876a801b14ac40c400b814600b4034805f00ca018c6f6800b1bea3ce440a400b80ca01a402f802d001a37fc05582ff0eb63cbc6ec809b1bf6002c04c8095012e02042eb842d0f7a1e843f28301022a14a40db400d81460bfc016806900ca017c78c8df5001a10b4032805f0eb63cbc6ec800f06ba009c744400f811e0264032805f09fa143c0078dea801b00b402f806500d21d6c78c8df501460bfc7978dd9013637ec10f86cb1bf232940068d0f06e1003602f806500c637b4006809709fa143c6f58dfd057a13b40e98de91ef208bc321812b1bdd02ae032806900be00b465782fb2171028e17f802d00d21d6c032805f00c637b405380b880d301a402f802d00c632a417f82fb21723aea034c2ff1f16353c034809b05fe00b4030806500be37946f38de10102175c22987bd0f42202c3fa83010dbe1df4350860b1bbe3b5c17287668103175c04088210932202a04dc2ff07a612ea040c7a70ff60c0c3c5402d85f63cec0168ef90bc20b4c041806100ca02043d0880b0fca1fd436f86a10a5a182c4148ed702e21d9a040c2fb1e7600b477c85e105a6020c04d80810d0e028c3e98529100d028e030806508de126c35085fd0c161bb40c287810f4a3b5c51d83f70e860edc3b7409b80c2019403187ab0ffe03840e38ed50f0d00b62f0802c810301840318f6f01021ea440587870f1902067b7869900c20194031846f08e232143d0402d82a20bec2c3802d0ba901d603a82fb005a2092034cfbb1d1100b6032805f00c6170477c802d195201a4657402d9df20c742e080831f9a120410e802d014e1c9203ac0210bc6115c22a807501021d2a03ac075010a09143ac407581de0114391808500e902063d287e70f123b5c32f861b124e40b43ba407581de14bc022879280d33eec786404793623be201ec03d010a209a022cc8d1dad010e229809c80831bc42958714807f14ac418403d8a4e20c201bc1810de900a612c80d8802b001400a40238052008c249803102b6020c229800500e600f47fd4029800a0c3c21484510062124c01183fd05f200ac01480fd08a600142c581eb00e61de472c8d9d05920d9c72d80750cf60f1c222843f0eba201488c402b80b603040ac402988a600140f580730ef2037a011c28300520534018824101ea008c11e8005006e17840f585c303461b5c07d80f500d200ac07e81290b1601cc1029177232e1de487480ab1cbd00de78682d2805300143608029000a01cc2298779007a180401b403d88a60ada01bc005061e114c0f583fd23320d4401f844a8053114c03983fd2332203c1a18ffa80473ef4120401580e63fea002c029002a001409780470b5e0ff42c5802303e200dc0a385c310720ea47c8403780460014229812f002a) (q (ReplayFast.packedGroup 6 0xaec2c8805f02862da47d3840d1a8602ec0b2826d04960f0c04c820510f2068c41b802101890266181912105e6159414a82930266187c30e85690132141c2a040c5817200e400c805f1446277c1dc89fe817300e41c6805e816f3ad436e860d0da23a0c3698f9f15ee3e646a18fa7081a05ac12880bb07861ec205ac03900be01bc6258eb51f2e444436980e703463e7c11f9062815f08a48ce40aba222459201cc03900be09346268fd9132901b619c800a80d71b7430686d31f3e3e9c3a6912080bf017c005406981162a7a02fc05f00d201ac0bd8b6a80d7017c035817b00da02145b3406b8362017c03580eb0a363d9c0bd8ac080d7017c010817b13bd017e034802110ae238c0d885b90da619ac055805f00d623147e48cfd0346159c20b83391aca237a02fc06d08a202ac03488e30042215c039831711be14bc422806d0362084c14181a31106017a055c0690156234c47188e100da02bc46f852f0a5a0ac442281e7117102be042806c815702ac228806c815701a4471802110ae01ac7be88c480d301b422a806908ae02bc0bd88c5015604c4818886e815f01b422a806908ae02ac06881312062299a034c06916b102ae01089df02f6215a036c06d0abe05ec03640958176025a036c06d112901ae07580ef1189014e0458c28809b0f0416b8bf8807f0aec039402f804228e200fc5e70ad202ac05c80510581005e05d8165012d004e04a802f003e005c00985cf0ba217242c3858b0b1a07d4049807f050200fc0f780ff0026174412085cf0b1217242c383bd19763314665801109da08ac4d2402f80de013401784970a663a7400b85cf0ba2162c2c6807f0739013600f80170026173c2e8858b0b1a024c0fa807f015e00fc6628011197607bc65f8247006500fe2c5858d020900be707801f002e173c2e885c9099a03240fa813711ca097a00fce0f0b12161c2c5801f07d2002c6a5834d1a8e01bc08c4017802e161c2c5801f087e131c22c40178b16162400b8587003e014c1a64017803e01ac00b802f009a002c1b480130ad617242aa803f024a33aa026c5870b160134029c3e908c101362c3858b08c201341df8fdf1ac101361f383ef002634ec02680b51ad2359c02980c50caa354205ac0130b92422200bc02f024a005c6734095802617242aa406b805e007c2c4858b0016383c1f4834d1a8e0da46a5402f803e16242c3858b1c1e0fa41a68c9101ee01bc64d401f802646e200bc5870b1606ba009d1bb005e173c2e885c90b1616341ac8013002e007c02991af21ea04241de402f8b121634141802f00d6019c029843b1a2634cc65a822723961cdc39f87350a6a35ea017c27f002602d41ea87ba805b126c016400b816e002c01783088017002c06e407b860a194c671400b801601ec0458acc80f7025403d8305019a043c2938117004205dc448815315b5045e293817b116101ee017810f1156002c045810f00f603ee293835280f702dc06e80950016022c2b0810f0a66149c53f807b166903765e7802f039902de818800a812b002c045890c80f70c1465386e90dd6192430d858e805f022c005c1170016047404a8072801700bc005807b0576008406e852b016e242206ec0b702ed01ee0398116805f002c087808f01f5002e08b80730042075c36986d10db63a0c30288bb072623ec29387d117722f3c0bb800b116205145cf800501ba43b424e8a1f02ea13144a3825702fe00ba005c073004205dc1c981d70da619ac32486b300de020c17d800b173e3df40978af880172f3c3e8807300de001403d80dd00162f1a09bc0930c661b0a083cf7d020e04be20881e482570c0c15c4117912e021415b8bbb1166060459b41158a4e41840bb41078032346a080d061208d03e62d9808e813b0f8c68a408b81f21784042808b08a6430c0f88ddd1aca136c1d9408b8bc2027404540f98bc2156c07c85e120ee1554818882d03fa04543709145020e343c04288cb0666068c08090cf004203640bb852b030a241a08ac1c10bc2156c2aa8085198e04546879138822b11f422986788203034407ec185038d03ee41f828303763ed411a40e5814a12f2038c0711d55037e06f80e517bd037e13c82a91866037c7ec88d701f6300c07e8fff0bc204b207ec2a9186608b406f40fb855230cc34482a9186606ec06fc0df131103962948c3a81bf14ac61d40d1a096034479a81bb169d034606f81c716ae03ec24e8b4909362d2c24b80e516aa034479a8b4f038a121c68840fb81ca0a0c5aa80d116a22d5c2cc80df038e37dc356853307b2155a018c5e1050608c40189011198d039679a8b4f16a6055c82440df810a1a0a068cb532092149c2f840c7838e036407080ef02d9002e00581c8818b002c0b140c18016083205fc00b017d02e60058d26815b002c256402f801600ba055c00b0c1d028e00586128137002c6774099801618da04bc00b1e910256010824504b602540d38acf0d023dcc293853315b6103459a40958042025436981d6812b19241228527106e2b6a047c45f000a1182040c33b066e0bda03ac94b030a263a036c17d02f62d92034c17b11a501961fa82e880c72f942948c4a80c300844ff405f80de16dc3698649106e2c1402ec52915c101165d98b6d04d2017402282b7189d011602e8c590a3601140108a270a5e265c29383ad1645) (ReplayFast.packedGroup 6 0x1f404b8021010a02dc06c402f804205dc83f8097000a01f401740978042001404b808501d60a0c0c78fe681d7025c04280211231025e0108005012e2744010838d02ee14ac48240978042001404b802f071a40f204bc021000a025c4f1838d206d025e2c8802101b2001418190ed0b722c2435f8e870da61b7424b84a1093e00c40c38f9f0c1a12247d3824b10ba1d5c50d80970e22089420c406f800a30740688a0f00de232205bc1770a5641040c0890680df0a3c579404d80de00147f3804d2222082458a40b590be2c5201ec5e5027900162968004804b1e74018401582d20112002c0050a4e2d0c00282d700e601bc75a86dd0c1a1b447418005004a13942d98125002a087c29387dd17c22ba46a18fa7081a12a425380bb023900960398021022a00940d180050a5a075c369864913fa20dc56f402583ae1b4c33580050b66002c012803121a2034401e84090a5a2f6c35f8ade807b075c369866b0016009401890d101a20084092800504be0bec7cf8649080614b44fe8bdb02562b7a012c125000a097c17d80b501f1001600580fb00e6075c3698f9f0c92006409280250a4e001401e8afd004627a457a83391a81001605b8527004a03ec151807303ae1b4c32481251112236410380051f3902de29380fb00e6075c36986dd024a02dc00281450276309205bc0fb0a4e009403981d70da619248948afc804b149c07580fb00e6075c3698649024a00946b1820702810096075807303ae1b4c335800b1ea204fc07d8649003204940738025106e051a012c0e7016e03ac09281a3004a23fa05bc0eb00e6075c369866b00163d4409f80fb1f3e192400c8125043e050c0738527028e00f441b8713034a02dc44e414795ea05043ce83331a81050e075807303ae1b4c07d8649024a358c1038527028327a4444413b95ea042c06840eb81f6149c03981d70da619240758207027503ae07580fa827f03ec03981d70da619243688031027e20dc0a084e7025d050603981d70da6192407d813f1f3e049401e866b001600c4868814100e6075c36980fb027e19248944141824a149c466800511b104fe092807303ae04fc00280310a4e2bf408d8b22827f01cc0eb86d30cd6002c01890d10a4e2bd209ec1d70dba18347d3906b081904de1d3803082673acc018412f8b2a0852092c4e5024a192403981d70a5e00844198527123226bc0358940824b1b4c01b411d8496025a08dc6d10d2210c208cc2bb01c609f2087c335001503a65be810f023231d458b80e9051a046c61b83150b36180c2ee826d0dd21bbc3248f9f021620dc89088f50346081411088791349046e5328b17023200c422882bf1835046608c817b11e904660c48b7d0b820184532411781e2206a007c00f15ed030e24480c3027d043e0108a3682130f5405f41079b2e119c6d740ff85f620ba07bca5f011603dc5b0403d906e081c0d1803c81ef297c42e889300e6008400c89dd01d634fc55f4013802607e206ec0130eb902fe00983a28173004c08d40b5802606f204cc013040501d6009839880d3004c2b6406380262232030c0131c71017e009817880bb004c748405380263aba022c0130b0900e62d18744806300e4045805316ce00c4005805301a20ce402e8a6715820a4401090cd13bd00c60298b67008a0184010805313be00e4005805f08a61154068820f0a5e068c4a5859f0061018602e805314ce2d6401089df051600e422b805d00a6299c5b281f31581014e0308053007200840458a2280c30084029806100ba26f2030c0130072017c03180690bc23a44029806080d3018c15d803900be0e94118856105060e2c864406380a614bc010891080a7018c29780690982011401c807505160c1407b8ac908a6014a03ac05d013101a603480750072115c05c803880d301d402e8039017e022c03480b5181102fe02e804501ee2a7205ac03901de01d422a8f7700a50266034803880eb14bc031c0450072017c03180750132008c07b818520622a7204cc18500ea018c04c804500be309c3fe805d153a0acc145811319c6333432986570bee186c00584a90c9217a4377866f1db63e845388319144a049c05f836c80eb01d4031c03900c602d422a8984816b0114031805d12520c14145803919c6115c329830b12f1018e04c805f091e01141518063016a149c06e40b585a2018e02280b500c503de0c283050ffa071c09890dd01de191c32482a11d0619b47d08efd063209540b283c3018b02ec06040b98116310a05ac05f05f6123c0f68b028133022c01c405da06200e6022803900e60264295809900be02e406280b516063f6402e40b5818a017c05c803903ae1b4c32480f7106e081c0d180e7004a071405a40f7818a008405c809900be288c7ec9064818b149c04c40b99272252c01c81d70dba18347d380bb0e5a1b447418d4302ca103412580990a72025a04cc0b90072075c36e860d0da23a0c36c85eb0da63e7c32480190576164402f814316d22c144c98fa7081a350c0b2826f04e20f0c010809902ee088441b406b906e0a3403540b98172312c02f80c50926419c0108b6901bb017c17d8b0503da05da062c0c50172037458180210072075c369866b0c921acc00c805f139a041c57740dd818a02e44288b02818b00e40eb86dd0c1a1b4474186d90bd61b4c7cf86490032))) (q (q (ReplayFast.packedGroup 6 0x3662080ce6b08ce391a07dc09700fa041a07cc0f9012e01f46d840f99b6e01cc73740c9807e0fac04c80c881eb13a479e40eba1fe465472c80991cb503a61188018810b022c00cc0850031037e02682d2819b166c2ee8497094604ca007c603001e125c2518129026501ee05b807a80bf043c7604015a332005407a805f048502360468453003103267258e7508ce39ca046c453010b021415b808c818736cc2338db680cf019c351406f87a201ba005c00b1cc102ce7178e3508ce385a018c043006102c605980b11c390276712809d21fe388204ec07d232a388a047c06d09ed00fe6dc84371b3500be22b803e8047048471d400b9cc6119c7224005800a114c23e40058046023c002800b019a00ba03dc053026d008e1a280188017002c04e8345004600ba005c5e108a6022c06480c307b20ccc01081a901be002c4f18a3901b2286c18290830226094c375400b801603dc0c28c2c8017002c5bf818518c1002e089828b01d22dbc8a3807b0cae19242f48029024e002a074c11305160aec3c1918081bf006c06f82bb000e03a45c2818518c903a60748b7101b205ec08988e90c8a0b4c17640e985761054194828b1591032681880c3019203a404580eb030a29aa075c01b019103a6045801b154503260619031154a061453640c388ae021404ec09d0036001205ec45d0bc602e622e837d0701002e1b6800a81570dbc005409986ce002a02ac0550015025e1b5800a80fb0d94005407386d2002a037c4630e4901ae2318e88806310ac0184063870e00c202dc4890061014e2428030809b1704018404b814a02f2024c331013100762f0808b019206a400e81f7070215d43198e0d12e500760d485e1019218cc22b805b01261e7400e8049083a3f0c663404984c6331a022c633071e116a01fc085003100f62d18048806f0f6c00540198032149c0024023856e01f200cc037003201f415b8019809601ac01b8053007a00fc18180190156018a00cc04d006200f4029803f060600643a4804508a2008a026c053009a05ec031404d803217040378036809714b400240238186012a00cc04d00320adc026802300310136029804d009601cc0c0806280e702e40188053007a122417d82b700e600fc0f68352809b02e401885c100c200fc1a9803d00a60c0c03180b90062013404b810b022e1a3c0948d391dee0112061c18100a502e61a9804d057e00fa055c15306a5001600280e8811b0014046409d800a04b204bc0050625023e00281c280f3001433a4073800a3fea035c00517fd018e00288fc80a700145c3404d800a308a025c00518cd01160028c40807f0014590403d800a31ea01bc00503120adc011402f800a404a011c00511fa02140be8c668037145c00540198312001601780230032097c3448023000a1104011801904be00bc248803d0bca0fa411b802f0046006412f802104ba04340b3803d200a25aa00cc03700e60064010803d004600bc00d896a806f01cc01f803d0046008413a8045004200fc01e8923053a06540258079230616bc01b4045807e00bc0228d912305011601e8972807f068c01e802f00e6006401f804d00a63b14205836301560112029c07303ae1b4c3248019034600bc2d984f300a60a94144801b1a32117a029c03f0089013601f807303ae1b4c32481a301ce0aac022c03d03d100fe03981d70da6192401781a3004600843f780e7055617fa01ec023007a097c0dd81a30042013201ec0730b6607540474023807e00bc249803d0046020c171403d81f600fc01780eb067e0d1c039806b226a00f410d819704323ccc0cf80a7233e0b8468c8062807b2174080802f08a200f401f80eb067e029c452807303b20d1c035913501f6011402980b905c209ac0864045805e00fc0808451007a029c25f88e4807b00bc039803f01d60d1c19f806b226a030c08080fb10ba075c3698649000a0fa408a8837040e068c073809d1cfa03e40228097129e00f44d340f9820201cc00c85c7142a055204bc02f0202030c03981d708a2001442e803f01d60d1c19f806b226a03ec36884cf09c6014c04b80f9006102762f281a1021a430404e4115807e0fa442e8073004200144f1803d147101ae03581008187217400280b4812f00bc42e80eb007e0d1c07d810100e60cfc89a8053006207740eb86d108a210cc04b40538b820ffc2868053128604e4061410190ba001457f852b10ba0014017918300463baa07dc0fb007e17941f48553007e001442e80730b5a16bc005853311ca125c6fb820081f701cc2d7918281f304bc61c40eb805e01cc01f80f91b22039c011885d000a00640758d3f016903e68c183e5007d02de1ff803080d733b401fc03f005e17042d9806b00df008c030845e80d721744b9403f8b660adc018802f00e6075c010800512e63f9c011844d007e14a45bd806b162900fe03981d7000a046c5ee4037808a01cc00c801a805f00bc07c80b6805f03ec01790610e0202dc0178005007e0bec2478af30f2a00dc0d686d2807f0014010803f151a01bc0eb40fb805e00141dd40f9871a01f205bc0b720c200ba05bc0b70b660adc06880f9038e060481440f9810a02da035c6d30c9201aa05bc101005d025e0028b5b0c722bea017c0970042001405b802f13c601cc7f380f907d200f44e840f9800a00840ef40b7812e) (ReplayFast.packedGroup 6 0x12646d5402590f622843b48866803b035c04681ff002a004403e800f002612641bc801b804200d2009c021009a022c099807b004a053c00980b08023004400ac00f098202348658ef101ca008c0384011811a01f4007830f002215ec2bf8583083e108402180b70802006c0ff8499002a03e40a4401b8092005603f909f00e90046007830f004600442498425002a006c024401582fa035a008c07d011a008400784c1061e0dec1d280bf0142047c00880150852461c02c84c31b550056046804500910046046807d00420dec1d280bf023e0284052810900f6007400784c103fe1264008803701be00541c7804500c6030a00ac429230e052404b8d2e802301f40468e43030a048411980110852005200ec07d011a00844ba835f074a037200dc0730ab5003e007802f0471003e0468021001e03dc0178c3100360362007c00f005e0384187808d004200f406c807d004e00a40738025050e00746ac8035878e02fa014c81b040e04a43238e830199009e046847c801f00bc127802f004e444c070803d0b3600a400780350b360fe400e86290bba1894375403584da00f40708133025245c430586ef20aa176a014ca691586338c09987cd0ca5009e0468287016e014c24b82a3007a166c2ee86e90c9200a40738ecf071d006e00d80cb0a661964042808d00162a5200dc02f00360214046862d005e149c00dc08d030a30ba00bc1151199002608790cc800314cc0658085021602240108327002e006c004800109a20a2c2cc84fd0a66009c2eb82bd00721b1c349843901ee0234028803501a100e601c80d107ea03dc028803480730fcc04680f707f2014c0714027802e0004013828b0ca600e4028808d01a20a2c8664027802e002429980270bee1bbc4f680d1011a00bc07b8cfb01962532013c017004d0146046806d01a1009e14586491db6009c046803999c603da013c0ef01a1005e00d84ff00a20024000853d0a7e16641828017228e0254336866f0c92188c80f8edb09de048c055401b80020a2c00d8ec30492009a00dc00900020a2c299801b01a201b401ac2a30196016c66f401b8002006c268828b0b32023407b85070d6e17dc01c40098a5e000629a8001010a2dea000c085060a0a2c29980011d86186c337831900461f12000c28b0c82166429f853d0002014428080090a6a02bc58a400985160a9432290d30cfa191c0b282711ede12bc2178185018211941fb8f8915e6023457d40018a66000404280cb129d0006145853f0b320c1401a804f0002002404889370c8a186c0d5866f0c2a466c18c4035860a0a2c29e853f0b32005c76191470a02072c27f809902de0254336866f0c921b1c31182a7203e033c01a81ab0c4e028c0568055063e02aa04ac0950631026631e809582c2025200bc5f70c361bbc33785dd002e0c62013c4d105160c142cc82c30cae17ac2834003804e000a03fc1ef000501f604f800280e707dc00140418afa01041d2405b81de241a024c04900b601f404c8dac80b736a40398e68809339946d380971ccd0106024914e8017000c08b84e50112000c08b85270a5a2a1c53781d5030a2a9a001c10b0006010406a4003810a000a003c05b01a5000e03f800708b60234005839b004234dc291839f013a000c03e84a4813b023400591948107061401e407f80fe035201dc08301fe167a003c0bd000e046c1cd836105b603ac6ce4007804200bc0038105023602741ce82ad060a040c07680d0800f02e405e80f5000e00bc0538021007615cc0308ec51a6e3ebc167813481eb046c1cd80bd805e046c05e40b9805e046c05380b921fd038e1bd87f7026d00ae015823b13d5003600680e101b20bc40e340df8232038c544401d8932128c01e4019803a006206aceed0031034e1d580188197158400c40b190020062053c5e30031027e2de801880ff169c00c406b8b4a006201dc381003100ce27580f48023000c0358e1d1c6200ec0f781f51c363864123818b01260044058822b1d6e19cc8da8e3309fa1dcc32e8395006500ee01d809f0032000c173807e813f000c0f78e1b03ea38640c5806b1c3a091c7188093002202c411586731c663adc8da84fd194901ae00c800300d6115422b81f71b1238c4042807306f638a4190884280d7006400181f705ce01ac046807f823e0162035c00303ee116c01dc44700b100c608a88c8805709ec885402780320b9c36086650061008e2f08018801734ac00c40038006368409382ef078a388a001c0190042029c0118e23007618cc0498a41013e37c472b800b08ae25dc7d7810501aa123c722802b05f60c4410b8e5b0006393a005c0a70046388c03f845b0c66028425e835b06f6009c03d806b001501fe00c8021014e008c711808d08aa041486185cb0b9a01fa053c0190042029c71180d3011a169c22a800d012605f40c2810301960e02069c0192062047a053c0d312ee0234105408b8142029c1e480fa807b00645bb85e101163184816802118d22aa406c84d3051604740468c3102f623bc0708223007a267c1fc80de823b071c03681c701b2003466f411b88aa006208bc2e7003104560bd80d0821740c400c4107851a0a2c52e410180da337a031c0d5082601ac03183ae8103020423b400d801a036207dcf4300f5032604685a921220e3a061c0c901f203ec08080730186)) (q (ReplayFast.packedGroup 5 0x4013802b0026003c085802f0cb214cc065852f0059000e085800f00260004006800310462aac077818503660012001c00b001a003c00980010006434c33e82650a4e19140b283c3049602ec02783fb0135000e007828b0002069c00e8003001225c2001c01d0062004c006830500da00541878d53000e01841da8002803b003c0d381a3002600341828015061e0074011805706a90076000800f0e6224fc077818501e60012006c00f000231bc00e8ab28007000c00640398006031a01bc003038d00d600190468047008c02e403380064112018c003069900be0018a8e805b000c4bf402b8006305a014c0031519009e0018c20804b000c612401b8006307200ac003004a006c1a6800f020a005408a80f100da00cc7154015804a006c009810b002a003c077852d10d60044461401580060052012c0030036003c0188025117a0024145810b10e500960bd8012800b3ddc002401b8f82046c00bc8e51d9e0f9200ac527002d004e0098015001e000c068810b0c32149c537828b0262006c07b4015802a22d400fc003092a00ea00dc00301a2014466f4019a01a0aba00ac013002a149c5a140158a5a004e5bf80230f5e004c45a8015091a220c086804b105500560018b6f002622d40688441005a001a009cfe116f50006007801b0516000400a808f0006134414580190a5e004c4c1800700d2021c0e340158036003c00f800301a20054602811b01f9007e000801b001e0076077828b02010066001801501a10006001801b010a003c00080d1002a3072000c00f0036021400e800118722dfc08d80828003003c02380850002042c00c401d8b420a2c1fa81130616036a00dc003021602140058aaf001e2a34000804700331ba43c18ca6802b000432c400f802a003c0c280d8801f046c085800f021a220c03e807300560c3c0e78108801f000c042800f02160c3c1a6802b023601f46a98023003204242a9401980fa354c085801a802b40dc00180d10032036404289e3002a032c4f5853305be03dc028817d109e001c24d8ee08033000c08589b501a227ac08d81d501ee276402f86870ca20b1c4e4401587b203a2003c04d000d004e001811511a100461828edb0c8e192474186510cda3e8477e9147063200041e1824b02de02ec00f89d6801f000c04040059db6192433686470ca23a0c8a382a11dfa3e8418281110786095406283188007042c007808d0006061407b40038022000c03b8093001e06140be80250926057417d801880070054008801308521094002814900061b041f080b3024e00fa009c08d0022005403e800f061e06140be80f7003a009424980130192) (ReplayFast.packedGroup 3 0x420214007801300060014000800701de436c05a8303033606143df8eea800f046c00b89730003005417d80070002042c0658283003e151c2a4806f074a01840548067032100160008003002a003c03680050196151c2a480a90346433a002c013000a000c036800f0012061401c4009821601b408d8009034e03bc0088d730a4e0fd454c4009821601b40778019002219340328078800b000c007806d0216041c866400380020054001801b0a4e0092001c013000600140c28036800b01ac085830f0066032c0ea80610a8e0102001c0130216003c01486590a66032c01a40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26437 : (runProg 6 (evenMask 217) (s26437,get4 s26437 0) p26437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h96 h99 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s26437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4624,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5366,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2117 121),(R (R Z5749 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨Z292,(R Z4969 u93 93),Z292,Z292⟩,⟨(R u84 Z1220 84),(R Z5452 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2347,Z5964,Z2347,Z2347⟩,Z3672⟩,⟨⟨(R Z487 u76 76),(R Z5056 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1554,(R Z5559 u93 93),Z1554,Z1554⟩,⟨Z2626,Z6284,Z2626,Z2626⟩,(R Z4076 u100 100)⟩,⟨⟨(R u16 Z774 16),(R Z5273 u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1895,(R (R Z5643 u96 96) u117 117),Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6732,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4671 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z5389 u127 127),Z1077,Z1077⟩,⟨(R u108 Z2166 108),(R Z5782 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3454,(R Z7129 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4990 u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u93 93),(R Z5487 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2411,Z6030,Z2411,Z2411⟩,Z3741⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z5210 u100 100),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5582 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u54 Z2729 54),Z6440,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4196⟩,⟨⟨Z859,Z5298,Z859,Z859⟩,⟨(R Z1946 u46 46),(R Z5670 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3033 57),(R Z6843 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4926,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R Z5413 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2221 108),(R Z5812 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z361 71),Z5010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1362 u28 28),(R (R Z5513 u93 93) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,Z3825⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5231 u93 93) u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1744,(R Z5603 u96 96),Z1744,Z1744⟩,⟨(R Z2848 u56 56),Z6524,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4259 u93 93)⟩,⟨⟨(R u84 Z906 84),Z5321,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1993 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6888,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4950,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5432 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5842 u127 127),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3594,(R Z7754 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z430 65),Z5031,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5534 u93 93),Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6192,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5254 u100 100) u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R Z5623 u96 96),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u57 Z2941 57),Z6606,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4299 u117 117)⟩,⟨⟨Z961,(R Z5345 u96 96),Z961,Z961⟩,⟨(R Z2055 u56 56),(R Z5721 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6923,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4636 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R Z5372 u127 127),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z5762,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z7047,Z3385,Z3385⟩⟩,⟨⟨Z296,(R (R Z4975 u93 93) u117 117),Z296,Z296⟩,⟨Z1235,(R Z5463 u127 127),Z1235,Z1235⟩,⟨(R u126 Z2384 126),Z5984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨Z491,(R Z5196 u100 100),Z491,Z491⟩,⟨Z1568,(R (R Z5565 u93 93) u127 127),Z1568,Z1568⟩,⟨(R u99 Z2651 99),Z6360,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z4091⟩,⟨⟨Z811,Z5280,Z811,Z811⟩,⟨Z1902,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6743,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4691 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1083 54),Z5397,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u108 Z2177 108),Z5790,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3491,Z7147,Z3491,Z3491⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4994 u100 100),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5493 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2420,Z6056,Z2420,Z2420⟩,Z3758⟩,⟨⟨Z599,Z5214,Z599,Z599⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5588 u96 96) u100 100),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6456 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4204 u96 96)⟩,⟨⟨(R Z885 u20 20),(R Z5303 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,(R (R Z5676 u100 100) u117 117),Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z6851,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4933 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2225 108),Z5823,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3564,(R Z7375 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z367 71),Z5015,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5517 u93 93) u96 96) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2491 108),Z6136,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3837⟩,⟨⟨(R u16 Z663 16),(R Z5237 u96 96),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1757,(R Z5608 u96 96),Z1757,Z1757⟩,⟨(R u120 Z2858 120),(R Z6548 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4272⟩,⟨⟨Z917,(R (R Z5327 u93 93) u96 96),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5700 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),Z6892,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5436 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2313,(R (R Z5849 u117 117) u127 127),Z2313,Z2313⟩,⟨Z3613,(R Z7789 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z443 12),Z5037,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1435 84),(R (R Z5538 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u54 Z2572 54),Z6224,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3882⟩,⟨⟨(R u7 Z719 7),Z5259,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1834,(R (R Z5628 u96 96) u117 117),Z1834,Z1834⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6626,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4313 u93 93)⟩,⟨⟨(R u84 Z999 84),(R Z5350 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u120 Z2070 120),Z5730,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3318,Z6953,Z3318,Z3318⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,Z5377,Z1047,Z1047⟩,⟨Z2145,(R Z5770 u117 117),Z2145,Z2145⟩,⟨Z3424,Z7056,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z303 7),(R Z4981 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R Z5469 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),Z5998,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨(R u12 Z499 12),Z5200,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5570 u93 93),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u99 Z2659 99),Z6392,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4103⟩,⟨⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R Z5658 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3019 57),Z6759,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4715 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1104,(R Z5402 u127 127),Z1104,Z1104⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5801 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3503,(R Z7165 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4998 u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1336,(R Z5499 u117 117),Z1336,Z1336⟩,⟨Z2428,Z6084,Z2428,Z2428⟩,Z3763⟩,⟨⟨Z620,(R Z5221 u127 127),Z620,Z620⟩,⟨(R u65 Z1704 65),(R (R Z5592 u96 96) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6484,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4233⟩,⟨⟨(R u84 Z894 84),(R Z5312 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1974 u118 118),(R Z5681 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3069 u127 127),Z6860,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5423 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2269 108),Z5830,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3572,(R (R Z7650 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z398 1),(R Z5020 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5522 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z6160,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨Z687,(R (R Z5243 u96 96) u117 117),Z687,Z687⟩,⟨(R Z1761 u100 100),(R Z5612 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2924 120),Z6570,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4284⟩,⟨⟨(R Z942 u20 20),(R Z5334 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2019 71),Z5710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z6898,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4497 u100 100) u117 117)⟩⟩,⟨⟨⟨Z259,Z4959,Z259,Z259⟩,⟨Z1196,(R Z5441 u96 96),Z1196,Z1196⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5858 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3619,(R Z7815 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5544 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),Z6244,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4055⟩,⟨⟨(R u7 Z725 7),Z5263,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5633 u96 96),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4320 u96 96)⟩,⟨⟨(R u84 Z1007 84),(R Z5354 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2078 u100 100),(R Z5737 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3326,(R Z6996 u28 28),Z3326,Z3326⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4659 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5383,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5775 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,Z7090,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z310 7),(R Z4985 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1270 121),(R Z5477 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,Z3733⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5204 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5576 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2674,Z6408,Z2674,Z2674⟩,Z4115⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z5665 u100 100),Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z6774,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4921,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u118 118),(R Z5407 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2215 u35 35),(R Z5806 u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3521,(R Z7249 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z341 7),Z5004,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1340,Z1340⟩,⟨(R (R Z2450 u79 79) u127 127),Z6100,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3805⟩,⟨⟨Z632,(R Z5227 u93 93),Z632,Z632⟩,⟨Z1726,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1726,Z1726⟩,⟨Z2839,Z6500,Z2839,Z2839⟩,Z4247⟩,⟨⟨(R u84 Z902 84),Z5317,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6881 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4945,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1158 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5837 u127 127),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3579,(R Z7733 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z422 65),(R Z5025 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5526 u93 93) u100 100),Z1389,Z1389⟩,⟨(R u121 Z2535 121),Z6172,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩,⟨⟨(R Z702 u80 80),(R Z5249 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u99 Z1808 99),(R Z5617 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6592,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4291⟩,⟨⟨(R u84 Z948 84),(R Z5341 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),Z6911,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4531⟩⟩,⟨⟨⟨Z287,(R Z4965 u127 127),Z287,Z287⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5445 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2342,(R Z5868 u127 127),Z2342,Z2342⟩,Z3654⟩,⟨⟨Z483,Z5049,Z483,Z483⟩,⟨(R u126 Z1545 126),(R Z5551 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2611 u118 118),Z6260,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z5269,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1885,(R Z5638 u96 96),Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4348⟩,⟨⟨(R u84 Z1017 84),(R (R Z5359 u100 100) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2095 57),(R Z5742 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z7010,Z3341,Z3341⟩,(R Z4607 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4627,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5367,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2119 121),Z5756,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩,⟨⟨Z293,(R Z4971 u93 93),Z293,Z293⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5453 u100 100) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u126 Z2377 126),Z5968,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3689⟩,⟨⟨(R Z488 u76 76),Z5193,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1557,(R Z5560 u93 93),Z1557,Z1557⟩,⟨(R Z2634 u35 35),Z6292,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z4080⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5276 u127 127),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1897,(R Z5645 u96 96),Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z6738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4673,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z5391,Z1079,Z1079⟩,⟨Z2171,(R Z5784 u117 117),Z2171,Z2171⟩,⟨Z3456,(R Z7132 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z325 71),(R Z4991 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,Z5488,Z1288,Z1288⟩,⟨Z2413,Z6032,Z2413,Z2413⟩,Z3752⟩,⟨⟨(R u12 Z548 12),Z5211,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1692 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z6444 u116 116),Z2735,Z2735⟩,(R Z4199 u93 93)⟩,⟨⟨Z864,(R Z5299 u117 117),Z864,Z864⟩,⟨Z1951,(R (R Z5671 u100 100) u127 127),Z1951,Z1951⟩,⟨(R u57 Z3034 57),(R Z6845 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4927,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5414 u117 117) u127 127),Z1129,Z1129⟩,⟨(R u108 Z2222 108),Z5817,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3547,Z7284,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z363 71),(R Z5011 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5514 u93 93) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u16 Z2463 16),Z6124,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3830⟩,⟨⟨Z652,(R (R Z5234 u93 93) u127 127),Z652,Z652⟩,⟨Z1746,(R (R Z5604 u96 96) u117 117),Z1746,Z1746⟩,⟨(R Z2849 u56 56),Z6532,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4263 u96 96)⟩,⟨⟨Z908,Z5322,Z908,Z908⟩,⟨(R u7 Z1997 7),(R Z5696 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),Z6889,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4951 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5433 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3595,(R Z7760 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z431 65),Z5034,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R Z5535 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2556 u117 117),Z6200,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3875⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5256 u100 100),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5624 u96 96) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2945 57),Z6608,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4300 u117 117)⟩,⟨⟨(R Z969 u67 67),(R Z5346 u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2058,Z5725,Z2058,Z2058⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4647 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,Z5374,Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z5767 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z7048,Z3386,Z3386⟩⟩,⟨⟨Z297,(R Z4977 u93 93),Z297,Z297⟩,⟨(R u57 Z1239 57),Z5466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨(R Z492 u76 76),Z5197,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1579,(R Z5566 u93 93),Z1579,Z1579⟩,⟨(R u99 Z2655 99),Z6368,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z4096⟩,⟨⟨(R u1 Z814 1),(R Z5281 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z5652 u96 96) u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6745,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4695 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨Z2187,(R Z5795 u127 127),Z2187,Z2187⟩,⟨Z3498,(R Z7150 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z334,(R Z4995 u100 100),Z334,Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5494,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2423,Z6060,Z2423,Z2423⟩,Z3759⟩,⟨⟨Z606,Z5216,Z606,Z606⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5589 u96 96) u100 100),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6460,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4212⟩,⟨⟨(R Z887 u20 20),Z5305,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,(R Z5678 u100 100),Z1963,Z1963⟩,⟨(R u121 Z3058 121),Z6853,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4937,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5420 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2226 99),(R Z5824 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3566,(R Z7390 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z370 71),Z5016,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R (R Z5519 u93 93) u96 96),Z1370,Z1370⟩,⟨(R u108 Z2497 108),Z6138,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3840⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5239 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,(R Z5609 u96 96),Z1758,Z1758⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6562 u28 28) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4275⟩,⟨⟨Z932,(R (R Z5328 u93 93) u100 100),Z932,Z932⟩,⟨(R u71 Z2013 71),(R (R Z5701 u100 100) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3202 126),Z6893,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4489 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4955,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5437 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5853 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3614,Z7803,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z452 12),(R Z5038 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5540 u93 93),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u54 Z2573 54),(R Z6226 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3883⟩,⟨⟨(R u7 Z720 7),Z5260,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,(R Z5630 u96 96),Z1837,Z1837⟩,⟨(R u121 Z2950 121),Z6656,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5351 u96 96) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2071,(R Z5731 u127 127),Z2071,Z2071⟩,⟨Z3319,Z6965,Z3319,Z3319⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z5378 u117 117),Z1049,Z1049⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5772,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z305 7),(R Z4982 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1253 57),(R Z5472 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2393 126),Z6000,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3718⟩,⟨⟨(R u12 Z503 12),Z5201,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5571 u93 93) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2661 u116 116),(R Z6394 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4105 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5288 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5659 u100 100) u117 117),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6761,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4716 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨(R Z2212 u44 44),Z5802,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3505,Z7166,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z338 7),(R Z5000 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1337,(R Z5502 u127 127),Z1337,Z1337⟩,⟨Z2429,Z6092,Z2429,Z2429⟩,Z3776⟩,⟨⟨Z621,(R (R Z5222 u93 93) u96 96),Z621,Z621⟩,⟨Z1712,(R (R Z5593 u96 96) u100 100),Z1712,Z1712⟩,⟨Z2825,(R Z6486 u116 116),Z2825,Z2825⟩,Z4235⟩,⟨⟨Z897,(R Z5313 u93 93),Z897,Z897⟩,⟨(R Z1975 u118 118),(R (R Z5686 u100 100) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3071,Z6869,Z3071,Z3071⟩,(R (R Z4455 u96 96) u117 117)⟩⟩,⟨⟨⟨Z141,Z4941,Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5424 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2271 108),(R Z5831 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3574,(R Z7658 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z415 65),Z5021,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R (R Z5523 u93 93) u100 100),Z1377,Z1377⟩,⟨(R u57 Z2512 57),(R Z6162 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨(R Z699 u80 80),(R (R Z5246 u96 96) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1762 u100 100),(R (R Z5613 u96 96) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6572,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4285⟩,⟨⟨Z943,(R (R Z5336 u93 93) u117 117),Z943,Z943⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5711,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3209 126),(R Z6899 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4523⟩⟩,⟨⟨⟨Z267,Z4960,Z267,Z267⟩,⟨(R Z1203 u20 20),(R (R Z5442 u96 96) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2321 u61 61),(R (R Z5859 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3620,(R Z7835 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z472,(R Z5043 u117 117),Z472,Z472⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5545 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,Z6248,Z2596,Z2596⟩,Z4056⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z5264 u117 117),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1876,(R (R Z5634 u96 96) u117 117),Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z6680,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4328⟩,⟨⟨(R u84 Z1008 84),(R Z5356 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨Z3333,(R (R Z6999 u28 28) u116 116),Z3333,Z3333⟩,(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4660 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5384,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5777,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z317 7),(R Z4986 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5480 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R Z6022 u116 116),Z2404,Z2404⟩,Z3735⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5207 u127 127),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1659,(R (R Z5577 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2680,Z6416,Z2680,Z2680⟩,Z4116⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5666 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3030 57),(R Z6777 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4922,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1125 u118 118),(R Z5408 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5807 u117 117),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3522,(R Z7252 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z5005,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1341,(R (R Z5510 u93 93) u96 96),Z1341,Z1341⟩,⟨(R (R Z2451 u79 79) u127 127),Z6114,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3806⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5228 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1729,(R Z5598 u96 96),Z1729,Z1729⟩,⟨Z2840,Z6502,Z2840,Z2840⟩,Z4248⟩,⟨⟨(R u84 Z903 84),Z5318,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1986 7),(R Z5691 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6884,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z4946,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u71 Z1161 71),(R Z5429 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5838,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3589,(R Z7736 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z424 65),Z5027,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1390,Z1390⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863⟩,⟨⟨Z703,(R Z5251 u100 100),Z703,Z703⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z5619 u96 96),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6594 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4292⟩,⟨⟨(R u84 Z950 84),(R Z5342 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2041,(R Z5716 u127 127),Z2041,Z2041⟩,⟨(R (R Z3233 u61 61) u64 64),Z6919,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4535⟩⟩,⟨⟨⟨Z288,(R (R Z4966 u93 93) u96 96),Z288,Z288⟩,⟨(R u84 Z1209 84),(R Z5447 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2344,(R (R Z5871 u117 117) u127 127),Z2344,Z2344⟩,Z3656⟩,⟨⟨Z484,(R Z5050 u127 127),Z484,Z484⟩,⟨(R u126 Z1546 126),(R Z5553 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6264,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5270,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1888,(R (R Z5639 u96 96) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z6710 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4356 u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5362 u100 100) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2097 57),(R Z5743 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩,(R Z4619 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4631,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5369 u117 117),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z5760 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z7043 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z294,(R Z4972 u93 93),Z294,Z294⟩,⟨(R u120 Z1224 120),Z5458,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2380 126),Z5976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3696⟩,⟨⟨(R Z489 u76 76),(R Z5194 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1560,(R (R Z5562 u93 93) u117 117),Z1560,Z1560⟩,⟨Z2635,Z6352,Z2635,Z2635⟩,Z4081⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5277,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1898,(R (R Z5646 u96 96) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2964 121),Z6739,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1080 54),(R Z5393 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z2173 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3458,(R (R Z7135 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z326 71),(R Z4992 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5489,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2415,Z6040,Z2415,Z2415⟩,Z3754⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5212,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u65 Z1694 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2745 u61 61),Z6448,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4200 u93 93)⟩,⟨⟨Z873,Z5301,Z873,Z873⟩,⟨Z1952,(R Z5674 u100 100),Z1952,Z1952⟩,⟨(R u121 Z3046 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4929,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5417 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5819 u117 117),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3550,(R Z7357 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z364 71),Z5013,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R (R Z5515 u93 93) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6126,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u16 Z653 16),(R (R Z5235 u96 96) u100 100),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1755,(R Z5606 u96 96),Z1755,Z1755⟩,⟨(R Z2850 u56 56),(R Z6536 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4264 u96 96)⟩,⟨⟨Z910,(R Z5323 u117 117),Z910,Z910⟩,⟨(R u71 Z2007 71),(R (R Z5697 u100 100) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3198 126),Z6890,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4485 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4952 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5434 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2308,(R Z5846 u127 127),Z2308,Z2308⟩,⟨Z3596,Z7771,Z3596,Z3596⟩⟩,⟨⟨Z436,(R Z5035 u127 127),Z436,Z436⟩,⟨Z1424,(R Z5536 u93 93),Z1424,Z1424⟩,⟨Z2560,Z6212,Z2560,Z2560⟩,Z3880⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5257 u100 100) u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1830,(R Z5625 u96 96),Z1830,Z1830⟩,⟨(R u57 Z2946 57),Z6620,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4307⟩,⟨⟨(R u84 Z997 84),(R Z5347 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u120 Z2059 120),Z5726,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6929,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4648 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z5768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7051 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z298,(R (R Z4978 u93 93) u127 127),Z298,Z298⟩,⟨(R u57 Z1242 57),Z5467,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2388 126),(R Z5992 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3713⟩,⟨⟨Z493,Z5198,Z493,Z493⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5567 u93 93),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R u99 Z2656 99),Z6380,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z4099⟩,⟨⟨(R u1 Z817 1),Z5283,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R Z5654 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6746 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z35,Z4703,Z35,Z35⟩,⟨(R u54 Z1089 54),(R Z5399 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z335 7),(R Z4996 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R Z5495 u117 117),Z1322,Z1322⟩,⟨Z2425,Z6068,Z2425,Z2425⟩,Z3760⟩,⟨⟨Z609,Z5217,Z609,Z609⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5590 u96 96) u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6472,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4221⟩,⟨⟨(R u84 Z891 84),(R Z5308 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1971 u118 118),(R (R Z5679 u100 100) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3059 121),(R Z6854 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4938 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5421 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2230 99),Z5826,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3569,(R Z7537 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z387,(R Z5017 u117 117),Z387,Z387⟩,⟨Z1372,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1372,Z1372⟩,⟨(R Z2504 u80 80),Z6148,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3841⟩,⟨⟨Z683,(R Z5240 u96 96),Z683,Z683⟩,⟨(R Z1759 u100 100),(R Z5610 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2913 120),(R (R Z6564 u28 28) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4276⟩,⟨⟨(R Z938 u20 20),(R Z5332 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5703 u100 100) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3203 126),Z6895,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4956,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5438 u96 96),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z5855,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3615,(R Z7806 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z453 12),Z5040,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R (R Z5541 u93 93) u127 127),Z1461,Z1461⟩,⟨Z2576,Z6232,Z2576,Z2576⟩,Z3885⟩,⟨⟨(R u7 Z722 7),Z5261,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1840 u35 35) u44 44),(R (R Z5631 u96 96) u127 127),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z1002 84),(R Z5352 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u120 Z2072 120),(R Z5734 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3323,Z6976,Z3323,Z3323⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4655,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u93 93),Z5380,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5773 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3427,Z7062,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z308 7),(R Z4983 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1254 57),Z5475,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2394 126),Z6008,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨Z519,Z5202,Z519,Z519⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5573 u93 93) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2668,Z6400,Z2668,Z2668⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5661 u100 100),Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z6762 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4719 u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5404 u117 117),Z1114,Z1114⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5803 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3517,(R Z7170 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5001 u100 100) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1338,(R (R Z5505 u117 117) u127 127),Z1338,Z1338⟩,⟨Z2432,(R Z6094 u116 116),Z2432,Z2432⟩,Z3789⟩,⟨⟨Z623,(R (R Z5223 u93 93) u100 100),Z623,Z623⟩,⟨Z1723,(R (R (R Z5594 u96 96) u100 100) u117 117),Z1723,Z1723⟩,⟨Z2836,(R Z6488 u116 116),Z2836,Z2836⟩,Z4236⟩,⟨⟨Z899,(R Z5314 u96 96),Z899,Z899⟩,⟨(R Z1976 u118 118),(R Z5687 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6872 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4456 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4942,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1148 7),(R Z5425 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2274 108),(R Z5833 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3575,(R Z7676 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z418 65),Z5023,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5524 u93 93) u100 100),Z1384,Z1384⟩,⟨(R u57 Z2518 57),(R Z6164 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨(R Z700 u80 80),(R Z5247 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1764 u100 100),(R Z5615 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6580,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4287⟩,⟨⟨(R u84 Z945 84),(R (R Z5339 u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5712,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6900,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4524⟩⟩,⟨⟨⟨Z268,Z4961,Z268,Z268⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5443 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2332,(R Z5862 u127 127),Z2332,Z2332⟩,⟨Z3632,(R Z7846 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z473,Z5045,Z473,Z473⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5547 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6252,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4059⟩,⟨⟨(R u16 Z762 16),Z5266,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1879,(R Z5636 u96 96),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6688,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4331⟩,⟨⟨(R u84 Z1010 84),(R Z5357 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2086 57),(R Z5739 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z7003,Z3337,Z3337⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4667,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5385,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 Z2163 108),(R Z5778 u127 127),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4987 u96 96) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z5481,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,(R Z6024 u116 116),Z2407,Z2407⟩,Z3737⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5208 u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),(R Z5579 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2723 54),Z6428,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5294 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1934 54),(R Z5667 u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4924 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u118 118),Z5410,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2219 108),Z5809,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3524,(R Z7254 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z5006,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1358,(R (R Z5511 u93 93) u96 96),Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u127 127),Z6116,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3823⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5229 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1735,(R Z5601 u96 96),Z1735,Z1735⟩,⟨Z2842,Z6512,Z2842,Z2842⟩,(R Z4251 u127 127)⟩,⟨⟨(R u84 Z904 84),Z5319,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1987 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3107 108),Z6885,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨Z194,Z4947,Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5839 u117 117),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3591,(R (R Z7739 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z427 65),Z5029,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩,⟨⟨(R Z704 u80 80),(R Z5252 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5620 u96 96),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u57 Z2939 57),(R Z6596 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4295⟩,⟨⟨(R u84 Z952 84),(R Z5343 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2053 u56 56),Z5719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6920,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4537 u117 117)⟩⟩,⟨⟨⟨Z289,(R (R Z4967 u93 93) u100 100),Z289,Z289⟩,⟨(R u120 Z1212 120),(R Z5448 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2345,Z5956,Z2345,Z2345⟩,Z3663⟩,⟨⟨Z485,(R Z5052 u117 117),Z485,Z485⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z5555 u93 93) u117 117),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,(R Z4071 u96 96)⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z5271,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1893,(R Z5641 u96 96),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6713,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5363,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2112 121),Z5745,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3372,(R Z7025 u116 116),Z3372,Z3372⟩,Z4621⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4635 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,Z5371,Z1025,Z1025⟩,⟨(R u121 Z2123 121),Z5761,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,Z7044,Z3384,Z3384⟩⟩,⟨⟨Z295,(R Z4973 u93 93),Z295,Z295⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5460 u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u126 Z2382 126),Z5980,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707⟩,⟨⟨(R Z490 u76 76),(R Z5195 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1566,(R Z5564 u93 93),Z1566,Z1566⟩,⟨(R Z2637 u35 35),Z6356,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z4084⟩,⟨⟨(R u16 Z778 16),Z5279,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1899,(R (R Z5648 u96 96) u117 117),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6742,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4687,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5396 u127 127),Z1082,Z1082⟩,⟨(R u108 Z2175 108),Z5789,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3488,Z7146,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z332 71),(R Z4993 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5490 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2418,Z6052,Z2418,Z2418⟩,Z3756⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z5213,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u65 Z1695 65),(R (R Z5587 u96 96) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6452,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4203 u96 96)⟩,⟨⟨Z882,(R Z5302 u127 127),Z882,Z882⟩,⟨Z1954,(R Z5675 u100 100),Z1954,Z1954⟩,⟨(R u121 Z3047 121),Z6848,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5418 u93 93) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5822 u127 127),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3563,Z7372,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z366 71),Z5014,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5516 u93 93) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2485 108),Z6128,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3835⟩,⟨⟨(R u16 Z654 16),(R Z5236 u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1756,(R (R Z5607 u96 96) u127 127),Z1756,Z1756⟩,⟨(R u120 Z2857 120),(R Z6538 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4268 u100 100)⟩,⟨⟨Z915,(R Z5326 u127 127),Z915,Z915⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5698 u100 100) u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3199 126),(R Z6891 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4953 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5435 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5848 u117 117),Z2310,Z2310⟩,⟨Z3610,(R Z7774 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z440,Z5036,Z440,Z440⟩,⟨(R u84 Z1429 84),(R Z5537 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u54 Z2567 54),Z6222,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3881⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z5626 u96 96),Z1831,Z1831⟩,⟨(R u57 Z2947 57),(R Z6622 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u84 Z998 84),(R (R Z5348 u96 96) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u120 Z2064 120),(R Z5728 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3317,Z6931,Z3317,Z3317⟩,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5376,Z1046,Z1046⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨Z3390,Z7055,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4979 u96 96) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1244 57),Z5468,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3715⟩,⟨⟨(R u12 Z496 12),Z5199,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R Z5568 u93 93) u117 117),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u99 Z2658 99),Z6384,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4100⟩,⟨⟨(R u1 Z823 1),Z5285,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R Z5657 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,(R Z6754 u28 28),Z3018,Z3018⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4707 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5401,Z1103,Z1103⟩,⟨Z2202,(R Z5798 u117 117),Z2202,Z2202⟩,⟨Z3501,(R Z7161 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4997 u100 100),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1331,(R Z5498 u127 127),Z1331,Z1331⟩,⟨Z2427,Z6080,Z2427,Z2427⟩,Z3762⟩,⟨⟨Z615,(R Z5218 u117 117),Z615,Z615⟩,⟨(R u65 Z1703 65),(R (R Z5591 u96 96) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6476,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4227⟩,⟨⟨(R u84 Z892 84),(R (R Z5309 u117 117) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1973 u118 118),(R Z5680 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3060 121),Z6857,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4939 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5422 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2233 99),(R Z5827 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3570,(R Z7647 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z396 1),Z5019,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1373,(R (R Z5521 u93 93) u100 100),Z1373,Z1373⟩,⟨Z2507,Z6152,Z2507,Z2507⟩,Z3854⟩,⟨⟨Z684,(R Z5241 u96 96),Z684,Z684⟩,⟨(R Z1760 u100 100),(R Z5611 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2914 120),(R Z6568 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4283⟩,⟨⟨(R Z940 u20 20),(R Z5333 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2018 71),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),Z6896,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z247,Z4958,Z247,Z247⟩,⟨Z1184,(R (R Z5439 u96 96) u117 117),Z1184,Z1184⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5856 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3616,Z7809,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z456 12),(R Z5041 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5543 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u54 Z2579 54),Z6240,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3886⟩,⟨⟨(R u7 Z723 7),Z5262,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5632 u96 96),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u121 Z2953 121),(R Z6668 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4319 u96 96)⟩,⟨⟨(R u84 Z1004 84),(R Z5353 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u120 Z2076 120),Z5736,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3325,Z6986,Z3325,Z3325⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R Z5381 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5774,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3428,(R Z7066 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z309 7),(R Z4984 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),Z5476,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,Z3722⟩,⟨⟨Z535,Z5203,Z535,Z535⟩,⟨(R u16 Z1614 16),(R Z5575 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2669,Z6404,Z2669,Z2669⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5291 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u54 Z1927 54),(R (R Z5662 u100 100) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3022 57),Z6771,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4720 u117 117) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,Z5406,Z1119,Z1119⟩,⟨(R (R Z2214 u35 35) u44 44),Z5805,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3519,(R Z7248 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z340 7),Z5002,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,(R Z5508 u127 127),Z1339,Z1339⟩,⟨Z2438,(R Z6096 u116 116),Z2438,Z2438⟩,Z3792⟩,⟨⟨Z625,(R Z5224 u93 93),Z625,Z625⟩,⟨Z1724,(R (R Z5596 u96 96) u100 100),Z1724,Z1724⟩,⟨Z2838,Z6492,Z2838,Z2838⟩,(R Z4240 u117 117)⟩,⟨⟨(R u84 Z901 84),Z5316,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,(R Z5688 u100 100),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6875,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4944,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5426 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2280 108),(R (R Z5834 u117 117) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3577,(R Z7692 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z421 65),Z5024,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5525 u93 93) u100 100),Z1388,Z1388⟩,⟨(R u57 Z2524 57),Z6168,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3861⟩,⟨⟨(R Z701 u80 80),(R Z5248 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u99 Z1805 99),(R (R Z5616 u96 96) u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6584,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4289⟩,⟨⟨(R u84 Z947 84),(R (R Z5340 u96 96) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2023 71),(R Z5713 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z6901,Z3231,Z3231⟩,Z4528⟩⟩,⟨⟨⟨Z270,(R Z4962 u117 117),Z270,Z270⟩,⟨(R Z1206 u56 56),(R Z5444 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2336,(R Z5864 u117 117),Z2336,Z2336⟩,Z3633⟩,⟨⟨Z476,(R Z5046 u127 127),Z476,Z476⟩,⟨(R u126 Z1544 126),(R (R Z5550 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6256 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4060⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z5267 u127 127),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1883,(R (R Z5637 u96 96) u127 127),Z1883,Z1883⟩,⟨(R u121 Z2957 121),(R Z6704 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4340⟩,⟨⟨(R u84 Z1013 84),(R Z5358 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z7007 u116 116),Z3339,Z3339⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5386 u117 117),Z1076,Z1076⟩,⟨(R u108 Z2164 108),Z5781,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3447,(R Z7128 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z321 71),(R Z4989 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5482,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2409,Z6028,Z2409,Z2409⟩,Z3739⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5209 u96 96),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1668 1),(R (R Z5580 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u54 Z2726 54),Z6432,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4192⟩,⟨⟨(R u65 Z856 65),(R Z5297 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R (R Z5668 u100 100) u117 117),Z1937,Z1937⟩,⟨(R u57 Z3032 57),(R Z6840 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4925 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u118 118),(R Z5411 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5810 u127 127),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3545,(R (R Z7255 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z344 7),(R Z5008 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1360,(R (R Z5512 u93 93) u96 96),Z1360,Z1360⟩,⟨(R (R Z2453 u79 79) u127 127),Z6118,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3824⟩,⟨⟨(R Z650 u93 93),(R Z5230 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1743,(R Z5602 u96 96),Z1743,Z1743⟩,⟨Z2843,Z6516,Z2843,Z2843⟩,(R Z4252 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5320,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1992 7),(R Z5693 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u116 116),Z6887,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5431 u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5841,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3593,(R Z7740 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z428 65),Z5030,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5532 u93 93),Z1392,Z1392⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5253 u100 100),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R Z5621 u96 96) u117 117),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u57 Z2940 57),Z6600,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4297 u117 117)⟩,⟨⟨Z958,(R Z5344 u96 96),Z958,Z958⟩,⟨(R Z2054 u56 56),Z5720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6922 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z4968 u93 93),Z290,Z290⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5450 u100 100) u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2346,Z5960,Z2346,Z2346⟩,Z3668⟩,⟨⟨Z486,(R (R Z5053 u117 117) u127 127),Z486,Z486⟩,⟨Z1553,(R (R Z5558 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2620,Z6276,Z2620,Z2620⟩,(R Z4072 u96 96)⟩,⟨⟨(R u16 Z773 16),Z5272,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1894,(R (R Z5642 u96 96) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4368 u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5365,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2115 121),(R Z5748 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7026,Z3373,Z3373⟩,Z4623⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26437 ok26437)
