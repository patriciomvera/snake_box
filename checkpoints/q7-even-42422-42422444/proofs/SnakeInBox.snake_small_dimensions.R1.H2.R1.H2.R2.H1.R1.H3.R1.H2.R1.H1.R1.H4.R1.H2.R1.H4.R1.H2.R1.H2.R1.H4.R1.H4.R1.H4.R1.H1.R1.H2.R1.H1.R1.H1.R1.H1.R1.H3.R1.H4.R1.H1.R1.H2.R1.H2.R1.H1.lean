import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s31930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368305602600) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 12080332852) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973270597) (lf 1130514567211335702) (lf 5973270597) (lf 5973270597)) (node (lf 1080995317913796814) (lf 1044957170347261988) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 221195) (lf 136348502524004) (lf 221195) (lf 221195)) (node (lf 128104447385737) (lf 918839883811356736) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 1130534361105285182) (lf 7449731143) (lf 7449731143)) (lf 1121531563521933528)) (node (node (lf 1543675923) (lf 8855491083462813499420) (lf 1543675923) (lf 1543675923)) (node (lf 11611218065) (lf 14227898452) (lf 11611218065) (lf 11611218065)) (node (lf 52232909840411) (lf 7969759126551875895304) (lf 52232909840411) (lf 52232909840411)) (lf 3326241)) (node (node (lf 102814874558611) (lf 7822284272944942678060) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 1053968763756265572) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608643271) (lf 8191291194421656813580) (lf 128108608643271) (lf 128108608643271)) (lf 3318163))) (node (node (node (lf 1138823) (lf 12080734260) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 8855446060660679245876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 138004279803930) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177961) (lf 1044953872214982698) (lf 16175177961) (lf 16175177961))) (node (node (lf 112711552835717) (lf 94568469331996) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 131954281152576) (lf 129204227498147) (lf 129204227498147)) (node (lf 7583965261) (lf 138004280197194) (lf 7583965261) (lf 7583965261)) (lf 210014640652350)) (node (node (lf 10182981059645553156100) (lf 8264979106917989695528) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959857203) (lf 8855473099850629562452) (lf 3959857203) (lf 3959857203)) (node (lf 6510338127) (lf 8781559980984648679432) (lf 6510338127) (lf 6510338127)) (lf 3375413)) (node (node (lf 88521223397517) (lf 11543543852) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404841) (lf 8191120062033862934548) (lf 132506789404841) (lf 132506789404841)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 112159246549068) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 8633995063081749282874) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921869) (lf 1130512369127571492) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 1071984267817238596) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (node (lf 11611234445) (lf 9150639008433912496192) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898670224) (lf 6124949611188743929864) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293449)) (node (node (lf 1252017190627065862) (lf 954855486690852904) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566751396) (lf 15435874404) (lf 134152566751396) (lf 134152566751396)) (node (lf 1585320401054597152) (lf 7305577262904345001996) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408193)) (node (node (lf 6375596055) (lf 9150620983040286703660) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245291) (lf 8781397859094644441110) (lf 131407546245291) (lf 131407546245291)) (lf 3506547))) (node (node (node (lf 73735) (lf 15704342535) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 8634085135074296856634) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323533) (lf 1130507971483648042) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 1071984268622544976) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 131951865233436) (lf 2214731789) (lf 2214731789)) (node (lf 1433767) (lf 1053954470105006156) (lf 1433767) (lf 1433767)) (node (lf 121510330671253) (lf 6125039683181291503624) (lf 121510330671253) (lf 121510330671253)) (lf 3227927)) (node (node (lf 87970997764232) (lf 1008898682219397160) (lf 87970997764232) (lf 87970997764232)) (node (lf 4362510377) (lf 136347495727194) (lf 4362510377) (lf 4362510377)) (node (lf 7181492323) (lf 7305631306099873546252) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 112162266251316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289283) (lf 1130488178797658132) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 7231862355198526914592) (lf 1957999) (lf 1957999)) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 1116985075625295912) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 1130534358420930582) (lf 5973270537) (lf 5973270537)) (node (lf 1080995317645164718) (lf 7969876236634862157862) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269899) (lf 6346436651858344083484) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 954868680159297600) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966989007) (lf 134705745264708) (lf 14966989007) (lf 14966989007)) (lf 3113076)) (node (node (lf 5570256915) (lf 94569274638376) (lf 5570256915) (lf 5570256915)) (node (lf 16174653585) (lf 136353669906516) (lf 16174653585) (lf 16174653585)) (node (lf 1558297154224209946) (lf 7453367386077380771848) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227943)) (node (node (lf 837755303000948874) (lf 9150449846254446313516) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1126004372998078634) (lf 1117024657037197412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 135805324288167) (lf 8781650055176219508748) (lf 135805324288167) (lf 135805324288167)) (lf 3490145))) (node (node (node (lf 1204363) (lf 1008908580441292858) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 1080962874132430900) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 1130496975696117792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1044953873557159998) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 9150359765465805717532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810658) (lf 1053947873035239488) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 1130534362313244752) (lf 62128917192721) (lf 62128917192721)) (lf 3195139)) (node (node (lf 117108525670547) (lf 864783493472190504) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 9150666041026793046100) (lf 12148170915) (lf 12148170915)) (node (lf 15034212558) (lf 1044953869933281288) (lf 15034212558) (lf 15034212558)) (lf 3211577)) (node (node (lf 990879889489084556) (lf 1008900880974168108) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144299262110) (lf 1130493675550572552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117024664621465768) (lf 8191264177221939052564) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 1035944471588290644) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 8634031091878768312378) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495237412451287052) (lf 134705745002532) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 1044949476047454278) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 8633941003393546321948) (lf 1302667) (lf 1302667)) (node (lf 11611185293) (lf 8634031101774372962380) (lf 11611185293) (lf 11611185293)) (node (lf 14295916739) (lf 1044912088490803208) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 1237139) (lf 9150539916047970631720) (lf 1237139) (lf 1237139)) (node (lf 12819259559) (lf 128658296356966) (lf 12819259559) (lf 12819259559)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1130491476795719692) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498250) (lf 6272613645666841002010) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424633))) (node (node (node (lf 1122439) (lf 16107266160) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1080966172667314234) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 1130517867088445482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147495)) (node (node (lf 5436088337) (lf 1053928081825939484) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 8486511192379956658252) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 7231862342004387381256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 118757994430600) (lf 1053934678895788072) (lf 118757994430600) (lf 118757994430600)) (node (lf 171528109326376) (lf 1080992560946430042) (lf 171528109326376) (lf 171528109326376)) (node (lf 15772442819) (lf 1044923083875680268) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 123705863954589) (lf 8486421107193269551156) (lf 123705863954589) (lf 123705863954589)) (node (lf 112163408068740) (lf 1130512368053829652) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584210991) (lf 8191291205416773091360) (lf 7584210991) (lf 7584210991)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 837764098019508268) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 98962758123572) (lf 11476967587) (lf 11476967587)) (node (lf 5973352457) (lf 1130496975293464602) (lf 5973352457) (lf 5973352457)) (node (lf 24696987758) (lf 7969930279830390702118) (lf 24696987758) (lf 24696987758))) (node (node (lf 42334217805837) (lf 756690505345335324) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831894059) (lf 8634031095177303195712) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1130522267014070342) (lf 16040714443) (lf 16040714443)) (lf 2007261)) (node (node (lf 14161207443) (lf 7822230227550390878248) (lf 14161207443) (lf 14161207443)) (node (lf 16174817425) (lf 1080980466318393428) (lf 16174817425) (lf 16174817425)) (node (lf 15101305037) (lf 1044942874816839688) (lf 15101305037) (lf 15101305037)) (lf 3408169)) (node (node (lf 18143888236557) (lf 8633995055385167888428) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 137998105485324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 6272586620770541846548) (lf 131407143297191) (lf 131407143297191)) (lf 3424613))) (node (node (node (lf 1597587) (lf 1080966174479351866) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 8855491096656953032756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206509461699) (lf 1130514567882424352) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 1044943978355015748) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 8264952078723155656732) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 8634085138372831739968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 138004280361054) (lf 132506252353743) (lf 132506252353743)) (lf 3318163)) (node (node (lf 14295474325) (lf 7822338313941447966760) (lf 14295474325) (lf 14295474325)) (node (lf 1466515) (lf 15704342618) (lf 1466515) (lf 1466515)) (node (lf 123160269275294) (lf 5534689831825006821388) (lf 123160269275294) (lf 123160269275294)) (lf 3359035)) (node (node (lf 2214846491) (lf 1116987273641672748) (lf 2214846491) (lf 2214846491)) (node (lf 12953575585) (lf 1130512367248523272) (lf 12953575585) (lf 12953575585)) (node (lf 1925227) (lf 1044957169273520148) (lf 1925227) (lf 1925227)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 128655343566906) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323595) (lf 1130507971215212582) (lf 130306155323595) (lf 130306155323595)) (node (lf 1728691) (lf 1071984267951456326) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 8633995046589074866204) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 5682272789415183171592) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 14563860629) (lf 126455112319016) (lf 14563860629) (lf 14563860629)) (node (lf 16577454247) (lf 136355548954736) (lf 16577454247) (lf 16577454247)) (node (lf 1013431976714764496) (lf 6051225687487578062860) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408201)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1130507969470382092) (lf 15235375299) (lf 15235375299)) (node (lf 9224444022773874507946) (lf 7453232287984164061210) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3187075))) (node (node (node (lf 1122313) (lf 126452897726554) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 9150620990736868098106) (lf 11342766245) (lf 11342766245)) (node (lf 5436465227) (lf 1130534359763107882) (lf 5436465227) (lf 5436465227)) (lf 2023655)) (node (node (lf 14026940557) (lf 8634085118581622439964) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1053954470105088076) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 1044925282630533128) (lf 66526963769429) (lf 66526963769429)) (lf 3326235)) (node (node (lf 50031738724379) (lf 9150666016837537234984) (lf 50031738724379) (lf 50031738724379)) (node (lf 1405189058732654632) (lf 1053965465221365856) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1603345245797105732) (lf 7453250294686092181516) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473749)) (node (node (lf 15100813469) (lf 116560312827956) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 7674593222366639472676) (lf 7449960495) (lf 7449960495)) (lf 837755301926486044)))) (node (node (node (node (lf 1138821) (lf 1080958477897957420) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1116991671688183860) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 1130514567479771162) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 1071984265803972646) (lf 16175194349) (lf 16175194349))) (node (node (lf 95118293082253) (lf 8855193845887406506012) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 123158187999296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 1130517869235929162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986864191)) (node (node (lf 1220629) (lf 810740298614734888) (lf 1220629) (lf 1220629)) (node (lf 1080969475363537040) (lf 8855446078252865290324) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14832738461) (lf 1044943974328483848) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 1279039888305635340) (lf 8486457131592242069548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228341807) (lf 138001997799494) (lf 4228341807) (lf 4228341807)) (node (lf 9076843046387410583718) (lf 6272613642368306118676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615))) (node (node (node (lf 872488965) (lf 12886040640) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 864793389076840506) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053954476615417994) (lf 1130534359092019232) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2056437) (lf 8191291225207982391364) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 9150395794262824747036) (lf 385055) (lf 385055)) (node (lf 164929764409380) (lf 1116998268758032448) (lf 164929764409380) (lf 164929764409380)) (node (lf 132506252353681) (lf 5460866824533992112136) (lf 132506252353681) (lf 132506252353681)) (lf 3178761)) (node (node (lf 117108525670533) (lf 8486421100596199784488) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187621) (lf 126458870415456) (lf 3557187621) (lf 3557187621)) (node (lf 53332689952801) (lf 6124985642184786214924) (lf 53332689952801) (lf 53332689952801)) (lf 3211583)) (node (node (lf 2080595991) (lf 9150593961442522431532) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 134705744773128) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 8191093041535610290198) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 11074183301) (lf 11074183301)) (node (lf 11342766243) (lf 1035930175722438714) (lf 11342766243) (lf 11342766243)) (node (lf 121509793849485) (lf 1130517866820010022) (lf 121509793849485) (lf 121509793849485)) (node (lf 958565) (lf 1044957172897398858) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 8634031075386093895708) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 136353133035596) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 1044917586049024008) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195157)) (node (node (lf 10805747849) (lf 1008898681950912552) (lf 10805747849) (lf 10805747849)) (node (lf 135252682358934) (lf 1117015860944044122) (lf 135252682358934) (lf 135252682358934)) (node (lf 1013430876934635680) (lf 6051252709085342334988) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195211)) (node (node (lf 8191210140627843104918) (lf 8486367063997741006900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778626117) (lf 1130517865075179532) (lf 6778626117) (lf 6778626117)) (node (lf 16175177933) (lf 8191291202118238208026) (lf 16175177933) (lf 16175177933)) (lf 3416479))) (node (node (node (lf 11342520453) (lf 126452897726564) (lf 11342520453) (lf 11342520453)) (node (lf 15637749927) (lf 7822338327135587500096) (lf 15637749927) (lf 15637749927)) (node (lf 5302214727) (lf 1130517868430622782) (lf 5302214727) (lf 5302214727)) (lf 136905775456473)) (node (node (lf 1319057) (lf 1080949679992897564) (lf 1319057) (lf 1319057)) (node (lf 12953444521) (lf 9150639015030982262860) (lf 12953444521) (lf 12953444521)) (node (lf 15101272277) (lf 7969741112153366380552) (lf 15101272277) (lf 15101272277)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 8264952087519248678956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 8855473106447699329120) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 7969876222341210996748) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 12953329809) (lf 8486457135990288580660) (lf 12953329809) (lf 12953329809)) (node (lf 126457193447558) (lf 1130496975025029142) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192090799) (lf 8191237164420267802660) (lf 132507192090799) (lf 132507192090799)) (lf 1053928084040663068))))) (node (node (node (node (node (lf 155653) (lf 1035920282332479528) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (node (lf 4765294601) (lf 1130517865746268182) (lf 4765294601) (lf 4765294601)) (node (lf 1080995317913796782) (lf 1044928583178731558) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 352267) (lf 1080992562758418538) (lf 352267) (lf 352267)) (node (lf 15637749897) (lf 8486421113790339317824) (lf 15637749897) (lf 15637749897)) (node (lf 7449862223) (lf 1130512371275055172) (lf 7449862223) (lf 7449862223)) (lf 136905574121688)) (node (node (lf 1812111379) (lf 9150638988642703196188) (lf 1812111379) (lf 1812111379)) (node (lf 16174653609) (lf 126458065109076) (lf 16174653609) (lf 16174653609)) (node (lf 50033349713947) (lf 1044928581165465608) (lf 50033349713947) (lf 50033349713947)) (lf 3178789)) (node (node (lf 6862900449933387776138) (lf 105564659515436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 1117019159478976612) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608643239) (lf 1044949472155140108) (lf 128108608643239) (lf 128108608643239)) (lf 3342687))) (node (node (node (lf 1204359) (lf 1035926879402246196) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9150593965840568942644) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1130534358689366042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177937) (lf 1044957170749915178) (lf 16175177937) (lf 16175177937))) (node (node (lf 112711552966797) (lf 774704903854850076) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 136352327729216) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448785) (lf 1130534361910591562) (lf 5436448785) (lf 5436448785)) (lf 210014640521278)) (node (node (lf 10537312403) (lf 8633913988392851816488) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 9150621005030519259220) (lf 3959840787) (lf 3959840787)) (node (lf 6376087631) (lf 7969930263337716285448) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 86322065875085) (lf 126455380754476) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 1130485978969063432) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915945) (lf 7305793440084505690132) (lf 136904835915945) (lf 136904835915945)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (node (lf 810742502202319010) (lf 116560715481146) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 42336231399437) (lf 1130514568150859812) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1044946177512521798) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 864776896402423836) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 9150666030031676768320) (lf 15906218155) (lf 15906218155)) (node (lf 1080987069898653840) (lf 7231754255613330292744) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3178765)) (node (node (lf 1252017190627065862) (lf 8486457129393218813992) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566751380) (lf 15704342628) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025212121) (lf 7453151215494289850380) (lf 123710025212121) (lf 123710025212121)) (lf 3440961)) (node (node (lf 6375858207) (lf 8855491092258906521644) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 1071984264730230806) (lf 131407411962027) (lf 131407411962027)) (lf 3252619))) (node (node (node (lf 188423) (lf 15704580202) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 9150593969139103825978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 1130511270018580522) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 1071984269159415896) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 136349911810076) (lf 5435957261) (lf 5435957261)) (node (lf 1564847) (lf 1080976068271882316) (lf 1564847) (lf 1564847)) (node (lf 9003002018649834406084) (lf 7453205256490795139080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277079)) (node (node (lf 972865490509791368) (lf 8634085125178692206632) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8120705077) (lf 1053968763756265562) (lf 8120705077) (lf 8120705077)) (node (lf 15772475619) (lf 7453205258689818394636) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 10625756967207516225552) (lf 918833286070501428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289221) (lf 1130491477332590612) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 7231871362397781671968) (lf 62129856929895) (lf 62129856929895)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 810742494416699399) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 131953475846196) (lf 3422904355) (lf 3422904355)) (node (lf 5973352517) (lf 1130491477735243802) (lf 5973352517) (lf 5973352517)) (node (lf 1076488969238724782) (lf 7674737338654227218470) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1400971) (lf 6641584557038233780252) (lf 1400971) (lf 1400971)) (node (lf 58827026571307) (lf 8265096213702441074752) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040730831) (lf 1130534361507938372) (lf 16040730831) (lf 16040730831)) (lf 2056429)) (node (node (lf 10134659219) (lf 8486276985408123666472) (lf 10134659219) (lf 10134659219)) (node (lf 12953395345) (lf 1008922871206723668) (lf 12953395345) (lf 12953395345)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 112161729380396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 9150639029324633423974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608413863) (lf 1071984264059142156) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 1335435) (lf 1053944574500093959) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1116991671688265780) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455107) (lf 1130507970812559392) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7674737355146901635140) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 7527082315773431414812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 1116998268757950528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901350691461298487312) (lf 134705745428568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3219847)) (node (node (lf 117110136283283) (lf 8265006128515753967656) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 15033172058) (lf 12148170899) (lf 12148170899)) (node (lf 123160269275294) (lf 8781623031379431981064) (lf 123160269275294) (lf 123160269275294)) (lf 3227961)) (node (node (lf 990878240020267148) (lf 94564711612460) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 131957033582760) (lf 8191291198819703324692) (lf 131957033582760) (lf 131957033582760)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 1053958868151468039) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 12482986042) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1495239061920055308) (lf 138004279885860) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056371) (lf 8191327255104513048646) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 918820091930968092) (lf 1433739) (lf 1433739)) (node (lf 15906218149) (lf 8855392030659290234956) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 7231790284410349322248) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 1302679) (lf 11275026472) (lf 1302679) (lf 1302679)) (node (lf 12819259543) (lf 136354877866086) (lf 12819259543) (lf 12819259543)) (node (lf 123709890961617) (lf 1044916486805815308) (lf 123709890961617) (lf 123709890961617)) (lf 3227975)) (node (node (lf 14966595743) (lf 837768493448773684) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1130493675819008012) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498218) (lf 7231844337501482516506) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3449251))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 1116994970223149114) (lf 2751782921) (lf 2751782921)) (node (lf 8707854107422429315212) (lf 1130522265135022122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974951)) (node (node (lf 9731940489) (lf 1116978477548650524) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 8634085144969901506636) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 7305649318299359805448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163)) (node (node (lf 1269787) (lf 1080956277062664232) (lf 1269787) (lf 1269787)) (node (lf 171531867521076) (lf 1117021358502264922) (lf 171531867521076) (lf 171531867521076)) (node (lf 15772442787) (lf 7231871351402665394188) (lf 15772442787) (lf 15772442787)) (lf 3375445)) (node (node (lf 12953329823) (lf 8633995059783214399540) (lf 12953329823) (lf 12953329823)) (node (lf 116561454579844) (lf 1130514567077117972) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960551) (lf 1044953871543894048) (lf 7449960551) (lf 7449960551)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 954857688062918700) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 1035926877187555380) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061658427460) (lf 1130507970409906202) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 202317723713616) (lf 8191291208715307974694) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 80999653353768227677749252) (lf 8264898035527627112476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8855392024062220468288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1130525565549002822) (lf 14966972615) (lf 14966972615)) (lf 1941725)) (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (node (lf 864786797510852752) (lf 1008922871475208276) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 15101304989) (lf 7674737322161552801800) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 137999045009434) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 7231817312605183361044) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381))) (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 9150639001836842729524) (lf 95119098552483) (lf 95119098552483)) (node (lf 927853687049044106) (lf 1130517866417356832) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 7969903274725300846660) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 810733701544968220) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 9150593972437638709312) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 1130534363252768862) (lf 132506252353741) (lf 132506252353741)) (lf 3416479)) (node (node (lf 12147925125) (lf 112161460944936) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 16107044954) (lf 12550824099) (lf 12550824099)) (node (lf 14966964382) (lf 5682263784414951669772) (lf 14966964382) (lf 14966964382)) (lf 3473723)) (node (node (lf 2214846487) (lf 1008900881242652716) (lf 2214846487) (lf 2214846487)) (node (lf 12953567392) (lf 1130514566271811592) (lf 12953567392) (lf 12953567392)) (node (lf 61030076604459) (lf 6125012669280108625942) (lf 61030076604459) (lf 61030076604459)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 1106010) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 136351925076026) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 1130511269750145062) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 8191291228506517274698) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 9150503880653881835548) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 13691027532) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 5903633718300100444168) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293455)) (node (node (lf 10805764233) (lf 128654135607336) (lf 10805764233) (lf 10805764233)) (node (lf 16577454231) (lf 123152013983834) (lf 16577454231) (lf 16577454231)) (node (lf 1013431976714764448) (lf 6125012663782550487052) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457353)) (node (node (lf 12819095703) (lf 864790090541957172) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1130511268005314572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177963) (lf 7674593216869081333786) (lf 16175177963) (lf 16175177963)) (lf 3219847))) (node (node (node (lf 2751537157) (lf 128649974726663) (lf 2751537157) (lf 2751537157)) (node (lf 92919941079177) (lf 8855491099955487916090) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 1130511271360757822) (lf 5436465223) (lf 5436465223)) (lf 2039929)) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 11745468585) (lf 1117004865827799116) (lf 11745468585) (lf 11745468585)) (node (lf 8120901717) (lf 7231871349203642138632) (lf 8120901717) (lf 8120901717)) (lf 3391773)) (node (node (lf 50031738740763) (lf 6862999537914772619308) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1080987063388242016) (lf 1531963) (lf 1531963)) (node (lf 1603345245797105700) (lf 7674611223571009454092) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3490133)) (node (node (lf 106113677893777) (lf 954862083089530932) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 1130491477466808342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 8191102056431446442020) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85771235835932)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1008905279289163828) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1130517866014703642) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192074449) (lf 1044942877098541098) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112710479126669) (lf 9150341751067296202780) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218878664867) (lf 12885721152) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 1130522267282505802) (lf 1712209) (lf 1712209)) (lf 7986733119)) (node (node (lf 46732801187861) (lf 8633886966795087544360) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475363504272) (lf 1035944469373681748) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1008927826794610844) (lf 7674755336560062316552) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3375405)) (node (node (lf 1279038238836817932) (lf 9150539918246993887276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893935505438) (lf 138002668888144) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266164902) (lf 7231844334202947633172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 954875280248963148) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 864793389747929146) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053955576127045770) (lf 1130494776941264932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007267) (lf 1044949475913236548) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 837755298638151708) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 8634112159970596012096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898670284) (lf 5534653800828964536328) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211529)) (node (node (lf 117110136348821) (lf 9150503887250951602216) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 128657893703776) (lf 3557072917) (lf 3557072917)) (node (lf 53332287299617) (lf 6272559594774731063308) (lf 53332287299617) (lf 53332287299617)) (lf 3244351)) (node (node (lf 4228112411) (lf 1035922479141126188) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 138004279656456) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 6272640665065582018582) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 1106020) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774371) (lf 1053944574500356154) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301381) (lf 1130525563401519142) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 1044953874765119568) (lf 958549) (lf 958549))) (node (node (lf 7600842271574581133446) (lf 123155772080156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1008918473160212556) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 5903651732698609958920) (lf 119311307530437) (lf 119311307530437)) (lf 3227925)) (node (node (lf 14563942549) (lf 92365688356904) (lf 14563942549) (lf 14563942549)) (node (lf 135251876954262) (lf 126450683117658) (lf 135251876954262) (lf 135251876954262)) (node (lf 1859683) (lf 6125039685380314759180) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 1318945) (lf 8633941016587685855284) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 1130525561656688652) (lf 6778691653) (lf 6778691653)) (node (lf 16175177901) (lf 1044953871141240858) (lf 16175177901) (lf 16175177901)) (lf 3441021))) (node (node (node (lf 11342585993) (lf 128651921014884) (lf 11342585993) (lf 11342585993)) (node (lf 128104447402121) (lf 112163071557696) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989323) (lf 1130522266477199422) (lf 6375989323) (lf 6375989323)) (lf 1121531563521933528)) (node (node (lf 14027071633) (lf 1116978477548732444) (lf 14027071633) (lf 14027071633)) (node (lf 16174669993) (lf 9150666036628746534988) (lf 16174669993) (lf 16174669993)) (node (lf 16711885013) (lf 8191102041038283653128) (lf 16711885013) (lf 16711885013)) (lf 3211553)) (node (node (lf 85232590957989897477251082) (lf 8633886968994110799916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 9150621011627589025888) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 1044942875085275148) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 15100813457) (lf 8634031088580233429044) (lf 15100813457) (lf 15100813457)) (node (lf 126457663250566) (lf 1130507970141470742) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192058031) (lf 1044942876695887908) (lf 132507192058031) (lf 132507192058031)) (lf 1080949681804935196))))) (node (node (node (node (node (lf 286725) (lf 1035920282600914984) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 12080414772) (lf 2617548835) (lf 2617548835)) (node (lf 5973352519) (lf 1130525562327777302) (lf 5973352519) (lf 5973352519)) (node (lf 8855513644349823500462) (lf 7305793449980110340134) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 614411) (lf 1117021359777448042) (lf 614411) (lf 614411)) (node (lf 1044928033423917192) (lf 8855355995265201438784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448523) (lf 1130522266879852612) (lf 14027448523) (lf 14027448523)) (lf 2056427)) (node (node (lf 1812127763) (lf 9150666010240467468316) (lf 1812127763) (lf 1812127763)) (node (lf 12953428113) (lf 128657088397396) (lf 12953428113) (lf 12953428113)) (node (lf 1558297154224275530) (lf 8781415865796572561416) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162407)) (node (node (lf 711654513434574986) (lf 864785692495446060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911211163) (lf 1080992560946430052) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777095) (lf 1044953870201716748) (lf 131407277777095) (lf 131407277777095)) (lf 3408225))) (node (node (node (lf 1335431) (lf 102263910252602) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 1035926877187637300) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1130493677161185312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145169) (lf 1071984266072408106) (lf 16175145169) (lf 16175145169))) (node (node (lf 6346382602072256233604) (lf 774704904525938716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 105559827890240) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 1130525566220091472) (lf 62128917192781) (lf 62128917192781)) (lf 210014103650366)) (node (node (lf 12147925139) (lf 7822284270745919422504) (lf 12147925139) (lf 12147925139)) (node (lf 1482931) (lf 8855491114249139077204) (lf 1482931) (lf 1482931)) (node (lf 6376087583) (lf 8191291192222633558024) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 720662262378037388) (lf 128654404042796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 1130488177992351752) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803241) (lf 8191237155624174780436) (lf 136905372803241) (lf 136905372803241)) (lf 3506539))) (node (node (node (lf 2483200005) (lf 14228217940) (lf 2483200005) (lf 2483200005)) (node (lf 774711505958748292) (lf 8265096210403906191418) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7969930297422576746566) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 864776897073512476) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 8265096220299510841420) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 152834129715206) (lf 8634031081983163662376) (lf 152834129715206) (lf 152834129715206)) (node (lf 1098977826827436180) (lf 16107044964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025179345) (lf 7674512144379207122956) (lf 123710025179345) (lf 123710025179345)) (lf 3522881)) (node (node (lf 10805829787) (lf 9150638997438796218412) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1130485979237498892) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 6051252716781923729434) (lf 131407411765419) (lf 131407411765419)) (lf 3375481))) (node (node (node (lf 319495) (lf 15704342539) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1035930175722520634) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 1130512369530224682) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 1071984269562069086) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 85768618590236) (lf 2214731785) (lf 2214731785)) (node (lf 1958063) (lf 1117004865827717196) (lf 1958063) (lf 1958063)) (node (lf 9003002018649834406036) (lf 7674566185375712411656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293463)) (node (node (lf 118757994446996) (lf 9150593959243499175976) (lf 118757994446996) (lf 118757994446996)) (node (lf 8120606761) (lf 1080990361923141722) (lf 8120606761) (lf 8120606761)) (node (lf 15504007363) (lf 7674566187574735667212) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 10805829789) (lf 8265060178308352278580) (lf 10805829789) (lf 10805829789)) (node (lf 116561924366530) (lf 1130496974890811412) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584211051) (lf 7674593220167616217120) (lf 7584211051) (lf 7584211051)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 810742499986800684) (lf 548875) (lf 548875)) (node (lf 6644129827) (lf 136351522422836) (lf 6644129827) (lf 6644129827)) (node (lf 5436383241) (lf 1130493676758532122) (lf 5436383241) (lf 5436383241)) (node (lf 1974385) (lf 1044943976341749798) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 6862945485923151052828) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 954868680830386240) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1130514570432561222) (lf 13893198023) (lf 13893198023)) (lf 2056413)) (node (node (lf 10403094675) (lf 8633850937998068514856) (lf 10403094675) (lf 10403094675)) (node (lf 16174817449) (lf 116554944168020) (lf 16174817449) (lf 16174817449)) (node (lf 12765570287405265141786) (lf 7969876220142187741192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309863)) (node (node (lf 1286173) (lf 918828888023990316) (lf 1286173) (lf 1286173)) (node (lf 1126004372998013082) (lf 9150666050922397696102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407143526599) (lf 6051225691885624573972) (lf 131407143526599) (lf 131407143526599)) (lf 3375461))) (node (node (node (lf 1597579) (lf 1053944574500093963) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 8634112153373526245428) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 1130511269347491872) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 7969885260326791331908) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 98966515908636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 1008911876358930496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085573325) (lf 138004280311896) (lf 123709085573325) (lf 123709085573325)) (lf 3227907)) (node (node (lf 10537312389) (lf 864783494143279144) (lf 10537312389) (lf 10537312389)) (node (lf 1532083) (lf 819290) (lf 1532083) (lf 1532083)) (node (lf 15034212510) (lf 1044957168468213768) (lf 15034212510) (lf 15034212510)) (lf 3277113)) (node (node (lf 990879889489035404) (lf 1035922479141044268) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592289) (lf 1130496974085505032) (lf 4362592289) (lf 4362592289)) (node (lf 136355080093864) (lf 1044949472692011028) (lf 136355080093864) (lf 136355080093864)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 1080980467862077524) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1130534359360454692) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 1044953874094030918) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 8265060165114212745244) (lf 1695883) (lf 1695883)) (node (lf 15906218125) (lf 9150539935839179931724) (lf 15906218125) (lf 15906218125)) (node (lf 116562394103954) (lf 7305577260705321746440) (lf 116562394103954) (lf 116562394103954)) (lf 3211535)) (node (node (lf 10805764245) (lf 123156577386536) (lf 10805764245) (lf 10805764245)) (node (lf 12013854871) (lf 131957099724906) (lf 12013854871) (lf 12013854871)) (node (lf 123709890896033) (lf 8781316788803793485836) (lf 123709890896033) (lf 123709890896033)) (lf 3260743)) (node (node (lf 10671579287) (lf 8633913994989921583156) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1130494775330652172) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234301610) (lf 8191093043734633545754) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785))) (node (node (node (lf 1368199) (lf 16644137080) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 8634112156672061128762) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898083468) (lf 1130525563669954602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130791)) (node (node (lf 10805715085) (lf 1008892085149630492) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 9150593979034708475980) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 7674584199774221926408) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 32437539397651) (lf 1116985074618499112) (lf 32437539397651) (lf 32437539397651)) (node (lf 171531867422760) (lf 1117024657037197402) (lf 171531867422760) (lf 171531867422760)) (node (lf 1053968771877191842) (lf 7674593209172499939340) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3391829)) (node (node (lf 10805813393) (lf 8855355988668131672116) (lf 10805813393) (lf 10805813393)) (node (lf 954875284410613892) (lf 1130525562193559572) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833839) (lf 8781650066171335786528) (lf 61030076833839) (lf 61030076833839)) (lf 102263909990407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1053941275965472820) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061658411016) (lf 1130511268944838682) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 202317723713616) (lf 1044949473899970598) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81000833945388945089052676) (lf 756690506016423964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 9150539929242110165056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 138004280164422) (lf 16040714439) (lf 16040714439)) (lf 137455329968348)) (node (node (lf 14161240211) (lf 810740297943646248) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475363537064) (lf 8486511196778003169364) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14832804045) (lf 7969885227341442498568) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 18143888187405) (lf 116559775957036) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 137999716098084) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 6051252713483388846100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 12886007872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063587) (lf 9150666023434607001652) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634004080183119200394) (lf 1130525562998865952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13651122103079349665842) (lf 1044946177378304068) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385035) (lf 8486313007608072929308) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1053947873035321408) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 130857453920366) (lf 123709085556881) (lf 123709085556881)) (lf 3482023)) (node (node (lf 14295408773) (lf 918826689000734760) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 16643981402) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 4228128799) (lf 8486511174787770613804) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1130517864806744072) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 6125039690877872898070) (lf 58830516477995) (lf 58830516477995)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794660253702) (lf 1008908577555562554) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793849541) (lf 1130512369261789222) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 8191327257303536304202) (lf 2007157) (lf 2007157))) (node (node (lf 1433759) (lf 8265096193911231774748) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 128656551526476) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 6124994647185017716744) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326223)) (node (node (lf 14563942551) (lf 131952670539816) (lf 14563942551) (lf 14563942551)) (node (lf 104465551376534) (lf 1053965465221333082) (lf 104465551376534) (lf 104465551376534)) (node (lf 1013431976714698912) (lf 6272586616372495335436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490121)) (node (node (lf 14966579351) (lf 8265006135112823734324) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1130512367516958732) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 8191120065332397817882) (lf 15906726093) (lf 15906726093)) (lf 3375485))) (node (node (node (lf 2751602697) (lf 128651921014874) (lf 2751602697) (lf 2751602697)) (node (lf 128104447402149) (lf 9150639005135377612858) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 1130512370872401982) (lf 6376005711) (lf 6376005711)) (lf 8121147481)) (node (node (lf 1187977) (lf 1035913683048103964) (lf 1187977) (lf 1187977)) (node (lf 12953444525) (lf 8855473095452583051340) (lf 12953444525) (lf 12953444525)) (node (lf 8120967257) (lf 7305658325498614562824) (lf 8120967257) (lf 8120967257)) (lf 3440925)) (node (node (lf 50031738707987) (lf 7822230229749414133804) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1117015860944076896) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604253569890156580) (lf 8191120057635816423436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359067)) (node (node (lf 123705863938193) (lf 8265096207105371308084) (lf 123705863938193) (lf 123705863938193)) (node (lf 113263053914246) (lf 1130493676490096662) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192090855) (lf 1044926384021225508) (lf 132507192090855) (lf 132507192090855)) (lf 1035913685531148316)))) (node (node (node (node (lf 1335429) (lf 954862086109429812) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 8486511179185817124916) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1130522264061280282) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 1044943976610185258) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293049477) (lf 6641602571436743295004) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223439) (lf 999910175803162698) (lf 6510223439) (lf 6510223439)) (lf 7449862207)) (node (node (lf 10182836931262867980292) (lf 9150395800859894513704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080969475229286544) (lf 1080980466318475348) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 1279039888305586188) (lf 11543461932) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575611) (lf 138003608412254) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 112159514902604) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 8633941019886220738618) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 1130496975964553252) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 8781587035567761784900) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 837755299309240348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 164929764360204) (lf 9150620994035402981440) (lf 164929764360204) (lf 164929764360204)) (node (lf 1008921229322190992) (lf 5682227753418909384712) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227913)) (node (node (lf 7822230220957683957892) (lf 116559507521576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716796102272647188) (lf 131956428636256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401457315920) (lf 7010429357724455305228) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277119)) (node (node (lf 6375596059) (lf 1116987273641754668) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 1130534357481406472) (lf 5570650179) (lf 5570650179)) (node (lf 1630361895557480490) (lf 7453232285785140805654) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859))) (node (node (node (lf 13221798021) (lf 1138788) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 1080966172667232314) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323589) (lf 138004279902246) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 1044957173300052048) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 10469802012) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 112156897656908) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 6125012661583527231496) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 14563844233) (lf 1053934678895706152) (lf 14563844233) (lf 14563844233)) (node (lf 135252682260630) (lf 128649974808666) (lf 135252682260630) (lf 135252682260630)) (node (lf 6913040483) (lf 6272613637970259607564) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 53330676293661) (lf 9150449850652492824628) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704818693) (lf 1130534357749841932) (lf 5704818693) (lf 5704818693)) (node (lf 15906480301) (lf 1071984264998666266) (lf 15906480301) (lf 15906480301)) (lf 3473789))) (node (node (node (lf 756683911430455428) (lf 131950455947364) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342749833) (lf 918839883140268096) (lf 11342749833) (lf 11342749833)) (node (lf 7449731147) (lf 1130525565012131902) (lf 7449731147) (lf 7449731147)) (lf 136905708437736)) (node (node (lf 1712273) (lf 8634112140179386712092) (lf 1712273) (lf 1712273)) (node (lf 16174817455) (lf 14227816532) (lf 16174817455) (lf 16174817455)) (node (lf 16711950553) (lf 1044926382142177288) (lf 16711950553) (lf 16711950553)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 9150395803058917769260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 9150639026026098540640) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219142) (lf 7453376395475658784780) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)) (node (node (lf 15101075617) (lf 8855392017465150701620) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177349128326) (lf 1130511268676403222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 8191291207615796346916) (lf 131407411994831) (lf 131407411994831)) (lf 11275395112))))) (node (node (node (node (node (lf 548871) (lf 1053934681110429736) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 5436399625) (lf 138004279771158) (lf 5436399625) (lf 5436399625)) (node (lf 1080995317913600174) (lf 7674728331454972461094) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1155211) (lf 1117024658043895920) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1130525565414785092) (lf 14027448519) (lf 14027448519)) (lf 2056379)) (node (node (lf 3422773267) (lf 7822194198753371848744) (lf 3422773267) (lf 3422773267)) (node (lf 16174817453) (lf 131955623329876) (lf 16174817453) (lf 16174817453)) (node (lf 1558297154224275482) (lf 7305793433487435923464) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211559)) (node (node (lf 837756402579759242) (lf 8265006130714777223212) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 102816351084699) (lf 1117021358502264932) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777063) (lf 1044957168736649228) (lf 131407277777063) (lf 131407277777063)) (lf 3440993))) (node (node (node (lf 1597575) (lf 1008908577555300359) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1053941275965554740) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 1130494776672829472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1085498367919587536) (lf 8191291221909447508030) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7526974222789667537028) (lf 8633850931400998748188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 1035933474257322048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7584096337) (lf 138004280246352) (lf 7584096337) (lf 7584096337)) (lf 3187075)) (node (node (lf 14295408787) (lf 105564391079976) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 9150639019429028773972) (lf 12550840499) (lf 12550840499)) (node (lf 12913153249393756454942) (lf 1044949471886704648) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178809)) (node (node (lf 990879889489084564) (lf 136350985551916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325087) (lf 1130491476527284232) (lf 12819325087) (lf 12819325087)) (node (lf 136355549880550) (lf 1044943975133790228) (lf 136355549880550) (lf 136355549880550)) (lf 3211631))) (node (node (node (lf 4630683653) (lf 116557293060180) (lf 4630683653) (lf 4630683653)) (node (lf 810740302977712260) (lf 954865382295502906) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1495239061920104516) (lf 1130525563267301412) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056419) (lf 8191291226307494019142) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 8486367050803601473564) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 8486457149184428113996) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 7674476113383164837896) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 1252017190627065862) (lf 8855392010868080934952) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566636692) (lf 16643981412) (lf 134152566636692) (lf 134152566636692)) (node (lf 123710025179297) (lf 7969660049559096819724) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 10805829783) (lf 9150666019036560490540) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 6125039693076896153626) (lf 129207851638955) (lf 129207851638955)) (lf 3408249))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 1053944574500438074) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 1130514568553513002) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 991351)) (node (node (lf 5435957257) (lf 1035913683048022044) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1008918473428697164) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1044923083607244808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326231)) (node (node (lf 118757994446984) (lf 1035920280117870632) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120705065) (lf 1117019159478976602) (lf 8120705065) (lf 8120705065)) (node (lf 15504007331) (lf 8191075021639542636556) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 106113677910173) (lf 918833286741590068) (lf 106113677910173) (lf 106113677910173)) (node (lf 954875284410613892) (lf 1130507970007253012) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211047) (lf 8191237162221244547104) (lf 7584211047) (lf 7584211047)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1008905279020679220) (lf 11208532131) (lf 11208532131)) (node (lf 5973254153) (lf 1130494776270176282) (lf 5973254153) (lf 5973254153)) (node (lf 202317723713616) (lf 1044946175365038118) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1155085) (lf 7527028272577902870556) (lf 1155085) (lf 1155085)) (node (lf 32438747488291) (lf 8486457142587358347328) (lf 32438747488291) (lf 32438747488291)) (node (lf 14966972619) (lf 1130517868967493702) (lf 14966972619) (lf 14966972619)) (lf 2007277)) (node (node (lf 10403111059) (lf 9150359772062875484200) (lf 10403111059) (lf 10403111059)) (node (lf 16174620817) (lf 1053958868151517268) (lf 16174620817) (lf 16174620817)) (node (lf 15101305045) (lf 8191237149027105013768) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 18143888236565) (lf 8486421102795223040044) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126002723126591642) (lf 9150666053121420951658) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805726941383) (lf 6125012668180596998164) (lf 135805726941383) (lf 135805726941383)) (lf 3391845))) (node (node (node (lf 1335443) (lf 1053944576715079738) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 9150620987438333214772) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206375243971) (lf 1130512368859136032) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 8191246189211708604484) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 810733700873879580) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 8486511185782886891584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595533) (lf 1130534362850115672) (lf 132505178595533) (lf 132505178595533)) (lf 3252619)) (node (node (lf 12147990677) (lf 8633941009990616088616) (lf 12147990677) (lf 12147990677)) (node (lf 1466531) (lf 15435874394) (lf 1466531) (lf 1466531)) (node (lf 123160269275294) (lf 1071984263790706696) (lf 123160269275294) (lf 123160269275294)) (lf 3309881)) (node (node (lf 1302559) (lf 1053936877918961708) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 1130507969201946632) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355549880488) (lf 1044953870738587668) (lf 136355549880488) (lf 136355549880488)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 1080980468130512980) (lf 11074084997) (lf 11074084997)) (node (lf 10846892702916925472774) (lf 12483067962) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121510062301387) (lf 1130496976098770982) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 1044957172628963398) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 8486421093999130017820) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 13690945612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1044916486537379848) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 10134659209) (lf 11275108392) (lf 10134659209) (lf 10134659209)) (node (lf 12819161239) (lf 136355146301546) (lf 12819161239) (lf 12819161239)) (node (lf 123709622460577) (lf 1044917586317459468) (lf 123709622460577) (lf 123709622460577)) (lf 3342663)) (node (node (lf 12819095707) (lf 7822284277342989189172) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1130496974353940492) (lf 14161633475) (lf 14161633475)) (node (lf 9224435015574619766954) (lf 7231871359099246788634) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506553))) (node (node (node (lf 1630343) (lf 123154631229530) (lf 1630343) (lf 1630343)) (node (lf 1333088032240467976) (lf 8855473085556978401338) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695823) (lf 138004279935018) (lf 1695823) (lf 1695823)) (lf 2040055)) (node (node (lf 1187981) (lf 8486511165991677591580) (lf 1187981) (lf 1187981)) (node (lf 16040452263) (lf 1035940071327170636) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 8191093033839028895752) (lf 6510288981) (lf 6510288981)) (lf 3277083)) (node (node (lf 50029725442067) (lf 9150638995239772962856) (lf 50029725442067) (lf 50029725442067)) (node (lf 171531867521064) (lf 1035951066443448416) (lf 171531867521064) (lf 171531867521064)) (node (lf 55531981545509) (lf 7231889365801174908940) (lf 55531981545509) (lf 55531981545509)) (lf 3424597)) (node (node (lf 12953329821) (lf 9150503893848021368884) (lf 12953329821) (lf 12953329821)) (node (lf 116561924366468) (lf 1130534358286712852) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960527) (lf 1071984265401319456) (lf 7449960527) (lf 7449960527)) (lf 774704907143184412)))) (node (node (node (node (lf 1106053) (lf 1053936880133685292) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1080962874132348980) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1130512368456482842) (lf 1663051) (lf 1663051)) (node (lf 24696987728) (lf 1044953871946547238) (lf 24696987728) (lf 24696987728))) (node (node (lf 81000834017446539126980612) (lf 8633832917002489233436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 12885639232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1130534361642156102) (lf 16040845519) (lf 16040845519)) (lf 7986864223)) (node (node (lf 7748434236364146507923) (lf 8264952085320225423400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080959579624636560) (lf 8634085149367948017748) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 14832803997) (lf 8191246156226359771144) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 1279039888305635348) (lf 8265096202707324796972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592287) (lf 138001460928574) (lf 4362592287) (lf 4362592287)) (node (lf 8781695141208057757862) (lf 6125039689778361270292) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539301))) (node (node (node (lf 1089541) (lf 12885426187) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 105565599039546) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053955576194228362) (lf 138004279853088) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2023669) (lf 7969930296323065118788) (lf 2023669) (lf 2023669))) (node (node (lf 385031) (lf 8633886960198017777692) (lf 385031) (lf 385031)) (node (lf 1351104630041640972) (lf 1080969471202197568) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 138004683096174) (lf 132505178579089) (lf 132505178579089)) (lf 3383707)) (node (node (lf 14295670933) (lf 918826689671823400) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 15033204832) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 6051198665889813790732) (lf 53332690018337) (lf 53332690018337)) (lf 3522875)) (node (node (lf 6375612447) (lf 8634085127377715462188) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1130525561388253192) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1044923084546768918) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 15033171979) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 102261293006906) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1130514568285077542) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 1044953874362466378) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 954848889621086236) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 131955086458956) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 7305586267904576503816) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178773)) (node (node (lf 14563860617) (lf 136350717116456) (lf 14563860617) (lf 14563860617)) (node (lf 135252682358950) (lf 1080987063388209242) (lf 135252682358950) (lf 135252682358950)) (node (lf 1013431976446263456) (lf 7231817308207136849932) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162443)) (node (node (lf 14966841503) (lf 864790091213045812) (lf 14966841503) (lf 14966841503)) (node (lf 5704884293) (lf 1130514566540247052) (lf 5704884293) (lf 5704884293)) (node (lf 15906726061) (lf 8191264180520473935898) (lf 15906726061) (lf 15906726061)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 128652189450330) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 9150666026733141884986) (lf 11342766217) (lf 11342766217)) (node (lf 7449747535) (lf 1130514569895690302) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583256)) (node (node (lf 14026940553) (lf 1053928081826021404) (lf 14026940553) (lf 14026940553)) (node (lf 16174669997) (lf 9150621000632472748108) (lf 16174669997) (lf 16174669997)) (node (lf 136904298930389) (lf 7674593206973476683784) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 98967589650476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 8634112177562782056544) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603345245796859940) (lf 7453367388276404027404) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3391835)) (node (node (lf 123708011454621) (lf 954862083760619572) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 1130494776001740822) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090831) (lf 7674728330355460833316) (lf 132507192090831) (lf 132507192090831)) (lf 1053928081825431559)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 8634085131775761973300) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1130525562596212762) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194321) (lf 8191291210914331230250) (lf 16175194321) (lf 16175194321))) (node (node (lf 112710479093893) (lf 7084324429206577840156) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 1130525565817438282) (lf 6510223437) (lf 6510223437)) (lf 210014640652382)) (node (node (lf 10182981046450943836164) (lf 837761895707918376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 1117009263874310228) (lf 1466419) (lf 1466419)) (node (lf 6510338139) (lf 1044946173351772168) (lf 6510338139) (lf 6510338139)) (lf 3522861)) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405471) (lf 138004682154094) (lf 106115691405471) (lf 106115691405471)) (node (lf 136905372803303) (lf 7305649324896429572116) (lf 136905372803303) (lf 136905372803303)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 1008918476045942860) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 7822338323837052616762) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 1130507971080994852) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 1044953873959813188) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 8633913981795782049820) (lf 1187979) (lf 1187979)) (node (lf 11611234469) (lf 8855491103254022799424) (lf 11611234469) (lf 11611234469)) (node (lf 1080978823360118928) (lf 5903588682303826657288) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260681)) (node (node (lf 1237015) (lf 8265096200508301541416) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 136354475212896) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401457315872) (lf 7231790286609372577804) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3350935)) (node (node (lf 4228112407) (lf 8634112148975479734316) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 666609718516678668) (lf 6644392003) (lf 6644392003)) (node (lf 131407546245347) (lf 7674593214670058078230) (lf 131407546245347) (lf 131407546245347)) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 15436144742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 1116994970223067194) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1130534359494672422) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 8781650092559614853200) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 128653330300956) (lf 1140957193) (lf 1140957193)) (node (lf 1433771) (lf 1035940071327088716) (lf 1433771) (lf 1433771)) (node (lf 119311307415701) (lf 6051252706886319079432) (lf 119311307415701) (lf 119311307415701)) (lf 3211543)) (node (node (lf 14563942537) (lf 1116985074618417192) (lf 14563942537) (lf 14563942537)) (node (lf 1107989973884518550) (lf 131948912345178) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 7181475939) (lf 7231844329804901122060) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 10625612834976808796176) (lf 7822338320538517733428) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 1130485979774369812) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994218401956012) (lf 6125057710773940551712) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506557))) (node (node (node (lf 106507) (lf 131950724382820) (lf 106507) (lf 106507)) (node (lf 15637749925) (lf 8265060184905422045248) (lf 15637749925) (lf 15637749925)) (node (lf 6375989319) (lf 138004280098878) (lf 6375989319) (lf 6375989319)) (lf 136905708437720)) (node (node (lf 1204243) (lf 9150620974244193681436) (lf 1204243) (lf 1204243)) (node (lf 12953428137) (lf 123159530176596) (lf 12953428137) (lf 12953428137)) (node (lf 136354476007636) (lf 7453250292487068925960) (lf 136354476007636) (lf 136354476007636)) (lf 3277089)) (node (node (lf 102815008792731) (lf 8633913990591875072044) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 9150666047623862812768) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012121219110) (lf 8191264172823892541452) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 123708011454609) (lf 9150539922645040398388) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436399685) (lf 1130512368188047382) (lf 5436399685) (lf 5436399685)) (node (lf 131407411994799) (lf 1044949473765752868) (lf 131407411994799) (lf 131407411994799)) (lf 11275427880))))))
set_option maxRecDepth 524288 in
private def p31930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa461c868d01c203945ee8bbd010e012c79b80a51ecb053c0d342a998723cfc7ad86870c9618fc604806306b60bb41d483ab0552050436e86a70df23d840ef80dd01c203945ee8bbd04ee3d8e025807c9ec306347af8c231e6606440778bdc9ebf1a1c7aec089030d3cce7998191010e2f727adc64b0c7e01ac036835a9eb31a9c35c80769eaf04147aac0bd1e8b1b3c35786e1028525ce0e78f1a91431b8c3d4870a901f050403b880d8dba1f4435c480b8fa61b62112cf450756228411282651e7226847578c7101061a1c34283931eaa090c626822b04da20344b9897b101e202c5de8cb705c60a4407a83b101b60c5c61c846f0c4a32a407480bd0d961a9c37c872703c60dac29d8f229eab0894132864b0c7e18e41a0834300b209141078c5f06b609ac0a78bbc9e8b3d1c450c8a113390896112899c9e8709e465b42259d5e08946384f1d8fca1eea757c6870d0a022c7a142259d5e08944508f1d19660b8c041806b12120d3c62f806504120b4c12787090d5e1b3c79c830b076230e47a280db08de122405e8f5181d232a27a2cc390d1a021c0448bdd0352308c0c887ee9e3b020c757822500d6228479c8f2f05c60d3c62f806504120b4c12787090d5e1b3c05e80dd076230e407080e917ba32a40438f3701b6308c242850119453b4622984369d5f22847a349918cd63b42112c8a10d0e3d1465982250752205e06c8532855303fc0828f1c844b0b8c1d58f451966302445089091e72268434386850c9618fc1ad806d04b20aa46388f51184604144bf8225076a205c65188a7811a3aba40bc6850842205c45342258dbe1aac35486dd0d4e1b0c082808300c6089401b8015040e313402c805504e62fbc5ee8bbd01be064c049497f80c60502112c3ab00c61b7436f86a70d561c9c354899104920da44bf8c4d044a00524c8c3ab066e0da24bfc24906d208bc62648a798461a1c34284210776106c4bf8c97132205c424988a703e6036a7a8c0630d0e192c31c80890316006c07f810d17de0d0c1248141189a1b7419d86a70e4e0da27a2cc0900c6228479c86870c9618e47a88501184602240c58f45003600bc07f810d18e22fbc0a383430dba09243538c4d0e06081c19d804504613d4e12786b18d621c327a8c9a1173e1a144d28f4f8abe16dc7a6c6b70f39228634686850186032406b81d7039e07246598c231872147c2808f33194610dc450899f0352114c2aa4f4b8fce1e7e3ec879e9e931c3405e86b10da53d1e343824a9e6f1a1c79b4f458d0e1a147a1c2e905593d0634383b104970b8c1d44243848600741254f399e7e30e40d786871e720ec41d44f3f835e1a1c0d881b31846302479ec0891e6d3cee104824e9e7306bc06580d91e7214cc6594f398d0e07040de8c0918463cde087818a9e6b1f443654f33831a063c0c88bef17ba3cc602980a49e5f1a1423f847b1e5b325c7638ca29e5701a47934f2980da0bb410782628f6b184435ac6b50f693c9e07a807c9e4b014403e4f238cce1a84739ce730ced3c86323863f04ba165278fc0511d213c766118f1b8d0e3c66044818a9e2f124c2994f158c9618fc1ad4f138d0e1a14178860b01ae0ea2767c4f5094e3b3a10dc2190436194a0f9c51903e53c4627d8ee69e1f198434a4f0d87aa11b2785c6690ced3a2e0b881968faf199c35146b38d661f5c7454f098cee195c77b87c68e471f643914f07825e3bfe3318efe8d6f1adc782c7d50d113c0e2d283129e033be429e4eff864a0d0a77ec66f1dcd3bee29f8ef98f0a3bde35987d70d1119ee32f867a9deb199c33b4ef3825e3bc632f832706853bbe29e8eed8eda1f643c24eeb83da04c40d34ee98cc20c9c09b83429dcf197c33f47bf8f7e18d237ac6f50edf1f2c3b74ee58cbe167c336867c9dc71df43c587349dc31dac3bac7e50ee93b7e3ba87e50f8919ee2cf867a9dbb03e41894edb8d0e0e2c1c6833305551c963e587249db30c4417e80da83e707cc04d81a89daf191c31d8e889dab0ba41534ed385ce0aaa768c69f0c1e1f8c3f287ae9d9f19dc3c3c53d09871f243e58786897712ec06384c29d9b006c01883e68427084c108838e9d970e2c1c78ec98116084417482aa9d270f247494ec7811a12341e4843a9d8b198c1a0438f8d0e0e3a761c4051a313b0603783f49d7f1d3475ec7a90dc53aee19383409d73033406980349d6f19642bb8eb58d121e443e587da9d67084c10a86529d6301bc24683f49d5f123c21d4ead892e036a755c51108d13aa633686809d4f11c42554ea580620f141e3813d067e194a751c51108d93a862ee86948d07197c3414e9f8b5e16ac336867e9d3b01a407a827d00f93a6e034828100f93a6607c83189d2f049411b80349d2b0b943044e93811a1234219454d8a9a1a52747cbb30a022eda296c08d07863a3a294c52d01ae14a2748c06901ee01f22a4c1cb0a9212242974e8f889a12142194e8d890e0fd2745c6570d113a2628c86949d0f10742828e858d121dd4741c7e50fa93a0617582ac9cff085c1534e7d8f8e1e3e3ec878e9cf70ae4344871d0f6e1f7273cc5dd1cef144434a4e758ca2190c12e835a8a47194432181cd039e0d62286c5230a1a11f434f4e738f8a39c63f287e29cdf04540c24e6d967a13c45834e6b8992132c01a4e6989ea2a6233bc6570ced399e25084a715d9) (ReplayFast.packedGroup 6 0x1c1613c8c208daf0e4c35dc6d90647192c31f835884e70dec1be832306420a2435d82731fd22e9415986e901ea1a3431c864b0d0a1b5c0d383431f462f8c45b46d78c9618fc13b814f06b509ce1598c13175e1c145e886d917f603ac7d181a1185606cc7f68be700c6050436e86e30fa21ea436b870b1fe23cec0228c5104e630fa382c2b504fa30fa35dcf8b18261c1461581c51ece2f4406f86ba8e0b039435d46d9839a3cda35dcfef00c20acc03b86b90d761f443e987050db23cec6288ff117a20ad41388c3e9fe302243438fed17ce04740c681870312030c00d80a49fdb02243438fec9fdf0224343803900762f445f38fed821a068c0c44f8b80c2020c34382e31fd23fb41d480d7035e074c0eb81c917e2307c60580e502821b7437187d10f521ae436880bd08fe11ec23a8f8b18313fb603083ab0762302c07283690e5e1cb43c087a90d821c2c03b8f3b007a303c1388c0c9fd30b8c34381cf1fd20ea27f5c1ef03593fa60e78f371fae18e4325863f0d0a0c3417c834306b609745188603145a3f9e2f380008d6f1adc3984fe58d0a0bc4245861b0c0d1f8e3f287e30fad3f8e60885b318313f867478ba49fbf122c06d4fdd880e31a27edc3bb00293c4e12e8f129fb303ac7d14fd7821a25ca798c0c301923cc25f1cbe31fae2f0c0c78bc69faf06540c88be097c72f8c605819317913f5661881b318013efe7df8bf103622fca7e9c1af185206c40d98c111e6e2fe2389c7d10e253e2e7c584529fa31a146338ec718c93f3e342843708a610f47e6c03901293f2e104857b04ad3f260328f3b04aa15ec6324fc78f861c227e2c14117f13f0e37e86bd8f861af27e0c7e50e61114e342808d1d8e10dc5ea8453191d3efe0d981b918153ef662b857b19193a0e3e986c48d571c5435587071e751eee31a86891d061eea7ddcfa90d453ee632b8faa9f6f323c78b8ca49e3b18d478e878c9f6b3ad42b947db8fb61a227d9c05501491abe35780bc9ecb3d947d146af8d9e1abc38482549f63020c03282091f260a543838faf8fa61c5279acf350e113eb60328f929f571f5c7d4c6b70fc53e9e0d88191017a02547d2c6cb0fa21b0a7d1c087009602927d0c6870d0a17945364f658d1a054c7b24f9f8d1a012c02681aa9da312147684f9d88fa12046464f9b8d5e3e6636780bc9f2f01940338c549f2b123c2994f93841209427c8c4890a653b4604386851da13e3e1dd83f29f1b00bc1584f8b807201da7c4c5b3077614042144f3781123cda7c3cec719253e160318f549f0703fc082897318213e0660b8ec718313dfe03b800302813a6e0278e9a9efb02347bdc48501b53dd679f80bc9ee31f0c3704f3f8dc23cd63e186ce97df2fbc60f81c117e12fbe0dc81bd180924862d98c008ebb02040418c108e071f4436e46a780c63d5a118c063007a039403b80bd1e6a1ae2112c6870d0a085c15840018eba3ce43748c391e7e3dc4626834f1812018c7ba81410dba1a9c35c800104ee2ef401e80e500ed000611282b300023dc462682c118e2081c79c875d069e302403186e918723cfc7ba81410dba1a9c38182310dbe1aac3548083010e2484654804917de00f47488bbc97df1a1400a83b50872328c1dc83e9191508c601b805304620cec5f74049840e020c22f84531916328c02483b90029248679c834f1812018c3748c391e7e3dd40a086e10d5e1b3c3ae822500020b04638808305da1a343438685093603a47bd83ab0752075c65985551e5e14e405e8963052224827bdcf390dd230e479f834f1812018c7ba81410dba1a9c37c80e903c614d429c852919653dd607f810512e6308a3aecf711e7201b462680010eba09941368f6317793ce67b88c4d18be099c79c8f71189a317c10280650002021c3ae822505c60b04638808305a63dd47bd824f0e121f0c7ad86cf01b611bc05e4f7b844a00041608c7105a6020c03281d719663cbc7bcc0bd0d9e1abc3848f3a9eeb089400086e9187203940748bbd1952012c7ba81d31e293dde17f807c9eeb0b8c34383a905fe3a427a9cf5301793dce08281409ee3000416482249edf06e40a04f6783423d7a7b0c7d10e0900065ee86e91872038403f800103ae074c0e78cb31812308c0c8810500c63cfc0a086dd0dbe1a9c35586f90dd6078428f8178800308943748c3905c62f74159868707520eac000818d03223d7c611400181c23cfc03f81df0df21bec35386ab0dba1b1404980010006010401c814117de2ef40a78c089e831f4c375475d844a1a1c06180c5060a0ea2112c6e904491bbe3428ec708ae114c64b8c8b07fe32a2374c1c91e810aa628f8b3a844b08947578c71010630e479f82a9018603240eb81d3039e32cc6048c231e5e3ccc08286e901c203940748bdd177a32a402580a9087a114c22f8ca3191614041dc817908461bbc3d4875c8dd3041403180830d0e1a147b080bd05120a2c0bb8a5b0dd2147c35386f903c13d8608280631e890aa661c8f6105513d4e7a986d285533abc63882a9069e317c169820900ca30e479f86871ece031406e83a90756077c07a86f9177a1a9c1358705049d3d9e7578c71044a1fc4154834f18be0b4c0328c391e7e3d6c0418f6705c63db23f8c68d0d0e1a14043808903521fe414687f09edb1a1c1d480db075611bc0ef8f6b817a3da679a86f89ecf)) (q (ReplayFast.packedGroup 6 0x184134803d00ed3f361ba839a98f70414040900702ed1b760ed813f10ae07648108c790dba31cc2078c7b0a8a14a236ec8571826041404080e5035e035c061806102861b743e886c30df2408c0f08535097a10f422f8fcd17a1408e06180c9031e06445f38bd100a6117c053502181ae033c203840d18ea31cc1e083f4a00f1bac3e986fb1fdf078429a85289eff00f4136807697ef00e40c88092970331c47f98c4c90af192c31f86d9039e0d7c0e281d101ae03543428ff5200e215c5fb8b8090af1a34041807f010a30a45e78c671da21554634853910ad2e068038ff5038a07440e781af00c22e046308c2901ca3dfc81080bc9eff3fd461480d701aa1a34342868705ba31c4303861f0aaa31a429c839914992e067bf8b81039e06bc030902300063fbc0a082d51ee9408e7bf8b81039e06bc06b80d5019e032403086850d0e408c0c4802f006203fc21d81410dba1b8c3e887a90d721b443a68077017a099416a82d704c631dc64085790b223e3c63a4f7f81be3dfa811d00702d62fc40e281d1039e06bc06b80d500c21a34342868720463dfc81080bd05aa0b5c1488c2b1902181c30f855518f2409629c8a4ca0432e040d7806120421b3a7bfc16b17e2071406b80d50d0a03940738c3317923b447bf8c30a04706340b58bf1038a073c0d7806101be408c159828b017a1b2c3e886b900ee09941d98186a047037c5c081af00c2024c36390218f861b840a250079fea2e040e281d1039e06bc0308c7d186a31b4072808305aa408405e86cb0d9e1f443e186f90dc20eb4803502183a2035c0648685203a407e64f8ec70876324c1e18403190d407606b80d50d0a11e423e8c931966406e2c8860aa03316cc64f4bf7890611fc7978bf70c15405616e8c709eff16cc3e48c3897ef16444078c9497031b640e88c05039e2fec80a8bf71702301c407c0d701aa1a142c3860a8d83018436087810e1a093c0078005101d1b0603086c10dca3dfa80bc4831e5d405636c81cf0c9618fc126835ea02730dc30e8c38a02330c47638c2ea01f1a746384c2598523fcc612500d8c4a0c5a803c1af01920184343814103be03fc803500b8a723da605e8f6903c540261598312a00f06340c450059ee63dc437650038c3a180a800c2e50c153ffe7ff8c229fe708447f94fff86ea31c23a7c73f0e9d3ff604386850d0e0b041564ffb8c3a181a7fccfa501793fde17286269feb022c5c94ff38d0a1a1c04582bf055d3f0e7e181de8513191c31f868505113fc61ba81769fdb030c1894fe98d7a1b1a7ebc37505253c9e0418292830f0224346868705c20c4c06180ef030e3c6c08681ac97e3089436c864b0c7e3fa45f84f138d161a1434382cf183b0b7c1584b938d0a1a1c5c94bf1844a01c45f0c6d90c9618fc0b08fd706b120b603080e50366077c0a085379ee21bf2112cf1317c2089413285370a7701a40268f268a6f08941328685174a018429b83ab0a760e843748f5b181609b413580e5181a303c610820f069e098c5f88fbf0b16305c0b3882d183e051459886dd0fa21be428f81e2905b14a42a2840718351f562948c1e8a77192c31f83590a6e3c4c3ea8be08a6f14dc11282650d0e14ec17183a9019e030c0e9831b04ca192c31f835b04da3034610820f0c4a098c60d858b105914ee7898be10c9618fc0a883588a6f0894132864b0c7e307429b8c130a763fb418d82e106ad14de60e868d0d0a1a1c37482e318160ea40eb8c1f0aa614da364c7190f021b2229dcc1d0d1a1a1434380fd01f2306c60585590a7629841ca8ab09fdb1044610862518353f9e333851f1d9d3c4e3468119044a3c4c1b083651fce3fb40d3833b181a1a147f884fd0a52307c7d98be311d2147c4784fb3810e3eca7f8c68d034e1a14442890317c63ece07782c91f653fb6325863f02aa3fa637483589fcf046434686390c7e1a1432484e50cfe2c9c560811b120607bc0d34f138232192c31c83431e253e8e0fe85589e271a145044b93842e0b9c1584b818d3a30224e1cc1b105b101c60b45378a6e2cea3eac14d07651f2630f86068eef17842ce476d8fce1cc63ec87768e371f2c3e442258d0a08944a947058fb21db21bdc32106f51b5e21d8c7684e7192c31f8356844b09cc325863f0d0a1a1c36b82e3044a1b640e783a906b60bfc186825d1386180c7f389be844b09cc36b82e30d0a089417f830d1d5e270c60887050d0a303c1698fb10af2179c3018f38844b1b5c171864b0c7e1a1c1d481d306b61a1c17183a903ae307c0e98bf1035e03243748c0b04e209dc7898225181a2e940008c110eba120c16b82308d5709741ab42b784f231fa144c5950b32125430342738c9618fc342868704e61b5c17182890db2073c1d4835b061a09745398a6d0c063f9a144c6d705663abc343868504e620b44158c11056e303c169820905110ade31c864b0d0a1a1c1388c0d068227341168a6685131aac14c42738c9618fc13987310fca1c6c36b8f5b0faa1b641ad80890d0e073c0c3818d04ba0b8c1d48fd70db21a3434286e904e209dc186830b035a180c04780011fd20a241168b810bce2e12144cbf5056e30945d480630366020c14480e51ed91f5613987310fca1f545c986888daf1b5c35d8c129f1731dc23e8c8084e71b5c1394f3781160b7c15646d787261b5c325863f06ae) (ReplayFast.packedGroup 6 0x31dc2d98501166105b60b68f2f209a40c480d8857007e3fd43ae81af00c2415c0f080bd20aa301e34281d9187e00020f0cf2f209a215c01f8ff50eba06bc06b80c30d961b343e887d30df21bac0bc810517f62fcc0eb8c0503c214d429c8c0309821894603505782da3cbc82690312036215c01f8ff50eba06bc0308bfd017a3e2482ac1d720a7318416b8c809f1300fc7fa885701ae032434281d900020b5c636850118ce10ec1e1903297fb41340d786cb0fa21be45fe8fef20552ff636787c30dc206bc0308f731e5e035c0648685180a14046008bfd08753cbe82690312036215c01f8ff50eba06bc030813f03a63cbc6308c8105ae02f436687d30eb241447c48c76a0a3413406b80c90d0a10ec7c0c403078631ca0b6d04d2036215c01f8ff50eba05c40b68f7f03b6071c0e4901117f6318464082d71f013dfe80d86d700021a140a18c3f8be22cc20a1c6d703a600fc0c6903110ae3fd43ae81af00c202f436586cf0fa21f0c35c86e1187e06440a18bf4846309b41184bf580c22f147d98f7f17e930fe0d78061028e2fca36bc18d209a40c480d8857007e3fd43ae81af00c231846408c2b05ae063c0c880bd17ce2f443668fb31e621f4c61f82b30d521c5436b4323838e0c8a81ad03518e12fde80d885701ae0324342904917ee10ea5f2cc29031e2f92827cbf9178a2fd47989029840e40a20a1c061028541361c9864b0c7e052c1ac439b87560e6a825c20d04161eea824c03f1fea215c823cbf1208b3f8c61150438b6610a2820c69d194540fe42b803f1fea30440d7806103aa40ee7b98bf8a06b1a74636501585aa4052819c40318c540c680d83f1007e3fd442b81af090211fc2398f59184631c40008cb319523b4464081cb03aa2f741ba8c391812064463d501f8876319a80dc0d70d0a0354303861f007e203c2038ca6a02340ac63e81c918693fee342901a88430b541ba8011002605f421082989f3b11f43429031090612040e58c2c9f0f3b1c64f4f81835e3e1c7c246d7807e3fd463088570eba035c06480610d0a00f41038015052a0ed42d986d69eb33e7464b847919453cbe63e81d517f53c5636580bc98a73b4463b4c4b9fea31ba01fcc53189600fc8198ffb1961312e79780d701aa1a1401f860b0af23c540e38857035e03240308687203e312c60580e51eb23e041588033040610ec1df808518313e063ae8c1104120efa7acc68508f611fc7c04c4ba03e3cbc06b80d50d0a00fc30585790c0e3c540e381af00c202046258f59205a0efc23d847f202140b6073861f18653d6606a80c90d0a1a1c1018209205931767ac86ca98970394040901f1e5e035c06a8685007e182c2bc8607035e01846258205077e11d47fd861f194d312e6258c5ca03f31741348857007e407c78a81c70bc2035c34280d50c0e312c809501f9ff63082625c03f1e2a071c81980d70d0a0354303860b0d1a191c31f86871ff6187c2cc8c4b0aaa329c7638ff30a72328463785011f9f0dd452a4c5d807e3c540e98c5c9f0f1a1423d847f18ee3b1c63a4f2f807e3c540e98c5305b231767fd8c7e98a7317401f4c51832214e4449403f9e2a074c01f8c15982a0b6c16e8c50982b317c16c8c80807f40d478a81c703a640cc42b81af01aa032403086850d0e00fc62f8c23187232046598f2f010202f436587d10d72305463882b1042240846264c1590ae308c04081af00c23cbc05e86cd0fa61c5437580d701860324342837504120a4c1598f3302f614046518ec70876325c1e18bd38806322a01fd0351e2a074c81988570d0a00fc62d8c7d183e2f4c6368375182a11f42408c2d9f0e327a60acbd318da082442b8c1f010206bc06b80c900c21a1405e86cd0fa61c5414c85b3203d2f4e42b8c1f010206bc06b80d5019e032403086850d0e0ac40198203042210ec6238c9f04d211f41df85790af60fdc649403f890640d442b80d701921a1401f8bf1181e2f4c7f18ec70876305c5fbc3c3080630525e9c857035e035c06a80cf01920184342868705623ff47f9803304062f1c606807f04d20efc2bc857b07ee305a01fc483206a3c540e381af00c2020405e86cb0fa21ae401f8bd3184e40846124bd3890640d40d78061010202f401f86cb0fa21b0c78a81d30d3a020406a80c90d0a1a1c63082ad1ffa0acc5fb8bd080e71a74630403f890640d40d78061010202f436787c30e121b343e987590d961f443618f15038e074c06b80c90d0a40ec7638437087610f481f83c309363b44616803f00e62f540c88fce807f02046298bcd007e064404a4073810201842bd8f9300e6100c7d38bd2985b30bc2018c2ca07f3c5434281d3090606bc0308081017a1b343e9875920763b1c34e8c79207b101c63a503b8102120c34286870d3a2e5c63b85010b66296c214903986ee0ef634b83bc9e931a143438f49185540de2d98a5aa06b3c540e381d32066215c06a86850d0e039406f80e7181630ac61a8c39179230cc7fe8ed118523d2661883750b66140452d43bf9e9209421dec3bd077e1eea5fec3c308062ff2819c64b0c7e075c0ea835e9ff7035c06a86851ff540c6342847d09024042817c5b318c140b61588c28a057072c0eb8c2a8f7b1f643de8634a0530acc14950278c4a0c6a811c7c30dc23dca62ec0d701aa1a14303861d18b91b0613586c0a043))) (q (q (ReplayFast.packedGroup 6 0x50c0248c171d8e3fec82440498286215c01f8ff50eba06bc06b80d500c2012411881c70392072c5e28c07017a1b343e986eb0e2a1d641fa8ffb0d0a0fd47638bed05262f9c082817d06ea0ddc5cb8c7d18ee0ef4821429398120a4c64043f597fe319463a8293820a0dd40be42318092050c42b803f1fea1d740d780d701aa018434286870462075c0ea8bc50dae0a4c20f8ec707ea114c37587d30d9a02f47978f8b06ea296c63d85ef1871114e0bc817b020a0dd45fd43f581aa035c01f814303ae2f1442b8ff50eba06bc0308f2d148202f2149c6d7046207540eb80490286215c01f8ff50eba06bc06b80610d0a0fd414984531d8e3cbc7c5810506ea40140be4453992e30bc7ac84770322114a149c18d07ea1b5c06a80d7007e050c11881d7178a075402488571fea1d740d780c300c21a1405e86cd0fa61bac38a875905262f947638be7020a05f41ba86dd18552f9e5fd8c010842410a5f2cc7506ea2fa21fac6d701aa035c01f81430462075c5e281d51fea3cb45fb42318092050c42b803f1fea1d740d780d701aa018436b8231178a074c00082d717f23e0c1fa900502f10fd601f8ff504621b5c06a80d702862f1400082d718523f44603804910ae1d7406180c900c206345f28191179e3ecc0298c3d014e00f4136843d00ee1ae43e887570be2109a118c6d7007e050c603804910ae3fd43ae81af00c21a1405e86cd0fa61bac3ac8be703a600041188179002204145ff8bf91d8e410c60042318d0a3dfc7638f3310ae00fc7fa875d035e018405e86cd0fa61d64024823118620fd482142318d0a3b1c0c68857007e3fd43ae81af00c202f436687d30eb21b2c3e886b9009206445fa83f520862f5c7d9823118850fd606b80cf07e93dfe0c6814310ae00fc7fa875d035e30bc5ff819117aa3ecc1188c409e67063442b803f1fea1d740d78c2917f206445e78fb3046230f25f3c6cd0fa61d6438a86eb0eba06bc3428be702f605e40088bed06ea31d46408ec7208631da5f3c1af01860324342818d17da0a4c7998c7518563b1c0c7819118ee2f9c5e885b300a6109c21e80a69e671a14343837517d2296c7638f318d3a4062149cc3919023ccc1ba82b302fa003c1494beda06a3182490c6d5017901260a18857007e3fd43ae81af01ae03540308685009207240e581e1178a05b460380bd0d9a1f4c38a86d708323b1c4908b9d0d3a327a5cec3750b6614042818299173a1a648254beb980a14046004921996614044074419992e1a746494049828600fc0d780d701aa1a145f681d703aa01245e2892117d6107c7638ffb1f160dd47978c7b08313cbe604847d1801107e0ea81d70286215c01f8ff50eba06bc6179007083d2fae7fa8c651ff63cb25e2cbc505aa0b5c63a8ffb19012f167fa8c6118ca3fec80a492180922fb40ea81d70286215c01f8ff50eba06bc06b80d500c21a1405e86cd0fa61bac38a841f1d8e3fec5208bc502ee003c0828299124230225e2cbed0092290436587d10df2075c0d783751fde30aa520c6cf0f861b8481f441f97fe319463a81051fe101265e286d7009210667ce8c38809300fc7fa81431e5a02ec0b78171031a215c3ae80d70186033c030818f0322012423b847d08a62fac5eb8c8d1f663cc462182b3007a081c14987170f861ab400a83f5876a0fd2024c191017605bc0b886850d0e203c7998bdd08e2107c20c82b3059232a45208297189a012438b87c30d593cb67e8847d18e12f165f681d7007e3fd436b8bc517bf40548294bc597da075436b8171031a050c42b803f1fea1d740d780c30192018434280bd0d9a1b3c3e987c30dd61c543ac86e117ee2fa47638bc5187240ac61884210b66109414b843d01220acc0558bc8978b05c40c681d510ae00fc7fa875d035e01840c781911ee62f7c5e28fb3209d2fa60c68c2f031e06445f48bd51f663cc48148c4097ef215c01f8ff50eba06bc03080bd0d9e1f0c370903a97db050c42b803f1fea1d740d7806102da301c5f681d90dae000416b80bd0d9e1f0c3708bf7187f3dcc6024bf7807e3fd40a1816d10ae2fb40ec86d700020b5c603875d035e1a142808bf71d8e1a9c6004bf78286215c01f8ff50eba06bc3538bfe97db00fc0a18c071fea05b442b875d035e018434281d303c20dd416a80bd17da1b343e986eb0e2a1b5c0bb800f05322fdc6498cb31d8e40625fbc14317ed301e06b80d50d0a2ff480b8c93203a3e1a5fec6850c0e3fec30f8c9308ea323a5f6c18d007e3fd40a1816d03a6078416a837510ae1d740d780610d0a02f436687d30e2a1b5c5fe8c93196630d4763818f0322327c5f68bdb0b663cc4159829697fb07845fbc5010d3a203e3428f2c8daf050c01f80d701aa203c7fd8c9483c31a1463a8c7d1d8e140463b416d9fa21404636414397ee413480d803f1fea1a143438c3f02da050c52d81e103ae318464090510b6631da0f0cc3f02da1a14343814314b63cbc818901b07e2215c01f8ff50eba06bc03086470c7e07646038001017a17ac2f281e114b229747bf8593020a18942038c02828730fc0b68f2f209a06bc0a186d703ae40ac63d8bfa8daf30fc79790312036215c01f8ff50eba06bc03086d71f1202f236bcbfd028730fc797901b02de1b5c0eb8f89028530fe826901b007e3fd434281db039240446308c8120a2) (ReplayFast.packedGroup 6 0x3640108685077a3b1c046843b07861b5e34e8bd3192d0fd61de802104620fd47fa900e8463023401f86850d0e037406f80e704620ac401280db090a3ff45ec43f580420e4c60a83bd202e06f40408061017a1b2c3e886c30d3a0fd2363c039012d12de5ec840717a90fd604680810d0a1a1c63882ad05620acc01982110872313421e86ef007a025c5ee43bd8a020ef41fa82e318ed0fd62808021208105b6072816c877b00842808ca307ea319c16b9017037a020403083bd017a039461886e90d8d0ef6010850119460fd463382d7037a018436787c30dc21c2482083bd18ed0fd601085011946405c0de80810dae0fd425b46d781be3ff45eb46c78d3a31da25bc0610d0a1a1c0458b930562315c01280330406084416d8c4304d20efc2bc83f71f790ef625b83bd18ad12de030826b1e750fd606680210a02328c80b81bd01020184342868717260ac462b821105b6310c05e8269007a3172010c2e507ea122c01086850c0e186c65843f585ca008465283f50d0a182c01084071926161465843f58042329424a840719250ef61a78f7317d50a3e28090331fa1050e2038c7880430b94280803f0d0a0ef401f868d0d161a141fa8021011a0a3a010c68507ea181c01081430a0200fc346868718ee32641d486e908a6155461885391051114e7ad8ed887eb00840a185010d1a1a1c2488c770a3e293437485548287140401f868502860ef6245860707ea023421d802707790fd624586850c0e186c6504143807e1a34345868502860234248828f886e10ec01383c310ad05d6077846c8287050c16a8501037a020403086851932039c23a80bd0d9e1f0c384828f0c1615e42038c8d1ff6315c1048256828714040de80810d0a05d40a1808d0922009c21d43bd8d0a02344498436851f326424a84071919050e28081bd010205d436b8fd1077a050a0bac6850d0e319c0458b9305620124101821108a500860b9817102ea0a3c01084b705e20fd463e44b7980a00fc34383f518fa0ea41d5882d083f1ba461a402185ca0084245803f0d0a181c20f808d086e10ec25b86c5804e036a20fc02109161a14303861b0a023282010c0210d1a1a2c342841f011a124421b843b078611b404786c505e20a4c20381e08d8b1a2c342841f011a124421b868d08760f0c23680270db9107e0108501051e05d40b8803f0d0e2fac63b82f107520eac416816d8dd230c2010c5010d0a1a1c1ba816d004a008401380d101a60ac480f428f82ea05c40b9868500d60a3c1fa8c7d05e20d3c62d841f04d600fc1788687075201843428ca501ce1b1c3628c9e8d8f329404084710d8e31b41698f788d8f329420b816b0d1a1a2c342868701160ab47fe86e905fe2f6c23481a90882223a1fac0810d0a1a1c1ba8c6d01162e4c17586d70562316c64f820304220b646238269007a0fd4652841f89161f221fac0610d0a039c23883bf017a15e4366860b0fa612543548fdb19250a3e03586850a0205b414781e107ea2fa47f28ec719410fd6343806b02da0a3c0f082f1007e0ea4280817301021a141fa841f0d8b023424880db0622181a20fcc9908ea2f921fac06b02da14040b8841e851f01ac0b6850102ea05c40b9808100c21a141f8847f07ea2f9c24d848b17d20a4c63b80df0072023421b843b087a0ed404a86c70d8a1f0c3e986ad0d9a005414780bc97d3122c323863f0d0a0bc47f2860b069e16625f3c17302e21404035816d07e211fc1fa80810d1a1a2c3428be5011a124421b843b078611b40478be705e2101c1494be78d161a1404081730a0211fc5f2808d092210dc346843b078611b403586dd807e1b725f2c06118ee3264073834f18ae0b4c520c20904d63d4a1fac06b007e1a1420f848b07ea319c630808d086e0bc43038893896e036a20fc06b007e1a343458685083e023424884370dae10ec63083c305e2215e23686dd81de036a20fc16b007e1a3434586850d0e319c63b8c9901160ba45c982ad0752315c1358ffd060e1ba417f81a908d222642aa8893094a223a0b6c50102e60204342868706ea107c0b6808b17260bac158820304221b5c6468453090e1f2236bc68701161a1417582b10066124421d445380c21a146468c9918ae310c24a80e708ea0b64134860b0af20efa20fc3750a0205c40b98081007e018434283f108fe050c1de849b01f6122c1fa8c670462023421b80df0072036c21e809505a23fe21dec501007e1a34345868500920234248843708760f0c23680ed080e036c1758c68828711fc1f885010102018434283bd0936122c1fa8c67185208c4046843701ca00e421e8fa705a2050c30343f58916191c31f868501162e4c17586070c16186c2cc43bd8a021a3434586850d0e01240468491086e10ec01983c308da023c203823105d60ac2024c407193100fe34280d501ae215c02480df01ce00fc5e38c1b1da21f2482443779fea2fb2191c6850c0e3fec30f8c8e807f00fc0e48322852731f463c8bd10a02314a118cc6d179e31a42808ed118cd050e30f8c68807f012407380df01ca00fc7fa868518522f246198ed11862050c61c85b304620e4c808850100ea257413c8c368463012407280df1792039c6198ed1007e3fd461481431872192c31f8f49186a07541ac41438092039406b80d50d0a40b43034049807e215c06b80d50d0a)) (q (ReplayFast.packedGroup 6 0x12463a86e9185e06c424b86dd091e11bc040806118aa0b6c135816f017a3cd47e443bf80920084244840718f2125c36e846f010201843748c3303620efc7fa834f18d2300c537c2d71ead0efe20380210912012463c86e9186606c424b86dd091e11bc040806118b20b6c2bd826b02de0efc1048c688d5312dc2f38a72896f1a1c7d08a6e8093008401f804901ca039c25b86a90a922e4e78b8c2e8d5314747db45478912124c64744b78042012407280df01ce1b4c0438bcb06ea037401f8685172614bc5e984b71da210dc61984570a8e1aa25e9c06d05c2036a5c9c021091e2e4a369cbd90a922f2225bc3f10c8e18fc3428687170216743698549186230e461385b3096d1b4e64c8ca90b661b4a5e5cb9d0a9230a420f8bc8973b2f6420f8c68972b31c420f8bdc9703191c31f868517012e4e02480e701be00842448497105232645ec841f18d20dd42d986d301ce1a1434380751246293613c8ca684171bac38a875904151b4e1f886470c7e1a1434386d318b11aa6204840319090bbe046868508760f0c01384370d160b8414780db01de3a8a024c0490d520082024c021007e0124237853285270bbc7fd42318c8e18fc34282e50c0e182c78b8a4c809308c416a81bb0042020401f8061017a1b343e986eb0e2a1d640248b9304160a4a5c9c049004200fc281853297230b843428ffb0c0e187464a4a418d0a181c30f86998c3a329a281c493092e325a024c23105aa02040dd8061017a1b343e987590e2a1bac010803f1482082c024852f041b10242038c9b0a8a3262024c23105aa02040dd8061017a1b343e986eb0e2a1d64520820b00421224024420b86ea0b540dd80810d0a1a1c28184210b66109414c882f052e10f40078207041a082c159869902ee063404887bb17222e5402a80ac97030b94303860b149b18742cc4a418042101c449c03f0a6620a62448497195108c601086a904611c5e7f480968d5300fc7ca4231804200fc1188829004200fc3548ff514821b5e7fa8717007e14bc20484070dad1c5e7fa84891fb91aa638b82dd037600840b7889285273c5c646416f8116020403080bd004200fc342868705be3fcc20f82ad05620acc101816f1e2e323436687d30d521b2c3e886c3010201846208bd5007a0a4a0b7c08100c202f436687d30d521b2c3e886c3149a00f45288c57179a0eec0b74a5180c215ec13483be949b1b343e986a90d961f44361808100c2310c5e583bb007205be0b78092912700fc4498a419e2e3192449c03f080e3e446344717804208c438b48299e2e3d6238bc03f0e2e3c5c64b4717807e10242038caf195212242a2852e8e1b1b2c3e886b918e2022c5c98c5f20422e02118c03f04611b5e634854518d508c624b8532804308c401083bd8d0a3b1c6498403080e321c2968ca4804300841188cb30102327c1de80dd01ca037c0738c3517b632943748c7d083e31b42d983750dae32c417086850d0e09e43128923062e09b41648c468daf1a1434380df17b6107c63680e7194a02c46598c5b04120a6438b87c30e121b5c2f38a730ddf189465846d78162018403a8f928da7167425bc57b14d9107e16f8ffc877b00841188cb3193e11f4040816b00c20ef463e83f518da0b5c20f8c5b069e2fbc7ab8bea883f00841188cb307ea31b416b841b810201843748c35036229021fac08100c21a14343808b17260ba462d82b105b6080c1088c4704d2093c38687810da602f40d8841e877b00841188cb308fa020403081bb05ba02f436687d30e2a0ef47fa8b9d18d90ef60108231196611f404081bb00c20b7405e86cd0fa61c5462d83bd18da16cc1ba820905310ef61188021196611f404081bb00c20b7405e808b0d9a1f4c35486cb0fa21b0c118808100c21a1434382df1ffa0ab41588bdb0566080c01c82938d8e024c20d816f82de0052118c021007e0ef425b83f50462039406f80e705260bb442b42318042405c04081bd04620ef425b83f50dba0b5c03080bd0d9e1f0c37086cb0fa21be401f82e1051e20a463c834f0d8b3dcc60143f585c20fd225bc021077a12dc362808d0d0a036421d83c305c61bbc0f046c5811a1a1406c843b07863b1c36b44b7877a00fc25b86c501ca037c073829310af0a3c3748c328d8b008480b8081037a08c425b86dd05ae018405e86cf0f861c2436587d10df21a141de8ec7007e0a3c36288298d0a3b1c01f86870a3e101c63a83a90dd20eac0f18c2e8d8b1b14647428f811a1a1414746c585ae01847e58c58896f00841de83f58d3a0fd20bac3c302e90fd63428ec7192e023401f840719520a3e24280fd0d8a10ea118c685077a008480b81bd010200fc34383f50dba0a3c7fa8c6105da0ea4118834f07561ba45fc8c29020a20b47c281710be22942147c3f5077a0234342828f096e0364174843b1f020782377c40318e512de147802107ea1b741de808d02d600fc34686850d0e08c415682b10066084421d8485096e305416d83a91876316417f8ffd0dd22f342aa81a9184e09b462844b78d0a023434382b1006610e421e843b090a0ab41598ec7202e06f40408061017a1b2c3e886c30d8e3ff425b46dd80023202147c685077a3b1c0109017037a02040308c71189e0b6c14782311f361b72147c3bd011a1a1406c843b07860a3a36ec70905b609ac7e443f587ea) (q (ReplayFast.packedGroup 6 0x1c340bdc375104a1a7406d80fd1951041e0b783f51fea0204030810702f62f7c05e86cd0fa61d640b7817b07ea3fd4010808118760ef4244848f1052314c64c417b892e122c652410782de0fd41708ff50042020401f806102f62f7c05e86cd0fa61d64083810998c231e436e828f18a631da083c08100c202f436687d30dd605bc01086850d0e1c341ba8a5b080605f434e869b191604240838b9f195214b482085b50f7505ee04086850d0e12442458c9918f22e6c5fb8c6882df0fd401f817b02de06ec5f386e90a662f320b7c17b07ea3fd401f816f069e101c4378b91000214cc040806118da30fc16b8f74972300fc1498533192521be203816f07ea00fc1708687069e0ea41d586e9072605ec24d8ff500421a34342851d1732155436e82930c0e30bc229853910dd05be0bd83f5007e101c0b78b91172e31f478b8c74978b314463b4b979fea008401f853308431a143438c9318da32cc7638375206e327a0b7c08100c205ec1fa82e1080e2f1405e86cd0fa61d647fa80210d0a1a1c620816f172e318436e8c751d8e108463b4c4182f62e441fa43bd804202046598c6d077a314c64f416f82f60fd41708ff500da00840b5803f0d0e05bc07c80db104a1a747ff416f8a3a1a740b7483d888220f20bdc3f505c23fd4040803f00c21a1c0bd83930dd20ea45f383ab069e101c62a80011732310416b80bd0d9e1f0c3708c3f0926315e7b98bfe987f018461f4b998102018462b82d7017a1b2c36787d10f861be43708f731731315e0308c5d17f2408c37e4c5580c2125c24a8c9317fe30bc29c8f730a6f14dc0f14c538776410a5cccc5317e529763438a4a82f7101c0bd81bb179a124c63a417b880e0fd47fa8b9917be008404080610d0a1a1c05e86cd0fa61d640bd8b9718c231d436e8ec7092631dc63e84218b66108481c8a5a82f70fd47fa8b9917be020403080bd080e126c010868b0d0a1a1c0bd869d18820dd452d85b30bca17ac52e8a590c4e162c649848f19193106636849318c930ee7fa86d718d91c3634e870c97330fd47fa8021010201843428687092e124424a8bcd080e31d45cc8c65192632345fbc37505aa296c05e85b50d361b343e986eb17ee05f25e6c1bb037a31f24d4c49b0d1a076c29c855513512e4e61582d5185126a6342868714aa2d54148839918c10fd601f827307ea11bc400895917023c5c620495985c6000480b848108fa3edc1478f591e2e327a400c46f08e614cc5f543f584e60b8c01f8f5b00421a144ac83f51002316407e828f0f92036c62b8001011621dc2d98c4e90032564139803f0dd220042998c6a900309cc01089591002320400048018d0e0b8c01f83a90d0a20021fac9590d0e09cc171803f07521ba4010868d0d0a126c299855507ea309c62d853916aa21bc229860716ae179400043f58dd231ac34382e3007e0ea41c980210d0a0fd436e88018c0e114c186826b1001256613986e9172625640d88c6b091230ca4accb9304e625640008081135231ec62c848718a9106e030841a93532e4c13989590002033434382e3007e0ea4374802102d61a3434289a918b2309c1478c57077631cc16b8c4f1fe6107c1568c3b179a06a417f826d032222424d4c95904e626a40004b9384e600fc3748407190606c45c98c6a9907101c24d827312b2000434382e3007e0ea41d586e900420204030868d0d0a320462a8c271e2e155462d853916aa078c2f88f6a9903020463dc06105b602f436586cf0fa21f0c35c8709083709ac03b8005049d0fd616d808100c202f436787c30e12309401f82e30d0e0ea41d58c7b08360fd46364c258dd20184135824f1e7608146124c7b8102018416d900a98e709cc3748c2705c600fc4ac8001018e03347ad80210102018405e8f6d0d9a06443e98bcd0eb2107c8218c4e9353020403082db0af609ac3574959819a00fc13982e30d0e0ea43748021010205ac030868d0d0a125c2458c6b12b23164619826b0d321abc1698b9d18d2023c0c882ad03520bfc448495984e61ba424b848b0d1a155424a80cd0d0e0b8c01f83a900421a142038c9318aa30bc29c826b14aa2d544ac82ff055a26a41468c6498d706f40d88c3498bf0b4c79d4c5d9852314e29c81e298a31a14045902f10ed1f2634282e50f91311e78b846f007e14bc7ac8c8f0a5a1514641840f19213106237868517020b943038ec70c3e329423d8c98986f1a746528c6d180f03f45f74bfb994a1a746544bf78212041c3dd46998d0a15e434c860297eb1f4c3ac4bef81160b7c06d4bed811a10da5f5c68508ea11c46164be98d0a1a1c04582ad0da70c2406d4421a086108c6308441083e2f420bdc6cd0fa61c5437581bb0102203c38684210d9a1f4c3ac86eb037611bc06380cd00420204407870d08460dd421e843f088205ec6458bdd031a015c05344b7989e107c5e6416f89361a342aa80210d0e32cc61c870d0a723f3a024cbd1083e3182010c03f004201240b780dd01ca037c0738be90da60b8c37480871866122425b4be998f21524615416f804200fc0b7853297cf05ac0d88fbf069e30aa42bc2e310ad2f962a486e918f12f563428a6f811a10ea25bcf5b01b50efe30685e7096d05be024802109260efc63a84970dba11bc04080610dd230bc0d8816f1fea0d3c6328a6f17fd05be0108493077e) (ReplayFast.packedGroup 6 0xe641478bfa873300840248109182a03640668bf1007e1a1434383990db2062c01780ff056202bc07280df206a0c242d98c311ece2f5a1ccc46f01b203340108bf10d0a1a1c6118c0f18323f8c0428ff3083e0ac46068bc70406037c52842b78212008420382b7009210847fa90150d760e620bdc69d02f510860108407056e01240848c1508410ade06c80cd00422fc401f85031e2e123c15b85b319191086073846f01b2033401f80610d0a1a1c1cc86d9031600bc07f82b1015e105c7638fd117fe020c7aa40af88de00845f88061015e020c05e86cf0f861b8420c85b30282300220cc06102823022057c46f01b2033403080af010a02f479f8fc48733039c23780d9019a00845f880610d0a1a1c60b8c231d8e3f8c60c8ff3083e0ab40428c0d178e0acc05e803d08823e9404b430998723d9c5ee42318042061e61181478d3a307a084c021007e1a3434382e507ea051c1fa82e5004200fc346868704621064118810907ea00841cc840708421a141728607004200fc036829317a63b6460b80f9061e0c240c344218d0a0b9411886070c3a0084325863f06be1b6461043998d1a1a2c0448087011a2f1c234883d183108c608483f505de008401f8687019a11bc2488497009208c42038c1b19321b640c58085180603fc52583991f0908c601084970092125423780cd07ea0bbc172803f00c21a1c15b8c1701060b5436c818b017a2ffc07f8f4482130fd41728021007e1a343438109028f304c63c80891ebe062c011810d0462125481e410987ea0bbc1728021007e1a3434381470212106660d832381123d7c0c58023021a08c619180da82130fd41778147004200fc3468687080e04241498c1701123d7c0c58bd3021a0c8a084c68505ca0fd417781470c0e1874010810901123082084c68507ea0bbc0a38b811d8e01bc20382e50c0e187408482d50106008401f80610462036c0248beb01f202f436587d10ece328430e860d07ea0bbc2f0802117e210747538cb10a72404a177c021007e039406f80e718662f647b38c1a828f008424b8049092a11bc066810905aa020c1fa803f00c21a1c05e86cf0f861b84177840718361b640c5814718050bbe010803f00c21a1c60b86d903162ffc0a3c0ff028d04261fa82e5004200fc346868702123fd46348c1101123d7c0c5810d05de2f4c191c0ef01f206b2177c0211822022424a8407056d01ce010803f0d0a1a1c6098c61011201ca084c2e5007e1a140848b810c16181c037858517d231ba084c32305ca00840668491092e125408482b7015e012416c82ee8647037c0738b9c85df021423782e500c202f436787c30e96101c34c8f8e856f008401f86850d0e305c0398c648213008401f86850d0e303c0398c4e815f008401f86850d0e306463380739f1a062a024c1bf0386301436c8c1e8043012403980e701be039405980af016203740108081007e018417186e910ae30cc6188bc9010e107c7ad80db1852121c2458c2f0002314c3ad87c30dc21c246128c27069e3dcc5f94049809200fc010807301be039c19181090d0a09cc170828f08321b7463b85b305de0adc4ae4419807e008403980df01ce0c8c084827305c20a3c02480dd0d0a1a1c1ba8a5b104a2f4c2448f3100420c8c139868705de3d0c48f43778af62d8a024c07301be039c19180e5179601241bb807301be12dc07280e717960c8c5ca803f004210842a3841900de30da2a3c6470c7e0fc42bd859d10e230da210c03f004201cc06f80e706460424323863f0d0a121c2ce84190af62d8c2f2869d0dde041a084c6470c7e1a143438c7919522e741ba869d14b632942d985eb19322964763848f02121672191c32307eb122c3e4432380e6039c06f80210d0e31e45ce837504e60bbc526891e85df01d4039417b8d0a30b20b7c10503723e12083c68516d217ac5b24073804200fc34283f500da3fd4170807308de041c0b78323202e05ec36e847d021203f406d85ef10ed05ee80b8021007e311c210416f820e11bc17083f108f211fc084828f0f923d62084cca519320bbc297410788de11cc23b847117d6203c297829305de3232039c3f502de01cc0dd8be70dd22f945e6407382de0fd41708ff500da0084040816b007e018434686850d0e041c03986e907520eac1a7817b064600042a382d7017a1b3c3e186e1021203f414780db010e21dc0d485b30fe630c40c88bd68a8f00fc6348c2917f203f408280db105a021c0c88bce82f70204030820d077a0b5c05e86cf0f861b84084848718ad042603086c480e7041c0b783f505c23fd40368021007e04241918547172e05ec039454798f21b7407e828f178a036a0bdc68702f501ce0398c708213151c08483bd0b6a1a7421045b598f2121c63a43bd821232a42438c96841b31a42438c648213122c24a8c8e820f05bc1fa82e10042041c0848a410419042608383f5069e05bc7fa802102120836000820d020e0fd401f82e1069e05bc7fa8021010201846018bf9051e0b5c60080bd18a62fd4366420d81021a140828b310be23e12084c0810d0a122c6348c0314ba041459882911f09041e0b783f505c23fd40108081007e01840838a4117be02f436687d30eb204242da83bd0a5e0bbc36b820d18a6224a2dac08100c20fd47fa82e102de041c5208bdf017a01b4010803f0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e23e80210776003c145c6251775003e3438685105629cc2f383f2800b01c413982e10d0a125c303861d18fe09cc170868500e2125c303861d194209cc170868500e2125c303861d05260fd42f08ff50eba061c13b80f507660c4c6258375096e001480983f501ea09dc0368f63083100161ba82d505660c240dd80bd0d9a1f4c3758715052e3f5c0078005040e05f420e80970a060a2c8094503988a0b245ec44b78526125c343806300ce1fb45ff81d517a50a2e1ba82d5061206ec306828b017a1b2c36687d10fa61d9c3758715052e3f5c007817d02ee10740ee8ea688a73c94631443b883230cc0718bc8883303a40708bd8861311e42388c8e85170b540dd8308830f00845dd407184e63fd43ae806d00421a145e6828b175e31dc6308c2b18fa09dc07a847b0a0201c436e8bdf0b6621cc0c38c7518a61d643e986cd017a03847b18bd080e331f423d8c2b1fea0fd41498c7900e231d44d4853900ce02f436887a90efe149a145c2731fea0a2c64f8c6706ea410464f8c310d1a1a1c1fa8555204a3262145c2731fea0a2c1d9843b186a31b41ba83ad083110ee80783750d3a10641d68c3885172f3413982e11fea1d7431c863f0d0e0fd414580f5052610ec22984b704ee0ecc189831b0566187433e85470a0603a46148c3506ea140452f8a3906ce247a2a3c68718663294634850106ea0eb451c4503817a1b343e987150dd632c42808c6f06ea3f5c007817c896f0b545c98c6d18d214044d4445385c211bc23c8bfc88771a342aa868700ce31946498c8f185e0dd429c882685271254149428b80422eb41ba828a886f075478b442181163a0220dc2eb0c15062e010818a88331a143438a39147a14041dec5b319650e662d0807c86471b4405e4309817a1b443d4873d1f990bbe0758f64856f31e463b868d0d161a145e88469035211040c888d0851f007403e428b8d1a155401086871fc22edc5da8ba70a722952144c0f5004a00740bd423181fa121c06d420d81fa078624480da83171a745db40979ff2025a0c3c021175e0fc4037868503c201f4026804b1f3e2f8c474417b850601f20bac53916a905b68228224828702f436787c30e123f2a0a0c6250b5502be64c80e9186101c663c80e9185501260108ba701d22ed201fc2890c050086343803f009201c405782ed07520eac1a780210dd23efc0a0848f064500860a18049015e00fc34382ed069e0ea41d58ff50dd20c8c0108141092e00020a1c049015e0d3c03886e91f7d0086038802117e23f4c2d98fd482831a1c044803f031603fc7af818d0db201c40a0882d038230d20a0cbf3036e3012057c0710092008401f864b0c7e1ba41ad86d9181606dc60f8f17015e305a084c497170101c602480710286050401f868705da0d3c1d483ab1fea0234374816d1ebe062c0848323031a03fc248839905ae00020b6c03f00e201240a082ed051e1a1476380211385050e024803f01ca039c42b414180e21a147638049004200fc325863f05c60a3c1ad86d9138501c6024802117e200fc34381411fea0bb41d483ab069e01c4177816d028602247af818b031a03fc37483f5073216cc0004071809205041768ff502ea05ec02480710dd22f820bdc687009200fc1d4802117e21a1415b8c1105220a2c37483f502f6181c2298307102105ee60d8c0b0d1a1a1c24b8c1f0aaa40920bac14102ea04263438089007e062c07f8f5f031a0124176834f07520eac7fa806d00c21ba41918399018e11bc0418f6d017a04245f94175809205041768ff50042306415b875d007e012434383a90756008403086e907ea302c60d8471017a1b2c3e886f903c614d429c87d48283192c31f8141028e050e072804900421ba460541418c9618fc0a08143028f1b641ad4143809202d40108c19181e0b4c16d8c1118463fcc20f8eaf07ea30345e382b3183600f481084410e2d05060248021007e0184325863f05c60d6c36c8c19181e02140a080bd08de2004520895882831b2c36787d10f861ae4384841a821301847a240af8a66101c2104073810a3e12024c02117e200fc34286870212012460986dd0112062c01880730b6631dc763843b18ea12140a14073809201cc16f8c608093042401f868d0d161a1405780491fea0b84191820d056e126c0468437087605d45e94049830e042460a80af007e051c191853305be0084024823102f61a1c044803f031603fc36c802117e20184042847d0b662fe40a086e30f521b4405e80e501be30a47b38bce846300840248687011200fc0c580ff0db201846388cb30832020c80b86e30f521b4418480bc828f008401f8c1718463c5c0a34187815e00fc2998109015e008401f86850462023421d80311e36061a118c10907e23054057802117e200fc7ac823106460b7c81a80831e621a1c044803f031603fc36c8021009230247c2830981ca037c18443238d1a1a1c19142b78042411a057c2b7015e03640848ff50d7608321cccbf9105a30a2106c02117e200fc60d8c23051e3f8a057c021056e108402480d9019a04245f8803f0d0a1a1c60a8399077a12dc36c818b005e03fc158820d0b6602bc763828f191d02be05782ef090e323225bcc1b090e305a210c0d9019a00845f8803f0d0a1a1c2448829091e306c64c818b0b6600bc1588c688733042415b80d9007e) (ReplayFast.packedGroup 6 0xe6603783fa8003105c00043778cda19ea1a0c6631d750c261e48eb085df03dc74d42b780422ef214bc021176d0a4e0108bb4852300845d9428f80422ea2145c021174d09ce0108ba2831700845d2417580422eba0b6cfc300ed051e2b4803482871edc38e41098bba118a05ec54f098102be03783fc8093072c299403f85b201940dd8fcd1e761c243e1873a8003192c31f8147000a1ba417183930d1a18e4325863f0d0a1a1c1ad81d307520124000808b1fe6107c757818b03520bfc00e814f05162f8c0ab867f007e089447489030a023ee201fc64b0c720d0401f841d1156234c1b2888e807f22bc448836511d5000602480050c7e192c1ad86e9072600fc00080af0a3a1a340d48685029e2f8c7dc890302ae3bf2057c68d0dd206a4342814f015e2f8c3fc40af8dd20894635868d035203d40e98f5b05c60214342814f17c623a43fb850118b630d46368bdb05a602ba01fc63f0c960d6c7ad82ef000a074c17180f500961a1c7bb83a88003001431f864b06b6074c7ad86e905c61a34323868b035200fc78b81090b3a00040b685b3189e30a45e78c65032215ec3fa88e7041a107423488ce807f1a3400286e90352012431f864b06b61a2c01f8c0b183e05b45e383f508d2306c2aa85390882050c466403f8d1a001437481a900921a1c171863f0c960d6c0e983a9007e02f40ba8c34817b1a340d480bd02eb14043f98143829e2f8a05ec0cd0d0a31b4139829717b500fe00286e918d6012407a863f0c960d6c0e98f5b05c6021406d846f007e309c61a8c291792019416985010b663ce41fa8495087630cc61780bd08820eec36a8423020f1cfc3b0403f800a1ba463580490d0e0b8c31f864b06b6074c1d48f5b0c8e050c0ba830d050600fc2ca80010bca041a0bac0050c7e192c1ad81d305c63d6c02480f501b61a3437481a9010a1a1c0ba85b31e720fd424a843b1f2e053c5f188bb05223db20bacc4f179e0644448826718de3a6c61e414385c603d43748c6b010a140462d8c6d17b601941698191015f03847b640498d0e0014171863f0c960d6c0e983a91eb61ba4010868d174a2e9c5d5804901163fcc20f8eaf175206a45d0829305fe0c1c18282670322036c44888991fc2179424b8bbc809300845d58065174a00143748ba703621a1c171863f0c960d6c0e983a91eb602145d682d3051e0a4c04380ef015e036c000846f02ea083478b804902862ec20bac005000200845d586e905c6191c31f86851fc205d41188bb10b3a0dda0bac021176e2e9c3468685176a15540ba4293800a1ba40108ba7174a0b8c346868b0d0a06a45d0829303223f843fc820d176a11a422088d0851f00845d68ba5174e06c43468685051e16cc04380cd177a06a45d082978c0e064418387f10fdd0a4e0108ba7044a1a3434281a917420644474428f80422eac5d682d30b6602bc5de428b8d1a1a2c7488468800b1aec0024273877a31b2105c08903a208320c5c6850d0e307203ec06900f900fe342803e8167013c74e40af810a019401086850d0e0b941fa8bb5009211c405e86cf0f861c240578257040608241588bac815f0b9401086850af2180c30e8bba800b00141398ff502da02bc610400581660014010828f175d02ce139800501663fd45ef828b051e0dd40dd8ff50eba0084323863f0d161a143438bb3177a11f40c585b30396152452d820b1e2e1f4c5d886cd0e720eec20c829304f2189c2c986a8852700845da8bbd0b6611f407c82e107360c4c15982970e321e043af84a308490a2e00282731fea0084325863f05162eb2059c273000a02cc147c64b0c7e0a2e0a98358816700845dd80af85c21a142c3900280e3083c122400f8186031c299400584e601b401086470c7e0b84002800f175e09dc057800f18ee09cc7fa8c61000a1b742d98021175e03d413b8c2b00da3d8c15b400f800a09cc170806d0042191c31f800f176609dc03880af88a60a2c312859304c60074748407180e2003c1498021176603d41398277000a328c7fa8c6703762f7c170875d0d160a2c64c80af0c4e11dc05e80b3051d0a4e0318067180210dc646428f81ea09dc17086cd0da21f4c3d487150e7a3f5c184900881673fd46338021176601b4101820704c6310c0278398801f001413982e11fea1d7403686470c7e003c13b80f505260fdc0598453051618941df40b386ea02cc07a82771fea2f7c170806d0d0a1a1c145860d0a0616cc52d820b0fa61e9c2f98579051d140e7a88c3887ef03d413b8ff500da30a40708f63179d0a4e1398ff50eba0014007827700da0a4c22980f504ee0b841fb84b78c4a0a2a229c0f500fa007c74643f780da191c31f83bf8b260a3e1478262852709cc7fa875d00e2001400780f503762f7c036868b05260dd41458627077e1064249817b0b16007c1fb44198d0a1a1c7ac80bd00ce20ac2d98c96877f0dd407a827705c201b436686d10fa61ea438a873d06120c4c15982971fae080c10382630732013c2d98c4c861306ec1d58fcc852709dc7fa82e100da1a2c634829318ca0a2c31382890b16098a149c0f504ee3fd403683ff08a50a2e07a827705c20ecc18d400f83763fd45ef80210d0a1a1c5de8bad08fa16cc1ba8a5b1056082c3e986cd0e9202f4024800f17620a2c0108ff5175a0dd42d986850d0e29cc1df858b1775)) (q (ReplayFast.packedGroup 6 0x2f9643887da97c729442694be187aa3ada5efc2e7042e098a5eec27100e12f6e170820f04e2098a5ecc057015124c64a083d912612f5e2f58ef70fce1fc25e8c28d0ec5087610e821f0ca52f3e107827504c52f3623e83bb0af60fca5e5c08508f61b5a5e4cdd10886373a5e3c133068d210607782c101511fc633586a08fc7072406d47c5892a0e62389c625090e12fa36ac2df057e1b0e10882a6884f1f8c3e2429987b63ada0b9c55f0ae902561eb83db1081004e35a87cc800f11f42d982d701c6110404a86c30e261b542128427000e004c3f881730531024e7f48092978b022c17480da977b17542514101820204146994bbb82263c625dbc05d00692ed610382b51e4d2ece2b286710ca52ec606380c50c0d2ebe06c80c7175b098c5d5c01d00f92d962468b64975306cc7ba8144974f1aec3f5877b0d3217942db831d8c521a7a18ac31d018a0c525d2c39d065a0e225d1c519014606b2539c1fd0a1e29ca5d0c7830ab12e7e2ae8572973b14fc36287ea973713f42898552973304bc1a148258a2e20925cbc50f08312e560868182972717943504b918d3222625c0c5d30d292d961e480ae94e715642a987830765297e2b88a5d8dd61e821f7c65b14a213621f2c3e5003e0fba52cc4a714ab16d435a861694a31ab42e44a4d87b615c2359c6b314971f1c77a4a41864e0e3a51cc7050f1e15c431784d286fb0e541be49c38d0a1a52369c0a30da526a619383428b773c1433e85ba92b316d448fc6990b79239e3318694919b13b42a848bb8d5a1f3c33b48998bca16ea449c1f7076522463c2853c911f147c2844877898e21ce3bc88718ede1352437c4f11de9215e17483a8907b1b2c2e5482d8f8e19da415c2390f5520a609c83fc904f13c426a84d302320f54369c1ad08da076c24d854085ef0bdc36941f583ea07a406d4825826210ea408c2a30945203e78283211f820dfa406c2a30711200619383888ff30c841bf47f784220aaa3fac71b0f4106660ee81988fe7157c2de450b898e142a3f8c08508fa1b5a37dc08701da036a0f9c51903e6036c04381a883bf077c37d80928fdf2fb453783c31d451fb6031870d1d7e25fa3f2c56307ed1f8628981ac8fbf1f7c67180df1ac51f7e07280e119891f76172861f091618123ecc1cd021e060a3eac27f20191dce1718773062d1f4e089832703051ede07a80510f6d1f4618b80d9097d051e2b581468b1b16342c786528f97145478747c985c60c621e6c3cd0796194a3e1c3c507cd1f061d887bf83920ea23dbc28300f91eb624a80ae8f570c9476247a981fa409a3d3c06b03a6036a3d1c5d5086d1e7600c807c8f37188c34a47998a2a1a523c9c2cd0d291e461d4878b865a0e3a3c4c5db059d1e0e17181d704191d860eb87608f031824303877f8ac610da3bec5f701b51dce2ec86948ed3121c1cc476780ba0f9a37dce830df5013e027807c808b011419d811c8ecb0f141f5416d807206440b647638d6e0de23b0c2f11d591d7624983988eb3174c21b475789263b0239ec73d0a8d1d5619083788ea7145421d474b87823b023a4c03307d11d1e75982448e8b197c34a46c98d92024a39fceb304911b4636885ca8e7b1c2c39dc5cf06d11ce62a387379142140a397c0eb00f91cb61e083e88e5703c422f80a8878b0f1c1e286528e3f01dc40685028e3b3ea434f471981f612f21aec6a90b910d561aa864506b9025e03f80968d5f0194357471780b63a9238ac1331d2d1c3623d8f8e8e131a1c765417b80de05ea118c06f04611b1e03f86c68dff0b4c7d846f788223b0a010c0211d1d01de03080768aeb19642ba4177810205da127c065049d0a56041829482f302040bc417d810205f2049c07f01251096042842487e7019c1f9425380ca094a12bc06504ad0946032825084ab019412a414580c60512213c085084d025603f8094867b197419e44d98cb6136226bc65b09ad135632d84d48533020c14c4429810a10a2269c65b09a515de32c85768ae319642b845738cb215ca379c7cb0f7d1bbe3e587988dd71f2c3c846e38fb21bca00ac7c300291b863e1872a8db71f0c36d46d78fa23c5236ac7d10ead1b463a387448d9f1d1c39b46cd8e8e1c7a365c7470ded1b163c587888d771e2c3be46ad8f161dca354c78b0ec91a6e3c587548d331edc3d1468b8f6e1e6a344c7b70ec51a063db87528cff1edc3c9467d8fca1e7233dc73f0f5918e639f87828c6b1cfc3b445ef8f021eaa2e8c7810e5d173e3d4872c8b9b1ea437f45cb8fc21a222e4c7df0d1116d63ee86888a931f0431a40158d5a00520b6c0e500c205b22a3c06518bd140e08280631edd13ae28b8eea89d3022c76944e781163b52272c65f1d51138e0378e8c8867023421940ad810e02b2054c08701510d163318344886b023421a4439811a10e2251c6850b95098e03682628563022c15842a781160a9a155c08b05550ab604582ac88a7022c73f42af81160aba1c5c687071510ee33084e4886f1a142e740a7810e029a052c087014902ae04380aa88471984275441f8cc2139a20cc66109c50ff633084e887f71a142e643f98d0a17421fbc6850b910d0e3318342868f198c1a343f58cbe19f21dfc65f0d010e463438390871b1a1c1c643898d0e0e221dec0891cdd06160448184830702240c14189811206221cdc06f07f1) (ReplayFast.packedGroup 6 0x16f20cbc11b09b21bd40cb4f2594b22c9278dc4a70c2d3c560ee81969e1f08ac75b4ef980fa058a775c21705ce0ac276aca1b1d96287a769c65d101e2922768c9f713f63b2e32c8ec38abe2562607c65b0236303a1bfc5bd0c62157c1bf89ca86fb0df44e64ebf89e22832525cef71495246e1b3891a9d773d3444c4c8b93ba276c4eb8c879dea157c3fa85bc98bf144c62f4c698d0e31a2641c66b191530f61ec8c3c8fdb07043f6411f8936047a020c103008131e61738c78985b320c6434ba78bca2e9a0dec511185905f60de817c973707c45cd471381fa1c4a3eac0fd0fa91c36033870c99c70174671452f83a214ba424c519109130562888c1482f703d40bd46c781be1b1a758c687031200c43428f5d01ae29bc0e780049d5b07444524ca78b06329a397c04b0e5d114e17384529d5301541244ea58ac216f274ec56112b13a6e252853c9d2f13e42a84e8f83fa154a746c3df06bb0d742244e8183ee313273fc32d06ad39ce11585729cdf17943084e478b4630ba717c55f1895373e017801b048d372632785989b4719441ad4d99840a099c1274c638412318a6c8c0590279358e1ef81729abb143c21d487981fa03e42ab411f880e047a37bc38f057e1c2234dc69b1a4e1bdc694469b90f21a6a692cb2307be2bda68dcd7b1a2201de01c80769a2f30dc3084d0f840a0b641274ce384fe0afc666c2110489332e32983c51963159c01a4caf8cce39cc34f4ca98782138a274c5850f59024e10b84e880ef037c0498076914b045478c488b81ca01da297c48f0a5d22262ea8569085e0fda301c6031112227411588a49113089c11488b28c07222444a822d1115180630080d90c05329e320863b0c8e193413c821b05c2098a652c0570149328e00f8ec098e315ec6384ca18a3206b264fc51507f9326e26384d28a833be42a04c998a961a520efc0e103bd325e75f83f2992b07044bf411f9c62103472440418082064c08f4c918db61bb21f3c027002e143c1f34c8f8bba0292646c023002e13e409e4c8b8bce15f22cdc59b0825321e718840f1c99320e20184091c7d21e620484071cb5219e1698fac87cf14441f3483b9a32100468842918366078a000c0010521110e68d8443198d025604a883b07b2211a34dce49082239322cdc69b0f9d165e2cd86410b2d217e0d98dc6909b199c34f48498bba028c2364803872a1f5a298c13d02c114ae116857680772154401852b007616942538866807700ec3fe883506c221e440f403b9dfa13ec01d452b8a56200a01dc803007614ae4248c828077200c2988027002e0fac06980cf00de01a401d859f109a21f41ed852b10b7343c2038e2e8077216c01d811910863bf427683db09b21dc433f885f190b15742b845319006129c42a403b8076200c013801707d6321a01dc3ab100614c401d880300de01b4203840d190a381201dc03b01ce19cc13580770d7e173c1b745319916034c0678069004e005c29883eb1a1d322e40180d3019e01bc03483ff0a62345a643c06f190e101c2068da2990f01bc0348ccd07fe332a642c027002e0faa641c06f00d2393c640c4071a5921e63378c7a9007200c77e484981a6033c298482384ae22844bf4803900631fc06980cf00da14c441188490c4a384a424cc7f1006033c06985311046169431280691a4a09ac3fe48238af2034c06880c100de01b426086091c26391c2bd8e5e900731fc33c80d3019e03040378069004e005c27d8531100613046928e4707d6100c71c4803804e005c01285a50b3e200c424887907d631ec1ed8247104608ac6fc4c7f8cde0fd263dc06d00d60c941ad4891988a224263cc21717be0c0c1554c778c9a19441104c7585620cb41c54c73840a31c616d825098df158c1fc4c6d8b162f3a635c5fd0ac6164a0bcc103032605e2634c0a51d1202a20bec50102f9319e07681a1014931961e8865298c70b4c12b467b8cf617ca630c6631d4107fe0ff84b50aa9317e0d487e1021a3c620fac4b503ea313262ec3631415316634c877a98af01b4131802b01b53156343869498a713241f44c5187b6313e2af8570989b144c2aa4c4b87b215c2623c1c917892e9e28f8ba70c5e18ac2db8f4b0d3d2e9e28f8ba7187531162778c4387b628e2268c62f09a215d2620c693187f06a40d38053015130f62ae8571088e1aa43ca4a5f8bca157c52f85b69877147c282477f811a022c3bf4c398b560fd261bc6eb0f6530d675a8b9e9867157c7da4c2d811a021c0168019185929362ad8a4c98631284307416d836205b2617c66d07e930b61f584649857127c29e4c29893e0f5c71c4c2789fa3b9a606c511181930960fe83b2984739c43504c15811a021c01680190baa3052610c2231d6d15262a486ad09a5307e28c8468983b07bc0d44c1b886e0fe42e98608983317843504c1787b6134a606c5d9181930561f5846a9817021c0448c0a982704640d54c119b2a064469b4c0f8b961b2c0cd4c0d811a021c259846897ff022c5ff8c0d0322064c6cc4c0d97fe021c0458d3b031e3572605c51303ee06a2604c4c709a9301601c807698071ed42da4c018b6a19fc2b84bff810e022c0448d551b9206546c84bfd9f521a82309c5b50d6a184a5fdc55f0ae52fe62638bf78a3e3a1a5f9c51f0a0d2fc60f783b297d7021c044851317d307c40d44be7898e))) (q (q (ReplayFast.packedGroup 6 0xc1c46448fd882e2da453a830713b522fe263865d050e105c53685a50b3e248c44b88f7117e23f411583db064215743358f1d0ae9248e263811b12462da60b8850b1dc61fe2491c92314cd29b6497862705be121447549238b4a167c4918a6d045615741ed857509ae2afe35687948e430a1c52d88e9161e2d7408d8720939b2dac4b1c36313991c8619089630e423f043aa8395139b0c1c5544963867a08ac181895c925f124417588ea86ff010c1bf491f9d0a142a1bfc287082e0dfc76849018ce20d5a1bfc65b1e0a1dd44808ec306fe272c5088171116524064e68a15116e05c428548eb856200cc537487193e6258c4fd44a986c62aa222ac35902c707340878184812f0d8c54740438086058c20b8287012e144434386950caa18f422a84a9050e3d5a431c4910c0d12a6288828709522c9c52584ed06c6154c0fe8a8c8953237c288811b1662131c3ed8f050ede1dd426a850b09da05ac2a8855310c60e2c25a84ad188d11562dd8a08812f12a432e89011eb219745c8809708aa21c42788ba7190e2392438cba711d5115632e811b1ebe25643ed84f10c5e21c204bc4550cba046c7af8ec309e2025c5af4901960a2cec32e887310ef13c452548739dbe2daa425c743098e13c443944a989523784501884b10ee13c46438ba7142123662de87a10e363bd243bcba71431212e50b8a290bd3247c3a144a99466285450f86b713f5115632e8ec311f1067641e819c85331574600404399161244242846f01ae031c32f81630d0e105c21e86950a22116422a829900850e5e277809790ee1d0a021c28700862f1432e8f59125e2f12021c201050e0acc76a865d12022c9458b8b0f11b22a44425851f03ba37a46f68de71ace12a42f48043012e0e5c3684901850e3b5432e820112022dc44788b5514a30f6c08d84c714a2135a480c65d12023e0476f8aa903ba13bc2a0c4a70a8124064808abf170a3e3c5b44ed59daa3b4450a8f258cb63b7e74287428533322c2428163053115f63d0876f0dde135c26a84010af9316662c87428edb129c307441b943e28c44fd8a15145a147c3a1876d0cd6179c34f42998d0e197c34a8511050e105c20d82989bc327cc4b1c9fd174e27d220dc41b0cba3d64497c65d1722197475d8f3316be23e43a184c709de3dd220dc41b14363de44fa441b883624bc5d38f79142124be7bc8a28853331fc20b86870cbe1a542888edf08aa3cb433685a3125e2dc44b1822b053124be15f8f25125e3b9c0ad89531bc22d0a792c65d1e493e0647488f70a3e129c1ed8e389ee713b477e4f2d85fe16aa76fca1f146227ec50a84c718761dec35a8f1a9b4b19b42c9492f8cba2964497429996e20a6458b492f970a2c945b4892f1b49322e5378c7987a20f3c5bcc32d16f12f16768865b0b752de632f86870cde194a497c90102362c9248dc1eb076515b62f285eb16f112be28f8afc883727cc5d389fc82c70a1c20b830702c612bc215849108361a442888627060615b448d892f178a1974761836312db0d844b64bc59e663cb2497cf7f15622b0454886b71551246e181891b1e863b445e28ec314221adc5154743898e30ea35bc4c7187613c476f456d853e167c2b68c791dfa19e473f86870702194c1ad81110999106e21584af01ae0c1c3438287082e1d14160830308da0f547b985510aaa1a5427681db0caa18f41f5801b030a0e2c1c9841b0d6e0ebc3a087430e0a1c6c7bf8ec3125e3bd458f492f89b2134c08d8f808d6f24bc32a8f888837322c76886b71ef2106a7b9c6870e8a0c1c14384171ee63e6c32e8f8b1d863e327c9c4c71f26142a7cdc3030d0e1d147bf892e9ee70b0423686870e8a0a1c7a183d51da23dcc7cbca15143e28cc26384f11f2b30ec7c9cee109a529762af8a5d0ae13e3e28f81dd07b6379a7c6c363168d3e2e32e8f899d862a6a76fc6671dbd3e0e02e83ea82c70234537802702c63e0c17b4df99f122df26f0c3db045637e46f085391bed3e2628f8b6a9f070e9c7c14f878a3e3bee0ee8efa9f070a7c14e8c749f03131c4724f7f86c20d8c4b7441b94560d9c48c416394de00c400f813d0d0e0e1c0c280c3039a071416083031ede106c03e84ff02c53be61b18a909dbf3b7c33b441b94de00c400f813d07a20f3c32f87450ca6113c336841b0c4e19e477c4a8d951a2a427bcc55f0b7a1e847bbc6eb18a13dd608d8872951b3b0c5464da58a3e0f6c6d24f739d86281248bc367122d3dbe25987ee923f157c48f877a978b3b0c50d41f585d207d45e24f6d8cba203a51ec36112d1276e1b18a3c9237276c35bc91b14650df64fd89db0cb61adc1be46d18da20eba52eca5d0b793d167a28ea49ecf3d4c58f4f49872a29aa2ddcec31e9216ea7b2cec10b393d8e2768ee68ec70c843b14f0d8cb617242a086ad09363c342694f5f9d863aec5c44f599d863aec58e4f579d863aec5a24f5386c62a327a8c65d02362f92464c36311913d361b18a9a953f0d8c54f4f498bca28a2785cf0b15213d1637987a09e87195c32d89fe9e7f179c3f84b919d8616d45c88b729e772df479cc36315613cd61b18aac9e6719747614ba980c62ea2785c363164d0dfe2e585b50d9e1a641bf47f58fea3c2a798c94106ca2c7a797ca5d0ae53cb64968365157124be5608365125d3c9e1ed81728deb1c143cf84d30c5e) (ReplayFast.packedGroup 6 0x146452d837d901e05ac60e40fb850e105c20d837d11fa248c05180fa86fb028c28c8a150b7629441be45bb8a3207dc2a984ed10e903ee07d80d50afb07c462f441b8cb624bc7758ec7050e105c2dd8a150da6287c513841b0e8619b43bc859d0dd6293214dc6f500860a1c20b83070afa1c6c51d865d050e105c14d8a5f164d1c6e14384171da11b761b389108afb010c37a8735060e1c6c2be87550db91dee1b1836512511d5632d80a3050e105c46488951d86299236ec417050e1cd438d865b0afa146418386dd1d860a6c5198b748537028c28c808d05351b7614384170eaa3b0c4978287082e22f452b8745072a29b436e859f0bd62d6a3aac2871d862a922bec0a30e6a1c6c14384170eaa15f444a8f7914351dae44a89d48afb196c14384170af91d5639a871b0cb60c1c14384170eaa1dec7bc87350a32272c5158a1b072a1d1428f8c7d14da0ba43b5477b850e27543a1877b13ae1a643f94755850e15f239ac5190e691c6e50483070146105c38d89630e430d8c44a8ab08e370c1c28c87210e36028c18387210a320a1c04684170eaa0a6e3a28a6d0b4a1dac06c829b14de3c4c413c01f048d1dae158801d006618941f588488eab29d45be83950e863b8c3aa471b925e3bac7638ac115621d1428f8a6d19661c6c2cf8aba8e432dac5548a6d0b4a0d844ae471b992615ec62d46f580860a1c20b86f50ed61c8438d87338cba3d6238dc71b104e1c8437a829d050e105c39980fb1132105c1b189cc8f4b0d8c552471b904e1c8414e80a3004e0a1c20b88d90e360a1c4378b07174e22643d28b1290df2c4447c8b0c8e37028c01388d90146105c38d80fb0fe6226443748d789e207bc43a486f912a2dca38dc8d711321e843cf871b0f62237c4378b5291af2d7c46b8b56904f1c8437a865d050e105c4138f58939b1fcc55b47338cba1cca45ec65d1399209e390829d050e209a43ac4c7014614645d181a9023205ac26a8ee10a15209e34385190e8a105c41380fb0b7a157c44c8b88904f1a1c28c8745082e2d8447c8b6c8e431bd452488271df21bd45248827053a028c28c8027011a105c43a88951e7207c40d48721189921d652486f50952209e14e80a3004e23644138b25161e3f9c58b482790ea209a013c027117921d60518519082e07bc0d4816b0a161de438d84f31de9209e051887516ba23643338b5509e219dc3e388270f1e18bc73982ff12b9292637a86870a3229245338745164d299e32e80a30a32105c5198b3b1e0a1dd42858a5182d62fa2524c5190e8a2daa3b5c0430dea0a7414384170ed60c1c5248a5114ce3d4c32e82871d85299e18380a3082e03ec44a87f314cb0d8c28c87351559294628c86870e8a197420b8a5114bf3b0c58f4a518d0e105c07d87f30a321d1420b8a330e6a2dd2519c4c70a3e1d0c3bc87310ede1e142778a3294930a1c52488c98cba0a1c20b8ec31191292628c86870e8a197420b89cd9d862d823b5c0430a321a1c3a286f5050e105c4e6876b164e0c1c51dc65d06c62a323b5c0a30a32105c2638a3b1ede12cc21588490aa20f5427684d307d61dac02d87750356291e0b5850a9477146434387450146105c51d8895060e3cea51dc5190d0e1d145a74a338a7e13540ed89db82322e8a4e6c5190d0e1d144e686f48e43121425a87208deb0a7414384170dea282447e89230f3e03ec3d889f711be27f2491c5bd0abe226451448fd9422285c47cc8990f4b237c33e87ae81f7131c0518519011a105c3d087a50ede1aec285816b0356046426b83d510921214537802701f5237e2f28a5f0c1e0f5424d884891b3146404681f703fe06a4626817f1ef503ee0d480fb0ff3079406d46f5853e0a743438519050e105c3a287f90dea27dc4f989ff0abe16f43d087a50d321bac35d87e911b227d4259884907aa313a46cc51f111e1f5c0b5839318e91bd628c86870e8a105c46c84b3109215441ea84ed0dea1f1c77a8f791455236628c86870e8a028c20b88d90bd2225450145e9945617a451148d98a321a1c3a284171422286450788d78abe13c446c48bf84ba165a3fcca150ff227ea45ec0d314dd1b4e50a86d313f5209e28c87c70f9e1c143628826912b131c28c87430ef21cc43b78785104d1fe63438519082e1d143698735896607c42aa46d39466146450f8f9709e21d0c42583d50e6204643c286d28e4305fc06d457d942a3b0c508437f8a221d12021c043050e105c1bf857d0e421cd432e8ec31d762c7447c8b6914d11cd632e8287082e1cce7618ebb16bd1c86021837f0e42237c14384170e6619745248a5114cd1cce0b887f90e6a1aec2858ed28e43010c1bf828714b623a4587811b16ba0c8432e87db1e0a1c947e0833d0eaa08ac1ca895d05fe2aa22bec65d125e3bac7638287082e1c8476188bf0afa291c46b81710ff21ccc34c8ea51636165c2d0859f1e6115f63908417050e197476188bf125e3bac76384c70afa22f419088fd11ea165c2d0859f112a0d9447d48fd8ac219ac7a2457d882e0a1c32e8ec302362da4263857d14d60c1c1b18a3a8afb0a1c20b8a6d0b3e29942b0866b0bd615f475248bf961a239408d88bf16c223261b18307154922fe52b8321050e105c53685a50b3e256c5ad85610cd617ac75287a10e4a1bbc19e857f84ce15fa390cb050e420a1c45f88fd1206)) (q (ReplayFast.packedGroup 6 0x46c0c684170da607fc5f6843901b200cc425c2ab17491b4e32d89650da6196c55d884a92cb26cc5c3435d831a196c20b8a1506ba07fc7828a1f125b1dd43a1487389662fb21cbc18d06ee130c3438a0910e6232453780330062007c124813d119229bc1e1867302363b1c20b837f125a0e5c32d822d0fb6367c6ce87250ede0cf4319840109a90e5e08d89af072e26da496ca3d15690dfe464837f17d921ce08d865b082e226c4e28b8716d6259426387db10e62be43b78b7d09aa1444528484b935e212c4db44c3831a065c21c830706ee0f441e78417125a295c1818b790985295e20b8377031a065c1838a9f125926ce5ae884b16e124b632d8a1513d6289c26383df0fb63c142da876f0eea1a2426b850b0326112246fc28716490dde589818d125a065c1bb81ff1136196c46f8923082e2adc5b949ab82d60e32485c627061a295a46fc11b082e23ac4d5459f8c4e0c34619822b121e167c48541ff811a144425981ff18aa155406c80d70c7a0ec476d8389030a00bc15543779136063449681971626046c32d868706ee1444259855109da0dfc46f865b17ce2d821bbc11b0cb6237c32d8ec7082e2dcc4648a6f07a21f6c782876f0cfa246c4d985e10b6e18bc26a84ed06ee2d024d9c72116b60e5c5b749ab93560e5c4d94b738cb62dd476f8b608db30cb436c492d97da10e406c8033006224b415580d7031a0df2496c43907a200c45f6849101ae2c4c0c6865b1d8e105c183837d050e3b2c496830316d21c8474e8b4096d33b2c4b6c96d157124b620b818d17da0c1c21c803101ae0df41438ecb06060d941b1892c83ff29bc00f85111ede07fc0524b5f8c6e18ec2c94a4d8a222932523ca47071d2d5e3dd8b2582d60c7c1c74b138cb6237c5024b119236284c3a18a1c961b0a1c3f94abb845a203e2da87db0cfe1c94364c33d0c6215ca2f8c80f0f2908be1ef865b1e9e16d476185f10cfe1a246b18449088e08bc5da80e30d912ade1968ba5073a19bc049835688b3176422c85db0b2e2adc0498ba4956f19c42ec84590bb6164c2cb83d104c2097421a8ab1818e0c4a546cc2f0c1529b627a8a4a94d30cb4533c67106b522d648d85b7116a29962f0859f0c4d298632d8be291df157c2cf857311de1e3433e891a94bf196c2da867f1e4d29761c98fba947b2e1c4978a3c94b708b47934a578b3e259a528c4b3119924be337892e949b12cc2a8489b8cb6226a524c5eb145d28ee259862693bb0c3c17d80da93b3024c73f49d789da292a4b2c09112c9275633f8c4e939b197449149cb8abe08b42b9497b86c62e9454840ad80aa02b23a0c7410fb5233e48d88ce91670d8c46248ab915622cc15ac3df0cb617243ed8ec30d521bac22482b51ac5259632d8e8c92c70f3c632495d8b6a1a6448d48c9818e2322497c5a507e924ae2788b369253196c491c22d1865247e1b18986923715842f585b691fb157c60048f981fa0c4a479c3df0abe196c60048eb8cb6237e7bb87da91b30cb41ce838a91af19c473f48c981b212142488f030c4d0d7632d897b144e27ac1ef809106b9230e1b2892a913713cc52548998bd6276243ac3df105121c6278886f8cb6292a414c5711cfa3bd2407c6ad09b11e2e2f58f4e8ec73c2c4fd475586c62a0a3a0c6eb18951cd624f8c3c8e673b944f447218b3e3692374c8ab11660f7c52e46558d0e0cb45d944598792123421a419986c225920cbc043032e116416783031b9e06641be80d7039e29bc109882686fb06143c5419987120e34199837d048d065e02183070d0e105c3a28199096615542a88c5503b613b432a863d071e0e240b58393032e1b442ddca4b1529065e2dd86d1123e2a9446183db032d16ee36885ba8333010c37481988a1305ac284471b898e2cb237ac5e11e9d1ba6196863f874e0e220ccc04303320e3c31e8c5483331a1c3a28043060e05ac1be8185066a0e241c9819913e22bfc32e863f0dc70d8c584463f95122a5428f8faa833300bc021863f03322a641818247059e023c1b18c0f11e5066620b80430c7e00bc3718303048e0b3c047819906c60d8444d46e38cb60c0c12382cf011e172460786bb0a16230a31fca030cb600bc75f8303048e0b3c04789d10dc6199c0cc88af075f147c7dd419983ba066431f83ae8dc722e47c38a188db30e3c1c481cf030918fe37187408b77292c4ee457d860616b2261cf7f158112a629f84c30ced0df600d801f030a035c5374175878605d21afc51507c620a214dc7a10dd6313a0bac4fb083103ee27a8b3a80870a1c20b80430a32028c37a829b06be0df478c81a903e203ec5828733082e21c207dc0fb02ea0a1c20b865b1ead0df6017803105620364537417586be028c0ba837d0afa105c39084a886fb0d7c051837d083707dc62f437d850e105c190865b0146146446b837d14c10d7e06a80d711d50c8632d887716a905d649783210cb60a1c0ba8a7508362b020baceeb014614643a2863f0c9605d436c835f05d20ade0e783a882eb06ac0d481590dd20a5c15b869d02e9106e1ca87628643028c28c832103ee06a462f81cf12350c864978eeb1d8e0a1c20b865b0146106c32d83210b761b4e4398b7c8b7719b476b859c8643131c32d83210b7621ca190ca6116e22ddc190855d0cd61eea2ddc5190e8a18fc26380a31ec621d40ed8f0c8837) (q (ReplayFast.packedGroup 6 0x8b475b41ff8cb62bac76f8ae083d3196c5ae8edf16e1066602385d908720f445f684911d8e046c39085db01b200cc15583c30062121406b8417033207a41b9837d031a089c0ff85610cb63b7c57442278cb6134c0ffc2b5045d07a60f481ff098e15845b783d709de298208ec9e3141e1cd4509411b882e089c02385db0bb22fb421c803301b20aac3478ba5079e19542f44047855204743438047156e0dfa023c2a9023a197c023811b18aa149428988b706061122154c047023a197c08d841706421b6c3448bed090a0aa236dc65b11e23b7c47442a99d8e105c5f68439018e1244464801f07a20f0c18682a88643011c08e865f1d8e105c62a852517da10e406384850922007c1e883c306060aa6390807d06421b6c1ed82a910b638e236dcb7115e2147c61446a1893e38e2261ca27143e27ac39a8a2c86432d745aa8ae10e6a2d8a08ec11b008e0c841bb889b023a240a224c8f711a2225c1ef8f0e8643011c20b8227844e226c7928b7c844f0c845b541f587be29820bbc4ef182d011e023811b1d8e1a1c20b84c303ea0ddc1bf81031d022fb421c80d901ae1244019803107a21c8418682ab030a180c1c786451dce13b4113855f0ae61e3433e88cf0892131c0bb422791ca158447a41f58cbe1a1c113868903ea113c3a241f5882e1a842af86db03ea189c7fb8491151907d62af865b0b4a180c47785730f1a24b40fa46db916222bc62c88b48d43196c4768edf11c91a263438e88844f196c763841717da10e406c848509222324019801f07a20f0c390824905560664113855f12461a241ef85710f1a1e5433e86a91236111c24f89b48d1326342b0898e844f07a40ff8561121626ec5b78227093e147c6fe4561898e196c2b085eb0cd6246c3cf87a10fce1bcc34486a08987011c32f811b0cb63b1c20b8c550a4a2fb421c80d7092200c41e887210986144c1be82871ef23a7447a45258a32065a261cec7082e2fb421c848509220f441e18721098623cc32d84d30a4a1d0c3c58ae88a4b3ddc3bc44d38f162b7a261c65b03d207fc261895d16dd130e263865b17ed07fe5a9876b16b507a656e8ae715de147c335879f0fce1e920ccc19903d21e3462841e98eea19f458841999436279c5088a250a3e127c2f58e5e82070ddc74081fe808f06641bb811b008e07a40814377890a21ca0f4c1e90a22155432d837703e222a449188fa86ef196c1b181f103fe227c49188c483eb228c49188e483d3105c5f6843901b2035c0198031055607a41bb8e8103e90dde32d868703ea144c626869503b618f41c483930da22ae4491898883eb234c45482b511f507a643784ed0aa2144c1be41779196228c15a88e48207011c0cc811b082e040c28884b30aaa1544276802701b2031c24886270cb621bc45c8a2b03ee0c4c2d08a491e9d009e013808d14de1fbc00f80ed18d2319c052863d071e0e2c0f481f48207011c0cc811b082e2fb42428103023b07c4626410391562272023c1990236011c3dd841717da10e406c80d7090a00c4181830705660dcc081811d0cb617243c88b68823b130c5b041038cb621bc27685510a260df41438ec31165011e0cc811b0f76105c5f6843901ae121401881030a2615442768047145628644f784c70891011e023837682070df414386e8808f131c1b98ef50f8e1c1439884d509a614142858103008e14940bb86ed0db604721bbca11115e157c28988cd06ed1eee25980438086065c42480a307863e0c1674791850e1aec285816b0f220e322f4c4170cb617a43dd8f2512ba2dea3ddc95d16cd17a620b87bb0cb617a42da869912360d8c557479f8ac2131c32d87310f3e1ef428588df1d4917a632d8f250b6a0d8c34c85e88f77196c3dd87f30e86147c3eb86bb145e1fac3d247f392ba28723ebc4f10e86147c35d87310fd61e1442687d70a7e0eb444c47bb92ba284a3d2c5eb0cd61a7a3b5c5eb07ae127c71e45e992362a9a1aec4c714c1066632d841703320d742f4889b16e61dac32d892313611dee1ef8a388ed73c143ba850b0da705ac46c46b7873a1a5e12e88d68bd3105c34b8a190bd20a1c5d2469791d6105c50886b7143511261ef839793aa1dc4269435d8332105c1ae839708921a5c7928929130d1a5e32d8edf15591126263865b06c62dcc2af8f4f1d963c1414387750a0a142c34b8b56872f0e5c4c2892915490e5e20b865b06c626c44918b7286bb0d7432d83971dbe288a1cbc4c70cb6199c7928a1b0abe256478287bb050e1dd418f8a4686bb196c507887714310666183811b06ba0e5c22486d315660c0c0cc46d3882e065c02180a3059e0c0c111896d0da61d0c3bc86eb1e4d1b4e555836112bd1126224830306c6230a344c393063e0e22224c417032e028c44a83030ef50e5e1598373082e0e5c2248b75045e2bb2224c2b30cb6112476f84c3845e2b92224c65b16c22fe4579439785660dcc22484c3098e3cd41b1839714fd130e56d822f16a5112632d84f11dbe1e942af836310ea29f21aec41706ba065c2248a191466288a224c417032e028c1818449112a245c3b5444993a60d9c48a435d882e112451589ef1432288c2638ebf06b911264388a1b13ca283c263839789e60d721bbc87513c50d761ef84d30ee219fc34486991ac611243f98223011e0a1c167411b89860ddc1cb8ab706ba) (ReplayFast.packedGroup 6 0x22563438449071e00bc01984cd0439223e32c8c3290ef196c75a8d6290eb046427684d490e70f5c71b8e33088235e2223c4a1088d1ee63dc853c8027004c30b4871864e2e62437c48517d9216e3ba8506909b0f5c24f84ef1dde326a3dcc6c50f7103b607680570355212e108874281db069c0d580ed015120a62638bf28feb13d454547f389ea13cc4fa45a38192168a3f8c06900d6059a3ebc7d709de13d458447eb866a0e223ebcaff09e62cfa3ddcec10b2d1e86044802b08910dde28b813109f60ddc21d479f8a2e04c42758bd9035504ee09d83428f231074390478d8a3e28023c5c9ed142e28c4292c41d0a491e1e0e481a68ef30b7c0778316871b0e2c1c6808b06691dae044808b07190cd6199833500691d8e044808703551d0e16f82aa8e6b10745d341ff8a2e07fa398c62b072616e4283828713551c8624f8e528deb04c47f546ab8ce21aaa379c39d1cfd1ba624584c08dc70e745f846a18bce183a2dec5990b2a169624a8ec08b4703540eb8eda8b3f0e4c26945259e0a1dd42da86990a3e223c61d816b0c5e18ac2de8fbb050e14920ffc4fb03fd0aee32e87db0b6a1c940a1833d0576023c60944e58b461392284c4c71f2913de2f0861089a70cb433786e2898730dc30b4439873a0eca1e8c15b07650dde3218f1080a7014c0524027804e14241bb810314110dde261843907a20f3c5f684911d8e040c20b84d309ee0ddc5a744f796f22df2269c4d302060c1c54f43778e422b545a18735169107fe098842282eb17643a2411d8bb63152081c0270206047428784f706ee154208ec103004e3b1c22c8bed0872031c24284910066007c1e883c30e4205d434985170c4e029c2d28247090a105c0ff811d082e1a8424284910cb2248c339841711921ba42cf46a1859e0a1c76541ff966e16dc0ff8b4082eb009c081845908720f3c0ba411d9406047428f81ff13d20f6435046e98cb21e2a2dbc51f1659040e01381030a13143c1bb8e968207130c21c83cf0206009c33084170a122864511851f03fe19545174509804e134c28485db0cc2145c62a450989862fb432e84390062035c081841706fa0a1c76588bd15e62dd42db851f0a11134e26184d28dc727641c446dd8ce2159c32946db80a61b6607780a48da7147c59f4103898610e41e183cf004e040c2f4855f087200c45f680d70cae105c2db410382062812269c43907860f3c018803317da036401382ab0bd2134a348c36712251a3e19686338db204341c74449871e0e2c17482aa8207009c081845908720f0c1e785e908b22fb421c803101ae061446c4103898610e41e183cf0206009c20b86330bd219841b184490caa231a319c4c308720f0c1e78103004e22cc2f4c51702620ff22ddce7d0ced011e31980468207195c20b818d0206157c2618bed0872035c01885b786fa0a1c4ac456189da3c22292c3930719040e01384c317da10e4292850f020514960c680d700620df41438657082e3cd41b18aa51502147c4ac85098c5e3a1a269c0d706f9130e01384598cc2176428a8c54808f1c94375833d008e15d2224c6570f150c8627c8a72856b0f640b9422f8cae29b20cbc65713ad040e2428e96808f0f5408c83fc808719c4665402780861764013865f0d12065c55b88c91915009e0238027008617644fd865d161e105c11782b502062c5c2e486bb0da6223a15ac047004e1d8a117c047004e2c9c023802713f60c1c77c4043808e009c21c83d1079e010c0138047045e27ec21c803317da0364155897a845f011c013843907a20f3c4fd830715220d8c021cb79164d009e021822f004e011c77282b4845f08bc2ec80270cbe149462a4043845e1764013865f0d12011c343841713ee19640cb83210e8a040c227804314ca3d3a190c047045e1764013865f0d12065c4fb86591d8e105c4648a6f07a20c8437a87208643011c4fb89f90cb2105c3c542b5882e19744ae865d1636248c4cc42a98bd6246c7a587f0845f009c63c8438808727cc4fa804313f1009e013822f0bb20c1c17e832d174a23641ce82ab012600bc0198a6f01ae0614344863706ad08be0138bed0872036401983071095010e28f81fe804f0ad41bb8047004e0aa4021822f0a221544276865d0b7508be53c855f0cba1d02021c2a9056a0ddc0238027064208bc32e80470b6a010c33f89cb133508be32e841717da12447a785eb164608bc22c862686430d8c01340438bb2010a15ac047004e105c154855f0dc62a2454a8a8b0a3e07fc54783210bc20ad21bfc7871de90c862db8f4b10990ad60238ec706ca24942d088be8553011c7b38026845f19742da867f0b4230cc627822b1261009e02389f7008e27fc1548377139e105c15a85d90a2215542a884ed064227e41bf822f004d0dfe2ec8047139e124431385a10db90c863fa891a856b157c02382a906ee27fc7a184170872277c1e7878b13f21954348855109da0f6441442a9808e27d44f9851f13fe199c7a1841713ee3eec76185c907260a1c19686bb0a120e42117c04706061b720ffc91b1e961e920f4c3db072d046e289811a8333131c59a411b830a0e3a023c0470bb617645f6843901b200cc15584850d26046c2aa80d7006207c41be411b808e176c2ec8bed08720f442488ec7082e046c3908199098607a40ff83df044e26dc39a89be844f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14941cb41f582ea13b4023851303ea12cc2d1435d86ba2a4a0facf0703ea177c5a78699953e28220facf0703ea1a6445589768d3327343d78a0a83eb05d40fa8f73134d07d62ef8f07139a07d22efcf7302e910ae75587ef0856229a230c4f31329117e2798b04833f13cc57e41758d0e011c28981750cc2117c34a819f0bbe1a6402381f70a261a1c3cd8558833f1e8434380470a26198434a81f70ab2154c2308525033e06a222fc04708be1a640f880470a26154c2ac8525096214ca22fc45f02ea177c330884090b7190c20c48418d0e011c289869488bf05d434c80470a2604c40f88423034e06b422f817f0136155c29980d90631067e2898397033d1e8627c80468f2f19ac5a54735845a08ac48746f38b5e164a2d1c1f10ab1067e28985a3033e154a371c6451dcd1a6602384f902e918ae1e0839a8bc7107456c45a3884611742a84175857605d22b6c6710b290d761b189fc853721c47624175865a05d20fac7af146907a6143829a82eb05d40f48b09166a116456c889903e907a602385130d0e1d142ef81e903ee0d740bf8513173613f429984b10ab10d7602381f70a261a1c3a287a107161124620839f004a031c76c41e983d22cc4582889715a907a602385130d0e1d142ef8ef303d20d7454389f1125e0d8449e41e995fa26745678a01045a21da0bac17503d114960bf85a283d32d3c59a845903d22c2225ac85b1e090e5e29984ad0ab105d625a817506ba2c120bac4b5072e1a1c023851302ea1ebc58344b58d0e011c289817516621ebc59941f5964e07d457c4459898e2c2218ec5e30e69023e25a84ad01b5011e0238b37008e2d0c371808f008e3c1c15ecf4d140904ee4958b00811f0cb4023808f027628ac32e879716c2147c2928ef70b6a3c1457987e70d321dd422c862b17120a1c2f2831c82770c9c44e4047865a011c59d8047133e226c28b88c50276011c5d280930de619c43218287057a04c40f783fd035a015c42042bd845a157c22c856d0579231609d8047011e3cec462813b008e247c462813b045a0d8c46448cd8c9a13242de48c99cd2199c28548c78aca32c2462c08f008e2cfa44dc6e30f2e04ec023836311362a2a09dc0470276280a45ec6dd006904ee09d8b99008e27d444d88bc91870f841fe48bd808e023c44e8a22916f01741f488af8066091244ec13b0f2d011e02384f51139225608c889491570d8c4c1489d8576011a448c2290a150aee32c8a4a808f22443cb8517011e2e6432c8a0d0fb63c143ba851f0c560a1c15d816b134e141c11684c50c5e011a15dc6591dee1f9c1c583930d46269c31682ba912b0f542114891811e2cd2438c235047a00d23cbc797011e2d1a3cbc08f112226e44388a23045a2df452f87969123023c4d3832d011e2d3c32c808f0f2e21c444e8891011e1e5c43886591e0a16d433f8775112a05ac4148a5b1431225604788711129227632c852510ee08b450c48958cb20e3c143838b0726146459a851f1f7618b415d8a0c9123248c4f747af8bca1cd23cbc08f133621c44ff89cd164d1e2e3cb82b88e6b1964601429b853622ba285c6771cfa2fea15ac5d90d11040e61187ae811f023c0818b36811f040c59d81031de6023c32c85b50cfe267c5018ad1045a0ad2047c1031de6023c32c85b50cfe280c4cf822d113a05ca047c50b065a023a285c103133d023e0818ef30d0e14640ba865f0cde22540b586590b921aec5958aff0a16280c59e822d011d1cce1ec8ada8e63027c6504103956e040a2dcc4ef1121167e5ce86a289a714640ba431d863a16e2081c4d30b3e14a45968ef30b6e2b4c398865d144e107439a8c9d020628a2398c5251685167e269859f1de61ccc398452b87aa14aa3b6c3d90a551cce32c87330a4a172c78286cd0eea2824196862b050e269411682b88e67147c4c586591dee1f9c56a87a512461ccc3c547319de6167c2698731133a1db459886590b6a19fc4558afd03fe0f5447e48ab9ac608b4500489d87aa07fa3b6c9e315c624bc1b089348e6319644e98a7d155216d433f889c87eb09d41fa467d80b201c22cfc4d30b3e19f2315c51f07120e3c1c9816b1f7618ac283459f8cb2167c3988ad48cfb134c32c867d15c21cc62528a548cfb196477b87b10bca1db22cfc6591dee3c143f387750cfa147c2af85e50d4a1cc434f42bd9e5e22ba047c4170cb2172c36682bd011e0ae42da867f02e616cc1ea88ab0c25134e343851902ea134c5a284d31de616dc5a18a050bca19742cf44d389a605ac343851902ea196445b84eb16663a144148507160e131445948b78cb222f445b89a50bca167e7d4859e917b196428c88bd0a3e3bdc78287e70eea20a428384c50c5622cc34f85e5160922f677986590a323bdc3f388bd166217942cf48bf87261a9245ec6590b6a050c33f878d166208b42f282bd02e63d3c309808f07aa105c455459f8b3e1a92275c51f1665134e343851902ea197c196866f09a622541d284eb063122e632c88fc916f147c4ce48b58cb23bda15dc22d057522ce09884fb087522c628f8a96915f157c2dc479797f61b343cb4891894e2242455c49b08c90e5e1ed84c7072d22a6248896314dd228e01984cc913f135c55f8c4e913b0f640b9822d13090d761ed835c913310741ef8c9b1f261dc40b58699161a0e3a44bc3df06b9) (ReplayFast.packedGroup 6 0x99407b804f15d52c962c58baf015d2c6e2bc86090c3a352a589c06901ea036a588c407081235142a28d46961f03f45198d44961b020c16a8f9895d31d2c519c40d1a7d22961698c071a7518e61e28bb68bf7352c2f9c3ff0f6e34fa2f7cbab018e00cc057858b1a95078623f81e11a91149e13d8d4a8957100469f444f8f6e34fc0af84011a8d0c4e20384051972057c6a340278546009c2478a3285cf0b7c1a782e7062634c21a4cae91a790b9e37386390c6a1b942f7834917be19c42bc821705ce2f0c5e080c301ae06bc1d381c903ae0c6c7758d351a9218342fd85b10ac635343298483079e17cc05884ab089e351429c8526889f18943cd8593089e3a4a255c60d17862f0428f8433087a12ac6a2844f0f350c4e45283130546215c0e78af0914b0e8c1d8839d1a6a22940d9810112fd2bc62818d3283c311e42398d431a8a02340f04aed97862f0434a4aeb84ce34da574c69d1a912b9e34e8d3c95bf15ec1db848107e5026604c81ac95bb2b7468684071c6d2b761ff84031a452b6e7a48ab8957f34945c146378c6e18f41ad405180a201f255dc3c307d526be2fa89ae956f37d41368cfc956b044c0c14ab38ba623b2558c40707fe3442557c4fd0a51211600e803307d51fee42284f110b10a360438089034a1fec1468bfe8f13021c0458788955b20f4745477f8bae1dfa555c5dd1d112aa61ca8bfc954f02340458c6e954b19143278592953f30446c641939ab237140c98d949483064c6ad48838c8a37223cec0bf0f390e3e196838e90630334065808d0116306a40cc08b01122902146c81911060a3441845bb8b76313a54ac1ef02622e8a053c2cf01de029a549c657180528f61a089a900b228f2546cbdf194e128a545c6930c4d2a264ce85548c7718ec31b865f0b5e169c13c859c950314e40db81e294ff0e4c4ce4a7d894e282a53cc1fd09fd22ae0aa8358913b22ac1b1889c94e713d449f4a6d867630d2532c1f70aa5296e025816894af0d8c4104a5181de06b2524c72f02d1291e2eb8563094528f615182a5048928e62ce83490ca51e2e146878a94670f3c5374749803a1d22518c4a11bed130e13684c30aed010e44b804280cf0184031806719ad28b60dc81b119a528ae34981a881d7144c0c2404b809603aa514c2c30629289e02d8418944b125c4fe48f38ac623ca50fc51707f926462f38990943b17d43f24a1b832a063c6a9425585b209523f7c6430fdd24860da80e91241285e28a8422942b196c77b4a139426064c0c78d5e9427355c0ca8dca941f283c69c481b83aa14ca230c461103528466c981911b35283e6c781911b2d27fe69f84011a8127f6178860693f700b41f449f3843a0a9a4f5c69508ba1e6c07e84be93cf030c06b84be93bf006c4ef49e3810602046aa49df80620fa229bc1b30a6e25fa4ecc2e106352756121807113a70c9402c8342939f017412449cb865200d409283429387196478486291f6923ee33188fa937f1a142ea87449377183c61b8570936f04dc1a349b584fe31fa4d9c3db09e616ec2bb499b8bce266a4d8c25d06a926be2b185949357158c3f283090b39266e68b8b9e8b37166c33b47e98bca199c1d983930fd22e4a1c6c05d11ad043e035838d021e00d20f0c0f700d2075c0f0421f855a0a9c10f83f68f3317643cc4853882e0fda01dc9ab10a6266c01d49ab90aa13d401d499b80da01ac4cd842690a7214c42a403b90d6215401d88538a3e214a4cec51d084d266e1c98354933301b403589958c9e19041ad498f850a0bfc124498d82b63bfa4c4c06d00d60ec41aa49878ce231ea3f4c7b50fd120462eb8810930b19c42ce497b9dfe091a479c5d311e522ce28b88b291a31a1c46844678cde309a232c4670d2611924b9c30505ea036a3e1c05b0f8525b611c8ec492cb13e46ae496389f23a3a4afc1dd0a7d25768008626884f109c77a4959857e2e9249ac0d501ae181a496c4a308a61672495cc2d1a5124a60a4835a924f190c3228116924719c412e85bc81d703ac054491f82be06b248dc2590441245e0a583a88f2f199c3cb491583ee1f82487c6710b3104a619a81289217132c78c47638a2e04c43b141298a2e39ac09480348bf717d42fd82b08da71b4c59a44bd8182034c25e4181806a06041c648fd97a22d3a47dc325176510762798a868553107415448f38bea128a1c7c08901160e3a46bc08d11ad23c605f80cb062523be06c8ab091db0b7c17284a291d303547f648e584220aba46fc1cf1e31178e59a85e3169d235e1e1803491a713d42798a44852b16cc14a48d1806600bc78c897301ae00165ea8004919f19441a148c985da098a305c2f10c15116632e8bd683cb116459a412983ca04a40c0811702aa069a462c671112e194a455c95706c22a8a453c69113a222761b2892682230d6c08886529137031406183a89133393c6408e5c865710dc2fc82a686530ca41958034912f0cbc44b439780da03441cb472b80ae1caa44bc331006921de7108e2906ea376a420c1a1034605a2348c3630d2112be2578afe8ff30684087816083cb145c7358035025210ea0d5c1ad0356079478c47f58146307a3f7c65106ad1ebe27987f48f430e541bc45df83da1fe22d1c1a902b606aa292c3951e7d0e5e03580cf07520d520fac5d7138505d60ba81f5008e144c27681f70aa6)) (q (ReplayFast.packedGroup 6 0x140a013c0310052008c00d8015016a353416b8d3b1dd60cd416e8d3d070a0d3c08b839d01260afc1a282d10186350c5378027018e09ec18d40c3806200a4011801b002a02d46a682d71a763bac19a82dd1a7a0e141a78117005e39ac6988d3301260b0c16880ff001a105c0618d490a5208347558d4507fe3b3469f40c38a021fb42f68b30816b02d424584950177351405bc16f1a8102d600a82d1004600a4017800d01b62d54302830f04c500561688023005200bc0068d3905b60b4c6a68d3b002a02d415582f70c0d02d669c82d91a7a005405a8b491a9102d669c82d31a760b6c6a685c51a8616c416c8d3d016a0e146998373017603fc018850102fa1bc40838429077616946a040b59a72003401482d1002a0b6469e802301b60b4c69d802f09ce0c1442b4015804634e40f08d4505a634ec16c8d3d05b6353405882d101fe00bc0068bc31782125c6a480150f820ea415883311a6a0eac2e1853902220d4c29b8d30802b0b6c6a684911a8612546a083bb092e352401181e11a8a0b4c69d82d91a7a02ec05b80b501fe00c400d802906e60cd41c28d330a0205f437686f1020e10a42d886f71a6e081400a803d0185078616d8d4d001a122c45241d780660e6a0eacbc31782103469f83c5080e35046a5858b073506fe03280e704d6151c7e38b0d036a06fc69a8d3102aa10446a341c585be071203ac495001a0b94589801900e9040607e82830202352400680690f3a07446a687b71a7e0bbc69b81d51a7208140eb8d4104620b8c57341d795d631c4387874f15bd0756006806901fa0a0c3ce81d11a9a04046a4848300fa007c1778d37164a0a246a081e11a6107461728fde82f70eac07383b11a6a06dc7b58526827f0b5c14a4101891203dc0808d470a8a13043128d4a8203352c0808d410f6e12aa080c757003e01d60bd8d4a802300341688b12801b06bc0068d3900ea35140738349197203cc69a80111a9207540eb81d11a6234f4699810105b202047c2849d05cd004603a8d45069232e40798d350a7211d4073800d1a7201940d780111a62074c0e68d3d1a660b6404083230b9a04fa008c0751a8a11d41a48cb9042e350406b83ad039e34f41c88010875b003469c8349197202cc69b82051a66085c6a080d70a06099c37286b104a60e462bc8398869301d46a282171a82035c57442e7875a14da09fc3ad03c500460068d3900ea3514073813f035e0b6410b8d410d5e0994008413f842e350406b80851a860f2476040e781ce03a409f421984220afc155421780ea07266a2816f880e030e2fd8cb880eb352c03a8cb917862f0406b80c301aa0a0c3128317098239e44f3407580ea34f40e981cf1a6234cc0b78ebd0a0505be6a580751a7a075c6a481cf039234d4072816f1a8208646998081001a34e403281af0d7e408469b821706450866241847b1a9a08646a14217801a34e406a82d3042d05be03a8d3d039e34cc04081c91a6a03940eb8d4903a634c40808d4b001a34e406a847f192a05bc75e82d30d7e34ec81081c51a6d01d66a5800d1a7206bc06b80c305b201d469881cd03aa071c6998d491a6a02040728625075a0b9c37c81e30a6a1302173c00d1a7201940d78bcb0dae350c241847f1a9a350410cc3c909d101d60068d3905b206bc10c80751a6a03943604219801a34e437286b104d6003469c8d4b01aa343c2a38d37042f34ec0e2c2bf0fa9067610e82b0827f34d40798cb8801b093c0064075838e07145788d30801b052c0068d4b027e3534698807501aa17bc0a2c58b04c504fe4ff80c3003a01f4006c00d027e34c2006cd35039234f40e58d49001a27fc227400d9a6a072469e81c51a66003406b80d5019e03245df8219042e34ec1c883750bbe0674446401181ae030c651807c801b00340a58d30801b0994006801104ca352c2c3858b1a9a01d66a084810186014469f83ff1a8a0edc34e8d3c8023099406180d51759003606a8cb91a9600345e7870a801b352c2c38d4d001a34c40e981d5069100366a585871a9a162c6a084810b06162465c800d1a92072c411400d9a8235342bc81af01ae030c5e18bc1028a1b9c3a784070e1a0fcc6a28d4300ea100c1da800d00223e1469f82dd05ae113469e8d3b086a0e8c1738a3893ff03545aa8262904704fc69a4591857e0c5a09fc1db027e058225bc5910f590a261a780f3051212dc6a242898f6e34fc144858b07fe3502144c27705c20a24131470b84da34da293c0e71501093e13c8d4a83c307841278d3d01e634d40d985271a72208c1028c711b32094c6a682d109162c6a293c527076f0bb407b80f31a6a06cc78f807d076e34fa0f0c24f1a7a03cc69a81b304ca099c6a58d390f6e0bb407a807d1a7e07841dbc01d076e098c2bc8c970289093e12785fb1a8900263858fc71d7a3e64004897e849f03cc69a81b30d3a34e4102826705b2093c411c70b1d7a051234ec0f3072612dc6a5444f8d3a3532079cd4b01e6113a39bc4e31a89113e2278d4081e71cdc14180f302be014403e8d47003e3b044ff4737890e2cb46a2400b8012002c411425785a20b8469c82090e6e095a134cd31069e34f2103c20705a609a41284b5d81ea32e407e8b5b880e351213dc4851a8a352c13d840719712d5e0a28d3096ab161c6a54b4983ae14ca596c7b702be34fc2058d4695d7) (ReplayFast.packedGroup 6 0x2c42608d3b05ae009c69c82090016099413f82511a6e3d8401e86b9111634d42a78d47081e02d2005c00d1a96008c24380271a72002c0378bef1a76082431280731a9a02dc18a82b300c61c1c7d7813f1a862d945238ec680c700240808cb8804f09e4170858b18ad002e6a586250046121c260891517822f0c08b80731a9a00340378bef1a760b5c0588713087a02dc01383170016114422e8d431a7e11f42d983b9084a03d43ad402784120eac0048cb9001a099413f82f904a234dc1188f61007a022435c8d33111600fc03a4023816e352c0048cb917862f046a08023017601cc3128d4d004e044c69c82db097e02c42608117122a018c3ea83171a6e099401e820504a2041c7b08d350d72222a031c0091972002c22e811480170b7c69d82e31a7a0eac0048cb9001600345e08c55030609ac0314117897e02c47504113804e02ec0398d4d0046352c004800d00da09e41708c5717a62fbc5538ba50112023469d8d331a8616cc41783751a7a0d3c1d88160804f352c05d8625004e34e413c89d8804f352c05d8625004635040048cb9004e350c0898115880634fa089c44d097d009e6a080bb1a96189401180091972009c0728d35020f002465c84090982153c6a34027810a02ec0398d4d05b635042408d4b0c4a008c05b80091972009c20484c11a8e2c442a78d491a6a06dc357410184d6219a07acfc718c5037616f85908047350405b8d4b001232e406c80f5004603743d48b5a81bb0374183816f1a8a002465c84031a7e116c25d850f07c9037605b80f501b2352c0048cb9062e18945ad40278012009a011c0b71a8203d406c8d4b001232e45e1802301ba0c5c31088e704da090c69b40dd801232e457682cb0e15008e6a0800919722d6c05b80f508de036406980cd1a9600340398625041a12146a683171a92350c1598625004634e40808d37038a34ec2d986fe80470eec1f9874d1d7a03740118b5682030acc5e18c73040a1c1c7d785af027e1d141618d3a81eb352c0048cb904ca09fc13c8d371a7203d46a68c730e1e1d3c2038d45090a2f346a140f58012040465c40b7801232e405b8d3901ea35042bd8d4d020301cc5ad40f58af203d43b48d4481eb002465c8579081a18ac69f407580ea34f205bc5791a9609e405b81411a8902de2bc80b705c2030a079c21b04c501d61d88d34801300246a54063807e34ca004c28301e634d40808d4501ce044c69881b300c603d403a8d4d08ee02cc03e8d37003e041c6a08b251a720b6c0048d9880eb04046a280750be63502089c1571a8e044c0808d4482271edc2058d3e81bb07040e182688187352c13c81d7028902e62c285a680e7352c30d848b17862f0407e80730202161465c8d410162100c05ac9eb1a7d02c625f8511098101ce6a5848b0c363a52011c34f15cd005617183b11db9004607e81d0801700340148023006202d46a080c31a66002c237848108fe11e42398d4d1a92350c6a284330a5e0b94047400b801635240588015018634cc05a8d41029234c400880ff004600a4006820b1a8a02e469a81b3080e32e4589848f00e502e6058800b1a92008c0618d330416351405a83131a8102c60058d49001a205a00ac0230052003406e80e701b612246a2400b801634e400a82ed029234c40e080c31a660454089801101fe2f0c5e080b11f0a020c0428d3b1a860e1477585c706a2194a058c02f016100560058d39005e005417080b183aa15e405c40159a7a03fc0a48d31038200447c28117089d002e05a8d41002a35342bd80b1029234c40e0801101fe07540058f848163052469880ff05be34ec0588c94802b052469881c1002203fc17280151f0a045e0188083010a34ec6a184910b8a29ba061c1171a9a030c69c81491a6206e40088029001a0b9400a817d16261b0465c417d822e353405a8d410916072208bc117016a35040618d390af6052469882df04ae34ea08bc0b51a82030c69c857b03aa045a061c02f01860b8405c40c3816a35040118029001a05f417681e1018611bc23f80db001e35220f0c57903ab02d46a081491a6203fc0118029001a037407380db1a8a12242428d490fda350a0bec14902d6249c1988358822f02d46a084810187052469881b90102018c00880ff1ea902d605a84931a920524698846f0382121c6a280e701fe0044246807380e6350a058c8a118c5009e1358cb8802b008c014800d01ba039c06d848b1a8900460088d4d002a2d5400a82d1005e02e2008c027002a0b4401785e105ba0b5c69e8d3b002202c405cc24f04c502c63f2825d0ba6175c514839d054d004601382d71a76171c16e8d3d0bc200446a0801501620b440178bc317820cc41a783510ca634c408a8d330172164c0618cb9020f04042f98d448187100c69f852d16b502e61318bdb04ca09dc69b8cb9007a1c7a008c0111a86123405ac0311d8100460138015005e105c05a8d3d002202e46a682d71a76139c2eb83f7194e352a05cc031096d02d600a803105ba030a008c373002a02e407f834f1a6202d465c897f0dbe3d040088495092635346a482d702fa34ec1c28d32802300a400840b580621cdc00a8351066202d2061c4b71a9902d60ea8014804f005405a8d4d05ae34ec77582dd1a7a0e14699837301fe00341a78d31004e350478b8ec71a92350c0be86ed1ee2))) (q (q (ReplayFast.packedGroup 6 0x64c0ca818f1aa1121628784cc890738fc72683ff1cb5020604086a68903148c0c24359819220641d440858c960d62041c6590cb62c7a03fc08300fe02146b8447f9cd60ff223ec67108f70c941ac4477811a0b6423ac3cf11f511c6278894c820b041429b40f981f20ec418c41cb8ab2072c2a841b98cde3c420d8c471036206e46da447190be36ca0d9ca2d19b606cc6684383839e0e0c55a4469958e0f6c57744278ad215ac23941c19c82386c2d98e34836f06dc0e08db6838f074c0e383b311d1069646f81a4882703f426043f1907a3c521c3c469194a118a150c2a10ad6246a1c2c1e10b390e062528616840b00644fd41bf892210ca0ddc2f107510676119823b006902d606f8c048083191431e864b0ca20672006c32f06123b0406c85a50c9e191432586510cc211ec00684f909f601bc76080cd08e606ec0df84ed040a19440208667166e16ec1ea83d9193e2b42020c6671d82124c06c839b09c60c24276851f0ca23b3c3c880b5060e0e04569898b112232bc02085a112650e06325837f8cc21e6205acad7193e02d45a24205873615e459d886110ca199c28f8ecf040906fe1848ec109260334271806f0ca22cfc23881be83773b04066865100de11c41848ec10926138c0dd8197037f178c56c86d30e4106ee59f8a9906c60c94501400d89f2003459540419cb216cc1c08e22801b13ec18484e30b4a0e6c76080cd092601bc239838509da003422681bf195e0c24760849300de13b427d84e30b4a033423983850736003422681bf01ae031c06c86510082044c23a40418cce113423984ed0ca2133c19682b1070e2eec1f8889706fe104c02081bb084d0dfe23b809d06fe12a424f818f119511de5ec85e901550e1e6d58da1070e36a2209cd7f1b020e1c6ba43f19baa375c6ec83878b66127c57041bf81b219445b581bf08ea044c572849f1ca616cc70f8381865a0ac20dfc0cd0ca2397c24f847115c900361848ec10926031c06c839b0b4a138c00681bf16d62db425385e51cbd06fe32883f10cce06fc64f83d51666129c2cd41bf837e0dfa006c64f0c8a192c3288661099e0fdc2eb800d07f21a4c0df89f307fa36ac1c0838717b2389c6ec8d81037601021c2c06f1d82033418480c709c613ec27c83f1070a1b4c2098b2b093e2b3a209c4ed1dea1f343408477082511ee1fb85d707f20cb44f9447788ee16dc1ec8ace88ef1ccc5a94475819a225a239c127026a00d21c2c651070a11c608988968087052402143858a2a137c09a813108ca323c231425784ae0e1222bc2c10ef1009e07e802688a31454461444f842a273a226c5d31439110603f89e2886b073479e44298cb615221f9c65d0da1044619881108657174c19543c98cda3d921e2c10d0ff10eee19786dc87730f041e583fc82f30c246548468808305e46488040876f14442ac43ad8c86368a061c0c315ba102420284011a15030e06183ad081e102c68943ad9c56104468340c3818638b21c8c49b0c2d0e1602385dd0d110b760b88828840b13d477a87cf0d8a109c65782dd06fe081429f867b12410dd612f822086e7129c4c843518cb62f921a4c5131742224a1a2c13102d10cd627c8824864705c425a43138a26299217bc5dd18a90bbe32c855d0e810bb63368ee685cf143c4b140c38186391216fc2df171a17ac5c742df8bca179c5c542d9820e272a0dac1b7036a109a168c43707ee0bac30441038206183a05bc5e7016d0a5628a84188513153c38c4283854a088213dc35906b60bb407942698dc63b1212bc5d50d11094677f87ab026601c2127c22d0f1e1c8c364421b8ab618a460c84a2842f0f6c1f7420d80c21652105c517035908260a38758840f0f6c1ec8aca840b13d424e852106fd075e68584411a1107460e881d7126d07861e68ec083af0f5c49841d580b61d920e8c3db1261072672d8e3f081a34a20e2c32511f622f20c2c10d030906fe253849f15c5060e53e8a0282fb2adc135826719e105ee01982a7055e0bac444416f805e006c12241458bb239da0a0c4c9124504fe3428b80822b17e43be411387c6327a083c9d30f550406287855881eb126c2ab40f1865a2eea073c6430ca20d62061cadd081a345205dc5db0bba12fa05bc55d137502d61ea85ba816300d473583e1143d01d607880a480e717743fa40638da61a7a030c64f0c820d5a01ec2f10fc5009e172861f0631008e3008609092210da006c5d50fc9002e22b8bd8801300246a08b5d0015002600580c7001232e43a58b0e8017352c011800b1a720b842c580c28017002465c826b00163514011806f016e002465c800d004e34dc0318d3b10ce1c1c7d78061007a350c04680db05ca0b8c6a68d3d08ee06fa01ec0271a6e018c69d80b710ce1c1c7d78061007a002c6a2802300de352c0048cb9001a105c23881bf1a7a0b8c06d88050b0216141fc8d4d0b66201a030c20905a6020c01e800b1a8a008c0048cb900c203642378493091a12540df8d491a86353469e813f02f64022031c00b1a8a352c0048cb919c628ca013c00b1a8a008c03780b7001232e40068026807b002c6a2802300de02dc6a5800919720034132827f04f234dc69c8027804e1ae47b0820718e634ec6a6849517dd009e0048cb901ce4082005c02300de02dc6a58009197200345e18bc100e618942438d4d17de) (ReplayFast.packedGroup 6 0x54413f84e90f56088c5a28707911e117a2cdc671064a09741ab839303761eac35b849d04461c1c240c6730b361f5a0ddc3250ce209741ab835b03a606ec1e5c341049506ee338825d064a0d5c0dd835981960d620ddceff046a0c94338825d06ae0d6c0e98f470662171c78381c5097a14fc24083cb089206ec2ce459b8b36117a383c65713863c243168a4f13422f445a146fb826e233c4b244e99c421cf470b4329865213a212dc25b0df51bfe0988517034d13a6274802f00dd025604a89a88df70a7c11046e58dca093a37cc1fd02d11bc60b4810b02cd1b9614f86e48c0f122c30341cd8b6e2cda0d1c1cd03460582376ca0f143629046e3451f965e147c59c46e98706073c373cb9506851b9612d8c768dc717743e546df89e62c0236ec53f0b291b5e1cf829a8da30ecc0f5829a8d93012c0d6427b8c9e09ea360c24f0d391ac62aa815b0aa11abe34981fd05af0ecc2a982d70ab11a9e0a783ac88e311c4539469f97621ba234ec47312c91a2628784971d2d11fe25c84b10f4d0e9e0a583a706a908061d185fa83cf0e8c0f340d7818e035c100411d8a1e198409881f109f211fc0c98559023a1cac0d641478d0e051a340cc77002d19ee1b18a068c7b00cc00f82448c77199c5fe4639803602a2073c0e701e518de59b85b71f75189e4a783651409087e10f83fa82cb05940b3804d1d21040627c81fd020101460b0805107f9186e19287ab13aa0d5a0f3c1e70765184e127865280af015c0d6460582aa0d6a2fdc14b06a917ce28a85ef087610641f084728bdf1454264824f08e60f8c21145ed8ace19342b284730875152e349854b0c4d17ae2ec8a3a8bc7289c21d435f82620d7a1a2c1f10689177e086818888ab0cb41ce845511b100167a380048bb73174550403d83f600f2106c26104190716338825d0662198c2e381c4841b19c417182e504190cc619889288b9b098418b45c7847a2f1a2ddc3251dfe0a24762459b83fa1fa22c8c51d01e915b625983b6888715b4051844284370a1c10d43498bca1ed2189c1f718160d2418945898a2607c40d3843502c916162888c60891b17f42ff80da855f17f4635848d0fc9087610e82ae8b0304c40f781ad034e012c21a81608af70c2c17c80da8887145c21d84cb035510fe05d83f8807700ec221843f088a33122b6c5170876108c26584c90ad90e461c8884886bf0d7c058456d87d2015c0d541418c9a05022a7cb1305090e163268651070915260e7878688ff145c19a813109f207c42a98ead034d02ae07780aa802f005c23f4477802e11da213c017084d067600b819c88e7005c2394043802e010a16cc01705b10d2600b83488a83005c4ee4209802e082229fc017118d071600b81c4822b005c08a4537802e3df2293c0170c710e3600b838c8023005c008403d802e00f2058c0170161148600b88c489ef005c3f544f1802e25ca274c0171395060600b81808253005c09444df802e235a194c0170651023e00b808e8983005c44b44bd802e21c2190c017064112d600b86fa83e7005c0f943e7802e1d8216bc0170f050a6e00b8ed88513005c38a40db802e036a01ac0170069093e00b8e6a84830b5c36b42178cc60c940f041d78ef620b20a3c663028904fe2b1892c81a714644df40d19dfa21d477f40cf805e228a060c661027d02f607783188177005c0a34095824a01be00b829a80db3bb44af406b87c20a52034c25f0ad900ee0eb8cc2802f005c278803a804b100c70340178076005c012827f0f56005c43584c109da3bd43e380cf004a0bfc1f3811909d207f46468069103a204c127884680d31f3435a87c70e0a13641ed8513019e0c347ad80690d2a033c04a887d0baa1fa443d406980de18ec27b887c804b09043fe40178176033c120880905fe01b40348285002e00944408249017a13b432c806b00d203040b08119026e085c42840c1819e0904404830d110e076c0fe84b4817b033c12080bb101201a418680d300de1304209869a8177149c27684df09da033c05d803b07ce07f46468c4d14fe224a05dc0bb0a6e3d6c069853f017a0a241f386230f9613fa05dc0cf00da01a400b802503de12f42a5898f1eb6034c06880c10a421a543cd80bb062d12f60678f5b01a6030420984bd061a0c1c28c83b30a421dca29fc06b00d2058429bcc8d007514b62ea85018a22239a1f3c0cf00d601a40fe81608483033c29b81fd098201a40358161048209943d589870a5a0f9c2a5826500de01a42d6811e84833d6c64685210a261a5412085db0a0114de29b84ff0a4d14de274803a8a5b3d6c00b80250a5a239a297c26d04d637ca296c2cb0489149e06789890fe1090613280d1018201b40348017004a0c5c120862102f91486036806b0c6d14064cc826501a60344037806d00d2175c165860702fa26142d444f189fa1302274c4f90983033c035806903fa059a1cbc5e70c250df61be83a8819f130406783971dd221ac26f84f31085137e63d84cd8cca3c22260c0cf106a207c1b1886a819f0344067806d00d60d541d6899916f20ea225bc5af05db0bb42d544b58a82215205ec0d3018202f2255c50f0aa112a632c8298894b380c1358d02893f0fdc21b82eb13e5127609b8efe823f127408f8ab11a3112766938e3b08063922248c3d51841065611189c28327145c211418f953e)) (q (ReplayFast.packedGroup 6 0x396a0cfc40d09c6396a02ec05d01bb02cc3d5405d80ba1eaa068cec9069e08c202ec05d0ce60eac19b80e501a207e40fe87d709fe00fc132823d047202943bc873b0d7d00fe0fe84ff0fae34a40fc81eb07560ec406e88011c5238840f68ddb033e0c5c1708e1704d600fa0cfc4ff030e198c11f82cb0a761a541f583e508b605b61e0869a81a3017407282230cae0cdc0b680d1033e30cc36f419f84ca0eac13882f9043213a2068c16d047208f402e81bb04ca03940c3867307560cdc27f8c251f663b2406883e5157618ac280851108ba155451287b506d2173c35f87b881a30be418581bb04ca19cc27f8c250686054407283ab066e0e8c30080d1023e0da418485cf0f6a1afc3e040d186d2173c35f86e10dfa14d42a285370f3606dc068416d80ba03940c3866302da059c0b486f102320cfc02c81c1184a0b8c1a98765033e091418b80331d6603f42428fa2833f03940c382370b0a085c49586df0902067c5838207098e227a0e0c16d02d2016402e80e50ce60eac19b87d71a5207046668071046338843c88e16838305a402e80e50ce61f5c02c833f030e198c15f8e210a760fac3b28abb0782395c33885b30d361f74731416d80ba039433984ff184a0b8c1a18059024a05b4122831700e200cc07e85f107d606be1cd811e82db19cc27f80e5030e198c11b85850596326461282e3043203940b68bdb07ca180408f830904d207440e0416d87ca061c3388217023d039633985a7037616ba02ec05d0f5503463f487b480bb126406883ab0cc61854132823d046a08e43ea830b184a07f405282f9016609c41a18ec9067e049402e816708720d4c3c187d901ca0b7c6f78d8b1a5e05b46ee40e5835e3c842b287e280bb0eac0fe8c25068614d419b826506e21b8437e849901a2054402e82df0c0237bc6e18d2f01ca0a4202ec1fd184a0d0c092830b014a12640d7849900b906be75c8ec113fa165a02ec18705f214d413283ab0cc60cdc2b287e300ba0f941e085010a22165c22e8a250aa90176321802d06e2173c35f86e10dfa01743f28607061208c43da81af0fd302d40f18d688fab02cc3ea47e58aca165c43183d28fc70f242cc47d581a213fc3eb83ab066e185413283710b9e1afc24c87bb9f661de669480b51b09185624c80d10c2a07ac0fc81fd0fae13fc1d880dd100207b443b8a528c2b034424c83ab066e02cc30a8779184a2f6c171821905be18047128e191a5e1e46135873c8ef30eac068849901661f5c27f8d29066e2f6c70b826b09d20afc4254615893203442c145f1848a0c5c01980c717621eea02ec11f0612163c02e87b48b07061c3318eff020e0c941068671024a1d9429d8c250b06059c3c1834f00d2085c2cb4583830e0c9433181070ce21d9477f812502a20d6c12f8071042e0b2c64c811e8a771f5c27f8e3f1a52103472d8c2d090f121c20944998f5609fc24c44a58a760d1a24cc0d10b5d0f261e68eb903c1085e1928663042e0f3475c426987921ed2068c26901a231fa203c26b1c1a101c70a405d823e0c241e4805d0f810f2613584a51c3216cc707434b84d63862134c0b304d109ce6758ced07fe33a20c5c18b19ed03463d587d50cda3b9c06883d11dfd03461d88343026604943ea877901a202fc06383050a7e01c4122803317620f220c5ccf307fe33d2068c7d50cda3b9c1d8834302a20cfc068858706b503461718779062e08fc165823701ba0eac1d883430faa19b47738151067e04647d98223066e25641ad83a306d61ba42c18c6d0e521c9c741870301a2062c126c50304e5034612682b308ce19b477384ed0cc6239c3b284770ca613141a5841317a6119424c80d10942129c41f40d181a21ec430a4499909e17c443f434b8a52146c24c843d0936034438887b106961b1c30a87911afe36242d98d748c2b179430a434b84de0d2a068c78f0e0a2fec26a80d116390d2e068895486870d0c1a581608fab1de42d547d384d60096012840d080e3812012c0251c151f466b6840d1ad51f3e6808d2b0b6634720f1c0e503c51ea61b885cf0d7e222c05a87a880bb1afc2e7837080b7016c02e83468ef31de463f47c1816a360c2068d7a84d309a40ae83468f7302d43cc84071b051ed668f8d030b6634ba3d4cd65080e35823bec4a70ef91e9e616883a8f3b03f43e8479b9cca388c2d98e588f33394472185b31c391e462758b3c8f0f193c1e945f187b617c46284783944a181c2ab40d18c2e1ec43c7870517f60344580477d8f72185a3bdcb0509de2cea3bcc27f0f551dce59d84a70c2e1ec45828c4516851dae32d85b50cfe0f6c3b0c5710c5e2982390c1310e411d5e5d9853f0a411d3e3348a9c8e9b15c431784d68dcf022c04382ce83db1f4c373409983da02623a5c4f313e11d0627a8b388e6f02fc06583188e6719dc45a87c68e470ccc14f86328e4307c428981ad013a2e8c19a84f918a6064a38fc84909be01ca38cc24f053e31da04ac32701290d1627c83448e270c1c389452d8d0a14b2034c56700d103e617180f88107195c04144518992114238ac65d14d91c4e13f89d48e1f09e4546410f8ed6043a27bc76b09ed166e3218384837720ac0dd42b1859e0bcc15841bb8b360c340dd470d87b60f6451f470b813e017a2cdc33704ca166c338832504ba0d6c0dd83ab0f563bfc35b849d11ca) (q (ReplayFast.packedGroup 6 0x63d580b30001001e046842f065100063d58007061a00fc003805900ba00040fe87d700b50006003805d0de2059c17c830b047208d42e380010766074c21c84e700e214b40408fa30aae1a4c032807f0bfa14ca040c4bf091614dc066843e80e3001c02e8169067e198c000868502ce0ecc1a981d5046a171c378821700b200fc3eb892a80bb001c02c800109fe29e42968c2500060f9419f815105f209c41858239046a171c21c820106b60eb453384e70c8220c419480db08620f4c3e283f880b331fc01fc27f000d00ee2e8875e800f01743d580071dfe049409980010ba600ec0fc81eb060e00e408a802b048900ee003803b1dfe049409980010ba60c1c1d980390bee187c2fa839900e200fc02c407181161b5c36a40598eb215ac122403f9576047a01dc001000e1eac77f8059024a174c183861d007333340324007800e1eaa018c26719f5008e01184a2800f001c0008a3d1749008617582a6800f001c0108c7f007d001e01c802118fe000436a816900b21bc400380710062091401580330ad600ec04088ed00460192040c5d50d5e12ec3eb81c8800f1b5402c85d7046e0bd4182800700ff019474a80230ad23ae2003c0590bae019419f86850cc6001c2fe858d022e1a6a01cc02118fe13fc001812500b21b54000852d0cc60f9401c807f048a1e7401981ae80ff0f9427f86850bae326403287c5023d019625183fb011a02ea01cc00300b21b542b1803900e20914019803b8ce216f201cc33f0d0a198c2eb8a47000e32642c6811e8043198c74f898d096e16bc36a80010d0a198c33c80030b560cfc2b186530382001e2b185d70efe0a241e784368003008403287ab00423bfc186800080070d0c1d9400180420164000814d060e000c5ee835480070ec4000c33f024a016400380210756198c18383b31d920c4417e80010d06059c0e3800300721f5c01d87dd0c16125c2ab403b8d061f5c03f8769007501fe5458fa28077056c29b879908121ed201cc33701a1000e1a9834f0006187c01c40038b2a191c001403981c61a6a001c59700d20f22000c0211f660ecc1838ec90102119c092815100fe186401d844101ba1f142f08663000e19f406f84ed072601641d58337023e2aec00088e70a86257423780391e46000a03fc6630042020400383070cfa037c06e80590a9615543ae807e81bf12cc3118c9910de000206ec021000e0c1c040867d067e016433180dd01be0384071c3090b4a163c00083cc81c300841838081000e016433e866301ba01fa06fc5970a961554249824500663b0206ec6230c3e32642cb83090001020627f800718fd00e667e8d0319ce332466c82d301c22ea2001c4070f520dc400180390e4e1c0c44c8c951a9d01fe018811e800f0084003806581660d1c026830d1e55001e010830d0f563bfc010830700b200c438986250c3a188406e80e50612000400388e680770ecc0b380eb09fd001e7d9830908ca000419f812500b2008418382fd0fee18341d58663066e08045d281ed000e05440a683b306a60f3410b8eb3090a1f5c03280df0f9e00ec0f08ac880cb33e4704840d1c21001e184807f07560d6c1aa867107620e640b3846f09fe14d400380df00ca06cc08380e90316334c66d8ce501c60202074c1b3197e32f465d8cc701d2020206fc26b0e7a0da42e786bf016a35bc2068d72800f001c6708cc119aa33740708104800f06c43e880071bc610346f2400781be00e40f186fd0e023dc431a81cf0a0606446dd8dbf1b82001c6de41cf9ba2374c5e48ea681d73ac40e780eb11cd039602c802101ba03942d6418b81c23da2083c2d305b63412072c625060e19c401881c1018503763d58efd0cf20704183802080cf1f141e9402181ba008202ec0b309490086010846700ba056c083402180ba00843bd810680b709941d5833706d2173c35f87ba8043008463f4025804a062a010c7ab04fe008403380e500b61eaa083c6b3169d039661282e307460c5c063853310f1016e02e805b00423bfc08c80e500ba0864010877b00ce19c4192810707560cdc038861b06b603460688d28843316bc02dc02100b507864398ad480cf1eac033802100b601742d7803f02d204640c380e50b0a0f940db815b88be2d3a072c6010b5e1dec73182df0cce19dc3e38705036e0f5426c8b0480cf008402d85af007e160a02dc2ed0d0500863d5806700b60084018c8af07d50086010806707ca039427f81870b090086033805b00ba198c2d585af07d600cc018824502b6062419283eb078619b43b28225155e008459840678cc6019c10c867309fe30940fe82e306860cfc1188317018e03f40c3811f073219c40f04231843219cc27f8c2503fa0d0c0928059067e019c0c384ed0cc608dc1658c99030e198c08f84cd0791086602e8b4f01cb017427e87731699019e07280670b5e16ac33681c19dfe0c944ea815106b5056e336823f0cc61a1c7788819064e04941e8853f0ca60e7c1de86f680cf16bc2d584fd0cda08fc11b82b3066e01741d58eff064a0dac0a8815b07a21ca4393835b12b21ba45fa8e830e06161c2c58eeb1f660b2c033824d0449019e77f812500ba1d1423b806708ca146a033c067088212ec209843d08de3ae41da84250fbe07040d98cff048234820e0c6c71aee100c6be41b79c7e34a4495840d0ed2) (ReplayFast.packedGroup 6 0xe94037853f029a3ba4783847702a20f34148844d09ca167404185e10bfa00f478285b51ce21ad403a86d30d4901d62ab849b011e183c0e081ce80cb001c0008663064a19c412e8a671202052c1ac8f470752071406c82f10709001e0038eff18fe03a408380068077023c755400780ea019433180a5056a01d441587ab046a3bfc1938291014a019403a8819012a22242fb83b50f5608f4003814703221f5c2d8843d0006099419b85290da613fc1cc8e551c9611e4212803b06d9029603a8327173201d43d582351dfe20ac193829100ea000c41587ab047a088c40c80650baa0254003856911120b44118848b014a11941ea818481d70a8c31940759e0e1274075882b0006019477f81190f5608f403a87d7020901d62ec8074820b04fc58440eb8f56088c00180eb05be180400085a7196a0b7c09d87db0dd6047c3cb8aa881d701942ea882b1dfe04940998105106203ac194411f94e22e7c53540659e0e019205dc2b70f7e06a2032c065064e26a40a1866f068208d44b6829110320254497823d0176119c3438663079a1f0c77e84bb02ba05441ad8275023d02ee40c812b049e02ec5bc414380ca0c9c4d48633050e0d044b681190446000c0cc8083038205cc2da89bd02860ae20cccee900c9061675b8b4682db19ac5a0406580ca3bf43d580651dfe0c94337815104e20d6a032c001000601943d5822302da06141ec8ad882db061432c816c830b2b6c15440659dfe1eac032866f07ea041e337832506b6054477e40658f5609c433183250d0a0004001882b093a1eac1118185046a21b477f85d303320b6410b83cf047a049405d86530cca10c41f285df0d2a146c08381bb00ca17842fc803d0186153425c8537029607b40ec41bb8446061455986c2820f000c08c84ed0382041a0c2c0831dee16d411287e70cfe2afc5cf81e281cb039457d41738b9216d4356867f0aea18bc2ae84d7164500265098a11001105b675a817282772b0c55c8289157904464e288b9137900862198436800720ac01080030b4206ec338825d135d03d633386730fae3c22074c2750f5501d628886d9061e0932001c49d00061eac11180e90d65009e1ad814f0509000e24e80271e0e1eac11e80210b620c9433980f5103226a404a8147000e22242f08003074e06143eb838b07263c8a001c3b5087a099413a80b30f8a1f5c27f8e571c9a11e4212875b0d7a1de403a800281eb08f411a800104e23bfc092800701ea05b41ac8060820704542514027893a1eac11e80211dfe04941758027103202541d381030bee1502081c0bb074e174c1fb84310a81009e00080210f5608d411e8111020604ec3338561004e030a081c0011dfe04943d58667047a088c01085d30cae01941438f090dbe040c20e42eb84e21eaa09dc7ad16ca085a08bc15506a9044676683ed071a085a081cf05033e3adc7e086310f421c3207ac0bb01d600d201ec00f0a660f9c2fd4021893a1acc010800103761a1412e86710cc6158c088832506ae0e4c53381d309da19cc1ac8117097a0f343eb812f0b3a199c2f085fd091a003c01e80f50205045e192835700020f2a010c6b30042045c3d582230e0d04be2798b06822f195c5a28ef70f620b845a040e98e0e1b7a010c021068226a41118f070d1e0a1c32b87db0b961bac36682b913462e7c4d040219dfe04943d582350446171c35984ed000204ec01081170d2604bc24d81cb0aa203a475c853281d3072c2a8853301b2125c21886c301d1045e08288ed022d04be09782eb168904be32b87db0dd62e7c175812f16410bae32b8a548277199c32b88d302761ebc73688b5072a1f9c79f851f1f750b9633987d685c3179c30842db8c52067a169c07508c506462ea819085532e1c5798b8305522d82155cac112060fc45be429188920a440c242a78a1e2e5c2f1872c85230354155863e85130c74560427f87be0a62139c56704b509a621d8643119909362598ea315760e1a0cccb65033200cc10b41058ad604120d9c1b307f9041605d810501160192120c6510f0d08e62da83ef14c219fc268417b8ad203ae0bd80ea846303140638608820b180405d85c30b7e032c08242259dee3adc3f381e28433012c48f42178ad205b20eac2e50631030e061828103a907b61c9808317f9075624181d51c76101471841d58816100472441cf9d6e2e220e0c1cf03aa2c7a010c6fb0b8e001c60a81c1065208d42b4802083c729ac5c48ab90a4a2e0a0f0c1cf1d6d070634283471d8a04cc32886450c9e07020b9cb9f02e62e2a010c5d50f4600841fb41d587ae0f6c57941cf87b20f6c56641c794a623f44d341c18cc6001c2ea849e83671934418824e836315740cfc6591f69066605787ad16ca036410f41918d0a1f2a0b6c5d306560fda09fc19906a104be2bb8b9f07be2bd208bc2a70045041e1f78b08820b15a40328eb90c1103ae21787a281d315a41fc40e587be2ca2071c6d31cc903462ea80228007034400140e187b20f6c56240df8b5e061a06ec0dd04da09ac6f840dd99da099c67b40d182da0faa040c0d9018e0c5a03fc7a71255000e0e48003081e102c69340039a22104471d40018002000c0598346800304bc00040718a2e14641f24003800207bc097800280bb17d409f405b9c7e24ac0cf8d288003127400040598fa609ca01fc51508d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b04260825904660a8414280af07aa1a64627878f0f6239bc2ed40af852a1a9c211409786520244119823b012e13e4060802d017e033410280af097e030a060c09104460ca427c850f01810a8e03c82a2866f1d544f44049868200041a087ab04463bfc09b811900920cfc19b877f06850cde19b833f06821eac1118eff026e046402485bb06a60d0e38386670a1622ec1a143538d0a11d4226434386860d46548836712890d1e794835a868730244a58367152d0d060248337060e229a19fc673009216b219bc0490ce616ba167c2b70d65022e044808b010e28ac16740d58056006412340bb81aa0e9c0a580bb06a9012617f804906560cce001872105050cae001832983da0aea144c3d9051103c612e831d064e1d8c3308671066201e4078832d0dca1d5a078c31d0262110c0ab815f14ce03c437f43278c963d1c355431d8a2e04c40a5854906a9026628b81310131010606a814b00820d6a187c5d70efe12344d5404985fe0122178c0910446270c0488223111e03ea024c00300920bb605282ba811b000c048822301190aa634f886308c9059e1d3814b06aa1efc0b3408d814a270a024c003009219c42d0825d031617740e184f900d6068c045808d0192032c066838f0f020ea476080610b39068e27c806b0a2a097433883310cc217b40ce829105720aa4343832d034617bc32942a987521efc0a582a8857303641788f6485530974533816700f21302148c25d0d561fbc197869c8317097400182210a1e13e414880c901960e3c10283a903150a46048823b0466088c060c24f17c21062024c6730b4e030414884b3057213e452683b70d120122151c0a1026a0f8c02f406787c2222421780668523000c112c1ed03a63c22060c6730b4e000c04882230442030411283630551030628780c0844b0a4453d422183da07ce0ca8090812f000c04882230546067c75b855d044a0f7c04b41e98c86190420c822107aa07a2039c15d02be2e8a02dc69b00b61cac3bc401380263bd2008c9350022218c039412d825a1cc204dc5fd0bfe12340f9809b1e32048c65042b788e20d943f941818066209a0a3c2b70301050e0a181471e310bae32c822d1cf50b56342837e857315f42f542b7854a13da15ac19f1d6e15741ef894280cb26a403283270c650ab63a489ce8553223c504411f8de23642048c0910552000c08f8367129d0aa608f809106c62812048c0911536047e3d5811e85470aa41b189e9054627b2154ca83150a0a8e2f38a92823f047c151836313c10a8e048811f14f50a264f0836314f5047e3d5811f0122070a06bc0d70969070e0f686b2833717b42d0859902820a9a0c5c7ef172d05c63178322823f1eac32b87db0dd6047c0488e2f0d31047e04888a7051205c4048811f03160a4208fc6b309da198419686850ce2158c12e86970ca60e4c264811f1f72178428e81c30b3905c60b886910cae3bdc3f386b309da05c41b18289033619c42b1825d13920e54401811f0a3a17842ce82a70992070e27184aa833705c40c5c36305de281a0b8c6571e0a1dd42e586cf0d961f6c3758ef70fce199c29a809107b2312c75b89d1146e230441b8833152e18bc19d817106462ab47b6837b033614340e182d503150a461778a9c85130244141c0a50d6509ce2b1852081ef1a841ff8c82812302441b287ab01ee03a43594091845e03dc048894c820b157437586ef0afe2e7a048c0f701221acc27a8b3681230bfc35984f501ee2b4432b87db0dd603dc048876d133d024618686b309ea000c07b86570b921aa44f288db12f2288404889e507b2041211ac22d138507de2eb81f684370f6423440f781ee040417384890a66032419040f781ee1eac1398365129e03dc3d5828304e60d940fe84390ce6195c2d783e5051207446fd88b90d663c143ed83b30672056c10e8e711f821bac1c983790bae086c11a428381ee0a1c1418365129e03dc143828306ca0c1c144c1d1044e2422143c1fd020213e40b2814b02750a0e3d5827284f71b7c35940f7861a03dc0fe86570cce30941c98f0909da04bc7dc859114a903de0fe810105ce13e424480f71036059a13ac74b057509ce3a586b281ef03dc25f427184ce074212dc23304e509362b582828347159c126413f8ace04fa035c4c900d501be037873e834306840d1424d8666096a11ec3fd00be1a02086c693059a06a40d6810d11bd08d61b281d10ae108c62eb82a3102218fc2468022844b27a41ef89f8801f003c43c421d89e6290a10cc0c717620e1210bc09713f1015e096805683ef30c422385e110a507b6734836301d1078e12c828283a719a433d874e839f1ebc1b38470838b1934323827a837709dc0b341998bca2a4a09cc13103de296c0c2401b8a2e006c09c81aa830b145c37a41738a2e16020a3c6390835050e0fb8513187d04fe1978374812719c404982ad0842087406c838482770b9c7c881008257057410c411f8cae18ea087c39d054a043c1aa410b873a041e5d288d917be058c1aa41058942112a074c4f51405029620e83630e9502560a58856810712cc358405d8ba6017203bc35b02a23bfa03ac0bf01960c6a037c0030cc61d1a032c003147900e669480771b09001e0b780388007198c001800700ca1a1c40c8327105619c412e8a671dfe1eac34b810b03a6088c11a823d0726) (ReplayFast.packedGroup 6 0x10e417c84ed07260e8c0a1808f0177267474040b181ea00440108321032e04e42f980af805e0232050c185061602a2046c13108a207bc0968517034e02c412c82011e322e94087804680b7000c12840218042016c33380a1083a000c00886770f8e023450a892481430084001805b0d660d9c04dc4f312790236046822913850236621898080b71274010403b9e123adc27683d5142d008614188a700b602ec0108011007600162ec85150cc213e4259806b0ada29340e581fb070e123c00281448077023402d80210cb216844eb803a80b7229c13280110176008428a8673013613e42f9806b04b201cc2d3839b0116088c108805b1d6e0f5405787a680b701ac1cd86730b4e074c00885150cee385c71087c70a8e1e3c7b085770d720f54057805a81170a14045807b0ea61f243f7408b850a053c03d87c906a901ce27c85f304b20cbc03585150cc219c403982910bda299c15c814b02c6023c193808b04220a04063816903f6028438483a8818f13e40a683b681170eec12c832f0ce2022c10c87c8813707b4008809b130608d44e8409b8cb216d435a809a8183097433885150cc2114464f8a170c9219343288e750fde055c15c831901de03f4063823d08da11942cd85c1115102ee05d88a680bb1134184805c8177008405d80bd023a089205ec13108a219c412e85a10282248c198856706bd02ee45380210022002c0f689c3002202ec4e8822d130502ee05d81d30cee1f3435a80110042002c04d40bb802200840ca8092801704c427c81f1066a0d142f981930c9a01ec2c487e1001605d415287a2814312345de409b8bb60d8c0c18616812704c422886610ce2012412e83e3066202c429f84c1027e1aac1ad8eaf0296022c0ba8092811704fc17481e307510086010809b1e0e000c0488223011607ca04dc2830043004401084f90a1e026c00189b7026e22dc211409b80420044034809100d2143c27c82ad172e108c32884c908e6083c10887ef075a18cc0a5824a80d3143c0f881310d920d12010c49d004201a4046c1d303da1cca034c1ed032a004404888a700af145c09885a104ba0a1409582688093097433881310bd2064c326865109921fbc30282b9017a082a010c011044a088445385170ce20974198831d064e0124010806909b6023402b815501f20d52046c79f0cc20fa43ab8655177501a6098882502d203e43f740498a2e04c4025812b035a20940a98e748043145c09885e9032619443f7860514a21f22008c02100221eac3318049011a026c000806881370514059818680d300443d586670cc600840468003012e01a4111809b0ce604bc0cc815a8137142c4d98350812f14440fa408d8022000400887ab00d2088c00189c3011710741b381d11d6d01a601086fb002100e6342827280430044000801100063bfc09b87ab039e0652008c0390092004417f81fd08720ecc1d180210ce201a404582f5060a07f41d985dd0a221b9c19084f1011e0abc2aa849307ce123c2158aa50b262d7c08480a10c8e1d92034c0210ce200e400882ff009207f41d983a304460354165832109e20abc13a8365111e254a010c03900220bfc02481fd07660e8c21c802100d2022e0488721021a0f94289841b0e5e061c34a8c8918922ee413681d080d3008401c801103fa0ecc1d1839305ea177428886e705ae023c2768a88804300e400881fd07660e8c17a82ff060e088c0c080d505960b241908021011e3e0c751402184ea0d944aa899b056a24e2008c011012e012401c830700420234339804f056e13fc03485dd0a320142034c67309fe0adc1f284bb1c7e396c0e8820706ca12844f04051995a32ac34a404f83de022c3308a95030a04c404c8517013a0b0409f824f002e1cbc02889df07d2061c3ab83b9069a220a008c039012e0234010804d01aa060402481ef041a0c1c15b8305057e2e94027812d048e01a412f80110402026a027c04d00920c1c33987670976013c27f81c8809b0b240c24021812e196401082b71495008604b8039060e19cc01080910bba145433086950c92037c0268f2a807701ac01d40218092023404b818101aa008401d84ed032900ee28a86710075008604b8181011a19c402482cb057e0bc42b182af004102961ed8946811b025c1678661012e00e4024808d030a145c39781870f250236046809700720c1c04880a512aa0d9450540a58cce029433b87cd0d6a18442f38a0706ca2542052c6670cb213b407487410bce266c2ae861106721ec43de878f098a32141ea8294811b023415d409785fe00e2046c22303621d02026c04d022500e601c88a680e7144433884f900d600ee2f685bd04be17ca01cc1c30666070c01c82ed0076097402484f900d6068c49180c901960e3c1d480608077062c0464039914e0c0c4538329012e2fac0f88513031a012415982650e42029406085dd01462e8c09681a902463bd43e387cd0f1e1a2c35a820504460bcc07b803900e6346c42283eb09be1c7c1e3803b095a0b440bf82b0807307c4096826517d6144c0c68e3f0072211413b84df017600ea060c329012e1c8405281d305123bd43e3878f190a0cdc0eb8216812f229c04b8a571071025e04b81d30182029478440f78ade0f6c10b80f706b908160e989b3173e085a060c0c1018708ec15140c180920ca427c806b0a22)) (q (ReplayFast.packedGroup 6 0x17c21982c1086d012612e8671001a175c4d585e10022018432c85b50cfe1b4c1ea85710c521c72021caf91bf228246158f3a807f04d433083e109ba1304021808e806f088c024401b8a2a0b4c01f400d8022006c4978003001a2d3c4d389cd1419003600d82d50019006e00680110026006c0018037023206e402bc0490446015c4d340378022004c006801b000601bc27d8a170ea617cc1ea88b91d6e0964328800304460244126803680df14a432c86d30b4e00a42da8db107aa19fc50b84ed00aa2e7c47f8b7b1df62af202ac2230676015c4be4037941208b44d2401b8cc2000c03080370b42050402a801b08a2327c2278922806f018400180370232269c05d8a0c806f0184369806f0d2e00dc28a80c10446018a037c451000619642da867f012a269c506852b193d018627d84e4807722e401d8110801b06e400640498cb216d433f8b9f018e28ba006c0130022000c00680490096015609381350cc2000c2d0853f0282248c01982490035012600680110026000c024804b969619642da867f00522e7c02a83d91325012600186610ce209742d08331028226bc369801b04460ab4031868d077601bc17d8743003e248c4ca806102960df200dc6d30a52000c338825d06620994142807900f6083429f86dd1246243c24a865501b606244d38a0d029608b41758db91be61ce46e6400d8022000c00681190036169c01486590b6a1ad433f84bb0a521b4c0248e5d00aa399c0638a34803704d400186590da6012c1118249065e1aac1c9801b033d003625d80130022000c32c808704460ab405685290da616d433f800d0b4e15dc72e8d87173e111457b400d8cb23c1473885b50cfe1b4c111867104ba0034196869714d20e4c0b180630d261c244d585e10d49018e32c83fd05b60082006c25d0ce2088c330808907fa107c346806f003e15cc330855b0c52194c031800d0eed022626480948053196401482991381021e008804a80ab08b42b78c4b13dd012e00186d30a5212ec4d38a0d045a37f4022ce6716a100de32c85b50cfe0e4c1ea8571003718a47dd401380260bfc009801b046608ec09882230a2e2f8400b401b86ee004c28b8661002214a4369801b0606169c0fa82df0c02399200dc6d30a5204c428b8661000619c412e80f106620a5c34a82c3059a06ac0d6832d0712076c1c98a0d07e62a8a009c0030026061400d8037015e3aa201bc131003611440098185013e1304008826507560dbc394880b061a0ddc0c685290da6023407f8149011e169c70080451b61006e009818500360154050401b8026145c09881ef034e061402581a1002209941d5836f0e52202c1868377031a133c18580a917b200dc2f4890b0a521b4c35b85a71c0236c419d81208027004c008801b010e088c4d38be103fd021e0088087134d006e009866104ae004400980890126132c3288643000604c428b84910326006c12c87ef0c0a237c0d340958ca21934321825d1cea1aac15c891680373aa400d824e8127088c0988be1193d0226098845101261304044817502520964126408981260224048824e812704c403c83e30e15024612c8c770fde02541d64089811202f404380030262327c1ea80288113021c001809300ad021e27d88b30be61934328825918ee0c743f7885703c605d202bc5290da6169c700822d146a288c1b98a2e809326e44c98381138d00a632c8227053228ba009c1310a2e00440148013134e13ec0ff88b309ca0f5426280ed02d6196478282990eea26b428f85068053196411180290da6067c75b86290aba0f542f48021009100a600182ad03fd00863288a5d0d55004e09885170006004432c802109da108c1ea8013125e00a2009c01106ee14a400186d3116a004c3d88a3514460e044f7402180060044010892f141a196449785b50cfe089c1168b9f00ae01261ec8af680530a641138057145d00861bb80030a521b4c45a8785002628d45118e9b13dd004e113822d07aa380402485a68023004c0088021003200ac12287ab0ffe0d944104013810e004401080190056000c12480ef1816024404488d90ce6004c04d8c1502b611843a5821d045a1e2a009c0190056000c1248c0b012230340fe808911b200a404d813d182a06f4146849b0025026e064813a810f008404387fb0d65021e0108011000603bc00c802b0492021c0c280910a2a1acc276882101362052077c01100420064015800304920cac5f58091181a1cda04dc22d044e2254063408f84ba299a01dc2271411008601080010076008404782870d661d2c1b2809a811f0084047803b01d207f435984ed01621444048827d01dd02c60fe855301623e8a077c11f0df103a608082e709f202c624481fd0a6608040a581ba807702c41678011011e02c412180910d6619d40748365121208b401d8119018d02ee11680c681631acc172801100420aec05d80b101d102ee27a899e816313b41168eb7018e27341ea81190e2a107c21186430d260c2c3a080fb04ba26ac100848c811f0084008808f01620c4c44982e309da0e4c1d180bb01fa036c258831681bf10b410f404783de10e402381728163023c01086b309da02c415b40c78cb2203a058c1ef026229240c240478a2e07bc09881a7030a04b4228872f02c210d41ce8147008d023e01081ef002202c418988930616) (ReplayFast.packedGroup 6 0x15e3b58910804b099c01240558a5e33ba025cddf04d6337a004c3e50c06002413886ec809318a42af8df90d45010e263842919360ce43b8867f0ae9010632c827e800b0104002801108ce21b2020c005008224bc4348859001b129c0064041800a0044436403b89da1daa00fc1c118410016008801f08ce000c5068011000a007c01d803f87b600f632c8eb70fb60cec375876f0e9900ee2338b0880730cb41ce88ab087100a60f7812c801f0f6c007402187b600a200fc01f07b6008200fc005003e0084497800300221f5c0078a0c8043001400f892f00222c2200fc021003e001401c83db15fe196458184a7072d00e600f83db000a2c1a01bc5e718050086723801f000a00441ed8b08803f007c0108e470052196414c8b38805319643ed876f0b6a19fc2b8862f02ed009e184817908d500860028021004e00a458a8c850f1e1ec41704029894e02dc581402789522c82010ce47003f00140088b09000a19642da867f0fae1d82009c4ef001f19641f7833b0471003632c8a5480173adc0d8821a800b003428784f901620034005811d001e0c0c002400f80160c0c008800d0016003c12e801e801f007c27c850f0ce2066a005c00d0022002c00780c309f201ac26085f300de096411984670a1e068c16f85a7010e259401381e9169d003e008800d0016003c23384f90a1e19642d38013026a0084239824f172e0f541e385c91dee0a6445c86a90f622bdc5c681f71715008601982330e92216c013401389f2143c0018965084613241ea862b07d2010c6d380791b5e1024667400f88ce143c27c85ed04ba19c432c82f30602003c09a8093011216d45cb82a70cfe1ad41ea890f0b3a1edc2f08c4f02ce18441878b8e801f0c0417984670006143c27c85ed04ba259421182690ca21fbc04483d50f6e08c41c988b902d2282456081db07e5002e0068011001e002c039846709f217cc12c80130232000c2d380370115003e008800d001e007e2338020801f004c09a81270a7e097427c8671001e1f240ea87ef054e1672009c4f912ca002c23380130be601cc2d3825901160eb43f782110296058c4b286510c9a0b8c12580d10e11004e23384f90a1e108c1ea800300522594264864d0c8613e4287842304ba0a441f482b900f23a640b4400b801601a2006c00d061a003417f801280370a7c5d24013803e00440068013003600f401d8119037200e201dc127026a06e429f803f07420974338803b0db6010201dc00307aa00ea020c2a90b3a0c242438464807f097435589b10fde192c0a8803f0529006e00f800d0026004401e81b90232196400d80398006015a00dc5d50d0a04d40dc86610d6e00fc0bd801b0da63c1401c84170eea13142828b348043000c025401f801a0c3400682ff002200340dc8041003e00842d3860105be017a010c1b90a2a196435b86d30b6a19fc01082230aee0f5403140218cb219c412e833108a23cdc09f803502261fbc01083930c5a071a00fc041001a00440dc80450976007c0304041801a0c3400682ff001a06e4008804104ca0eac1b785cf0d7e004c00180490b4e14a43698db100aa3804033827d1a59019e05a8fb31b0d01262ea867104ba08044d585fd0af5010600682ff007b00340dc84bb0022011400f85a70da614a472e401f84ca0eac1b787271ec215e412e86b70da614a470982550a8e094c7138e1f0406139a006c00d00ce24bc00f803d00920104008808c804f04d423984c104b2009a033c00d003e00f40248041026a004c008807b09f619bc03585f3098209641ad835702961c8c1254041884e010426480668093004401e804880c3180425d85a705be0114730404983720122020c127026a11cc0ce84c1054100f6006830300c2004400f803d001a19640c88f051ce209740208b4f00d602442f28b50807b003418180130022003400f803d011d024e33886610d0e0cb412d8612811f018400886590b6a19fc5a78e2f15b100f632c808f007a0cb4075403d80c2000c2eb825d1e0a39c43ed87250da619c44d585fd007a17fc2f08685024e04d408c86610bbe022450680390eae0c7c19e8223014e171412080b9050a153c0ac814f117e0762048c6d302a222fc1aa408f8cc213840fa408d8cb21b4c5a58b4f1e0a39c43d2401f801a0c0c00f404996960bbc56c401f801a004400f84510082012403d84fb142e1d4c2f983e3010f08cc12c8719012101ee30085a705be32dc371405f8a52038a024c00d003e1144020805f07c6012426084fb0be601be11982a080bf114428a8c9f0ca2132c0ce82a3054206ca024c011001a007c22880410b4e000c1ea85290da636c4021c6591d6e0a6419d8a2e80831454330867104ba0cc40ce82f70546022429f80350072148409f8041064d007e00f8003002206e425d85a70a521b4c5a58e5d1b621574733819f067628d200fc00d0026000c00886590ce2097403083310da616d435a801f0092017c03d80110da6010c20f405f80c209740018011047601e402f82f3008605a40b380d6808719642e486c50b6a13b40218349120a2b0c77d8b7e8093004403083d5000622e457c8a091e760e045c7401f80220184009867104ba0cc400686590bae158c4d585fd0092007c037807b899202540ce871880df1b4c20f84ed11c62cfc77d8aa2803f175c00f823b00f2))) (q (q (ReplayFast.packedGroup 6 0x223c593815b0ed5001e0038671005a00341928005000200f431e816f00163bfc02d82d914ce0d5c10a8211029a052c0a8803b08fe0ea408d8558807719c415c400b80020c52003c00d005a00f411180071dfe04dc01d803f00163bfc78385111f66013201fc00f00220034002802d007a001c01d8eff026e16a4111804117b6180416f834b016634ba01dceff026e088c33180970015001e01e822300760034783802d001e198c002803f026604dc0038315008a031402980490016013625980830bb210aa024c5110015011618a800b0bb20112003cccd02de18f434283150ba6051410481bf000d011e2d6807d02f9011647788f90b5a2572020c96f14be2522016c00d008a1eac1118041001e004400985bb06a600b2022c005007a18f4111800f007600440068f07008219644478013008a26a416c81190422084c479816b05550116338800f002201745a74041801a3c1c007800d064a198c0028011008a3bfc3d5823f046e004c33881250b7604dc29f80410d0e019431984770a4e0f3416382c5053a239c28d84650c0e1bca020c1e50da619645298f050eea238c5848b3505ba0102009c00d0f56088c00780110025011601d8005062900fe77f800c807b1eac006403b80020032009c19f0aba2d2a006c00f002221b40078011141a00ec0028011001e00341438012805b223c5a74013807e2c22006c011001e283401d800d001e00140088013060e24744be82291446196444785c9033e282435d862f0aba28bc226841718762862009c00d001e0014008801303de2fc40f3830708720bf4188839305361cd4012802d116a067c3f38048805b174c08a821f085a0782012c307008d004e006800f000a0044183802d0e6a090c44786d30a5238042d6867100ba29d44818b6b0cb205c40cf400d801e00440098a23001a28d200dc04d0b5e013a009c03b0026009400d8011001e07bc002803d12e208ac75b80c713b6039201ec011000a003c0f7803d04563adc06381191746070201ec65912923bdc01e87b107aa0f7c1c8893a803707bc0c286ff152a0274022824f0036015a022c131001e00140088a1f0b5e1d2402284bb12f636b419d8dfe80af148c4854025804a00ee0078005113900960078005002200ec32c819f0c5e238c01686d3004a1b4c52c804194c60c8c5ac403b801e0014008822b12ad004e00283150022003c0028013123a28d41d5836b0e4e019c7b0897d0452196477b8eb714aa39ec388840d18c609ba016c39d020e19c422a40138022003c00282430025009653b890506462db2009c7350b5e14a43698e00801f19bc7738013001e00043378eff02a20d6423d4013801e001406a8013004a1e2447840258026001403a800e802706e4002800f01aa033406580bf005a00640158c7f00fa3b041f587ff00263b941318625004a0162009c4670075003e233866f000a003c77f87ab0042004c773849d09da01ca010c66f1dca3b9c0a88040802719bc7738013001e1eac2dd8eff023219bc002815102ba01042768001093a3c1c5578057004213ac14b88fb098a2c1c26a806d11c1008601084af0ef9015e4588aa10b722a1a021c04102a216ac1df4041864a0d1c23d400f80260014031800f060e01e2007c06f00d6003c031866f1dce13b40098ee50cbe010c4e880410d0e0cb402b88ad15561e34500884d13c1015e0ee88eb141220341c980568083281c4e4839511d6010450489e10d0a2aac45681dd00ad010e1ed866f1dce13b47728361153a15743358043152d01be035800f037201da035c063060e004a007c1b90cde3b9c276806b000a003c48940638372001401d807900de01ec0318aa106c2282a031c4ef00c501ee037807793e20d84543406f804201ae002893c807706e433780051dfa13b401c806b00de01dc01d8efc80ef19644fa8a450456223c75b819f162e038431780d3095e2c2c19188d480df1dac49f406b9dfa13b43b5800d160d01a63378c3880cf19ac2f381050f661842031c3db188a129c3a884c30829015e3c6859f0cd6281a009c0130cde3b9c192866f00b601da009c06300ae06e40338ee50cde3b9c276800500de01a400983610cb201aa009c07b07b6004c4e8407b83622a3a037c65900de24f2033c00500ce01e64a6806995320d84501406780ce1964034836100d71f6c0cf876f0c5e05dc4f84069801a2a82033c8b50f623adc78d80a480af19bc0dc80571dcd018e33780051dfa13b4788806303de2fc421c839300ce01ac772806915fe2ce45cf87950d5a0f6c64d8b2a80d70e4c00082430102104c034876b148a2c644cb878b162e034c1f280e114622b12034c659033e18a403440679dfa00043378f1100af13b4002805680c7001403180671dfa19bc78884ed00d601ce3b58afe80df0f6c11c406b8cb2067c31483b3072601a61d7876b15f9019e77e80010cde3c44276805780ae08a4115876b12e9015e02b876b00cd018e0028efd0002090c0aa815f00d2018c0358229045625da031c0051dfa0554034815f0002090c031806b851e0ec402fcee50da2036402f40638cde3c4477e800102aa197c77281c503f207ac0378063021601aa037c8eb127901ae2e9810308a600541aa4069800a31fc2d583b11dfa05540fc85cd06a9019e116890680c72824116890c80bf19bc32f80e706a9) (ReplayFast.packedGroup 5 0x1eaa000c001000f0014006800708ce189c5a34007801a0014008800f000e00340048005002a002c27f87d7002607bc18385af002e38fc1eb8ad30bba028c28c8ba31092009c0b2814f00fd002e0028ee5001500560078007001a00240dc80250035003e00680050022001c0c6800d00120acc00283ab001e16b40f7801509fe1f5c0098deb002e06dc71f872f07ba36140ef81b5168d005e1f280710bba014200ac00d0012001c00785ad060e2a540c2801509761cbc0198749035d0056002800d000e07bc00486ff030a1cbc42084ed02620f1404e80990a2e2a541838247002e00d41e382f508ae0b341318023008e01844b0896b003224da007cc7f060e16aa003c00d000a004400780068027005458f4007801a001431380130cde3bf478884ed000a2cdc003801d0e3616dc46e8f011ea2060a00eca591639006633386770f9a1ad41c0400d80120c0c006400f860e0022006c005001a003c15e8b46801f00147238b45000a28140078b40801b0bfc004c005001a0af40028019001a0024143827a80330014006800901d209ea006c00908ce004a004c009001900564a0836513ed00261178009002700145a3400d800a2cda004c009001a0014008ca0515360d844a7400f8cba00da006c00503722cdc49780051c8e2d140028007094e0e5c5a040098cde00140048ee51e22002e0038b3714b22d12004c009136a090a004cefd09da31fc337865f000a002c497800903ce3c4401c81ef17e20a6c18882fd0c42189430e8393155e004c0078331001a1cbc0ae81a4801b0044015800c801f2324007801d11a21a3405485a280231c3c008802b12c1004e0f784d3005201f4149828b003e0a5a008c70f043e105c24780150026037429c8010802b25040e8850912b50026337800b125e3bf463f80051e22006400a83b30746189414d80ab005a05740ab8baf06b60e0c004402d955e00b200cc00b000a19bc78880071dfa00e44978c7f0bb200541d9839307420e8c312861d0536037c00c8005129e2abc7ae802d1fb205745d7818f04ce1bb2016c005129e00ac464834f003a00bc298402b80260374008801f8a722cda00ac00b125e3bf40aa8015125e19bc042805e803323d45eb88f68027012c133826d19c1002e0348c7f04f219bc0098393000a3c4400540139dfa045c1d9400b800e002a008c0550a5e00c2007c00f04c50026004818f11b9003e06780f2801b24644b4845912cd002e0b68636800f196c32e89f6800b0044002800f001a001c01580190f56088c12280130efe223c4424007801e003401680070022002c77f8137003e1eaa005ceff026e1eac33180970446)) (q (ReplayFast.packedGroup 2 0x1a1c5bc868f0e2e11d426282c7058a3b9c2768c550a36119424d8b0109aa1c143c281cd0a7a2cda008c6711dce0984001815108fa226c18d400f800e000c00083148013001c00180090002002e002894f00162d1a006ceff000d002e1b38a9a8013001c00480031dfe00843d54009800e19bc0018eff0086) (q (ReplayFast.packedGroup 1 0x2c003800d001219c419280030cc6003c53381511d3e0efa007c009000e00340928133001e16ec29f80010f5600142338f07026e046433886630022) (ReplayFast.packedGroup 0 0x800510b900060038003000200240068ee50015003600380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31930 : (runProg 6 (evenMask 217) (s31930,get4 s31930 0) p31930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h46 h52 h54 h63 h64 h76 h88 h91 h94 h100 h107 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4160 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R (R (R Z5382 u43 43) u107 107) u109 109),Z808,Z808⟩,⟨(R u36 Z1820 36),Z6212,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2872 u127 127),(R Z7564 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4686 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1012,(R Z5602 u114 114),Z1012,Z1012⟩,⟨(R u7 Z1996 7),Z6600,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u1 Z389 1),Z5051,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 Z1220 88),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨Z2310,Z6825,Z2310,Z2310⟩,Z3475⟩,⟨⟨Z631,Z5237,Z631,Z631⟩,⟨Z1484,(R Z5853 u114 114),Z1484,Z1484⟩,⟨Z2642,Z7028,Z2642,Z2642⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4280 u43 43) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,Z5400,Z859,Z859⟩,⟨Z1888,(R Z6288 u52 52),Z1888,Z1888⟩,⟨(R u88 Z2917 88),(R Z7683 u52 52),(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨Z292,(R (R Z4928 u43 43) u107 107),Z292,Z292⟩,⟨Z1056,(R (R Z5622 u43 43) u107 107),Z1056,Z1056⟩,⟨(R u36 Z2042 36),(R Z6668 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z466 u12 12),Z5108,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1242 57),Z5780,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2409 63),Z6873,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3563⟩,⟨⟨Z680,(R (R (R Z5279 u43 43) u107 107) u114 114),Z680,Z680⟩,⟨(R u91 Z1584 91),Z5956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2699,Z7115,Z2699,Z2699⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4530 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z911,Z5538,Z911,Z911⟩,⟨Z1928,Z6376,Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z7817 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4982 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 Z1105 88),Z5648,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2081 u100 100),Z6718,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3357⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5151 u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5802 u43 43) u107 107) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6894,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3615⟩,⟨⟨(R u7 Z723 7),Z5305,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2749,Z7226,Z2749,Z2749⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4605 u43 43) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),Z5568,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1966,Z6460,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7848 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5026 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5728 u109 109),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2180,Z6780,Z2180,Z2180⟩,Z3425⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5172 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1405 28),(R (R Z5826 u109 109) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2518 57),Z6939,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩,⟨⟨(R Z780 u12 12),(R (R Z5364 u43 43) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1743,Z6108,Z1743,Z1743⟩,⟨Z2825,Z7403,Z2825,Z2825⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4182,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5386 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),Z6232,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2876 u127 127),Z7608,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4904,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z5609 u109 109),Z1025,Z1025⟩,⟨(R u71 Z2012 71),(R Z6622 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z405 1),(R (R Z5064 u43 43) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u88 Z1224 88),(R (R Z5759 u43 43) u107 107),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6857,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R Z650 u109 109),Z5245,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1495 u94 94),(R Z5860 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2648,Z7035,Z2648,Z2648⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4396,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R Z5405 u114 114),Z877,Z877⟩,⟨Z1897,Z6304,Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z7792 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,Z4935,Z296,Z296⟩,⟨Z1071,(R Z5628 u109 109),Z1071,Z1071⟩,⟨Z2050,Z6688,Z2050,Z2050⟩,Z3319⟩,⟨⟨Z473,(R Z5119 u109 109),Z473,Z473⟩,⟨(R u121 Z1270 121),Z5786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6879 u52 52),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3582⟩,⟨⟨(R Z702 u94 94),(R Z5285 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1603 u127 127),Z5976,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2714 u114 114),Z7160,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u114 114),Z5547,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6394 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z7825 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4987,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 Z1114 88),Z5713,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2117 121),(R Z6729 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5155,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1378 91),(R (R Z5807 u43 43) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2489,Z6898,Z2489,Z2489⟩,Z3644⟩,⟨⟨(R u71 Z739 71),(R (R Z5331 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6044,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2766,Z7295,Z2766,Z2766⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4612 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5574 u114 114),Z973,Z973⟩,⟨Z1974,Z6476,Z1974,Z1974⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),(R Z5032 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5733,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6798,Z2187,Z2187⟩,Z3441⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5179 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5832 u109 109),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u121 Z2550 121),(R Z6944 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨Z788,Z5368,Z788,Z788⟩,⟨(R (R Z1761 u100 100) u114 114),Z6144,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2834 63),Z7480,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z5391 u109 109) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1836 36),Z6248,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z7623,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z267,(R Z4913 u109 109),Z267,Z267⟩,⟨Z1038,Z5613,Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z6640,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),Z5078,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u88 Z1228 88),(R Z5765 u109 109),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u126 Z2388 126),(R Z6861 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3509⟩,⟨⟨Z654,Z5264,Z654,Z654⟩,⟨Z1499,Z5878,Z1499,Z1499⟩,⟨Z2658,Z7056,Z2658,Z2658⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,Z5412,Z885,Z885⟩,⟨Z1909,Z6328,Z1909,Z1909⟩,⟨(R u57 Z2946 57),(R Z7801 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4945,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,Z5634,Z1075,Z1075⟩,⟨Z2064,(R Z6704 u52 52),Z2064,Z2064⟩,Z3326⟩,⟨⟨(R u76 Z479 76),Z5138,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5792 u43 43) u107 107) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6884,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R Z5290 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u88 Z1640 88),Z6004,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2719,(R Z7170 u52 52),Z2719,Z2719⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R (R Z5555 u43 43) u107 107),Z940,Z940⟩,⟨Z1953,Z6416,Z1953,Z1953⟩,⟨(R u121 Z2963 121),(R Z7832 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z5008,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R (R Z5718 u43 43) u107 107),Z1129,Z1129⟩,⟨Z2145,Z6748,Z2145,Z2145⟩,Z3386⟩,⟨⟨(R u76 Z576 76),(R (R Z5160 u43 43) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1385 91),(R (R Z5814 u43 43) u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2501 u128 128),Z6918,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3653⟩,⟨⟨(R u71 Z746 71),(R (R Z5343 u43 43) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2771,Z7326,Z2771,Z2771⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4630 u109 109),Z141,Z141⟩,⟨(R u88 Z997 88),Z5579,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u7 Z1981 7),Z6492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z364 71),Z5038,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5739 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R Z6804 u52 52),Z2254,Z2254⟩,Z3449⟩,⟨⟨Z609,Z5190,Z609,Z609⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5839 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6976,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3712⟩,⟨⟨(R u76 Z797 76),(R (R Z5373 u43 43) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R u63 Z2840 63),Z7496,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4244,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5395 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z6272,Z1873,Z1873⟩,⟨(R u88 Z2908 88),(R Z7632 u52 52),(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨Z287,Z4918,Z287,Z287⟩,⟨Z1049,(R (R Z5618 u43 43) u107 107),Z1049,Z1049⟩,⟨Z2024,Z6656,Z2024,Z2024⟩,(R u63 Z3229 63)⟩,⟨⟨Z440,(R Z5082 u114 114),Z440,Z440⟩,⟨(R u88 Z1232 88),Z5771,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u126 Z2394 126),(R Z6867 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5272,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u63 Z1568 63),Z5926,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2663,Z7070,Z2663,Z2663⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4436 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R Z5513 u109 109),Z901,Z901⟩,⟨(R Z1922 u109 109),Z6348,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2950 121),Z7809,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4950,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5641 u114 114),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2076,Z6713,Z2076,Z2076⟩,Z3351⟩,⟨⟨Z484,Z5143,Z484,Z484⟩,⟨(R u28 Z1290 28),(R (R Z5797 u43 43) u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2463,Z6888,Z2463,Z2463⟩,Z3608⟩,⟨⟨(R u7 Z716 7),Z5296,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z6022 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7212,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4596 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z945 91),(R Z5561 u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1959,Z6432,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7840 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z5017,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5723 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),(R Z6762 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3413⟩,⟨⟨(R u76 Z583 76),(R Z5165 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5821 u109 109),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R Z2506 u128 128),Z6932,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3663⟩,⟨⟨Z754,Z5347,Z754,Z754⟩,⟨(R u36 Z1724 36),Z6084,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2812 126),Z7389,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4674 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1003 88),Z5598,(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u7 Z1990 7),Z6584,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3105⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z5044 u114 114),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1213 88),Z5748,(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨(R u76 Z2281 76),Z6814,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3469⟩,⟨⟨Z621,Z5201,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z5844,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,Z7012,Z2613,Z2613⟩,Z3737⟩,⟨⟨(R u76 Z801 76),Z5377,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6188,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2855,Z7543,Z2855,Z2855⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z5383 u43 43) u107 107),Z811,Z811⟩,⟨(R u36 Z1822 36),Z6216,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2873 u127 127),(R Z7576 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4712,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1015 88),Z5603,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R u7 Z1997 7),Z6604,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u1 Z392 1),Z5052,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1221 88),(R (R Z5756 u43 43) u107 107),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2313,(R Z6827 u52 52),Z2313,Z2313⟩,Z3488⟩,⟨⟨Z646,(R (R Z5238 u43 43) u107 107),Z646,Z646⟩,⟨Z1485,(R Z5855 u114 114),Z1485,Z1485⟩,⟨Z2643,(R Z7029 u52 52),Z2643,Z2643⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5401,Z864,Z864⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨(R u88 Z2920 88),(R Z7685 u52 52),(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z293,(R Z4929 u109 109),Z293,Z293⟩,⟨Z1058,(R (R Z5623 u43 43) u107 107),Z1058,Z1058⟩,⟨(R u36 Z2043 36),Z6672,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z467 76),Z5111,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1254 57),Z5781,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2415 63),Z6874,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3564⟩,⟨⟨Z683,(R (R Z5280 u43 43) u107 107),Z683,Z683⟩,⟨(R u91 Z1585 91),Z5964,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2701,Z7145,Z2701,Z2701⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4554 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z912 u114 114),(R (R Z5542 u43 43) u107 107),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1931,Z6380,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7821 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4983 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 Z1106 88),Z5650,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2082 u100 100),Z6723,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3372⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5152,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5803 u43 43) u107 107) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2481,Z6895,Z2481,Z2481⟩,Z3616⟩,⟨⟨(R u7 Z725 7),Z5307,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R Z7292 u52 52),Z2758,Z2758⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4606 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z5570,Z966,Z966⟩,⟨Z1971,Z6464,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7851 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5027 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5729 u109 109),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2183,Z6787,Z2183,Z2183⟩,Z3427⟩,⟨⟨(R u76 Z594 76),Z5174,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1407 28),(R Z5828 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u121 Z2544 121),Z6940,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R Z783 u12 12),(R Z5365 u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1756,Z6112,Z1756,Z1756⟩,⟨Z2826,Z7415,Z2826,Z2826⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4189,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R (R Z5387 u43 43) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1829 36),Z6236,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2877 u127 127),Z7613,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4905,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,Z5610,Z1027,Z1027⟩,⟨(R u71 Z2013 71),Z6628,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z415 65),Z5068,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u88 Z1225 88),(R Z5761 u109 109),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R Z651 u109 109),(R (R Z5259 u43 43) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1496 u94 94),Z5864,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2649,(R Z7036 u52 52),Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4405,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R Z5406 u114 114),Z879,Z879⟩,⟨Z1898,Z6316,Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z7798,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,Z4941,Z297,Z297⟩,⟨Z1072,(R Z5630 u109 109),Z1072,Z1072⟩,⟨Z2054,(R Z6694 u52 52),Z2054,Z2054⟩,Z3320⟩,⟨⟨Z476,Z5120,Z476,Z476⟩,⟨(R u121 Z1271 121),(R (R (R Z5789 u43 43) u107 107) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6880,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3583⟩,⟨⟨(R Z703 u94 94),(R (R Z5286 u109 109) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R (R Z2715 u100 100) u114 114),Z7164,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4573,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z916 u114 114),(R (R (R Z5551 u43 43) u107 107) u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6396 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z7827,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5004 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 Z1115 88),Z5714,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u121 Z2119 121),Z6740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z5157 u43 43) u107 107) u109 109),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1379 91),(R (R Z5809 u43 43) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2491,(R Z6899 u52 52),Z2491,Z2491⟩,Z3645⟩,⟨⟨(R u71 Z740 71),(R Z5334 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6048,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2767,Z7299,Z2767,Z2767⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4614 u43 43) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),(R Z5575 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1975,Z6480,Z1975,Z1975⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z361 71),(R Z5034 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5734,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6799,Z2188,Z2188⟩,Z3443⟩,⟨⟨Z599,(R Z5180 u114 114),Z599,Z599⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5833 u109 109),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u121 Z2551 121),Z6963,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3707⟩,⟨⟨(R u76 Z790 76),Z5369,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6148,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2836 63),(R Z7484 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4214,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5392 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6260,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z7624,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z268,Z4914,Z268,Z268⟩,⟨Z1044,Z5614,Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z6644,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5079 u43 43) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u88 Z1229 88),(R Z5768 u114 114),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u126 Z2390 126),Z6864,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨Z1553,Z5890,Z1553,Z1553⟩,⟨Z2660,Z7060,Z2660,Z2660⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4433 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,Z5413,Z891,Z891⟩,⟨(R Z1919 u109 109),Z6332,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2947 57),Z7804,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4946 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5636,Z1076,Z1076⟩,⟨Z2070,Z6708,Z2070,Z2070⟩,Z3331⟩,⟨⟨(R u76 Z480 76),(R (R Z5139 u43 43) u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5793 u43 43) u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6885,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R Z5292 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6008,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2735,Z7175,Z2735,Z2735⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4590 u43 43) u107 107) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u27 27),(R (R Z5557 u43 43) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1954,Z6420,Z1954,Z1954⟩,⟨(R u121 Z2964 121),Z7834,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),Z5010,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5719 u43 43) u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z6749,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3388⟩,⟨⟨(R u76 Z577 76),(R (R Z5161 u43 43) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u91 Z1386 91),(R (R Z5817 u109 109) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2503 u128 128),Z6919,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3656⟩,⟨⟨(R u71 Z748 71),(R Z5344 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6072,Z1706,Z1706⟩,⟨(R u126 Z2800 126),Z7327,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4633 u109 109),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z999,Z5581,Z999,Z999⟩,⟨(R u7 Z1984 7),Z6572,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 Z1209 88),(R Z5741 u114 114),(R u88 Z1209 88),(R u88 Z1209 88)⟩,⟨(R u36 Z2256 36),Z6810,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3452⟩,⟨⟨Z615,Z5194,Z615,Z615⟩,⟨Z1447,(R Z5840 u114 114),Z1447,Z1447⟩,⟨(R (R Z2582 u52 52) u54 54),Z6977,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3713⟩,⟨⟨Z798,(R Z5374 u109 109),Z798,Z798⟩,⟨(R Z1791 u43 43),Z6176,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2848,Z7498,Z2848,Z2848⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5397 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6276,Z1876,Z1876⟩,⟨Z2910,(R Z7665 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z288,Z4919,Z288,Z288⟩,⟨Z1050,(R (R (R Z5619 u43 43) u107 107) u114 114),Z1050,Z1050⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,(R u63 Z3230 63)⟩,⟨⟨Z459,Z5084,Z459,Z459⟩,⟨(R u88 Z1233 88),(R Z5774 u114 114),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2396 u109 109),Z6869,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3527⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5275,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u27 27),Z5934,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2664,Z7074,Z2664,Z2664⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4514,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z902,(R Z5515 u114 114),Z902,Z902⟩,⟨(R Z1923 u109 109),Z6352,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2951 121),(R Z7810 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4971 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5643,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z6714,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3352⟩,⟨⟨Z485,Z5146,Z485,Z485⟩,⟨(R u28 Z1302 28),(R (R Z5798 u43 43) u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2472,Z6889,Z2472,Z2472⟩,Z3609⟩,⟨⟨(R u7 Z719 7),(R Z5298 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z6024 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7215,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4598 u43 43) u107 107) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z947,(R Z5562 u109 109),Z947,Z947⟩,⟨Z1961,Z6440,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7844 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5022 u43 43) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5725 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6764,Z2164,Z2164⟩,Z3415⟩,⟨⟨(R u76 Z585 76),(R (R Z5166 u109 109) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5823 u109 109) u114 114),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2507,Z6933,Z2507,Z2507⟩,Z3665⟩,⟨⟨Z758,Z5348,Z758,Z758⟩,⟨(R u36 Z1726 36),Z6092,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2813 126),(R Z7393 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4678 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1006,(R (R Z5599 u43 43) u107 107),Z1006,Z1006⟩,⟨(R u7 Z1992 7),Z6588,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z5045 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u88 Z1215 88),Z5750,(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨(R u76 Z2284 76),Z6815,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3470⟩,⟨⟨Z623,Z5204,Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5845,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,(R Z7014 u52 52),Z2632,Z2632⟩,Z3738⟩,⟨⟨(R u76 Z802 76),Z5378,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6200,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2858,(R Z7544 u52 52),Z2858,Z2858⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4172,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5384 u43 43) u107 107) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1823 36),Z6224,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2874,Z7605,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4716,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1020 u92 92),Z5605,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2007 71),Z6616,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z398 1),Z5054,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u88 Z1222 88),(R (R Z5757 u43 43) u107 107),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6828,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R Z647 u109 109),(R Z5239 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1487,(R Z5857 u114 114),Z1487,Z1487⟩,⟨Z2645,(R Z7032 u52 52),Z2645,Z2645⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4392 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z5403 u114 114),Z873,Z873⟩,⟨Z1894,Z6296,Z1894,Z1894⟩,⟨(R u88 Z2923 88),(R Z7687 u52 52),(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z294,(R Z4931 u114 114),Z294,Z294⟩,⟨Z1067,(R (R Z5626 u109 109) u114 114),Z1067,Z1067⟩,⟨Z2044,Z6680,Z2044,Z2044⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z469 76),Z5117,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5783,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u63 Z2417 63),Z6875,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3566⟩,⟨⟨(R Z699 u94 94),(R (R Z5281 u43 43) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 Z1590 91),Z5968,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2710,Z7149,Z2710,Z2710⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4556 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u114 114),Z5544,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1937,Z6384,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z7823,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4985 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5710,Z1108,Z1108⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,Z3373⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z5153,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R Z1339 u94 94),(R (R (R Z5804 u43 43) u107 107) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2485,Z6896,Z2485,Z2485⟩,Z3619⟩,⟨⟨(R u71 Z733 71),Z5308,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,Z7293,Z2761,Z2761⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4607 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,(R Z5572 u114 114),Z970,Z970⟩,⟨Z1972,Z6468,Z1972,Z1972⟩,⟨Z3018,(R Z7852 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5030 u109 109) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5730 u109 109),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2185,Z6788,Z2185,Z2185⟩,Z3428⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5176,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1409 28),(R Z5829 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2547 121),Z6941,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R u76 Z785 76),Z5366,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6124,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),Z7418,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4190,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),(R (R Z5388 u43 43) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1831 36),Z6240,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2878,(R Z7616 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4907,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5611 u114 114),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z418 65),Z5069,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u88 Z1226 88),(R (R Z5762 u109 109) u114 114),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R Z2321 u61 61),Z6859,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3505⟩,⟨⟨Z652,(R Z5260 u109 109),Z652,Z652⟩,⟨(R Z1497 u94 94),Z5866,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2651,Z7054,Z2651,Z2651⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4407,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5408,Z882,Z882⟩,⟨Z1900,Z6320,Z1900,Z1900⟩,⟨(R u57 Z2941 57),Z7799,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R (R Z4943 u43 43) u107 107),Z298,Z298⟩,⟨Z1073,(R Z5632 u114 114),Z1073,Z1073⟩,⟨Z2058,(R Z6696 u52 52),Z2058,Z2058⟩,Z3321⟩,⟨⟨(R u76 Z477 76),(R Z5121 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z5790 u43 43) u107 107) u109 109) u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6881 u52 52),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3585⟩,⟨⟨(R Z704 u94 94),(R Z5287 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1612 28),Z5984,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z7165 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5552 u43 43) u107 107),Z917,Z917⟩,⟨Z1951,Z6400,Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z7828 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z5005,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 Z1118 88),Z5715,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6741,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3384⟩,⟨⟨(R u76 Z573 76),(R (R Z5158 u43 43) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1381 91),(R (R Z5811 u43 43) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2495,Z6900,Z2495,Z2495⟩,Z3647⟩,⟨⟨(R u71 Z742 71),Z5336,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6052,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2769,Z7317,Z2769,Z2769⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4616 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),Z5577,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1976,Z6484,Z1976,Z1976⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),(R Z5036 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5736,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6801,Z2242,Z2242⟩,Z3445⟩,⟨⟨Z605,(R Z5181 u114 114),Z605,Z605⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5835 u109 109),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R Z2556 u114 114),Z6966,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3708⟩,⟨⟨(R u76 Z795 76),Z5370,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1763 u114 114),Z6160,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2838,Z7487,Z2838,Z2838⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4220 u43 43) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5393 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6264,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z7625 u52 52),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z269,(R Z4915 u114 114),Z269,Z269⟩,⟨Z1046,Z5615,Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z6648 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5080 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u88 Z1230 88),Z5769,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u126 Z2391 126),Z6865,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨Z663,(R (R Z5268 u43 43) u107 107),Z663,Z663⟩,⟨(R u63 Z1557 63),Z5898,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2661,Z7068,Z2661,Z2661⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4434 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z892,Z5415,Z892,Z892⟩,⟨Z1920,Z6340,Z1920,Z1920⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7806 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4947,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z5639 u114 114),Z1082,Z1082⟩,⟨Z2071,(R Z6709 u52 52),Z2071,Z2071⟩,Z3335⟩,⟨⟨(R u76 Z481 76),(R Z5140 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5794 u43 43) u107 107) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z6886,Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u7 Z713 7),Z5293,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6012,Z1659,Z1659⟩,⟨Z2738,Z7189,Z2738,Z2738⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4594 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u27 27),(R Z5559 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1955,Z6424,Z1955,Z1955⟩,⟨Z2965,Z7837,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z330 71),Z5014,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5721 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z6751,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3390⟩,⟨⟨(R u76 Z579 76),(R (R Z5162 u43 43) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5819 u109 109),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R Z2504 u128 128),Z6920,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3658⟩,⟨⟨(R u71 Z749 71),Z5345,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,⟨(R u126 Z2806 126),Z7340,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4634 u109 109),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1000,Z5582,Z1000,Z1000⟩,⟨(R u7 Z1986 7),Z6576,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5042 u114 114),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 Z1210 88),Z5744,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u36 Z2259 36),Z6811,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3454⟩,⟨⟨Z618,Z5198,Z618,Z618⟩,⟨Z1461,(R Z5841 u114 114),Z1461,Z1461⟩,⟨(R Z2585 u54 54),Z6979,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3733⟩,⟨⟨Z799,Z5375,Z799,Z799⟩,⟨(R (R Z1813 u100 100) u107 107),Z6180,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2852,(R Z7499 u52 52),Z2852,Z2852⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5398,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6280,Z1879,Z1879⟩,⟨(R u88 Z2911 88),(R Z7671 u52 52),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z290,Z4921,Z290,Z290⟩,⟨Z1051,(R (R Z5620 u43 43) u107 107),Z1051,Z1051⟩,⟨(R u36 Z2035 36),Z6661,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z461 u12 12),Z5086,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u88 Z1234 88),(R Z5776 u114 114),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,Z3531⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5277 u43 43) u107 107) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1580 91),Z5942,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4524 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z5517,Z904,Z904⟩,⟨Z1924,Z6356,Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z7811,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4973 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5645,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z6715,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3353⟩,⟨⟨Z491,(R (R Z5148 u43 43) u107 107),Z491,Z491⟩,⟨(R Z1313 u30 30),(R (R Z5799 u43 43) u107 107),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6892,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u7 Z720 7),(R Z5301 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z6028,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7221,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4600 u43 43) u107 107) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z952 91),(R Z5563 u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1962,(R Z6444 u52 52),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7846 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,(R (R (R Z5023 u43 43) u107 107) u114 114),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R Z5726 u109 109) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6766,Z2171,Z2171⟩,Z3422⟩,⟨⟨(R u76 Z587 76),(R Z5168 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5824 u109 109) u114 114),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R u57 Z2509 57),Z6934,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨Z774,Z5350,Z774,Z774⟩,⟨(R u36 Z1727 36),Z6100,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u126 Z2818 126),(R Z7397 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3877⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4682 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1008 88),(R Z5600 u109 109),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u7 Z1993 7),Z6592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z5047,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1217 88),(R (R (R Z5753 u43 43) u107 107) u109 109),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u76 Z2287 76),(R Z6816 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3471⟩,⟨⟨Z625,Z5206,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),Z5848,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z7016,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩,⟨⟨(R u76 Z803 76),Z5379,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1817 u107 107),Z6204,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,Z7558,Z2863,Z2863⟩,(R (R Z4154 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4176,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R Z5385 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1825 36),(R Z6228 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2875 u127 127),Z7607,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4722,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5608 u43 43) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z6620,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z404 1),Z5063,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u88 Z1223 88),(R (R Z5758 u43 43) u107 107),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6856,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R Z649 u109 109),Z5240,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1490,(R Z5858 u114 114),Z1490,Z1490⟩,⟨Z2646,(R Z7034 u52 52),Z2646,Z2646⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R Z5404 u114 114),Z875,Z875⟩,⟨Z1895,Z6300,Z1895,Z1895⟩,⟨(R Z2925 u128 128),Z7788,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z295,Z4933,Z295,Z295⟩,⟨Z1070,(R Z5627 u109 109),Z1070,Z1070⟩,⟨(R u36 Z2047 36),(R Z6684 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3318⟩,⟨⟨(R u76 Z470 76),(R (R Z5118 u43 43) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),Z5784,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2423 u43 43),(R Z6876 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3581⟩,⟨⟨(R Z701 u94 94),(R (R Z5283 u43 43) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u91 Z1591 91),Z5972,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7156 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4566 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z914 u114 114),(R Z5545 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6392,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z7824,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,Z5712,Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5154,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5805 u43 43) u107 107) u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2487,Z6897,Z2487,Z2487⟩,Z3620⟩,⟨⟨(R u71 Z736 71),Z5310,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,Z7294,Z2764,Z2764⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4610 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R Z5573 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1973,Z6472,Z1973,Z1973⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z341 7),(R Z5031 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5732 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R Z6791 u52 52),Z2186,Z2186⟩,Z3430⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5178 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1412 28),(R Z5830 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2548 121),Z6943,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z787,(R Z5367 u114 114),Z787,Z787⟩,⟨(R Z1760 u100 100),Z6136,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2830 63),Z7465,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5390 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1833 36),Z6244,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7621 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,Z4910,Z247,Z247⟩,⟨Z1034,Z5612,Z1034,Z1034⟩,⟨(R u71 Z2018 71),Z6636,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),Z5071,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 Z1227 88),(R Z5764 u109 109),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R u126 Z2386 126),Z6860,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3506⟩,⟨⟨Z653,Z5263,Z653,Z653⟩,⟨(R Z1498 u94 94),Z5869,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2656,Z7055,Z2656,Z2656⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z5410,Z884,Z884⟩,⟨Z1903,Z6324,Z1903,Z1903⟩,⟨(R u57 Z2945 57),Z7800,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4944 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,Z5633,Z1074,Z1074⟩,⟨Z2059,Z6700,Z2059,Z2059⟩,Z3322⟩,⟨⟨(R u76 Z478 76),Z5123,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5791 u43 43) u107 107) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6883 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3586⟩,⟨⟨Z705,(R Z5288 u109 109),Z705,Z705⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5996,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7168 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4580,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5553 u43 43) u107 107) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1952,Z6404,Z1952,Z1952⟩,⟨(R u121 Z2962 121),(R Z7830 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z5007,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5717 u43 43) u107 107) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z6746 u52 52),Z2136,Z2136⟩,Z3385⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5159 u43 43) u107 107) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u91 Z1384 91),(R (R Z5812 u43 43) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2498,(R Z6915 u52 52),Z2498,Z2498⟩,Z3651⟩,⟨⟨(R u71 Z745 71),Z5342,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z6056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2770,Z7324,Z2770,Z2770⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4624 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z993 u24 24) u52 52),Z5578,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z1977,(R Z6488 u52 52),Z1977,Z1977⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z5037,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u71 Z1174 71),(R Z5738 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z6803,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3446⟩,⟨⟨Z606,Z5188,Z606,Z606⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5838 u114 114),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2570,Z6974,Z2570,Z2570⟩,Z3710⟩,⟨⟨(R u76 Z796 76),Z5371,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6168,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2839 63),(R Z7488 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4240,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5394 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6268,Z1871,Z1871⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z7628 u52 52),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4917,Z270,Z270⟩,⟨Z1047,(R (R (R Z5617 u43 43) u107 107) u109 109),Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z6652,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z3228 63)⟩,⟨⟨Z436,Z5081,Z436,Z436⟩,⟨(R u88 Z1231 88),Z5770,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u126 Z2393 126),Z6866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5270,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u63 Z1563 63),Z5918,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2662,Z7069,Z2662,Z2662⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R (R Z4435 u43 43) u107 107),Z35,Z35⟩,⟨Z895,(R (R Z5512 u43 43) u107 107),Z895,Z895⟩,⟨(R Z1921 u109 109),(R Z6344 u52 52),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2949 121),Z7808,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4948,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5640 u114 114),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2072,(R Z6712 u52 52),Z2072,Z2072⟩,Z3341⟩,⟨⟨(R u76 Z482 76),(R Z5142 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,(R (R (R Z5796 u43 43) u107 107) u114 114),Z1288,Z1288⟩,⟨Z2461,Z6887,Z2461,Z2461⟩,Z3596⟩,⟨⟨(R u7 Z714 7),Z5294,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6020,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7200 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4595 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z943 u27 27),(R (R Z5560 u109 109) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7838 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5015 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5722 u43 43) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),Z6757,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3412⟩,⟨⟨(R u76 Z581 76),(R (R Z5163 u43 43) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5820 u109 109),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R Z2505 u128 128),Z6924,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3661⟩,⟨⟨(R u71 Z751 71),(R Z5346 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),Z6080,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2807 126),Z7385,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4636 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1002 88),Z5584,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u7 Z1987 7),Z6580,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z5043 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u88 Z1212 88),Z5745,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2280,Z6813,Z2280,Z2280⟩,Z3458⟩,⟨⟨Z620,(R (R Z5199 u43 43) u107 107),Z620,Z620⟩,⟨Z1464,Z5843,Z1464,Z1464⟩,⟨(R (R Z2586 u52 52) u54 54),Z7010,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3735⟩,⟨⟨Z800,(R Z5376 u114 114),Z800,Z800⟩,⟨(R Z1814 u100 100),Z6184,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2854,Z7541,Z2854,Z2854⟩,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4278 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5399,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z6284,Z1885,Z1885⟩,⟨(R u88 Z2914 88),Z7679,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z291,Z4924,Z291,Z291⟩,⟨Z1054,(R (R Z5621 u43 43) u107 107),Z1054,Z1054⟩,⟨(R u36 Z2041 36),Z6664,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z462 u12 12),(R Z5107 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,(R Z5777 u114 114),Z1235,Z1235⟩,⟨(R u63 Z2404 63),(R Z6872 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3534⟩,⟨⟨Z679,(R (R Z5278 u43 43) u107 107),Z679,Z679⟩,⟨Z1582,Z5950,Z1582,Z1582⟩,⟨Z2697,Z7088,Z2697,Z2697⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z5532,Z907,Z907⟩,⟨Z1925,Z6368,Z1925,Z1925⟩,⟨(R u121 Z2954 121),(R Z7813 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4975,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 Z1103 88),Z5647,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2079 u100 100),Z6716,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3355⟩,⟨⟨Z493,Z5150,Z493,Z493⟩,⟨Z1322,(R (R Z5800 u43 43) u107 107),Z1322,Z1322⟩,⟨(R (R Z2477 u46 46) u64 64),Z6893,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),Z5303,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z6029,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2746,Z7222,Z2746,Z2746⟩,Z3837⟩⟩,⟨⟨⟨Z87,(R (R Z4602 u43 43) u107 107),Z87,Z87⟩,⟨(R u91 Z958 91),(R Z5564 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,Z6448,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7847,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5025 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5727 u109 109),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2177,Z6779,Z2177,Z2177⟩,Z3424⟩,⟨⟨(R u76 Z590 76),(R Z5170 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u91 Z1393 91),(R (R Z5825 u109 109) u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2512 57),Z6938,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨(R Z779 u12 12),Z5363,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,Z6104,Z1729,Z1729⟩,⟨(R Z2821 u114 114),Z7398,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4684 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1009 88),Z5601,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u7 Z1995 7),(R Z6596 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z387,Z5049,Z387,Z387⟩,⟨(R u88 Z1219 88),(R (R Z5754 u43 43) u107 107),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6823,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3472⟩,⟨⟨Z628,Z5231,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z5850,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z7024,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨Z804,Z5380,Z804,Z804⟩,⟨(R u36 Z1819 36),Z6208,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2864,(R Z7559 u52 52),Z2864,Z2864⟩,(R (R Z4156 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31930 ok31930)
