import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s41033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6346436651858344083484) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 7822257256844736544822) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 138004279689228) (lf 6375989323) (lf 6375989323)) (node (lf 3113076) (lf 7305586267904576503816) (lf 3113076) (lf 3113076))) (node (node (lf 94568470126724) (lf 85769021325340) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124835161333661736) (lf 954865382698156090) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120901717) (lf 1130514567479771162) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 7453151215494289850380) (lf 3227943) (lf 3227943))) (node (node (lf 12282159251) (lf 1008898682622050344) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 1035940071327170636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976446263456) (lf 1103496269055787046) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490133) (lf 7674755344256643710998) (lf 3490133) (lf 3490133))) (node (node (lf 1318945) (lf 94566053871660) (lf 1318945) (lf 1318945)) (node (lf 15436669122) (lf 1130480481410842632) (lf 15436669122) (lf 15436669122)) (node (lf 16175194343) (lf 1103496271069052996) (lf 16175194343) (lf 16175194343)) (node (lf 3473791) (lf 936857579513495600) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1335443) (lf 774704904525938716) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 864791192066850870) (lf 128104447402149) (lf 128104447402149)) (node (lf 16107962577) (lf 1103490770289606676) (lf 16107962577) (lf 16107962577)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 8855211866882985787432) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 8855473085556978401338) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 1130507970812559392) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211569) (lf 8191075021639542636556) (lf 3211569) (lf 3211569))) (node (node (lf 118757994430600) (lf 8264952087519248678956) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228341791) (lf 116555346903124) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1103490771766001706) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 1044939577892519968) (lf 3391845) (lf 3391845))) (node (node (lf 3422871587) (lf 819754096281436212) (lf 3422871587) (lf 3422871587)) (node (lf 50033081294923) (lf 1103486371437723656) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506990739664) (lf 1130525565549002822) (lf 132506990739664) (lf 132506990739664)) (node (lf 864785690750451723) (lf 1071984267414585406) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 10000343173) (lf 8486322014807327686684) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 8486484158687564480566) (lf 12550774955) (lf 12550774955)) (node (lf 48933972369429) (lf 1130494776001740822) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178765) (lf 127552476020744) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 819747497869492264) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 954868681233039424) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101304989) (lf 1103473179177041956) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 7674701295563557027852) (lf 3522875) (lf 3522875))) (node (node (lf 119859250954395) (lf 8043618180232095678508) (lf 119859250954395) (lf 119859250954395)) (node (lf 12953567392) (lf 1035947769116541018) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394310) (lf 134703462531120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244399) (lf 127554489286694) (lf 3244399) (lf 3244399))) (node (node (lf 55528357437477) (lf 7822338320538517733428) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 1130534357481406472) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 1130525566220091472) (lf 2056439) (lf 2056439)) (lf 864793387331960839))) (node (node (node (lf 11342520453) (lf 864776898415689756) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 1080963974181027894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967054487) (lf 1103503964563554326) (lf 14967054487) (lf 14967054487)) (node (lf 3293463) (lf 7969903241739952013320) (lf 3293463) (lf 3293463))) (node (node (lf 12147925125) (lf 864783494545932328) (lf 12147925125) (lf 12147925125)) (node (lf 8120623145) (lf 105561170149440) (lf 8120623145) (lf 8120623145)) (node (lf 53332689952801) (lf 1130525563267301412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162443) (lf 8191237155624174780436) (lf 3162443) (lf 3162443))) (node (node (lf 88521223348365) (lf 954857685714108460) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1080990361923174502) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 1103490773108179006) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3449251) (lf 7674701312056231444522) (lf 3449251) (lf 3449251))) (node (node (lf 810740302977712260) (lf 981883682867068980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724033677) (lf 134699570036748) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 5682227753418909384712) (lf 2007253) (lf 2007253)) (lf 116556286296071)))) (node (node (node (node (lf 286727) (lf 8264898035527627112476) (lf 286727) (lf 286727)) (node (lf 26940786663461) (lf 8486340043499488362550) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 1130488178797658132) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 8191029983444245594120) (lf 2007261) (lf 2007261))) (node (node (lf 918828892453707908) (lf 8855473069064303984668) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 981886980059775034) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 1130525562596212762) (lf 1843417) (lf 1843417)) (node (lf 3408169) (lf 1044916486805815308) (lf 3408169) (lf 3408169))) (node (node (lf 10805764233) (lf 1080956277062664232) (lf 10805764233) (lf 10805764233)) (node (lf 1126004372998078634) (lf 1035940072535146572) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 1103503965637296166) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 7305631313796454940698) (lf 3440987) (lf 3440987))) (node (node (lf 10625756950164884652048) (lf 1080958476085968940) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352519) (lf 1130485978969063432) (lf 5973352519) (lf 5973352519)) (node (lf 202317723713616) (lf 1103503967650562116) (lf 202317723713616) (lf 202317723713616)) (node (lf 85769960259595) (lf 7305793463174249873470) (lf 85769960259595) (lf 85769960259595)))) (node (node (node (lf 1089541) (lf 6715425576528734748700) (lf 1089541) (lf 1089541)) (node (lf 127554691580068) (lf 918834386253217846) (lf 127554691580068) (lf 127554691580068)) (node (lf 5704933395) (lf 1103500665894404116) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 8191102041038283653128) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 7527082322370501181480) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 1080966173204283450) (lf 3557072917) (lf 3557072917)) (node (lf 120410684874907) (lf 1130512368859136032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 7231871351402665394188) (lf 3424565) (lf 3424565))) (node (node (lf 50031738740763) (lf 6863008545114027376684) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575607) (lf 8855473099850629562452) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 1130517867088445482) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 7453232293481722200100) (lf 3539301) (lf 3539301))) (node (node (lf 11208532131) (lf 8486340042399976734772) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 1103490769484300296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 1130534361642156102) (lf 974947) (lf 974947)) (node (lf 1035922479140667399) (lf 7969903274725300846660) (lf 1035922479140667399) (lf 1035922479140667399)))) (node (node (node (lf 11074117765) (lf 7527109337371195686940) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1008906378800791606) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623764) (lf 137998776008726) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 7674701293364533772296) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465171) (lf 7084387486198430908456) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 981890278594658368) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265136760400524181660) (lf 134701180649508) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3350935) (lf 8191264172823892541452) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 123152416669792) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 134704133701680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 7969849215037097885734) (lf 3375473) (lf 3375473))) (node (node (lf 88253503491431971867082756) (lf 918833287144243252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920104460) (lf 1103464381473275916) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056419) (lf 1103503968992739416) (lf 2056419) (lf 2056419)) (lf 102261695397899))) (node (node (node (lf 352267) (lf 8265096193911231774748) (lf 352267) (lf 352267)) (node (lf 1958059) (lf 8265006138411358617658) (lf 1958059) (lf 1958059)) (node (lf 14966907031) (lf 1130534358420930582) (lf 14966907031) (lf 14966907031)) (node (lf 3277083) (lf 1044953869933281288) (lf 3277083) (lf 3277083))) (node (node (lf 117110136348821) (lf 8265060171711282511912) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705065) (lf 1080969471202246720) (lf 8120705065) (lf 8120705065)) (node (lf 1585320401457250336) (lf 1103475378334548006) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293515) (lf 7231862349700968775702) (lf 3293515) (lf 3293515))) (node (node (lf 990878240020267148) (lf 981879283478380588) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 137998105485324) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 1130517868430622782) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 7674728333653995716650) (lf 3219847) (lf 3219847))) (node (node (lf 56628540153895) (lf 1008905280631341108) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 1103489670241091596) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7231754255613330292744) (lf 8121147495) (lf 8121147495)) (lf 123153356161035)))) (node (node (node (node (lf 548875) (lf 6641602571436743295004) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 7527136373262611120182) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965261) (lf 1103473178103300116) (lf 7583965261) (lf 7583965261)) (node (lf 7986864191) (lf 7674539163777948139528) (lf 7986864191) (lf 7986864191))) (node (node (lf 253963) (lf 6641602578033813061672) (lf 253963) (lf 253963)) (node (lf 3959840787) (lf 1008908577824047162) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905947) (lf 1130493677161185312) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260715) (lf 7010456379322219577356) (lf 3260715) (lf 3260715))) (node (node (lf 14563942549) (lf 1080956277062713384) (lf 14563942549) (lf 14563942549)) (node (lf 9224227823600260169882) (lf 981901273710936148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7453250302382673575962) (lf 3277151) (lf 3277151))) (node (node (lf 15100813469) (lf 7527091336166825705524) (lf 15100813469) (lf 15100813469)) (node (lf 5436383241) (lf 1103472077786349576) (lf 5436383241) (lf 5436383241)) (node (lf 132507192107241) (lf 1103512763743715396) (lf 132507192107241) (lf 132507192107241)) (node (lf 864783491727163403) (lf 1044942878440718398) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 4630585349) (lf 810733701544968220) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8043735279319965663286) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 138004279754772) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 7231889363602151653384) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 810740298614734888) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751380) (lf 918839883811356736) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224362949183415074970) (lf 1130517866417356832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211577) (lf 7305676342096147333132) (lf 3211577) (lf 3211577))) (node (node (lf 85232590957988797898440714) (lf 8043600165833586163756) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592305) (lf 1080980466855444564) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012120989734) (lf 134705745051690) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457383) (lf 127554355068964) (lf 3457383) (lf 3457383))) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1103496267042521096) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 1130522267282505802) (lf 811059) (lf 811059)) (node (lf 864790088797028363) (lf 1071984267817238596) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 13221798021) (lf 837755299711893532) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1035927976699265078) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9003002018649834406084) (lf 1130511268676403222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293455) (lf 7674728314962298044424) (lf 3293455) (lf 3293455))) (node (node (lf 10182836931262867980292) (lf 837761896781660200) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 981890279936835648) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087631) (lf 1103489671851704356) (lf 6376087631) (lf 6376087631)) (node (lf 3227975) (lf 6124994653782087483412) (lf 3227975) (lf 3227975))) (node (node (lf 1279039888305635348) (lf 8486367059599694495788) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 1080987063388291168) (lf 14161584323) (lf 14161584323)) (node (lf 131957033582760) (lf 134705073340464) (lf 131957033582760) (lf 131957033582760)) (node (lf 3482023) (lf 8191237165519779430438) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499043) (lf 954862083760619572) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323595) (lf 1103469879031496716) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763)) (lf 105559827677195))) (node (node (node (lf 42334217805837) (lf 8486484144393913319452) (lf 42334217805837) (lf 42334217805837)) (node (lf 130854635782310) (lf 8855301948771138011194) (lf 130854635782310) (lf 130854635782310)) (node (lf 999917878626533526) (lf 1130494776270176282) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3522845) (lf 5903624713299868942348) (lf 3522845) (lf 3522845))) (node (node (lf 10256632915856606773254) (lf 8265096200508301541416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732654632) (lf 954875277900152908) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025179297) (lf 1103486373450989606) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457357) (lf 882787994900496406) (lf 3457357) (lf 3457357))) (node (node (lf 4228128799) (lf 1008900881242652716) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 137999716098084) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 134705745215550) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441021) (lf 1044949474168406058) (lf 3441021) (lf 3441021))) (node (node (lf 10847144912192706764806) (lf 98964100382772) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8707854109071898132620) (lf 1130514566540247052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 5534689829625983565832) (lf 7986798647) (lf 7986798647)) (lf 8053882891)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527046286976412385308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 864791190724673590) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353741) (lf 137998641790996) (lf 132506252353741) (lf 132506252353741)) (node (lf 210014640652350) (lf 7453223270889304653832) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1140957193) (lf 8043555127638289121320) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 102261695742010) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 1130496975696117792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 8781343810401557757964) (lf 3457325) (lf 3457325))) (node (node (lf 972865490509791368) (lf 7084360466799689891884) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362592311) (lf 1008922871877861460) (lf 4362592311) (lf 4362592311)) (node (lf 1603345245797105700) (lf 855777395541000234) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3440993) (lf 7453250305681208459296) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 819754094939258932) (lf 1335331) (lf 1335331)) (node (lf 1477224662940811272) (lf 1103475376321282056) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1085498367919587536) (lf 1103496271203270726) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 92366090600459) (lf 1044946176975650878) (lf 92366090600459) (lf 92366090600459)))) (node (node (node (lf 2483200005) (lf 7527091322972686172188) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 954863183674900534) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569923) (lf 1130491477466808342) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 882780298319101960) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 7084369471799921393704) (lf 10134659219) (lf 10134659219)) (node (lf 4228309031) (lf 8043735284817523802176) (lf 4228309031) (lf 4228309031)) (node (lf 14832853197) (lf 134705744969760) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 936825693676109836) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 819749697295401004) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047604256) (lf 1080983764853358682) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288167) (lf 134702925594672) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457387) (lf 765703199339659302) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 8486367063997741006900) (lf 1351717) (lf 1351717)) (node (lf 119860459299010) (lf 1103503963624030216) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437)) (node (lf 98964099989515) (lf 8781587038866296668234) (lf 98964099989515) (lf 98964099989515)))) (node (node (node (lf 581639) (lf 8043645193033766928412) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1035927976967716918) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 1103496267982045206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 7674737322161552801800) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283283) (lf 7822284270745919422504) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421737) (lf 1008911877701107776) (lf 3691421737) (lf 3691421737)) (node (lf 15034212570) (lf 1130514568150859812) (lf 15034212570) (lf 15034212570)) (node (lf 3408201) (lf 7305631310497920057364) (lf 3408201) (lf 3408201))) (node (node (lf 88521223397525) (lf 8486421102795223040044) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 126451891093604) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 134706147213360) (lf 61030076801099) (lf 61030076801099)) (node (lf 3252619) (lf 8191291208715307974694) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 954862085102796852) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793849485) (lf 1103473177566429196) (lf 121509793849485) (lf 121509793849485)) (node (lf 991349) (lf 134706148212846) (lf 991349) (lf 991349)) (lf 112156897542155))) (node (node (node (lf 95118293049477) (lf 1008892085552283676) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 918836585679126586) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568218308758) (lf 1130507970409906202) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293473) (lf 666609713886167052) (lf 3293473) (lf 3293473))) (node (node (lf 1252030385236402182) (lf 8486484150990983086120) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1414164371814629418) (lf 981896877006602316) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622460577) (lf 1103490771497566246) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342673) (lf 7453367393773962166294) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 1008900882584829996) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366468) (lf 138001997799494) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960551) (lf 1103490773510832196) (lf 7449960551) (lf 7449960551)) (node (lf 3359103) (lf 936853181466918960) (lf 3359103) (lf 3359103))) (node (node (lf 12282306727) (lf 98964100431924) (lf 12282306727) (lf 12282306727)) (node (lf 5436465223) (lf 1130522263121756172) (lf 5436465223) (lf 5436465223)) (node (lf 8121147481) (lf 7969660047360073564168) (lf 8121147481) (lf 8121147481)) (lf 131948912394247))))) (node (node (node (node (node (lf 155653) (lf 6641584557038233780252) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 8043618185729653817398) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 7453160220494521352200) (lf 2056429) (lf 2056429))) (node (node (lf 112160656171140) (lf 1080949679992897564) (lf 112160656171140) (lf 112160656171140)) (node (lf 11216124826914660876304) (lf 8855392020763685584954) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120967257) (lf 1130517866014703642) (lf 8120967257) (lf 8120967257)) (node (lf 3260711) (lf 7674512144379207122956) (lf 3260711) (lf 3260711))) (node (node (lf 10805764245) (lf 8855446054063609479208) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276699) (lf 112157300392012) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013430876934635680) (lf 1130517866820010022) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3539285) (lf 7969930271034297679894) (lf 3539285) (lf 3539285))) (node (node (lf 53328528793629) (lf 1035922479409578028) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436399685) (lf 1103463281693196296) (lf 5436399685) (lf 5436399685)) (node (lf 16108085478) (lf 1130517868833275972) (lf 16108085478) (lf 16108085478)) (node (lf 3506559) (lf 1071967769371164720) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597587) (lf 8486276978811053899804) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 7822338321638029361206) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 1130514567077117972) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 7453232278088559411208) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 774711502937882664) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1035930176930496570) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 1103489671583268896) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244337) (lf 7305649320498383061004) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 810742497637990444) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935570974) (lf 1080980466318475348) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029808365607) (lf 1130512369530224682) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424613) (lf 8191237162221244547104) (lf 3424613) (lf 3424613))) (node (node (lf 6644097059) (lf 7084387492795500675124) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 974965) (lf 134705745281094) (lf 974965) (lf 974965)) (node (lf 954857684640038923) (lf 7674737355146901635140) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 11074084997) (lf 819740901202378780) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 981884781439172662) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734814781461) (lf 1103475377260806166) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 1071931485487235080) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 819747498272145448) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8855392024062220468288) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 1130494776941264932) (lf 14832804045) (lf 14832804045)) (node (lf 3211583) (lf 7674728317161321299980) (lf 3211583) (lf 3211583))) (node (node (lf 981886983818403986) (lf 8486340038001930223660) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581216) (lf 1080983764853407834) (lf 1581216) (lf 1581216)) (node (lf 9076870068535266394278) (lf 138001997414448) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 1071947978161651750) (lf 3285391) (lf 3285391))) (node (node (lf 55528894308389) (lf 8043699249423435006004) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 666609718516678668) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 134705745363024) (lf 2023651) (lf 2023651)) (lf 918836583665713159))) (node (node (node (lf 11275411588) (lf 8265060165114212745244) (lf 11275411588) (lf 11275411588)) (node (lf 129753983254668) (lf 7527136375461634375738) (lf 129753983254668) (lf 129753983254668)) (node (lf 16577667271) (lf 1130525562327777302) (lf 16577667271) (lf 16577667271)) (node (lf 3162395) (lf 7969930263337716285448) (lf 3162395) (lf 3162395))) (node (node (lf 14295408773) (lf 8855301938875533361192) (lf 14295408773) (lf 14295408773)) (node (lf 4362510377) (lf 1035933474525855808) (lf 4362510377) (lf 4362510377)) (node (lf 53332287299617) (lf 134705745002532) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 1044949472692011028) (lf 3195211) (lf 3195211))) (node (node (lf 720662262378037388) (lf 954857686116761644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 126451891126374) (lf 5704884293) (lf 5704884293)) (node (lf 1630363545428901930) (lf 1130512370872401982) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473785) (lf 1044939578563608618) (lf 3473785) (lf 3473785))) (node (node (lf 810742502000967812) (lf 1008905279289163828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301325) (lf 137998104920076) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007221) (lf 5903588682303826657288) (lf 2007221) (lf 2007221)) (lf 116556286296075)))) (node (node (node (node (lf 548871) (lf 756690506016423964) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 837769593363054646) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 1103469879568367636) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 5903651732698609958920) (lf 1941725) (lf 1941725))) (node (node (lf 139275) (lf 1035913684256079900) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 8486484160886587736122) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 138004279803930) (lf 15101272277) (lf 15101272277)) (node (lf 3162411) (lf 8781316788803793485836) (lf 3162411) (lf 3162411))) (node (node (lf 14563942551) (lf 92367030616104) (lf 14563942551) (lf 14563942551)) (node (lf 1126004372998078618) (lf 112158239965260) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778806339) (lf 1130525563401519142) (lf 6778806339) (lf 6778806339)) (node (lf 3473755) (lf 7453223280784909303834) (lf 3473755) (lf 3473755))) (node (node (lf 87046201075363972919820304) (lf 94566053920812) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436399625) (lf 1130488177992351752) (lf 5436399625) (lf 5436399625)) (node (lf 202317723713584) (lf 1130525565414785092) (lf 202317723713584) (lf 202317723713584)) (node (lf 774711497837576199) (lf 7453367415764194721854) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 872488965) (lf 7527082315773431414812) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 8486421108292781178934) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745107) (lf 1103503964429336596) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 1044926382142177288) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 7822230227550390878248) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 7822338327135587500096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675210) (lf 1103492970118201376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506485) (lf 7453232280287582666764) (lf 3506485) (lf 3506485))) (node (node (lf 85231410240267290920763402) (lf 7084369473998944649260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 1035944470581657684) (lf 12819325111) (lf 12819325111)) (node (lf 13208400242012121219142) (lf 1103500667370799146) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359079) (lf 1044926384021225508) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 837768493851426868) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1130512367248523272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 1103496271471706186) (lf 974931) (lf 974931)) (node (lf 94565113888779) (lf 7969930296323065118788) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 13221601413) (lf 8043618171436002656284) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1008906379203444790) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308434414017740820) (lf 1103486372377247766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211535) (lf 8781505937789120135176) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 8043618178033072422952) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 8486484164185122619456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 137999715532836) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 1044946173620207628) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1080987063388242016) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 138002668585008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 7305793449980110340134) (lf 3408241) (lf 3408241))) (node (node (lf 88255274378863047984037892) (lf 918833288083767348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495237412451287052) (lf 1130485979237498892) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 134705745428568) (lf 2056403) (lf 2056403)) (lf 102262634921995))) (node (node (node (lf 614411) (lf 954848889621086236) (lf 614411) (lf 614411)) (node (lf 1564839) (lf 864793389747929146) (lf 1564839) (lf 1564839)) (node (lf 16577716375) (lf 1103469879971020826) (lf 16577716375) (lf 16577716375)) (node (lf 3293467) (lf 8781623031379431981064) (lf 3293467) (lf 3293467))) (node (node (lf 117110136283269) (lf 918826689671823400) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405158271735988264) (lf 105561170198592) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1585320401054597152) (lf 1130496976098770982) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342667) (lf 7231871356900223533078) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489035404) (lf 8486484153190006341676) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 137998776573974) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 1103500668712976446) (lf 15906480301) (lf 15906480301)) (node (lf 3375485) (lf 7674737340853250474026) (lf 3375485) (lf 3375485))) (node (node (lf 10846928731713944436742) (lf 1035926877187637300) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707854109071898132676) (lf 1103490769752735756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447)) (lf 126450683117579)))) (node (node (node (node (lf 286739) (lf 6715389547731715719196) (lf 286739) (lf 286739)) (node (lf 2751782921) (lf 7822284278442500816950) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 1130494775867523092) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986733119) (lf 7969687068957837836296) (lf 7986733119) (lf 7986733119))) (node (node (lf 253959) (lf 6715389554328785485864) (lf 253959) (lf 253959)) (node (lf 12282405043) (lf 1008908578226700346) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1103473178908606496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7231817308207136849932) (lf 3309867) (lf 3309867))) (node (node (lf 14563844233) (lf 92367030665256) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 981901274113589332) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 7969876230037792391194) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 7822239241346715402292) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973254153) (lf 1130493675550572552) (lf 5973254153) (lf 5973254153)) (node (lf 132507192107217) (lf 1130534361507938372) (lf 132507192107217) (lf 132507192107217)) (node (lf 92365687947271) (lf 8781532989073698357310) (lf 92365687947271) (lf 92365687947271)))) (node (node (node (lf 1409392645) (lf 810733701947621404) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 8265096208204882935862) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794259) (lf 1103512760522489876) (lf 1794259) (lf 1794259)) (node (lf 3482023) (lf 7453250292487068925960) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 810740299017388072) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 918839884214009920) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 1103500666699710496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227961) (lf 7453250294686092181516) (lf 3227961) (lf 3227961))) (node (node (lf 85232590957989897410068490) (lf 8264961094718503436332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 1008926170412744794) (lf 4362592289) (lf 4362592289)) (node (lf 128108608643271) (lf 138004279935018) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359083) (lf 7231979450987862016036) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 8043645206227906461748) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 1130517864806744072) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987)) (node (lf 98962757812235) (lf 7969930297422576746566) (lf 98962757812235) (lf 98962757812235)))) (node (node (node (lf 73735) (lf 8855274910680699322396) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 100062672486454) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9003002018649834406036) (lf 1103490770423824406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326223) (lf 7969876220142187741192) (lf 3326223) (lf 3326223))) (node (node (lf 12147925139) (lf 8855274917277769089064) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220062870) (lf 1008911876358930496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087583) (lf 1103490771363348516) (lf 6376087583) (lf 6376087583)) (node (lf 3260743) (lf 7231817312605183361044) (lf 3260743) (lf 3260743))) (node (node (lf 1279039888305635340) (lf 864785693569187884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235326147) (lf 123153356243040) (lf 15235326147) (lf 15235326147)) (node (lf 15638249640) (lf 138003608223792) (lf 15638249640) (lf 15638249640)) (node (lf 3359091) (lf 7674737338654227218470) (lf 3359091) (lf 3359091))) (node (node (lf 99517413531813) (lf 8486457135990288580660) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 1130491476795719692) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 134705745477726) (lf 1728691) (lf 1728691)) (lf 105560230330375))) (node (node (node (lf 80999653353768227677749252) (lf 981870488727535644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 864793391090106426) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621060246) (lf 1130496975293464602) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3178785) (lf 6051198665889813790732) (lf 3178785) (lf 3178785))) (node (node (lf 1252017190627065862) (lf 954855486690852904) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1531963) (lf 8486457149184428113996) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 1130507971215212582) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490125) (lf 936831191234248726) (lf 3490125) (lf 3490125))) (node (node (lf 6375612447) (lf 8486511174787770613804) (lf 6375612447) (lf 6375612447)) (node (lf 112163408068740) (lf 137999850315814) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211051) (lf 138004280098878) (lf 7584211051) (lf 7584211051)) (node (lf 3473789) (lf 1044953872214982698) (lf 3473789) (lf 3473789))) (node (node (lf 10847144912192639614982) (lf 1035926877456089140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 1103496267310956556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 5682263782215928414216) (lf 2023655) (lf 2023655)) (lf 126450951569415)))) (node (node (node (node (lf 1204357) (lf 7822194192156302082076) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 8486367065097252634678) (lf 3288670217) (lf 3288670217)) (node (lf 131956429430988) (lf 1103486372243030036) (lf 131956429430988) (lf 131956429430988)) (node (lf 210014640521278) (lf 6272640657369000624136) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214731789) (lf 774711501595705384) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 1080966172667314234) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224209946) (lf 134700912214048) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506477) (lf 7231844329804901122060) (lf 3506477) (lf 3506477))) (node (node (lf 118757994446996) (lf 7527082324569524437036) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362592287) (lf 8855446078252865290324) (lf 4362592287) (lf 4362592287)) (node (lf 1603336999258325028) (lf 1130507971483648042) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 891800691847594016) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 8486322028001467220020) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061658427400) (lf 1130496974085505032) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 132507124990184) (lf 1130517868967493702) (lf 132507124990184) (lf 132507124990184)) (node (lf 92367030124551) (lf 1044949475510583358) (lf 92367030124551) (lf 92367030124551)))) (node (node (node (lf 4630683653) (lf 7822239228152575868956) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380184383498) (lf 8855392018564662329398) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 909801896485978120) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 7822239234749645635624) (lf 10403094675) (lf 10403094675)) (node (lf 4228309015) (lf 8265096213702441074752) (lf 4228309015) (lf 4228309015)) (node (lf 14832853149) (lf 138004279853088) (lf 14832853149) (lf 14832853149)) (node (lf 3440955) (lf 972854491231944716) (lf 3440955) (lf 3440955))) (node (node (lf 120409073868947) (lf 819749698234925100) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953567392) (lf 119854821310554) (lf 12953567392) (lf 12953567392)) (node (lf 128108608413863) (lf 138001460478000) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506539) (lf 882796790993518630) (lf 3506539) (lf 3506539))) (node (node (lf 55528357404707) (lf 864790091615698996) (lf 55528357404707) (lf 55528357404707)) (node (lf 14631395522) (lf 1130525561388253192) (lf 14631395522) (lf 14631395522)) (node (lf 2007267) (lf 1103500669920936016) (lf 2007267) (lf 2007267)) (node (lf 864791188308672523) (lf 1044953874765119568) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 1122313) (lf 8265006121918684200988) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 1035927977907241014) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564352199) (lf 1130517865746268182) (lf 14564352199) (lf 14564352199)) (node (lf 3211543) (lf 7969885227341442498568) (lf 3211543) (lf 3211543))) (node (node (lf 10537312389) (lf 8043645199630836695080) (lf 10537312389) (lf 10537312389)) (node (lf 8120623157) (lf 1035933474257403968) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 1103496268921569316) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 7453223277486374420500) (lf 3424585) (lf 3424585))) (node (node (lf 88521223397517) (lf 918828889097732140) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 131948912394340) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 138004682096688) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 1044949473899970598) (lf 3375481) (lf 3375481))) (node (node (lf 6641602578041397330052) (lf 8265123228703135580212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886871693) (lf 1130494775330652172) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 138004683096174) (lf 958565) (lf 958565)) (lf 112157300195339))) (node (node (node (lf 112710479093893) (lf 8855446047466539712540) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446953) (lf 918836586618650682) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 1103489671180615706) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 7010429357724455305228) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856606773254) (lf 981877084857778216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 1008918473428697164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976714764496) (lf 1130512369261789222) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391829) (lf 7674728322658879438870) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 1035922479141126188) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 138002266234954) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 1130512371275055172) (lf 7449960527) (lf 7449960527)) (node (lf 3383707) (lf 891820483057057840) (lf 3383707) (lf 3383707))) (node (node (lf 15503532199) (lf 1080962874669400116) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 1103503963892465676) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583256) (lf 5682272789415183171592) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 131948912394251))))) (node (node (node (node (node (lf 286725) (lf 6715371533333206204444) (lf 286725) (lf 286725)) (node (lf 1035927981128999074) (lf 8264979114614571089974) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 7674521149379438624776) (lf 2056413) (lf 2056413))) (node (node (lf 112161729912964) (lf 85769960849436) (lf 112161729912964) (lf 112161729912964)) (node (lf 11216124835161333661712) (lf 954865383637680186) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101272277) (lf 1103500666297057306) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 7969660049559096819724) (lf 3309863) (lf 3309863))) (node (node (lf 10134659209) (lf 1008898683561574440) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 112158239916108) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 1103500667102363686) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 1044953870872805398) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293661) (lf 8855473077860397006892) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270597) (lf 1130484879457419272) (lf 5973270597) (lf 5973270597)) (node (lf 1974385) (lf 1103500669115629636) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 972891874627551280) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597603) (lf 774704904928591900) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 8043699250522946633782) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 6715425583125804515368) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 1080966172667363386) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 1130511269347491872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 7453223273088327909388) (lf 3260721) (lf 3260721))) (node (node (lf 32437673631771) (lf 810742498040643628) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405495) (lf 116556286427220) (lf 106115691405495) (lf 106115691405495)) (node (lf 65428391780423) (lf 1130514568553513002) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457381) (lf 747687701318516772) (lf 3457381) (lf 3457381))) (node (node (lf 3422904355) (lf 8264979113515059462196) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 1103489669972656136) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 138004280164422) (lf 958563) (lf 958563)) (node (lf 981879282806915079) (lf 7969885260326791331908) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 13221568645) (lf 819740902141902876) (lf 13221568645) (lf 13221568645)) (node (lf 102266125508770) (lf 8855419040162426601526) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933972254741) (lf 1130496975025029142) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 7231979435594699227144) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 8855256902879259574312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 954868682172563520) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803997) (lf 1103475378200330276) (lf 14832803997) (lf 14832803997)) (node (lf 3277119) (lf 7969876222341210996748) (lf 3277119) (lf 3277119))) (node (node (lf 119859250946194) (lf 837764095804915756) (lf 119859250946194) (lf 119859250946194)) (node (lf 1597507) (lf 119854821359706) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 134703730999344) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309935) (lf 7231979452087373643814) (lf 3309935) (lf 3309935))) (node (node (lf 55528894341157) (lf 8265060178308352278580) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 1103512764549021776) (lf 2023635) (lf 2023635)) (lf 981886979388424199))) (node (node (node (lf 106507) (lf 918820093004709916) (lf 106507) (lf 106507)) (node (lf 1400999) (lf 7822284280641524072506) (lf 1400999) (lf 1400999)) (node (lf 14564253847) (lf 134705744887830) (lf 14564253847) (lf 14564253847)) (node (lf 3195163) (lf 1044949471886704648) (lf 3195163) (lf 3195163))) (node (node (lf 14295670933) (lf 864783495485456424) (lf 14295670933) (lf 14295670933)) (node (lf 8120705077) (lf 8855473088855513284672) (lf 8120705077) (lf 8120705077)) (node (lf 1585320401457315920) (lf 1103512761596231716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 6125012669280108625942) (lf 3244363) (lf 3244363))) (node (node (lf 990879889489084564) (lf 8855392013067104190508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6778626117) (lf 1080990362460094566) (lf 6778626117) (lf 6778626117)) (node (lf 1630361895557480490) (lf 1130514569895690302) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 8781505956480817807402) (lf 3506553) (lf 3506553))) (node (node (lf 810742502202318980) (lf 1008905279691817012) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323533) (lf 1103486371706159116) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543)) (lf 119853881704455)))) (node (node (node (node (lf 155659) (lf 756690506419077148) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 8855274924974350483510) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 1130491477332590612) (lf 62128917192783) (lf 62128917192783)) (node (lf 137455329968348) (lf 6125012661583527231496) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 139271) (lf 85769960898588) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 981886980462428218) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 6125012663782550487052) (lf 3195179) (lf 3195179))) (node (node (lf 14563860617) (lf 8855473075661373751336) (lf 14563860617) (lf 14563860617)) (node (lf 1126004372998013082) (lf 1080976068808933452) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778806307) (lf 134705745018918) (lf 6778806307) (lf 6778806307)) (node (lf 3490139) (lf 747682203760377882) (lf 3490139) (lf 3490139))) (node (node (lf 10625756967207516225552) (lf 1080958476622889004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973270537) (lf 1103469878763061256) (lf 5973270537) (lf 5973270537)) (node (lf 1657386792661942320) (lf 134705745264708) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 774711497837576203) (lf 7674728344649111994430) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 1409359877) (lf 7822230220953321111580) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 918834386655871030) (lf 127554691580040) (lf 127554691580040)) (node (lf 14698586323) (lf 1130525562193559572) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8043591156435308150824) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 8043699256020504772672) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675162) (lf 1130514567882424352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 7674593209172499939340) (lf 3522869) (lf 3522869))) (node (node (lf 85232590831888008332066826) (lf 7527091331768779194412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583414) (lf 1080980466318524500) (lf 105565935583414) (lf 105565935583414)) (node (lf 13208400242012121219110) (lf 1130522265135022122) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408231) (lf 7453250307880231714852) (lf 3408231) (lf 3408231))) (node (node (lf 12013838499) (lf 837768494790950964) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 1103492968507588616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 1130517869235929162) (lf 974899) (lf 974899)) (node (lf 94566053412875) (lf 1044949475913236548) (lf 94566053412875) (lf 94566053412875)))) (node (node (node (lf 11074183301) (lf 8264979100320919928860) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8855446061760190873654) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486509076) (lf 1130507970141470742) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244303) (lf 7305793433487435923464) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465157) (lf 8264979106917989695528) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974220161190) (lf 981890278997311552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338139) (lf 1103486373316771876) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 123153356193888) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404841) (lf 134704670638128) (lf 132506789404841) (lf 132506789404841)) (node (lf 3441009) (lf 7674728331454972461094) (lf 3441009) (lf 3441009))) (node (node (lf 95119098552483) (lf 8043735278220454035508) (lf 95119098552483) (lf 95119098552483)) (node (lf 1495239061920055308) (lf 1103466580496564236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056371) (lf 138004280311896) (lf 2056371) (lf 2056371)) (lf 1008911876090232839))) (node (node (node (lf 1155085) (lf 954848890023739420) (lf 1155085) (lf 1155085)) (node (lf 1958055) (lf 8486367067296275890234) (lf 1958055) (lf 1958055)) (node (lf 16577519767) (lf 1130491477735243802) (lf 16577519767) (lf 16577519767)) (node (lf 3375389) (lf 5534689831825006821388) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957683957892) (lf 8855355982071061905448) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058061565992) (lf 1080969471739166784) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123710025212113) (lf 134701314867238) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375437) (lf 7674593214670058078230) (lf 3375437) (lf 3375437))) (node (node (lf 2214846491) (lf 981879283881033772) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 137999045009434) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957301805228) (lf 1130522266477199422) (lf 131957301805228) (lf 131957301805228)) (node (lf 3391869) (lf 8191264189316566958122) (lf 3391869) (lf 3391869))) (node (node (lf 10847144904496058220550) (lf 98963160858676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974951) (lf 7674476113383164837896) (lf 974951) (lf 974951)) (lf 7114358795)))) (node (node (node (node (lf 548883) (lf 6862963500321660567580) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 8043645207327418089526) (lf 3288670245) (lf 3288670245)) (node (lf 7584096337) (lf 1130496974890811412) (lf 7584096337) (lf 7584096337)) (node (lf 7449862207) (lf 6125057697579801018376) (lf 7449862207) (lf 7449862207))) (node (node (lf 647199) (lf 6862963506918730334248) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 8855446063959214129210) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 1130494776672829472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375405) (lf 7305604284502109274124) (lf 3375405) (lf 3375405))) (node (node (lf 14563942537) (lf 1080956277599633448) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244535) (lf 981901275053113428) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531981545509) (lf 134701583302698) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375457) (lf 7453223284083444187168) (lf 3375457) (lf 3375457))) (node (node (lf 15101075617) (lf 8043600170231632674868) (lf 15101075617) (lf 15101075617)) (node (lf 5973352457) (lf 1103473177297993736) (lf 5973352457) (lf 5973352457)) (node (lf 132507192074449) (lf 1103492972668338246) (lf 132507192074449) (lf 132507192074449)) (node (lf 92365687947275) (lf 7674737351848366751806) (lf 92365687947275) (lf 92365687947275)))) (node (node (node (lf 2483134469) (lf 810733702887145500) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 954863183272247350) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 7674611221371986198536) (lf 3383707) (lf 3383707))) (node (node (lf 3422773267) (lf 8855247895680004816936) (lf 3422773267) (lf 3422773267)) (node (lf 134152566636692) (lf 8855355995265201438784) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305051) (lf 1130522264463933472) (lf 15101305051) (lf 15101305051)) (node (lf 3277113) (lf 7674611223571009454092) (lf 3277113) (lf 3277113))) (node (node (lf 102814874558611) (lf 819749696892747820) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1008926171352268890) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 1130534359763107882) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391851) (lf 7453340379872779288612) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 8265006135112823734324) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 1103500665089097736) (lf 13691871426) (lf 13691871426)) (node (lf 13651122103079349665842) (lf 134705745313866) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 98963160465419) (lf 1044949476047454278) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 188423) (lf 837755300651417628) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1080963973644058678) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9002984002601856041108) (lf 1130512368188047382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 14295408787) (lf 837761897721184296) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8486511185782886891584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 1130512369127571492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511))) (node (node (lf 1279038238836817932) (lf 864785694508711980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 1080987063925211232) (lf 13624729795) (lf 13624729795)) (node (lf 131957033582760) (lf 16443572272) (lf 131957033582760) (lf 131957033582760)) (node (lf 3391859) (lf 8781559997477323096102) (lf 3391859) (lf 3391859))) (node (node (lf 95119098552453) (lf 954862084163272756) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886871749) (lf 1103472078054785036) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056518695862450) (lf 138004280361054) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105561169854471))) (node (node (node (lf 81000833945388945089052676) (lf 1008892085149630492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 7822338323837052616762) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004269683425430) (lf 134700509560858) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 1252030385236402194) (lf 954855487093506088) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 34638576115739) (lf 954875278302806092) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709890961617) (lf 1103489671985922086) (lf 123709890961617) (lf 123709890961617)) (node (lf 3539277) (lf 7969849206241004863510) (lf 3539277) (lf 3539277))) (node (node (lf 2080595991) (lf 1008900881645305900) (lf 2080595991) (lf 2080595991)) (node (lf 116561454579844) (lf 138000118751274) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211047) (lf 1103512763341062206) (lf 7584211047) (lf 7584211047)) (node (lf 3506557) (lf 882809985133166640) (lf 3506557) (lf 3506557))) (node (node (lf 100616656707747) (lf 1035926878395613236) (lf 100616656707747) (lf 100616656707747)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781943) (lf 5903624711100845686792) (lf 16577781943) (lf 16577781943)) (lf 126450951569419)))) (node (node (node (node (lf 1335429) (lf 8043555121041219354652) (lf 1335429) (lf 1335429)) (node (lf 10920688686960707141640) (lf 864791191127326774) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15034097868) (lf 1130507970007253012) (lf 15034097868) (lf 15034097868)) (node (lf 210014103650366) (lf 747672308155727880) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288473613) (lf 8486276985408123666472) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 102262635266106) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 137999447097376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7305631306099873546252) (lf 3522861) (lf 3522861))) (node (node (lf 118757323341960) (lf 7822230229749414133804) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576148511) (lf 1008922872817385556) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134604253569890156580) (lf 1103489672254357546) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3514795) (lf 7231979448788838760480) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 819754095341912116) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061658411016) (lf 134699301601288) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507124990160) (lf 1103500669249847366) (lf 132507124990160) (lf 132507124990160)) (node (lf 92367030124555) (lf 8781587032269226901566) (lf 92367030124555) (lf 92367030124555)))) (node (node (node (lf 4630814725) (lf 8264961085922410414108) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 954863184614424630) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 936823494652854280) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 8043600163634562908200) (lf 14161191059) (lf 14161191059)) (node (lf 3691307031) (lf 954868680830386240) (lf 3691307031) (lf 3691307031)) (node (lf 15101305045) (lf 1103512761327796256) (lf 15101305045) (lf 15101305045)) (node (lf 3473723) (lf 7231979437793722482700) (lf 3473723) (lf 3473723))) (node (node (lf 102265051635858) (lf 7084387488397454164012) (lf 102265051635858) (lf 102265051635858)) (node (lf 1581246) (lf 1035947768177016922) (lf 1581246) (lf 1581246)) (node (lf 127008828350631) (lf 134703328297008) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539307) (lf 909818389160394790) (lf 3539307) (lf 3539307))) (node (node (lf 55528894275619) (lf 8855301945472603127860) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 134705744773128) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1130522267685158992) (lf 2007251) (lf 2007251)) (lf 100062269456395))) (node (node (node (lf 2751602697) (lf 864776897073512476) (lf 2751602697) (lf 2751602697)) (node (lf 129753983303844) (lf 1080963973644107830) (lf 129753983303844) (lf 129753983303844)) (node (lf 14967054535) (lf 1103500666028621846) (lf 14967054535) (lf 14967054535)) (node (lf 3227927) (lf 1044943974328483848) (lf 3227927) (lf 3227927))) (node (node (lf 12147990677) (lf 8265006128515753967656) (lf 12147990677) (lf 12147990677)) (node (lf 4362526761) (lf 105560230625344) (lf 4362526761) (lf 4362526761)) (node (lf 53332690018385) (lf 1103500666968145956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457353) (lf 7453232284685629177876) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 918828890037256236) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8053932132) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 1103489673596534846) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 1044953871946547238) (lf 3408249) (lf 3408249))) (node (node (lf 810742502202319010) (lf 981883681524891700) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121510062301381) (lf 1103475376589717516) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 5460866824533992112136) (lf 958549) (lf 958549)) (lf 116554944118795))) (node (node (node (lf 112711552835717) (lf 1008892086491807772) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446929) (lf 8265096210403906191418) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 1130511268944838682) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 1237139) (lf 8855419032465845207080) (lf 1237139) (lf 1237139)) (node (lf 1414164371814563866) (lf 1008918473831350348) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1013431976714764448) (lf 1103492970520854566) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424597) (lf 7969876227838769135638) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 94565114347564) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 138003608412254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927759) (lf 1103492972534120516) (lf 7449927759) (lf 7449927759)) (node (lf 3408255) (lf 936856480001851440) (lf 3408255) (lf 3408255))) (node (node (lf 127005875314855) (lf 7084387493895012302902) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449747535) (lf 1130525561656688652) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 6272568599774962565128) (lf 2056411) (lf 2056411)) (lf 8053932043))))) (node (node (node (node (node (lf 548869) (lf 7084306414808068325404) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 837769592960401462) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 1130485979774369812) (lf 7449731143) (lf 7449731143)) (node (lf 2007277) (lf 7969669054559328321544) (lf 2007277) (lf 2007277))) (node (node (lf 112161730035853) (lf 1035913683316555804) (lf 112161730035853) (lf 112161730035853)) (node (lf 11216124835161333628944) (lf 8265123232001670463546) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777877) (lf 1130522264061280282) (lf 1777877) (lf 1777877)) (node (lf 3326247) (lf 8191020978444014092300) (lf 3326247) (lf 3326247))) (node (node (lf 14563860629) (lf 92366091092008) (lf 14563860629) (lf 14563860629)) (node (lf 102816351084699) (lf 1035940071595622476) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 1130522264866586662) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 7231844337501482516506) (lf 3391835) (lf 3391835))) (node (node (lf 10625612834976808796176) (lf 1035922480349102124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294601) (lf 1103464381204840456) (lf 4765294601) (lf 4765294601)) (node (lf 62129856716849) (lf 1130522266879852612) (lf 62129856716849) (lf 62129856716849)) (node (lf 85769020735499) (lf 127557308121136) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 106663500726404) (lf 774704905868115996) (lf 106663500726404) (lf 106663500726404)) (node (lf 92919873962120) (lf 8265060179407863906358) (lf 92919873962120) (lf 92919873962120)) (node (lf 5704933443) (lf 1130517865612050452) (lf 5704933443) (lf 5704933443)) (node (lf 3285391) (lf 7969741112153366380552) (lf 3285391) (lf 3285391))) (node (node (lf 3288604689) (lf 7084360464600666636328) (lf 3288604689) (lf 3288604689)) (node (lf 3557187621) (lf 102262635315258) (lf 3557187621) (lf 3557187621)) (node (lf 122610245001371) (lf 1103490771094913056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 7674584201973245181964) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 810742498980167724) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 1035944469642133588) (lf 12953575611) (lf 12953575611)) (node (lf 65428391780391) (lf 1103496269324222506) (lf 65428391780391) (lf 65428391780391)) (node (lf 3506533) (lf 7231871364596804927524) (lf 3506533) (lf 3506533))) (node (node (lf 6644129827) (lf 837768493448773684) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 1130511267736879112) (lf 58829979607107) (lf 58829979607107)) (node (lf 958547) (lf 1103512763877933126) (lf 958547) (lf 958547)) (node (lf 94564711235595) (lf 1044943978355015748) (lf 94564711235595) (lf 94564711235595)))) (node (node (node (lf 10000375941) (lf 7084387479601361141788) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 134700241125398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293453) (lf 7305766411889671651336) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 819747499211669544) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8265123235300205346880) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 1130496975964553252) (lf 14832738461) (lf 14832738461)) (node (lf 3309887) (lf 7969903243938975268876) (lf 3309887) (lf 3309887))) (node (node (lf 1286173) (lf 7527136367765052981292) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1080983765390327898) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 138002265882672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342703) (lf 7453340380972290916390) (lf 3342703) (lf 3342703))) (node (node (lf 55528894275589) (lf 918833286741590068) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920104516) (lf 1130484879725854732) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023603) (lf 1130534362313244752) (lf 2023603) (lf 2023603)) (lf 102261695397895))) (node (node (node (lf 221195) (lf 918820093944234012) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 8043645209526441345082) (lf 1564843) (lf 1564843)) (node (lf 16577716423) (lf 138004279771158) (lf 16577716423) (lf 16577716423)) (node (lf 3244315) (lf 8191327221019652587528) (lf 3244315) (lf 3244315))) (node (node (lf 99516339626117) (lf 7822338313941447966760) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606761) (lf 1035933475465379904) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457315872) (lf 1130534359360454692) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260747) (lf 1044923084546768918) (lf 3260747) (lf 3260747))) (node (node (lf 990879889489084556) (lf 954857687056285740) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778691653) (lf 131949449314410) (lf 6778691653) (lf 6778691653)) (node (lf 16175177933) (lf 1103496270666399806) (lf 16175177933) (lf 16175177933)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 8855446060660679245876) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1130507969470382092) (lf 121509793800333) (lf 121509793800333)) (node (lf 991351) (lf 6124949611188743929864) (lf 991351) (lf 991351)) (lf 119854821228555)))) (node (node (node (node (lf 286731) (lf 756690507358601244) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 837769594302578742) (lf 3288670247) (lf 3288670247)) (node (lf 6510223437) (lf 1103472078591655956) (lf 6510223437) (lf 6510223437)) (node (lf 7986864223) (lf 6272586614173472079880) (lf 7986864223) (lf 7986864223))) (node (node (lf 253969) (lf 1080949680529866780) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 8855419042361449857082) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 1103472079396962336) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 6272586616372495335436) (lf 3244331) (lf 3244331))) (node (node (lf 10805747849) (lf 1035920281325846568) (lf 10805747849) (lf 10805747849)) (node (lf 1126002723126591642) (lf 8265123246295321624660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181492323) (lf 138004279902246) (lf 7181492323) (lf 7181492323)) (node (lf 3539291) (lf 7453232287984164061210) (lf 3539291) (lf 3539291))) (node (node (lf 12953329821) (lf 7084369478396991160372) (lf 12953329821) (lf 12953329821)) (node (lf 5973352517) (lf 1130491476527284232) (lf 5973352517) (lf 5973352517)) (node (lf 202317723467824) (lf 138004280148036) (lf 202317723467824) (lf 202317723467824)) (node (lf 819747494782369803) (lf 7969876249829001691198) (lf 819747494782369803) (lf 819747494782369803)))) (node (node (node (lf 2483101701) (lf 8264952078723155656732) (lf 2483101701) (lf 2483101701)) (node (lf 127554691563656) (lf 918834387595395126) (lf 127554691563656) (lf 127554691563656)) (node (lf 14295916739) (lf 134705744871444) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 765686706665242632) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 8264952085320225423400) (lf 1543675923) (lf 1543675923)) (node (lf 134152566751396) (lf 8265060184905422045248) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029609626) (lf 1103496268653133856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178809) (lf 7231889365801174908940) (lf 3178809) (lf 3178809))) (node (node (lf 85232590957989897477251082) (lf 7822239236948668891180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 116556286476372) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 1130525563669954602) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424615) (lf 909817289648767012) (lf 3424615) (lf 3424615))) (node (node (lf 15235063971) (lf 7527136372163099492404) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1130514566271811592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1103500669518282826) (lf 811091) (lf 811091)) (node (lf 819754091852234763) (lf 1044953873959813188) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 13221666949) (lf 837755299309240348) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1008906380142968886) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1103489670912180246) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 7453367386077380771848) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 8486340035802906968104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 8855419045659984740416) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338079) (lf 1130507971080994852) (lf 6510338079) (lf 6510338079)) (node (lf 3211591) (lf 1044949472155140108) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 864785693166534700) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1035951067651424352) (lf 13624713411) (lf 13624713411)) (node (lf 16108036326) (lf 138003205521456) (lf 16108036326) (lf 16108036326)) (node (lf 3457393) (lf 7969876236634862157862) (lf 3457393) (lf 3457393))) (node (node (lf 99517145063587) (lf 8265096207105371308084) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 1130488178260787212) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 1103512765085892696) (lf 1859795) (lf 1859795)) (lf 1008911876090232843))) (node (node (node (lf 42333143932933) (lf 954848890963263516) (lf 42333143932933) (lf 42333143932933)) (node (lf 1958079) (lf 864793390150582330) (lf 1958079) (lf 1958079)) (node (lf 1108007568621060294) (lf 1130493676758532122) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3490077) (lf 5682263784414951669772) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 918826691014000680) (lf 1237015) (lf 1237015)) (node (lf 1405189058732671016) (lf 8265096220299510841420) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123710025179345) (lf 137999849750566) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440973) (lf 7969741119849947774998) (lf 3440973) (lf 3440973))) (node (node (lf 2214846487) (lf 981879284820557868) (lf 2214846487) (lf 2214846487)) (node (lf 116561924366530) (lf 137999447662624) (lf 116561924366530) (lf 116561924366530)) (node (lf 1957999) (lf 1130525565012131902) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 8781559999676346351658) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 1080962874132430900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 1103492968776024076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974903) (lf 7969624018563054534664) (lf 974903) (lf 974903)) (lf 131948912345099)))) (node (node (node (node (lf 548899) (lf 7084324429206577840156) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 8265006136212335362102) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298487312) (lf 134700106907668) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210014640652382) (lf 738665108900970504) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 9961593097067841011718) (lf 7822194198753371848744) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12148170915) (lf 1008908579166224442) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 1103475377931894816) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 8191048000041778364428) (lf 3391789) (lf 3391789))) (node (node (lf 87970997764232) (lf 6862999537914772619308) (lf 87970997764232) (lf 87970997764232)) (node (lf 4362592315) (lf 1008922871475208276) (lf 4362592315) (lf 4362592315)) (node (lf 1603345245797105732) (lf 138000118186026) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408225) (lf 7453232291282698944544) (lf 3408225) (lf 3408225))) (node (node (lf 123158188531868) (lf 8264961099116549947444) (lf 123158188531868) (lf 123158188531868)) (node (lf 1477229061658427460) (lf 1130494775062216712) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507057856721) (lf 1130514570432561222) (lf 132507057856721) (lf 132507057856721)) (node (lf 92366090600455) (lf 8781541996272953114686) (lf 92366090600455) (lf 92366090600455)))) (node (node (node (lf 4630618117) (lf 7084369465202851627036) (lf 4630618117) (lf 4630618117)) (node (lf 10994520700901422022666) (lf 8486457137089800208438) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728659) (lf 1130488178931875862) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 7969759126551875895304) (lf 3178761) (lf 3178761))) (node (node (lf 5570256915) (lf 810740299956912168) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 918839885153534016) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130525562998865952) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 909804095509233676) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 8486322023603420708908) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477601) (lf 119853881786458) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 104461456883760) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441003) (lf 1044949473765752868) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 864790091213045812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14631403723) (lf 1130522262853320712) (lf 14631403723) (lf 14631403723)) (node (lf 2023669) (lf 138004280197194) (lf 2023669) (lf 2023669)) (node (lf 98964099989511) (lf 1044953874094030918) (lf 98964099989511) (lf 98964099989511)))) (node (node (node (lf 319495) (lf 7527136358968959959068) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 100063612010550) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1130514567211335702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 1044942874816839688) (lf 3227925) (lf 3227925))) (node (node (lf 99516339626131) (lf 7527136365566029725736) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362526773) (lf 1008911876761583680) (lf 4362526773) (lf 4362526773)) (node (lf 15101321435) (lf 1103492970386636836) (lf 15101321435) (lf 15101321435)) (node (lf 3342663) (lf 7231844334202947633172) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305586188) (lf 7822338316140471222316) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 126450951569508) (lf 14161600707) (lf 14161600707)) (node (lf 16108036264) (lf 16846225456) (lf 16108036264) (lf 16108036264)) (node (lf 3424627) (lf 7969930279830390702118) (lf 3424627) (lf 3424627))) (node (node (lf 99517145063557) (lf 8855392017465150701620) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 1130534363252768862) (lf 2007157) (lf 2007157)) (lf 105561169854475))) (node (node (node (lf 81000834017446539126980612) (lf 8486511165991677591580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 8043699252721969889338) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568620961942) (lf 137999044444186) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 1252030384766599174) (lf 954855488033030184) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 34638576050203) (lf 954875279242330188) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890896033) (lf 1130511269750145062) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 7305793441184017317910) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 8855446056262632734764) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 16845283376) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211023) (lf 1130534361105285182) (lf 7584211023) (lf 7584211023)) (node (lf 3539325) (lf 891817184522125360) (lf 3539325) (lf 3539325))) (node (node (lf 127004935774371) (lf 1080962874132480052) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465227) (lf 1103500665357533196) (lf 5436465227) (lf 5436465227)) (node (lf 2023607) (lf 6124985639985762959368) (lf 2023607) (lf 2023607)) (lf 126451891093515)))) (node (node (node (node (lf 1597573) (lf 8264916049926136627228) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 8855301946572114755638) (lf 92919941079177) (lf 92919941079177)) (node (lf 16107839692) (lf 1103489670777962516) (lf 16107839692) (lf 16107839692)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 774711501998358568) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1035930175990972474) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 1103486373048336416) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178801) (lf 7453205258689818394636) (lf 3178801) (lf 3178801))) (node (node (lf 118757994446984) (lf 8043591158634331406380) (lf 118757994446984) (lf 118757994446984)) (node (lf 4228341815) (lf 1035944469373681748) (lf 4228341815) (lf 4228341815)) (node (lf 1603345245796859940) (lf 1130511270018580522) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3375461) (lf 7305766425083811184672) (lf 3375461) (lf 3375461))) (node (node (lf 2886000675) (lf 8855256909476329340980) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 137997836484616) (lf 1663051) (lf 1663051)) (node (lf 132507124957392) (lf 1130522267014070342) (lf 132507124957392) (lf 132507124957392)) (node (lf 837764092583575559) (lf 1044957172092092478) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 9463472261) (lf 819740900799725596) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 981884781036519478) (lf 11611234467) (lf 11611234467)) (node (lf 48933972369477) (lf 1103473178237517846) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293449) (lf 972852292208689160) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 8264961092519480180776) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 8486457142587358347328) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305037) (lf 1130534359092019232) (lf 15101305037) (lf 15101305037)) (node (lf 3506491) (lf 7453340366678639755276) (lf 3506491) (lf 3506491))) (node (node (lf 119857237680274) (lf 7527109346167288709164) (lf 119857237680274) (lf 119857237680274)) (node (lf 12953567392) (lf 8855473103149164445786) (lf 12953567392) (lf 12953567392)) (node (lf 131407143297191) (lf 138001863180336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211631) (lf 972868784883105830) (lf 3211631) (lf 3211631))) (node (node (lf 29140078370853) (lf 864790092555223092) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 1103512759717183496) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1103503968455868496) (lf 2007219) (lf 2007219)) (lf 100063611633675))) (node (node (node (lf 9740061023700435124228) (lf 864776897476165660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303820) (lf 100063612059702) (lf 129753983303820) (lf 129753983303820)) (node (lf 16577716441) (lf 1130522263792844822) (lf 16577716441) (lf 16577716441)) (node (lf 3277079) (lf 7674755336560062316552) (lf 3277079) (lf 3277079))) (node (node (lf 14295474325) (lf 864783494143279144) (lf 14295474325) (lf 14295474325)) (node (lf 8120705079) (lf 1080969471202197568) (lf 8120705079) (lf 8120705079)) (node (lf 53332690018337) (lf 1103503965503078436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 7453250299084138692628) (lf 3490121) (lf 3490121))) (node (node (lf 121506572230805) (lf 8265096202707324796972) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 131949449314404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 1130511271360757822) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424633) (lf 7231979454286396899370) (lf 3424633) (lf 3424633))) (node (node (lf 774711505958748292) (lf 981883681927544884) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306155323589) (lf 1130496974353940492) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 5534653800828964536328) (lf 958517) (lf 958517)) (lf 116555346771979))) (node (node (node (lf 112711552966797) (lf 1035913683048103964) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132547092496) (lf 954865382295502906) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 66526963769429) (lf 1130512368456482842) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 7305577262904345001996) (lf 3211559) (lf 3211559))) (node (node (lf 1499287) (lf 981877085797302312) (lf 1499287) (lf 1499287)) (node (lf 1414162721943142426) (lf 1008918474770874444) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1013431976714698912) (lf 1130514568285077542) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473749) (lf 7674737329858134196246) (lf 3473749) (lf 3473749))) (node (node (lf 6375858207) (lf 1080958476085919788) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1103458883646619656) (lf 15503777987) (lf 15503777987)) (node (lf 13503521126143666995278) (lf 1130514570298343492) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3441023) (lf 972885277557686320) (lf 3441023) (lf 3441023))) (node (node (lf 15503515811) (lf 7527109351664846848054) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 134705744805900) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 7231799291609604079624) (lf 2056379) (lf 2056379)) (lf 131949449314315))))))
set_option maxRecDepth 524288 in
private def p41033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c2348da8801704b433286690c46189c32586e7012e002c1d4507b877a17f47f283e11bae364c82e8179213102368308d5b0bfa02ac6e38fe51bae0234634907b1ab50236265808f011a099c69a80690bfa172c2e080ef12d24274078865b0c461994840812ca13b0af41358d12a1330d2409683a90cd21d0c3735061997e41841338d35212242641648d13033e0adc65f906f213a356c851c057041e0cdc0f581870cfa1d9c33950a1830e427e04b90670ce5427684c8cbf0c0a026c0508c05178200fc83a8081213704140b25099a122425e2e685c120f9425601f8062a0c3051c84990611919424e2ff85fd028142462ff908f86860cb2846c0b32117025c32690858c4a1974079506381e240960f589318cbe1d0c34147a581e2017c32c85318ece18da049c09304d6344c1078d5a812717fc049832d01fe024c2ff902481270cbc1338d350bfa14c43d2809300d224c46ad906520c6371c65f8fe51bae417483d906aa0ff0ef41d4493198d217f4298826b0652344c15e89308a63099c2988d34a04b09ac829832c8a6314c419780930bfa01a48128dd704d6344c6ad8057211540960348531065e41fc0499024a0f7028c0848bc0a04b41742fe826b20ea344c6ad8c8d00ae41ac2499065013a40946dc495187a60eda298d07f012614c42ff85fd06260cb415b82c904ce344c83a8d5b1a6a015c0cf81eb191a01a433e867f0d02187c31186250d3e1a3432682390a1225446eb905d0926025c6dc80ab013a40961db8dc707a630124a8cd1300ae17f42e485c1099611a42a58951066e41ec65f80971fca02ac6e3495180ae254483282810bda409283fc09318d241fc1338d35210a25a605680b312d141fe83f8dd718d2015404985fd065e099c6ad8d3500d2422e8319065197e42267f28dc6a10f0154078507f98d2015404985ff0bfa417483f806b092632340a28267015a34d4842832f210d072615480390391421e2fe85ff0282024c6ad906320d632fc04e815b1809421602a85ff065a0adc13580fb1a2619840cf81eb210718ac342507f899617f42e585c120fd4206249907f9b72406c23c507d84d60b4283dd05d074a18742af90798efa1cd63b78734a0ef1a1404b862b0ca141d62ff85fd20d9247e2fe8657832213620f2cfe51bad024e049906f197e195c646817518d214c408182070b9a16e448f82b103bb077400e81e4923f17fc2fe85cd0b72339c15981c3123e04a448b4657a0de32fc048808f0a6217fc2fe8141028a05640a3815b003600840568c35180a00cc03986450c4a195c049820703be339c0e180d0a0df17fc2fe816d02de41ba839c19f03d541566eb8fe508c211a46e38dd1071236a240ed07120a9024e04985ff0bfa09ac13390711a26356c69a8dd7033e136440e832d056e07ac34186270cbe41cc6468145015a02fc07b8c68a0e705d407f8c68903b024404785fd065e41cc13f8c8d0d3e05b430f8cbf0d16064c11b8129024a2072839c5ff0bfa05040a28193017e32fc0b78c68a0e317fc2fe817d02f241be6348c8d20db02fc0a2506b84fe41a604b869f20cf1d9c32450658bfa02ac13f869f0c3e192404b83f707f2416a831c5ff0bfa029c13f869f0d4a187c31386490cee025c82e8dd709b2136c0c5814720c205046465061828e05240a58c35180a417e0238080a0bb17f4202840120b736a480d8db88e9f162c319c6330e9d41662f386191f9b3f342fd5057808a018a4b4cc8d0c6317fc2fe81448a6325a4318853120a717342e082d08c6303fc4b445319bb625a44c083130bce18643bc86350eb625c43bf86310e5e079c164905306f614ec298897aa0a7172c2e0847492e3179c23d85fa92d3414c2fe896912e2133482ac4d91bad414e2ff832d20a306541a1504f8bc21832826c4830bf5412e07f82d0a09317a42fd5047824e0542822c5e70c35410e2fd85d90c5e1d72820c0dd0edb178c3b6503f83020d0a81ec6350ed71dac300502fa07213923b6c293056113a630084e9205e1db281dc4e720731c5c317c62f0eda180281bc5e70bf540d62f7861aa0671394818c6fb205f1dbc38b50078bc210ac24384c501be114a354c601200e1aa2816c5e1052a039415847578eae16d237ec7610df940ae386871d0d7d1c163bd8704a0531c143bd875aa04f1d8435450258c2e16243bc877b0e91408e3af87610e3140860d681ab061d407e1858267061d40761aa83b2a0370d541dd50198bc60aba80bc283202b19f4809c7670d3d0c3e2ff830ea0230e2472e500f8e86197a806c295055d402e2ed851f2013180439190078ec21dc2802c1ad035e1752238c5f3070211c2801c4bf07e140062e185cf08e53ffe1fb84169ffb13342744ffb891a3f947f54ff9897e0fd27fbc56b0c193fd627984209fe708940314ff181a63fbe0e8802688ef11dc2e2847089ef13dc3064fed89da18327f5cbaf09262eea7f4c47308e217cc7f34fe3869e3f8a7f3c34d07013f9627984d89fc70f3c1d94fe18ad6172c2de8fdf898e18327eec3a31fb7125c7ecc6010e0a3f5e3bd876a9fab1d74390c76f0e413f4e30086990ea21dca7e8c4bf0c193f3e1d1849c9f9b1d6c7e5c77b0ef13f26061813e9f8f10bc21880269f8b09dc2c74fc3851e0c5417c4fc185be0ba44624fbf84ee09422fdc5d90bf53ef6208841515fd) (q (ReplayFast.packedGroup 6 0x2a40848c9c8c5700fc0cf907518ee43bc33f86850c4618ac87886d51aa643e6871805712a2351c87bc4691a8643d629490dca1df43bc15b8109212143ce67782671a2e067c83a8c770116015c10385fd173e02840528c9d1a963f941138d53009243c4311867f03da14842948d431fce34fc23283931a9d43c6871868d0dc625446a3855b092608e41d6824721d30ef404249518bfa2542858c26b19de24dc1338d17033e31244c4808f00ae081c84782bd213a07ac63b8683016642c2873c2331541423e2ff85cd0b820b4484750dd86960df24c4c93704d633bc00590f304ce345c4c490dd21e126260cf90e300ae081c2fe907518ee26240f685210a52350c80d90e71a8e025c2ad864b0c461b8c2348d5309260ebc1a28380931341d463b90e300ae17f434086250c9a025c874817913123272879c06921d543c662490e300ae081c04b864d0c4a1a0415e90ef80ae41cc875c2671a2d437687490a320a7427464e49378016438c1358cef00ae17fc2fe8be304ce019468b9053065a24dc86e809721d232748758c49214605f48498d5321db064c26c50eb8bfa41d463b81791313354c7f289891a9543a60b6816f18ee41d462450e7a0ea31dc0bc90df88d2354a86ec19f00ca015c10385fd0c92192c326861f0c46189431b868d0d0207b42948d571a86406c6a3855b047209346658225173e00ac02f4937a0a617fc196808d04ce345c5f1826b19de002c04d809f013232746a58b9f21ba24dc1128d56926f2f8c665824d21be350c2948937057a43960848c48a1bf2f8c30286030bfa406c7f38d471a7e0fcc2ad83c312b543762e485c10a8615340ca8420a0a709ac00590dd1a9633bc1338d17033e081c02b82b703d61a04312864d17c6019487185cd0b82414c04b809b193a437c16850e38bfa100c20390e19a8e406c6a150df97c601942fe8fe51aa6102404b809902122e7a829c5fd20a641d463b817902da354c7f28c9ca1bb33bc1338d17033e081c02b82b703d61a04312864d17c6019404f83fd012e414c83a8c7702f205b46a98c9d131317f426c84f108d2353c1c48d42930b26142bc8988a1b7015486cc02b01324192004c0690496027400450d7a036368207dc05501f5435605680b30c6231ca869c0970c9a189432e90d180aa03e2867cc7f20363202866c0550146086c04b86490c9a187c31286370cba432e02f800301e143260218ff2a15f42bc04b50c78086018a862c07304fe430e32190c18ed21a8285fc18f212542f60be9086a1771d6432e4ae595d215e457250b9814e0cdc83550b7866e32a285ac7590c9942ce2e585c108f142c680780f0a15f194414286a78c561a9a856c221191542ae8558c8902fa30da855c17502f2318a004c5fd04fe41ac34f800900aa016430f8c4518aa1a2c80d82390ab6315a854c06700d231ca853c0ab01462eca851cc7702ea312282fcc7302ea31120b0c16120bd426602a82a9211b0bac07890710d5d420637183aaa0e31d9c32c506f80aa4232833c055005e0284832c05f012e419c31b40fb812e1934312865d01f525a60c78080923f063c1a1481d8bfe08cc2bc88ce8cd3227c2bc889c8127405413f400b8126002c301826704b90b2602b85ff012e41ac326832f0c4a0cb434082b703d5024e13582c91782344c0498cbf0cd24242049c0930016356c1648bc10146095c69a8d13033e015c48f8069048e17fc2fe8969065a0cbc0ca881d03c925a668980570b9a170415b82d103d64204298c5310cf907962fe906520d6371c82e81e48593024c00582571a6a344c0cf891f0592051c8498c8d20de015c0848c6912d20af40ba9062a0df0b240a39093191a17342e08cbf2122052416881051869247e6ad891f041e344a48fcd5b043641bc5e042c99ab641c45e0821b0126247c65f909d191a426415b90711782014c00582571a6a428c30f86590cfa41cc68982c918d225a4852c17501e1428e84c8d5b20e22f04051891f197e17342e08637210241f284ec15b21254266049800b1ab641c45e080a300a6247c65f82571a6a091c2ff832d065e09ac689821b033e09fc34f86a30c3e189433e863b03d60af48408c68a11300b402f508180a6040c02f802d186941c648f8cbf0bfe17f42e585c120e20cb40848115032a41ee26c8472a0e3247c65f906f0b9a170408482d0a0df024c830c04920ab087c031491f8126002c6ad82571a6a41bc053826b1a26067c48f82b72145247e0c090908cd3024c0058d5b0422095c69a819f00ae029c12386688dcf0cdc13f4669866e0adc13f901503d5189e3b3867c8127002c046c60304ce097a005c2671a6a41846ad8093049630141248ce7009202040ad8c8d028e024c1338d3520c2356c1258c050492339c024808102c230d404280690bfa02c4046800b18d201540ba909d01e21974312864d012e189c82e8db91bae0fdc844400b811a024c1338d3520c2356c1258c050492339c0248081010a17f400586271b72124c82a46278bfa406c1eb83d31b52364c1c18dc68017356c1258c0502c230d405880690bfa002c6dc901b07a636a46e3805907f2247c6eb8179025a025c33281318ed2192a005cd5b049630140b08c3501620ef403486030bfa41ec6e3859d07ee002c8388dd721021b9c3138669026208cc5a1818f04ee2b32840c0690752) (ReplayFast.packedGroup 6 0x35fe83a90a9024a002c315820704d617fc2fe8ceb18e6015c2948d23203611a46bf8d251a5e100c0bc8493012e1924325864d0c3e188c312869f0dc61a0480b81eb21030adc196832f0aea0a1a80bc5fd0a52348c80d8d250806005c2bc83ae830701240404125a0ea002c315820704d617f4092901b08d2060c1338ceb1a5e31cc692840919c301ac6bf805708d234bc2ff817919c2025c835864d065e18941968681056e07c26bfc0a7014632640848b9a99c311a4697849302f201ac02b9075048e0b2404b80a3013a2e6c5ef8889a1364422164c24700d6015c325864d0c46189433286e30d0207b40098017025a0ea40a383bd00e2021c5ef4183824a11a483a800b0c56081c1358183046a156c4388c710592342a438c06900ae067c49b87f9847219fc39fc7690d190b26005826b040e18ac0928183046a156c201823100d2180c2fe85c90b8205e424987e5167a25b42a1854d04ba074c5a28b4313be0b24172906a859317f413e8acd05b60ca4521423580d211a42fe901b20ea320467f8db302f2067c20482c9014e028c6568109175d060e03484690bfa406c83a8207048e092412581830b0a161c13b8279046a320467f8db302f2015c49b840920ed133e85a8680846b081c2fe84030ab61cfc2678057046a1f92267c2070806156c39f80690bfa21c426786250d0224dc6818c711986124c0248421159a02043a0c1930685133e2fe864d012e05e4267817309a631bc5998c6d159a01240c980808e7f01a45fe8ce11a1637040248057010a24dc1de83e10cfe362c31183492101060e2349075040e060c201855b0afe1d0431286810e7e342c3f9c057126d1cfe10386030bfa1fe42cd854d0fe61cfc59e47f98bfa1fe45a1873f926e08d62498c708307092c124824700d211a42fe901b17e233fc66c8db300ae24dc02484090cfe1a0431186250cca19343a0857f046617f480d90751902020423481471b6610240bc80970256029c0588cad02c2308a092d075001618ac103826b0c0617242e0854b024a060c11a824704922a7c444859b0b3a254439f855b1b2e33640248225010a2ebc1f083871afd1cfe8818069131215fc5ab873f0e82188c31286e30d0224dc67d8cff06960eac583c36520152a7e124824700d2262410385fd0b0e441c13b827904662b8c59e8a9f0aee254458380970252134c6448fe506852c1e03489890c96193431186250dc61a0449b8cfb19fe330c1a583ab009243a254fc0691312340c6cd8c83126e101c8808680911317fc8738b60846b060c092806904d626242e085c90a9641d4005862b040e180c11a8c71033e24dc33e867f0c3e188c34f868d0472156c64089510b3a320c0558587216108d63018125046208d412e81b9030601a413589890b8217242a5800b0c56081c583859d153e405c44485871a06067c49b867f0c461a342b98238911317f4444807f076d405e03485ff0bfa36b48818cff0156161c0cf82c9167e04a45504b078c060494118823504ba06e40c1806904d626242e085c90a9641d4005862b040e0c4c4a89017153e33fc0cf89370cfe188c34682390ae6222484d8942953f17fc2fe855b153e2cf45ab81272016221c1b2807f160d405e301823104ba081c2fe85850b3608944a1855b167a2d5c5b184930bb626168228983a07a1de24a1ccff175e24dc0519016846b060c092806904d617042e4854b20ea18ac103800b0c0617fc2fe896b1286260c4c282350ab615ec2ce895119fe320409481270592208c05380a321363fec6564183824a01a413589890b8217242a59075001618ac10386050c0617fc2fe808d221a059c88b911b049602744b589431306261441182350b3a049c88c8c7118da25cc0c182c8a23701a45ed8bcf17a624dc053816d20ed44662ff85fd12d6250c4c189851046156c20c8127076e320288bc5fd07fa1024203910317da366c6d083b70496136420c8984a21b0234092826b0b8217242a590750c56002c301910d0b3a26141258bed179e2fd42c3838b1112426c5c04985930615cc4c2510d8bfa172c2e08fe521ff042c237487180d22f6c5e78bfd21fe24da092c26b131217042e4854b20ea002c31585fd024a099c6918b9b080e028c8868bdf00560e2c1c683871a5234b468f8fe31a4a042c5ef8c73215218142fe81671932052c88b8887074621c288bc16d0296445604b8075222719243b38640a21b443409282671736348c1c583871a52347c888c3e1221f012c042510d824a099c5cd8d2320ea1814301808d04ba01241c5838d070e34a46968d1f07c20de4041844f083a13e40b2412584ce09ac4c485c10b92152c83a800b0c56081c30190a919d631cc691840721360494444859b044a0974663819b03da19f430f869f22122f7c885c09d049e0a0a884c03f0101049610386030bfa34cc112825d198e066c0f686810c4a193488381250ae6221a092c125024e025c13c896aa20f17fc2b98a9e911317fc2fe8b3f1542049c444509b8c0a042484d51058c0a00fc0208168a207100c2038d96a203189409490fa8c5b025c3168652a1ff1a040bc90fd8c4a43ee3268096a1e71d6436850f189b211ba877c6850e261b52858c5ff16c22a8411982829313015c02c8cfa926f067c0f6462b840e09ac0058cef126e262404590b104ce345c879862b1a96))) (q (ReplayFast.packedGroup 6 0x406c691461f80ae025c32686250d02192430f869f0bfe24dc840907296f3015c83981f10a52348a5b9c7590d012d86051809d17012906127824b198d25b633a863b8eb218ea33ec05704224222315c05501e5188e2ad8cfe8a4b17f42018407024b33fc80d8cfa801309ac00582070c5604944b6852519fe17f480d8cfb080e310402a8b790bfe17342e082d1211e0cb4197826716e633ac004806917b6025c4a886491a06187c2c3869f050d14962928125001618ac13585ff0bfa17342e485c105a2423c19682670c46406c1dd854b00460d3c318867d18aa31441c383851712045462f48418156025a33ec5fd20360cbc10385ff057a19f46918c730a5229045048127031e210233ec0570bfe41cc33e861f0d3e2a7c055809d17da14a4504857304660a02311c26b024a423c13385ff0b821734168832d065e015c292896d001618ac103860318ae188c15e819f03d619f430f869f1b6e2a7c051809d175e2fc4112825d22392a7e2b9828692d31dec35b4525824a09ac2ff85cd0b821494168832c8a4b0494292896904ce31124b4c52512da0494135800b0bfa17242e086232036152c4b4826719d525a62fe901b0b9a17041688267214e348a311c2671a4914964b681250c56081c1358069211e149462b8cff00aa067c15e90730cfe188c3468239048e09241258cd912d22fc2292c26b024a423c2e0823100d20cbc005862b040e17f42e4901b0776152c011863118ce2a7c620852519f62dcc11284071afe2e5a54fc5c10b9217f480d854b0b9a0b4411882070c062a7c2ce840b12a23f948558b61214e2fb46d084090011429e29482bd14b12d861188c551796101c0044a9f840e429c62a852916c221c454f824b1795429e2e085cd05a20af48764c678b82173416886030b3643b468782bd18cd2fb62fe901b076e2fb41e98d9a9803029c0518b8e966f300484e8c8a95cb2b8c2ba8ae494bb4304141496da1b6002c20181250c56081c13585ff0b9a1704168908f065a0cbc1338a5d188a25b40048bcb166e091c1248c3d12d301244b44b378ab601ac10390e910e125b6005812504d6423c1338a5d188a156c2ff85c10b9a0b44196862b0bfa2cdc849909d032602345e584d90496318c269896c966f023c005812504d6423c1338a5d188a156c86d840300d618ac10386030bfa30dc8558fe50b3a2cdc62d4a5d84d6049484782670bfe17042e682d1065a436c315800b0c0617f48538175057a42fc82f90ab0ab63f942ce8c830b0e297259bc587166d429e1358125211e099c2ff85c10b9a0b44196832f0302436c02b800b08060e7c035862b040e17f415e90cd223643545cd855b001241cc5218b810d0242743128b8b0c9a3fec8538096a1ab423c13385ff0b821734168832d065e100c1038603044a097488e810f21aa156c004893917af09245eb50d5a1aa331c84c8c14a23b063c884511b8c0617242e0859b0a8643b42ad8d32a1db29742ba8a58a1b7002c201806b024a18ac103826b0bfe17342e08c4104ce33ac2ad82d1211e0cb4197852516e635fc5cb82251a1d35fe02a80a3012e41ac86d8649048e2f6c30f81610c6e42246094b738bfa05d40be8c711a1643b4849452599d6180c2e685b904ba330c11382af04922494154810f182504961338124846b33fc2948d96824b049483a800b04d642a46bf85250fca08d467f857916e5439e8618076a16b1da43215017a0d20a0a5b9c26b0c562de40058d0f0aea2dca5bcc0ab013a340c4a88bda96e7002c13585fd203633ec20389890c56081c3018b7305061a7c30f90b512da2d0c04689510b392dce2fe901b19f609241258cc317b608944a88b970716340a11ac00b04d641d409285250fca35fc854862b040e17fc2fe805716e6406c23482351b6e36cc1238249049610240bc8cd917e208940248baf0146025c32686250d0241cc15b832d12d242425b9c00b0a52067c02b862b040e17fc6cb8b7316f208e4345868d0c3e188c34f867f20e60adc196832f050209fc2c3809d1b3625445f64b798af2002a5b9c00b0a52369431582070c0609241258cd517da08944a8859d1b36429c1fe85870af22cde0cf80570bfe17f45a18aa5223604a430f80970d3e19341438625065e1a0419682b720e51f962fe8c71190214a480d8c7e8a4b35fc83a90a9024a1484315826b0016156c2928c710a52322c63f87e5049231bc1128b8b1fce31f42328393190d1f960cf805721cd14960058d7f024a18ac135831316f241d4854855b0fca342c2348cfb0a4a2dcc88c47e58806148430285fd0b9616e40bc8493166e1f9467d8fe719ee11941b390168fcb17f43f2834b075e1b8c311864b012e029c0518c9502122e5a85ac6490d1608e411d819d0252330c04b822501462e5a5bcc00b024a0c4c2938529216a44645bc846916f93f5e2da86011fae1d4a88dc6490d16025c094823ca233260c30d49858bb2261231ac71f0c6a1de430d51179f961c7a886cd9b08d23702880cbed08d22ff27fdcffb171d43a60cf80570ab6439e10385ff04721a2c346861f0c461a7c33f9073056e0cb41978575050142d6092800b0a4635fc0cf80570ab641d4854862b040e180c2fe8493168a2cdc2ec90b512da08e412e81d30d1a277c31182db0cfe07aa85ac2492163402428c47718ee2180280bc4511625) (q (ReplayFast.packedGroup 6 0xb7452f42798b7217f42e685ff036221c44708279028a02ec14888c305ae0ac445942918f2e03bc2e685c120fa0b3a13cc1b10bfe234443888e1062e0a442fe88fb0c0631e41968c77056e099c135826f18e631c43fc824704ee09241258b37122231bc5e7859d2192254413c48718f2e06c4438901318f242fc46182bd04d631c285fc871202631e483ec5c10b9a1e5c077907ca02742fc14848718f2e03bc2ff81b111a217342e08313063e404a3afc7610ebd1e5e0d88871116617342dc82b1018e1e5c14850978ca2025a3cbc1030f2d423663c9075189921c615282910bfe06c446885fd10e230dc84e81450282008400d80bb180e0aa461e81db031e238418b808d189921c60d8891305b603fc46142918bfe06c4468829106260c5c89a42918bfe06c446885b90b9a0a446369081226e0ac43be88b30ede0a3435c82fa852321c40d882910bfe23442dc85cd226e42443be876f0d72423406382b1226622ca846c0ff0f2f30dc8408c068df71dbc37d429190e217fc148832f065a03bc84b429182de06c489b877d0ede1ae42ff81b111a21e5c38782fb05220a3484651378bfa23ec3028913208a132c2668901091213f2438c1b110e244d619f88e0a2670a3417d487198f241d40d88870a0270b3c46148718b9a170416788c305be244a0d8c1b1214e44cc83a9013189a44d4650816f00aa34ec30285fd0bfe05140a08023017605ac89c887094bb15342d048719a76346c03480a70bfa0eec6b2913704da33cc438819f0a4208e42c1868d0b0a297289bcd3b1a3601a489b8d76a27341d4626816f00aa17f444a807f04d20edc6bb8d6500d644de20190b8a26b404c89a9075189a015469d85fd0bfe05140a0909d004602ec0a38be7183a019404e803300e6190c3b4864b0d4244dc13483bb050635dc6b28587080635a404b8fe502fa35ba89bc5b90b9a1704301825f12a60b3c158893905ae249289acd3b0bfa17fc1978341028a050484e80bb028e2f9c60e8065013a00cc8625013a0ea44d480985cd0b820b3a89ac5cd0b820b3c890c32f0bfe4482899d0a70bfe31e48999135065e44868949120a26b429c63c913320270cf4896468b8d16404c13f512d8bfe44b2899d0a70b9a1704898c1f9059944be2c38aa48ff3015c63990a9033e1fe4839512da25229ba895c1fd059944a618f83171439448618c8a0a836306c48539129048e225483a85cd0b8217fc19e82cf14de282c18c8d3b1a360cdc1259121194144a60d890a70bfe31e463b833d066229ba893c603224710642ce511f847a1a3c34687590ed21a043509073126e0c642908655850e16142c141b1a14e06c432a8c79048e225468d90750b9a17041678d3b067a092c50e8be7066e427465046558362447c89391230ca9449e8539075057a313281ecd65080635da44ac5ff2079195683a90a7189a015412385ff19e6449c667821f03522e8c1228d3b1122346c051824b00be2f9c31c87990ed2307432a80af112a0b5c16d8aeaa24f18c42e685b903720abc85380bb183a0aa44dd912585be27e2891d0a70679448684e8be6a23f06c48538c7883630c7c0d8503d848a3fee0108630836340f418985fd0b9a17042ff8317036241d47fd41b1848e17fc63981b12237066412250e9856242b605d81448363091c2fe85ff18e6091400e8025035606c413483bb18de31c463b8c8d1902093c02b81eb00d6100c5e78685010a1c4c1de86510dd20eac1a48c7d07c2320c0558321012d40f6189903d063e0c5c87485cd0b820cf450e90ad059943a6637824918ed40f618f8313062e41d42fe85cd0b8217fc7fdc2cf143a2db619f818f028122562fe85ff0f323074068814702811e662fe85ff0f3122462fe85ff005600b45f38c1d0f3302ec0ae81428ef3063c0b5470f851e0c7c17d427984de002c3bc870f04f11de633482670c0a16e42e585dd16ea2dec5b6824b0ab618c48408b6911ea006c22b83e101091c3e137800b062616ac2d6860f05f61ade36086cd0e1e126213cc26f04d6002c3348313112209dc13c85730aee23843cc876b0ef61adc3bc82fd0c36092c269861f17b631c484e834291230c4c44a8891051a228617d8899a07a1ada44ac26f0016099c2dc85cd056242048548c81080619a413385b90bfa1734005826b055e0ac40269081223a31c46398b8b1222092c0518bcf0c3e42ac042841909b1224e3bd87792089224633482670bfa17fc459823304d633ac5cd8c73014618c48408141015a30540a3802d01a219f43c5c6550ed218e2334c2670b7217f42e685c90b82180c2ff90a704de002c13590e9112a226444f878d0f1619a42b9857b0a86152c45188a1203617642f3859d1136142488d8ffb223a420483a82d111260b6c15888909ff704a480b80a3014e3fea88ecc730ab6320288dc5fd113217fc44a86050b7217342e590c900c60abc02080451122115c146889721db10947eb50e984d6429c10782150436330c8638b96a1b7083c67f50d5841e31c27f5cfeb171542ae09484d31911429e1378008a113085c6615081817618c26bfcd7f21022f1c0a48bcea103053c0a58c089aff3034636814d17a5331e656816f18ad2f5e64c816d02de31cc83a8c448263025c098868c948329045eb8bde98cf13bc23a4c51880e100c1fe8bed212a2fc2312c5fd1a4a) (ReplayFast.packedGroup 6 0x468c1c5911f230d45fe0bc806722fe185482e8053012e19243b386410bfa406c6d48d5b071617f48da911f849646746d24cf7858a45fc24882c522fa447c6bb85fd07760d3c80d905d02f2019c8c88cf722cb14a48b2511f8bfa447a8c8cd771ac633ec6ea8d42a2fb45f416285fd2322099c1dd919f234535de0058d76a3230b142fe83bb069e46428bfc0a3014a46fc4a88d4aa2fb12442fe82c5223f406c1dd834f0c2a43f68bf8da89b4b00ac03b42c58926124482e817900ce36e41628d251b4a3594135911521f93696249849123250b1624884931b49068e04b864d0eb21a0483b81f103460b147eb51158146351a87eccff1a8e3756108861e9b4b36e413386151ac9363e15c8cfe892317f42488d8f1a1f406c6874d8f8922445403380531b66363c136826f04d2354c6858d6f1a5e028c0cf821102ee36941d2911e9b4b014c83b85210b0616546ea4d8f892236cc24a8b7d222a019c0298dc1014a0fdc136826f04d2354c6858d6f1a5e08440cf8177012e192c32687690eb21a34340823d20e615748be4b7b84220a1c80a907289231244134826d092605e403385fd2372406c1db8951079e46448df8b7b0b2a36941c38d8e96f7014c2c1852119ee33ec6a1821116f533de029840521fa33da8dfc0a301322f8a67bc0530d020e1c67b8d3f033e08440f651918926464431251b984d209b40298d251a8e33fc0518211237e2dee0cf85830a42134483b449184de12448d1838b1ad112461368491092605e488a80670bfa46e45bd901b07760d3c8e0838b23870e446bd51c1a382366a5bdc05316f636b46a38cff014a0fec0cf8211012e41dc325864d0ed21d643468681047a07ac287917ca37309a424991b8a3830e1c6c151bf8b2a36da8decbf104be46ee1259184a37346e431251a18b0a0a1a88ad115234209bc6b751a185ee09a46975115a342445413791a2a22b468424981270252019c02985fd080a46ec205826f230e44546b251bb8926468430285fd0c0646ec1db83bb069e0fd4036826f0716461a8ddc26f1ac9468617b91bb04d246828ddc2f70926049c094806700a617f420291b9081609a469291b3222b0edc04c802b077a44528dcc38b236f09a469451b5980a25446e351ada35a36e28c3cd6f1ad22f9c2499186a36734bc5ef8d290926254469251b1989a315c8d7d18d2329194e3298096a35b18546d9519985ee156c2498495047a2df43089198a357318c2498c56a35331a42018c56a34f1d6432e919aa34b18942018d34a0b717f482d51a38bfa358c6b7901b092635928d0c625092634ba8cfc387069e357a859c37b216546761de83b6a337014c0795199834e06947eb519784f2447688e8c8ca32b156c1d751938c2a36e28c8c3871a3d463e05980f2a31b0bdc00a801702660e9c11e518b8c2a354a881d1031b520ffc6dc51898c92025a8c3c9511ac9461619a82f71279433e2fe8401080a433a8c1cd570a6a350a8c0c5fd080210146b2901b1ac545fe1c38d92a1af435c6d9517d858a45ee15f8fd6a2f3156c5465077a0ee07b28adc5fd0806101c8ad517781460a1a8bac76f0eab1d542da517381461e92323c0730c8e1a128aec31922b945c62fe85ff142a0c7c533516f80a60834017805ea2db0bdc191516b8c761a8a8b4c3951ac611746b65085a10a19d28b3c0a104221e926c5d0dd1ac5343e1dd8da1069e0e1c6c54c138a6a343a3ccc02b005a2f6c3cc8c12a2cb0e1c67b5163866a0a1a8b0c2bb1ac9457e15d8d1a8f4b014c86587130d0a07ac00980050f49432e029863f0cc2432a82ec40920b9133e26781f0a2bb17f42ff83171405456e656901b195145662008096a2af34ec1618c48a2ab448453746518ca208dc349c7130d25454e64682f71a6945460f0914f8356097a36bc6c90dad444e88980968f17192c04b40d18f1603428a6cd1705ee34ea4b6c96d030d452e31d8644a29302cc078514585ee08da874c069046d09e6148913d04f243a48a25013a026025a874d0750b9a170484e808d059d3fee31880bb02d509e67fd914904f2086c6654ffba27a09e410385b90bfa17342ff914b1ff643a40ed514b8bfa17fc00d8144a293086413c51478c06098a8a2d13d00b641d48408116a2871df435cc76f0d71450602980a102de061c07890bb0ce944fe23d84fca27b0a4413c80ff18ee17342e090d504d60b3a89dc04100c544e627791378716320a89ac5cd0b820b3287fc6930c8f1c4c32350bf831e059237cc1950a0518b631686f896db060419f47f98d260064314c7130c510a465b687f9063e0a4284fd0ff08f12db61489121225a17f42ff8a4316da063c0ca81411496133426c8c8896db2db41484143803600fc0b58142a0fb427c0c550138e86193a5b6d121225a21c6189833e8ff30a44890912d06261fe45b68c3710e2040c19f4b6da10221c259bc56f0a9521c62ff85b90b9a21c415889aa90e317fc50582d904f11fe62ff8a0b05760a4614887f904f216e42e68871133a0ac4840826b202521c63fc827905ce297a148c7f9052228742fe85ff16da31e23fcc87104f216e42fe85cd0bfe2cdc63c90e90ff12cde103909104d62cdc809d0d518ed2cde2dc85cd210218c484e82b10042006c04681da90e316e42e682af0ff309e417082d913f11e5e3be87078ede1c1a148c27905d2)))) (q (q (ReplayFast.packedGroup 6 0x1b443ac864d012e05b409481a51b0e00248838fe5192a14a410888cea20f17041bd85c90a96180c681859d0a5220526c3c5fd1b0d3ffe1c582c50bfa13640d0838d04de36f66b484ef1ad9361e6b48fe519412a862448502834f17f426c8aa1068a0d2c0d38d078bfa0eea550c4070bfa1364029837d071a14a468349118b0a15d440a490d921a15e448848158bfe441c55041a1858a06841d0c0a1014602940d2c5fd193a3f946a541a183420bdc0d283a11029360e1fe826d20b520562fe82c507760d3c80d8d7b0462048c30286030bfe350c1c88bed1b3601b41258fe504be32a40b3814b10290e861d082c5034a0fe411dc5fd07760d3c11d84d894f313bc1c683871b0d0e862fe82c5034a13641dd834f076e0ef480d81a102ee019c02980970c921d9c32083a11af600c46a1839117da092c03b43a1871608ee1c683871b0e13bc6c141a582ee0b1402985fd034a136426d8b690476365c2348c57016603cc32c87670ce60e841368db907fa36b47f28cad031a0cd46a343a198ae33fc16187a50422351a11dc2c5034206945b485fd09b2136c17b817700ce17fc20183f707420e9453c8fff04da36f46e386590cbe3f9420c87670e8632fc55286730d22063411d82771ab53ffe2fe84d9062617342e085ff1ffe11a416a912114de439e0ca83409fff0c4c2fe85ff1b36350c7f28ca90682355e19a8a6e96d317f426c83ff034d06960d08177058a019c02980970c9619343b487590cca1a34371865d16d2355c0d28d9708d2463c62b4d5796d2019c0bb8053012e19343ac865d058a36f413681a31aae2dac6cb846918ad36f6029918f16e1355e2fe82c509b2136c0d0806702ee014c04b864d0eb21a0432e864b0ed21a3432487670dee0bdc18984cb0bfe068c0cf823d07462dac5b88d0f0b0616147ff8db11fca165420c834114c60c6483982111aad36c68868c5a9a1f014c29090770422460a5b8cda908d231a25b5c17700ce343a5b4c1a100ce05dc02980970c961da4371868d0cca0b142fe8b6b034a13640d3c38d071636c42778dac834b0bdc0bb8067092a46342ad83ab047a08ec1de8013033a069c0d282470c2204ac0a380711fae2da45b88cd5809202225b5cb6b058a17f413691c096d70684033817700a6025c32687590d022dac67f8d4704220ae48394b6b8342019c0bb8053012e19343ac86d10c961da434686650c921d9c34f823106260b142fe918d07161364138837d071a14842c1858516d613bc2ca8dcc96d7340c6a58dbd042213c48b18cb0834305dc16280670bfa17fc0d0839f20360edc1dd83bd004a0d3c5b5823504ca09a4122824719aa416c67d8d431af60ff4108803117da439c8c84cd58bfa406c20390fc96d717f41dd834f068a406c029823504ca09a404b864d0eb21b4487e8b6b19aa33ea5b5c05322ca0df211ac39f046a18920d0c177058a17f48bf91410342101c88183fd080646942348dad04ca46a47f28525058632b48b38d46834305dc162806700a6025c32687590cba06841328b6b22fb348c234918f18892dae13282358bfa13641c6838b22f906868a0806702ee014c04b864d0eb2197416290f5046a068c0d08d9708d2343c62b41a1858a05dc0338053012e19343ac865d034612540d041a380a633ec234918f1881068602980970c9a1d64340865d0c921d9c34f83130b9a17042ff8cd508d20b5407c8211238e0914123827f050644842b8907703e206841618b6b0345471e32687590d02014c012819903da4716290838081f3014c8ab80f91891335632487670d3e18dc2ff8d43042246441238245035645bc66a51918bfa09fc14183350b0e32a47f28d9a846b019c0bb8053012e19343ac86810c921d9c31b837b232233fc11a8d47042207b4002805ea323019c2fe919109b20e341c58d079a0e13bc68151918696014c04b864d0eb21b448e250f580ce05dc02980970c9a1d643688d2519d643d46918469232143d602990f4a38b14a41be5141858a45fc18985fd0b9a17042ff8d351b72099468991c522060fdc1d284691b8e0b546348fe5224202cc1618cbf1416049c8a051c59a6a0994689817700ce47146d484691a1e31a28e2c5fd23830e341c58dd11b8e46e627784d8a2ff09b40bb917f233e11a41348ceb1a2e31148dac21123470b0c3d2519fa30e46761ff90aaa2ff45fc8c3919982ee019c234826919d646466878c44a30f09a4691517f8bfa13641c6838b04d245f669484ef1a5942ae1348d249a1f02cc248c2c301f50b16162849119ef17f46874491858a12440518d52892312441628dd71b66100c67b8d6f04ce34bc2ad90ab04d6342a855c491058a375c1338d2f00ce048c2ff8d530012084430f90ab11a133de24882c51bae100c033805302ee025c32587690d1a33dc13291991a5d33de24882c51bae100c033817700a6025c32587690d1a342c67b8d2f0ab60bdc0cf823c99ef0b1468584911bae100c033817700a612546a982110a4616142c38dc1083e0ef467b517b8ab23f5a67bc403012e192c3b486e30ae615d41d5801720ed149e18f857503e1148e04b864d0eb21a045be85ff202e091c122819920ee07ac293852322f50b1624882c522fa33dc8bf9191013202941359186a32345f424882c519ee45fc82e817900ce014c2fe80970c921d9c320826b1a76) (q (ReplayFast.packedGroup 6 0xb1407c81a100ce014c2e685c1012e19243b3869f04d2189467582110c3e161414382cd22b9187e0338053012e192c3b486e30342160c687841f002e41fa2aec17702da361c6bd42c5858a157407c81a100ce014c04b864b0ed21994346861f19e60bdc099812f0026051c11b8247049609243aacbdb0306330a30fc64d0eb21a0432487670d3e014c1089073126e0adc29085830b0a1654143915d1ae5157605a81a10bfa17342e085ff1ad20bdc166833d22ba299a162c1a100ce014c2fe812504d2346c0bb80970c960e1c3b48d331a3e199437185951fc60b14855851b87520ef420f4125816a46da07cc0b5034217f46a580f9024a356c135800919de146c05b82671a2e156c10988fa8a3709ac6778d5b0bfa17242e086030bfe0dec294854b167a2a2c87582310ab608cc6a3896b12a2097a092c26f01f3068403380531a7605dc07c8d5b012e192c32687690eb2199434686e30cba146c6a180b7024a09948d78d16824b34ec6ad8177024a33ba28dcd3b02ee019c02980f9012e19343ac86d10c961da437180b51a9617f428d8265220e0e3467b91b91a9d146e6ad81a722f903e61368d3b02ee2ddc0d0806700a617f42ff8cef012e192c32687690eb2199432e851b1a8602dc13480f91a2e45344678d528a3734ec0bb81a100ce09a48a68133071a02c40599090816b06842fe85cd0b8217fc05a83f907fa0fdc30f905b1b0609bc2ae901b08d2359467f851b22fd15761fc83f70bfa365c1dd834f2385146e16a8c5705ee0b0c50140b78bfa438205ac40b034217f430180b50b3a02dc005800911fa0e2c05a80b704d6002c004890d0816180c2ce80670246014c28d809702f2437c851451b8c961da437190eb0bfa406c6a381a100ce156c1d68411168502de2058603016a16741c581a100ce014c2fe85ff0a3602dc132916902ee025c32687590cba15742c38615151e368417b8ffe8abb02d405b826500ce014c0d0838b0816180c2ce851b22d205dc04b864b0ed21b8c3468665024617f42ff8754816f146c2058603016a16741c581a10aba45e40bb8175016e35ea8bcc0b50a36102c301859d0716068403380530bfe45e46bb8cf322d2161c8c782110a42405c83b911b848e446a8bcc0b500ce014c04b864d0eb2197432487670d3e146c20586030b3a0e2c0d085fd0bfe45e42c38615151e0c5c14382110346342a8bcc0b503420e2c20586030b3a146c2ae8d13072a37466e8846516d631a28b4c5fd1aee358c68d8587203645e2544c6151a151d5682d8d3522a646345478411075115762e485c11b52152c8c7451b8816180c05a859d0716068403380531a76350c6ad916902ee099404b8cef0c9a1d6432e8125a31603e623480f8816b09bc136838b016a05dc0ba8d7b1ac602de2348c4c816b0e2c05a81a100ce014c2fe80b71ac633cc80d82690422359468d8097033e192c68787690b0619943718585202e091c125824917ce333c024808501020ef40a383ad046604ba05bc40b071602d42b781a100ce014c2fe86030bfe025c32587690cca1a3405b85a1024a0bdc54681330722004c11b82490aba2a2c28785ed0a561cac3bd871f0a362a222aec5351a1e33ea092c40b0c0602dc2d0838b04d2348c29a839107020d3468f40b780ce014c1c580970c961da43718665034217f42ff8583016e0bdc0998a8f002a004c2088d0f0752049205bc38b0b0609a48c385351a6502d62b781a100ce014c2fe85ff1a76350c5bb8177203609a46a3826d1a2e4534677819f151a343c04b855d1516192c2f687690a56199439681330ede02dc05a8754a32315cc59e518f8b0e45928becd3b2316356a8bccd650ab62d0a8b4c5fd0bfe45346ad8a8d0ae62a3a8b2c5fd168615e459f48fd8b0e086c47e51079a7618546ad50919892353c0838c18a11f18546d04fff80a645f26d0c5fd0bfe36846978dd720360bdc8bc8db299ef06840338dd71a5e33dc6d98d9f869646526bdc17702f235ba267c4cf012d29e62fe84d92206366c7f184ef1af60e4c6cf48d39fc629e2467ca8d0266157430980b7016a3f5a367c6cf0d231da4371461f8bfa0fec1fb90d687430ae40f942c582ee06840338015069604cc17b90aa83430b141d0861f04d6187c46781a10bfa358c80d826d207a3ffa30fc8d3119e17f416284d909961a44883861f1fca13bc8488469211d4506339818ca12317042e5847501fe424230fc0670bfa340c6a58d9b1b62084480d81751b5a100c30f82671a51441e348856f119e06842fe8d631ffe406c81e4691834235dc13782c5034217f426c88d3119e136c0338cf31ac6361c80d846904d205b46b28c4d1a363ffc1d280b3033e466c32c865f0ece1d0c33986910312049c11e48d38342234c1368d7707fa09ac7ff4dbd891211d2469c40b119e0b140d086030bfe36f46bb83fd1ffe1674004890d08d2117413391070b0e45040ba812918820844469514187fa019c02980970c9a1d6432e81a3072a084430f8d2ca20f019c0918cef2146312405982bd01f5243620586030b3a17242e08cfb1a86152c108858712193ffe46782c50342019c0298d6308d231340598175211536f613788cf058a06848b448cf858a17f426c81a10716233c135838d1b79233e1c5837b03420b1403380530bfa17242e085ff1ffe35dc2a58407034e) (ReplayFast.packedGroup 6 0x5ec161819f0476197c3a18683238a07ca312c5fd0bfe0514056907500ba09e4029806b0806156c6758c45058603c432f87430c9e025c0508099193242745ef451b80ba465a26ac06901f50b260d08c568477014c63481a11a25069e0bd8c6918ae06962ad8c4483430b0c07840f980ba028404c80a519622fd484e8c82812b05ec0bf8c6320ea322202ec5fd0342025405180a501f246fc6a58951222a09bc005800904ce345c2ad805d11f503e604a80a50146028407c81a522f903e604a80a3034234ec312826d226902560d080f9012a069c005826b0012068c203852504ce469410882c8834f09bc04a412580a62dea05acd470802354a04ac0f9034217f42ff8125012a41740d181a7016a0bdc546857b1bae3f941a08cbf066a299a05ac0f9012a417405a85fd207a35dc6b7901b080e29e204ac26d09aa049407c809500a608ec388918119e635bc6b1821108d23134059919b0cb2197c3b387430c6e1a0c02f89370062148428d471183421b8e89a8625867a188a11dc62509aa049407c85fd07fe101411d8d6f1aca234c26c423b81f210141ff80b503420bdc371823b16d11b8e11885fd0c0617fc6d9895104be2ff412589408c4b049407c80b5034217f42e685c10bfe35a413682f71a0618946cd901b1b5a10046d8910d05860b54501462581f202d41ff84051b5a08ec6e044d584da34ec05a8d4b01f206842fe85cd0b8213546a180b70802354c7f2846906820b54311d15d22e1135607c80b507fe10146a3823b1aa5049607c80b5034217f42e685c1024a41740d181a7046a101c20191a504ca13547f28a790682456c80d846905aa35942aec33522e113562fe90d6846b17f42e685c11aee34d46eb82651fca0d0465f8335059a45c20d3c0f920ba02d42fe8dc71b82101c2018a79203636b20d1d0e31ab5049607c82691a360494312839f080245fc6974125880a467411a8d2e81f3068407c81250346002c1358009034e086c164c05300b617f42e485c10bfe232c47d85790466156c2b988f91286406c2a541a7824a068c1358009001603e40d080670246014c2fe85c90b82099c675821111f615e42b988f90a960dec3128ce120be025c1649016834709bc092c0f9016a068403380530bfa15740928265012e192c3b486650d1a1b8c0d181a70c4613546bb8d63203635942ad9195075a005400b83bd025a08e40a382470496021c5f344d58aba019c2fe85ff05ee2a34099812f002602c40598147046e091c125824917da13548d886150ab636842348d968c47069c0d180b50aba019c02980f9012e192c3b486e30c921d9c32081a10bfa188c6b48d771b3e35944a8911f17cd188e0d381a3016a1574033805301f2025c32687590da2192c3b4868d0cca06842fe85ff05ee2a34099812f002a004c0588147046e091c125824909aa15e41be44d5986a3014673804d0101069e0d180b50aba019c02980f9024a099404b86490ece1a7c0d08d351a3617f419e833104362a7c56641a384da049605a855d01f2068403380530bfa049404b86490c9619343b387690eb218dc332868d0dc61a040d381a309aa358c6798d77203608446b28937232a14841a4851b9fce357a26ac1a1016a157403385fd0bfe0bdc5468133002608dc1258bed09aa188c68944d5816a157403381a105ee04cc00180530422017a0d1c1a7016a15740338053012e193c3a187110c961da437180f9034217f40d18d691ac633cc68d901b0422359428d8fe71abe0d241d48393077a35b420e845d09b613546b7451b812e192c3b486e30bfe148483b8199002e09141d48247077a405c2c2841e8347069c05a855d00ce014c09280970c9a1d6432e851b1a26068c544451b834e02d42ae806700a6049404b86490ece1a7c07c81a104221d5428d8521119e17f42ff85790aea2a3418b8286919f36a47f38d93072637423aac1a7024a068469a8625073e43d4847451b812e19243b3869f0bfe133c83b82b703324574122824704fd069e05a855d00ce014c09280970c9a1d64340864b0ed21a3433280f906f6069c28d82f719e635dc1088529126d146e2e085c90a96068403385fd0bfe2a34099812f1516004c05881470af208dc61a90fd048e092c02780811809069e2e081250b920dec2a580b50aba03e40d0806700a617f42ff81a719e6346c6bb82110a522cf483b81990ae60b161228247202d069e05a81250aba019c02980970c9a1d6436882c51a26069c54442c5834202d409285c10b920dec2a5855d00ce014c04b864d0eb21a0432487670d3e03e42ff82110eaa0b142c29017050e091c8ae8245056e06640f542c58b8217241bd854b034217f4162852923224592162c1a1016a0b141bd806700a6025c32587690dc617f487e8fe31b720d2c28d475586f617f42ff8d3516f214a418f8a8a858b17042e4837b0a9617f43018d030b3a371c2949191167d049605a855d00ce0b1409288cf0eaa33cc0cf8d0f0b0623f62ca8d728eab019c02980970c961da4346866501f2068417b8133025e004c0a38237048e092c12487550cab014c04b864d0eb21a0432487670d3e08448398d0f06321952467c0b50aba019c0298125012e19343ac86810c921d9c34f82c501f206846818d690422067c8398d0f056e160c8ae91a0824b049430fc2691a35049609280b50aba))) (q (ReplayFast.packedGroup 6 0x180c12f86050bfa17fc27f871105ee195c249884b14ee2a1c533894100e206145e947118c0a13fc68b8bdf193234bc69483c1066a1384557462582ee019c0048b9717662e6c5cf805701560fdc17b819f012e192c32787690e86199434686c5046e091c125824917022e4c024862502c22e1404080b1028e04aa312c2f702ee002430285fd171e189419a84d922da140c1618461171119a62ad91548cab181430185ff07e2059c33482f70c221c441618d03192a19545ed47118bfe30e462d8655179519a66948c9919d62f7c62283c102960b0c41c465f822a11ca32bc5ff17fa32dc6e0865582960f0442446258c0a13fc00485fd0bfe3fac5dd8bb3171e138454346118bfa17fc5058a03074627fa17ac2f50c223f5a28dc009178209e630a8bba846b444c03b41db840e018a068c2b901a1069e24991ab0586342a068c2bb188102de17a84950c2245ea05ad11d2279017615c8d12801708dc009819f026633fc2498d0a801302d413585fd0bfe02dc0d380b500ba00241338c728013017463b8c71042217f405b901b18fe0e7c05a82790b921704312800b0012152c3f2881d113a02344a89136816f02d413385fd0bfe08d40a2801b004241d405a805d04f2189400580090592146c84e808d0cd229040ed82a5016e156c1258bf0816f17f42ff8145015a424c0a39081016e023c60a88f9005a034228dc0b700ba09e45eb855b198d02de05b80b504d6146c48680a300ba31da28dc51b016a017413c86250af6002a312c26f0169146e05a82670a3601a40358d248a37017413c80b5046a099c13782c90016014c04b86490ece18dc47c855b1baa33fa11ac0b504ce09bc28d40b580ba17f42ff80b518f20514011875500ba02d413c8235058b33cc11dc2651a36156c1368d76846b01ac02e80b5211a31e42fe85ff028a02ec60e9093028e24344488d3b0cfa18e43b48643046a05f40b78d6f1942361c84e8be7078201d211ac0b51a7601748468c790bfa17fc0a280bb183a243433e86370ece1964056919a816b02dc05a41a7828a03e601183ba816f17f480d805d1a0e008c1a7863118fa0e1c63f40b580ba09e405a80b704ca146c83a81a7016a02dc132851b0bfa17fc0a280bb015a243483a80f900a6016c11d8d9718ae34940348235012e360c82e8dad058a36ca11dc0b5016e099428d85fd0bfe051405d80ad121a41d4029805b00d608ec04b91030802100c1fb8dd71b8e0b167f2845d023108ee02e827904ca197a11ad1a70c9902de07c80b500ba17f41629075212602dc0bd8171012a195c61c40b7816a03e4162890d20ea08d44b580b6846b02d407c82c520ea17342e082d500ba09e431282310476068c2008403074a0fdc11a8dc684772254123806b0bfa17fc0a280ad2126051c486907500a6025c324864d0ece1d6432086370cba08ec32a87110f3201cc5ed805f04ae4222388c06b00a6025c32687590d0219243b3869f0c82091c02e827904220a0c835857122ba41dc0f883a3000a066c1618077187a095c5e5465580a631240d08cee8c4b17f42ff8145015a008c83a86250e210b1602e8c8d0a3631dc6408c7f18e201ac20182c502f602542348c36858b0844051805d04f2014c2ff80970c9219343b387590c6e1a0432a8c370586133c0f5857103320b1232ac2110146017432a80b90cfa302232ac05d00a645bc02f8c6f005200c40d58027069a31f207cc0b500ba09e407c82650a3641d448681a70a3617f42ff8145015a41d41bd910300ba09e4029865500d6025c32fc64d0eb219748cd81a5834a31a232ac0531a4a315c034908a8593351c68b855b1ab503e605a80f90bfa170483a837b0b96233c05a80f920ea42ca07cc37b0b8217242a5910300ba17f43018c8d190231c429480f902e202546368fe50b3a0c8440a40f98a5201ac02e8c770422028c02982b9099d02d613688cb00ba17f432a9075016a05ec0bf8171012a250c61c845d1fca317c1ca8db0816b232c32a9075121a17f42ff8145017609a40568053016a0b246758c4119fe01a407986590cbe1d9c3a186370c9e03e404b42c98bfa232c32a9075121a17fc0a28023059229e41088381151529e61c08d42859317f405a88cb0caa41d448685ff028a02ec13480ad00a614848c1821114f224dc034819f0d0a343c389863f0cc20b2407cc5cd0b820b5402e82790bfa0fdc1d280f90c463f941a040b5919619542fe85ff028a008c05a8cfb18260e0205ac8cb0caa41d448685fd0bfe051413480ad004602d41088a7915160e0454491a318ad2a2e8d18c549513067c03480530a42343c49b84010d0a318c38982c3219502d66a39157189202d403580fa94f3468c622465580ba31dc6408c7f18e2028c108865508d230dc469c17b2345195602e826918e6067c0358c770146025464490cf0ca9232e46988ca92d733fc8da8c56928701742fe85c10b9605ec0b88095187213642788474921b02840519053237d23e62fe85ff028a02ec68b8c150cfa33aa469c5fd20ea0dec2e085cb2166233e6de84d891970174640826d00ba31dc2fe88cb09b20e3489c8c8691970174638821104d231cc0cf83ff00d6028c0298095012e41dc324864d0a421d9c3ac85830d3e1a042c28287063207aa07cc0f91a06309c33e8d4a8eab0eec6b2471180a631a469a8d131b52) (q (ReplayFast.packedGroup 6 0xcc415c81a284f3002413c42f58ae628320edc20920d5068e31184950bfe0bd489641a18bfe0b248a6915483170d04005817700ce00242fe818b175e33fc6a38db9195a015c19a80a7232636cc0d0806d09b20e8433b87430c9e1a9404b8c510aee081c8b141a19a8e32b405380670c0a17f45f881670296217c26c857b09b641f20c5c34100161c440d181db03160cc465f8b6f192a17342e085ff034211a416a8c390c4644b4161849505eb156417a89fc834332fc5b78c950bfa17242e085ff0a9632a42948acb14da02dc571418b82ee019c2fe8335014e062c689852509b20e8433b87430c9e025c02a898908d231020c5c0a7066a05dc03385fd00ae0684201818b012d146e1d084d88343015c053833502ee019c2fe84d9074219d433b87590e861974327809707fe2dc405981a08743136c0c641db80160e8428d879f0cae00fc3f286e302ee019c05380570806025c32487670d3e19cc3aa8335092a076c0318207031a458c26d85850841076e201805702ee019c6e0858703b6148a3f2c7551bad0e861a0860502ce0e843cfc755196d0e862fe85ff066a0e843aa8b7d17fa1e660a58859108e02dc42f43a18bfa375c6028493029621620d1c177001218142fe8b9f19de32740d18d5b00ae1d546a98799007e136424485030f3e0e842348c4922ae018c059820720c50e862e085cb1a8611d429490f921de0e823cfc5ff0332066c122825719950e8602b83a08f33015c0bb806717c6026c04b864d0eb21b445b590f718911c4600582708d8700242ff8bc117362e3c2ad82f71aad002e134800a81eb1a14389866101e9194601f86258a9a018a005c5cd0b8217fc0058d471a4a0bdc166833d1b1e069e19889fc826302ac1fd8096825f34946a386030bfe46f2005c5fd025e04c47f286250e2219443cc86e30e220bdc2fe8fe502ee124c00587690d860cc42fe8fe502ee45b408481a68017019c332868d0fca002a3ccc5fd1fca00247f586e28ca30bdc0bb80670bfa180c2ff825f0f32092c04e89410f3e251424983a51a16025c0cf86508e2317f47f2881c8c4b17f47f28710826305dc03385fd0bfe0d040988ceb19de325417b8335014e1f045378a67074a124c04b8d0b0317192426c876709b64502098c341025e05dc03385fd00ae189426c84db09de04c40c582f7033e2224448803f0dc6227465a83310bfe29bc1d18a6307c210646528583070a32ec29a8ca8913b015c2ff8335014e29bc1d183a514c610642c180630a42081c83b489189de00242fe85ff171e2edc600833514de299c1d183a514c62dac1f08b89174e11a41c28baa911304bc02b8625068217f426c84db0262062c17b84ef193a353c37183330bfe29bc1d18a6307c2106469f8583070a460a0c5c5fd09b213bc26d83410bfe345c64c8d2d066a029c371818b14de0e8c1d28a6323320f8469183851a3d062e0bb80670b9a1704093818b0cee1d0c3278097074a467c894868f88d20b52098c05702ee019c30286030bfe097c0b3888905ee067c448868f113a2f4c125809d128a08dc1d28130913b227417b868f0c0a059c2ff8335014e4614537884704960e946bf8b6b020a2f2a44ec0090bfe2e3c8dd8b8091230bdc2ff8c9d17c6052c1998846911305dc03385fd1a2e2f7c64c814b013a0cd40c5885f10b219dc1d290128cab193c04b462580ae0d040bb80670bfe189432a82f7103a1b8c2498cb7066a029c53783a5012e193c3a186c5113920763aa8d528cab01b420591b30dc5189630286030bfe097c0b3862505ee19543478493196e46ec5fe468f8bfa17fc5338941066a092c5e946558bfa17fc64e8be31aa6052c249884a8c4b17f468b8bdf193234bc0a5833509262162097c17700ce17f42e685c10bfe18940978d0319d633bc1fb80ab05ee195432b84d90d1e224412382cd067a0cc43e0906b13fa0b84539468f99de33ac68186050c0617fc12f83f117b60f04125893e8caf1d546854655825e33ac17b8cef0c0a17f42ff8341192a0cd453384930cae342a097c6250bfa04bc32a84d909e2222440e868f1121227615c916c90830fdc420489183224422347c19f05ee015c0bb80670b9a17042ff8247046e1a3c34682cd0eb21da415c86810d8645b483982e9141d207668b8d291a5a02ac40e48898bfa136427884cb0c0a180c2ff825f07e2222417b88911a962fd4125894512820e8c49f489187ee22445f18bf901562dac5e58389220122461fb82f70bfe027c1e08b6b127e092c87248899a2e2f7c6948d2d013a20761fb91990712348a32ac05702ee195438882f7033e1d546e083f700ce354c05580970c961da4332868d046e1f96123910902c2051c616812b816204aa388c7551a5d195630285fd0c0617fc12f83f10caa0bdc3cc87111a963704125849312811e665fe875589261b8a388c5fd0bfe0f0449f8a770496124c6a946558bfa17342e085ff17be34bc6948493078229dc18f82cd144904be31286050bfa0d0432a812f0caf2a8426c412f80ae05dc033865705ee067c388864b0ed219943468237048e44244448147025e04ac05991aa8e231c446a58cb11b82029c8ac471187ee025c05580a91939195e30284ff0bfa345c64c8d2f1a520cd424984e1158d19561a086050bfa17342e0860307e2059c32b84d90a06118416a86548caf) (ReplayFast.packedGroup 6 0x2c132826d00122e7c5d785fd0c062f0413c8fe50b3a148a05bc00b04ca00245cd82f500ba002400582651736345c2dc85cd0b820cf41988109188a0b3c087915f0562288445c82e7131d017600582650012180c02e8ba31aca34ec68d826d1aee156c04a80630082010c01f910504ba29046bf8824812b00245d182231ae501761a0800b04ca002430185ff00ba2ebc6a38cad1a4a04bc19a82f7007e29bc1368db90ae615e45388a6d0c4a166a02ec341001609942e685c10c0617fc02e8237016e066417b80950262018c111821f0b36097420f818b2212426c16781a1025632fc1578ce6831709943028603092a0fcc09581fd1fcd04c6302800b04ca0d0402e823703320bdc04a91030262180c0d1821f04ba062a157c2492309068e157805c82630bdc0bb8265215217242e08063040e088c10f8541034604c424ac60304be17fc6ad8cbf148246121d0c1a903bd06661a082651a2e34d464c8335033200fc03182f5844634ca0cccc9916ea18142fe85ff02ce1e645ef40b7846e002c1a0805d02ee099430180b705ee025417a8223043e09740cc84cf092a0e82267c3f70806371a24ac6050c06021488483eb02ca0d3406f83748743002c1328341046e02dc17b86050bfa180c2ff83f107421f143e383a30f850e8600582650682017417a821f0446081c11b80b705ee05dc85483a103fa04ac6ed41998c0609742e08207215217248818541034606641d0cddb0263244409842f580160d0402e8265046e02dc157c2f7012a018a05bc6030b3a17f42ff8d171a6a2dd464c8d29066a161c5748acf016e29c211bc26d001504c60988237193a02745e94237814e026c5f141a38bfe01643e090b71a850666302818b8b82172c88481652136044c23a4131812e19243b38641026232746658be3029600d412680728263290480b40958c0a17f430185ff008200fc88280451afe0fcc42588510746212202ec26500122e7c13686c2801717f42e685c10c06002c63c8c8118ee017404a8fe5026232342ce82cd067a08da098cc770bfa3f946418009171631c402b806b18f2062c420817b021230da04ac05d001632040358c791912025430a8c8c812b32240048b8b18ee31c463c85cd0b82172c04a833d059a1b8c19882b9099a285c27c810908e502566448c79012a31c402b8c77190604c40c5c64d0eb21a04638805718f2435415c907305e901760058c7100ae32040358c7918ee44f42ff834118da05c419a80a70316068c05a8c8d0806025c32487670d3e01748359163048e15c4122819920ed068e63c8c71227a17342e081a307fe0e9463f868f0ab9068e053817100ae01ac04b864d0eb21b440d180a702e2015c04b864f0e861b1432487670d3e0cd48b190af055e0bd61348c72855f322c0048b8b227a17fc119824b064629c45e781e90ca229b20d1c5850b06322c290853521ba31fa0c5c00b18ee31b40538c79066a05c41a08c7100ae320403585cd0b8217fc64490cf012e192432687670eb21a7c34082cd21aa0ae48b189fd099e161429385210b06323202ec0091716082463790c91915002e00485fd0c06019c0058ba31aca33cc69d805700ba06040c582af1fca361c2ce82f50346210217acd7719e617242e08175189a11a42a58d63231e14a40948814855f00245d18cf30b7217f42e685c11ade124c6b982cd2192043c66782af183a0aa428d8994831733cc69d805700122e8c03383a1041e062c0ba8494831717f426c84db0302361c05583f700122e8c42086490c9a1d9c3ac86f70da2062c80b84170322091c1e082f4874334ec6798d7b1ade0cf41d0861f0b9a17041668493080233cc03385fd033e149447e8a45159e0b7c5a3452599e6083c02b8009174617f42c285830a4241dc13e8a150a370af424ac10918990e866b78d7b00122e8c02b80671ad204c40d1c64d0eb219740848c4d01660af4078405d801633cc69d80571aca019c650816d014e01746bb903d012e19243b386730d3e0cdc10782870b0a161c6b483a1084103ce2f78fd680bb34ec65080a702da0d04679805700ce0cdc10784951ade017404b83ff1ac603cc0cf861e81e7015c0d1858501e5017605386490ece1a7c143805d0c3d125603385fd0bfe1004249906b14ce2b34119861e81e7029c0b68009174617f426c846909b6313405980f30cb21d9c339869f03120a0c0a3814b048e0bd68848be6834705b402b85830a4211a40f68c4d0d0a02cc389866101e5017632687590d0219243b38673014e05b42fe805d0a35062e1fb85850b0635cc29085351b15017602b858504f6160c29089368017019c00485fd02ee002c0c584951fca01745d78cff1a8e36e46d6805707fa02ac04b864d0eb219740848c571b1e452202ec00b0c0617f40c584951fca16742e685c1067a01740d182cd046f0cc411b85ff14e20c7c50f42378ae644b20d1c33d0c0617f47f2859d0b9a17042ff8cef16ee0b3415c81a322420c5c17a41e5862e1842095c5ff05ee19a202ec17700ce17fc6ad8d131b8e015c1fb80ab012e192c32687690eb21994346868102560174198820f03ca446c0f5412b80122f040bb80671a6a454c0cf8237048e092c602910902c2051c0958c348a4700242ff8b9b17660bdc2ad912e892b002c8d6833d001617342e087e5103a1d546858b7d059a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3e31884e48d0b027401a824f0d091a36841863f00bd1a2e1e38621095d0b4e5b9849485970b2c2e382d28263007c098468580ca431211ac06504691a0602b90768cfb05bc833447188e211ca33dc0e11fe119de03491448ceb17fc80f40f182de03c2338c16f22cd19be0328da4801300247f54669872a404202fc05300bd14762ed851c83d7015c0f5407780ca01da11cc069047104b6033812c8267019c099407380ca01ca1d5c06b07550df602c837c83df015c0f741f380ae07ca0f6c05703d907c602b81f081ef015407b43a980d60ea21d6c06b075901d603280748557177c155444d8bba1132225c5dd089511262ee8448847b01a411e43af80d60eba223c5dd088d147e2ed851e8a2f176c28b45198bb61462332c7610ead198e3b0872e8cbf1d8436d465d8ec21c8a32cc76f0d2d195e3ac86b28ca31d9c8c4464f8ece1b82326c6cd0d95192e36686c08c931b3435646478d9a1a72321c6cd0ce118c638e871a8c531c7438646238e3a1c02310c71d0de5187e38e86de8c231c7433746058ea21ce2300c7510e6116d63a886f08aef1d4436e455d8ea21c92255c77b095515663bd87328a4f1dec39545258d921d1a291c7130e89146e3a186b4899f1d0c33b40198ed20062259c7690cf512c63bb8600895f1dd430044ad8ee61802255c7530b69006631080188363028402981b082ef0bdc0bb8322892b015c839445981660154852445780a23fca159c5e305650c2e2ff830a88a7178422944558bfa12b2228c5fd095d0e9e2fe84b0874b17f425543218bc21162188c5e108a90c362f084508613178422b42b18bc60ac215ac5e305690bd62ff8310859317fc18642c58bfe0c22157c5fd09650a462f1900c84f300245d7423b80122e9a11bc009174507963458238836325b402f41a58ea21a620d1c0a30cf906862b5825c830f43043464131804a078a095c4f9084103461089172816f136421984b0816b1c4c3634095841e025204bc175057a1e9204ac2131c75024e36486ea80bb19043b38662801700242e685c10c0617fc005812320ea0cf4167829100ba2ebc6b28d4718ae458419889fd0126099469282330256097c830825c812717342e0800b20ea0b3c19e85ff00ba315c8b08d471aca0cc40bd8009175e17f467f90db0362024c6569093028a05640568c23213233641128db6812701746a390db19fe0cf42e685c1001641d41678c5722c2359419885ff13fa1eec0bd805502460a4405380931a4a225412390b90af609a46dc4093a0e608cc049405d8016048c2e685c120ea0b3c14880950476002c02e909d012a2f9c8498159183a00cc091908d00aa34ec0048ba3028e01ac67982bd041e025c05a8d1b112a451c1128d72816b0274839824b0c8d025e04a800b001202dc5d1409580ba002c8498159213a048c2e685c120ea0b3c148833d0c06068c31183a507460254132825f012e02d4068821f14820aec095c5ff12560c5c49440d1801601740d180b78bfa17fc0a2801b00c502d60059075024617342e082cf05220254132826d0591025e301826504be01ac2ff8c49180e2f2c62283310066027412581a1127a0c8411a40958016048c2e685c120ea0b3c148833d00ba068c2fe909d0c0a180c2e580d1016e0fc47f2865e80bb002c09185cd0b8241d41678291067a04c4103805d194234ec1628337024642340b7805500d60a442fe85ff057a28544fe83a52172091c11988951a35017609882070016061c03581230b9a170483a82cf05220cf431183a500ba099410f80950c6205ec09185cd0b8241d41678291067a02b405d80b5012e324460683310576426204bc17b00aa0aec04b40b582f632746658c19057602d204ac06b20ea30e462481a5066a068202ec00b0b9a170483a82cf067a04c40c3809500b9025e2ff80a7066a41ac04b89fd0c9a08cc3ac8c150cba03c204ad07502460a4404a812b0c0a16e42fe85cd0bfe424c0a28021017605ac158807f03c506c615e820f117104c600581870262002a0c3c009030e2e8a0d3c065013a093c01a807280bb0d0483a85cd0b820b540358207024606c431183a5074e41d402e81a50bfa17fc0a280ad0176069c64a8c91181a0b0c0cd803903d600643148684834f17f42ff81450176424c0a3817b20ea01740d380a7066a42820d3c05d19de306466591570336409407841a5a0ea30e46248c3d02e2029c19a906b048e092444a8c44834701ac8498159028e427483a80090bfa2e7c5c48b6117022e1402a817b0066068c03986430ed2192c4208097176610047f28bba83470024123824b112a2e6a0d0c2650fa609b40d24187a0ea00245cf8c0117122e3c0bd833521022e14057800920ea2e2402a9093028e42140c340f1815e03c20ccc02300360dd205bc0b70c45062e0898472812b02543114143815e4262098c12b00c504be05d80268257010430285fd0bfe050a05ac333213102561d18095057602d205bc3a3016b07945084095988230e419982b91421017602a80571881002e005826500ba09b405a405d8016017404a805d001634ec1328d1b1aca180c1368d770ab602dc667825d0492085444f40b78012431c5d1405d816e0bdc02e800b04ca17342e085ff025e0cf408482cf04da06840c5812b0262315a0c5c5ff18d20cc415d89fc826345840d3412f80ba) (q (ReplayFast.packedGroup 6 0x3a726bfc14f02923a526bdc5e70c2d35de2b5807f07e91b3e1a58c070d9e0ea26b9c34b075135be0ba906e9adb35b46fa8ddd029637ca6b6cd6d1bc605347054d6d829e05246f04d69838a147a6b2c5670769358e28385169ab712e44a040f581ea07ca347c61b0d1e1e0a6abc4bb0c1902c614d830a80bb027c0bc814d09261b6c02e80b0825b066c0f640b18162053409644a5894a0512374c3ab0afe148c3744d5381023f7c0424d4f80aa05f484b4d4b82b602026a3c43506ba17526a1c5e31fed34fe24484fa9a7712b4302855e9a6b18143854d3384020b32697c5ff0c1934b621585f70ba934a621783729a4b0d9c691c5090a2d347e07f85f71a2d346e26084fe9a2f10cc1d28b6f08f1344e1b285169a1f133468785af0b56157c83c86169a1f13345d38ce69a1711f41b38a66888716bc221851c9a07182c0b3816519ff011c0424cfb8c421c9a67bc07119e712b42da83cc99df17dc2374ceb8ae614245b4855e99cf133424b4ce18ad601fc12f4cd9838209cc12a4ccf80960222665c65d0e99331e8048b8e998713cc20e4cbf821e0d0a65dc55b1e8532862ee828f194132de77482bd1e4d32d61b4900a996310442c44cad881e1392654c1c5055532967e5861899430c7c0da4c9d8b5e0ad4063844a99330da428b4c958372402a648c623088d32362ec862f0eba4132645c4c707e132261b384469907049c61ecc3d09613206063816898ff12f4242896c98fb12c4321815498ef10942244c738a1208cc638c3a30ac931be015805e98db17bc88c4c69895a18cc2c44c638c0a1af262fc74f0959316e256855d0a2d315e302856098ab22442b04c518ade31364c18618989312b4319858c988b142428c4c418bd6410a61ec64b0e1d30e62668498986f10cc1d34c35831e0cfa616c6650efd309e31984ac9847109460ec8cb0ee130663fb8446982b280c1b0900a91cf23cc1b288e6982703fc215830d1fce11d2606c5790c5e1df45fa41b584661b820d9c1b3036a1752604c069212d0ebe1ff834b06fa1b3c1d74c0788060d2c294837c980b0ed41dd8c0189722de25fec06b080219425fcc0e105692fd62f6861897e32fc472082131e812fc6107821b1c55224e449875a97db0d9c8054be7886624325f1c5090a392f7e2c58bdb8c661d8a5ebc39507223bf2039d14b00e52f4e02a908a979f01440134bcb833a09348744bc18a2217d42ea418784fe061c8744239833a092411c4bbb8b0e0a1a5dbc16f21a52ece2b08baf86262eae11882c4974f18a43c1870b0c0a15cc2af8ba38b52185a5cfc2330ae63d925cdc32505360b125cbc4c700fe05aa5c9c2bb1ddd2e3e28385188a4f141c2ba85190a5a149c38f4b8b8efa141c3908518971318c43c14b8581ba0ac240ec4c510392e0607282b096fb12f43064b7b897a0c325bcc43308a92dde05d813c96eb15cc30c4b71885a0c325b7c35507012dae2ee84ac96d3145c5b0c65d0e6d2cfe2ee8b3e9687177423e8b3f8fee113259ec1b9203124ae027837286f324ac1e5436f86de007c1bc4acf84ee2b2e20a8aaf895a18cc2c74a9f87ae0d3c1b847f78c4612ba3bdc77b0fed2a3e2da83c8951713342734a89896e10b42294a878eba40da53cc1b9056929de09c8a71852a0c3a533c6fb0e42145c2d7844694c710b41844a45862e0bf2520c5fd0c19289614a82b2911301fc4444a0d852a0ac22b1c76b0ab2158a167c5f7059d280e215831093ff3f4c12949fd895a2626302856492db10ac229496b85260aca4a2c5590d29250e2fb80ff059d1dee2ec88910ef525062f1860c927f11ec27d493d8ae6158a49bc4bb121924ae2ac86ec92530d8418649118bee03fc2438472921b04e422a48fd899a126a47cc425119f1c24465c6fd0891228632184b0913b1d742fd489583a61c4a448c5590ed522260b583f50302102c2754859885a0e92425c5b70c1921260c0913e908f16f4306484181d20aca40ec0df08a5205606781548feb191c12947eb88220f223f2c2ff0cdb25a433647d38ed60a344b482fe8f8f103c1e447c5852a0b123e1c28d05fd1f0603580690eed1e9607482b48f3f1d7c39b4799830a054a3bdc06b00d21fac3fa87778a1215923bac42509391dce02b86d521e6420c87d800f03d91dbe25c83a68ed3012c0414767876e0eec1a78ff881e3029404c80a31d7100ce019805501361d9c07890710c811d9e0a780728ec3178c0f04323a12e02d41914759898205aa3abc03f01051d5605f813c8ea715ac1f94751894a3f223a3c0c1052a04f23a2c33502e206c23a1c433096a135c1d2473988c20482399c1dd03be0a5c1584731827a050406183a48e5f130c827472b86b20d5c2ea4725858602bc07a84948e47084c24a471d88560c3238dc6650e12125a389c29320311c4614788a08e1b1aa41554701a29601d237bc2bd09291bce27981968de3130c30646eb8ace1832371c02d00bd1b8644c82f888b30af422c86df926207c2361c6c309291b7614682f88db70f1403a46d18986114a366c5970c191b2e1a683708d9300941b946c7a00a078a059c175016618aa362c64d09611b0e341851b05d51b06804851c8d6b24c422c46b3a0e21162356c34d06e907960348249033a07921a9c353004d1a961a983510ba9096612c860c8d3b18ec02f46999306185a34bc02b0361) (ReplayFast.packedGroup 6 0x2f9e17488b2977727ec4fc8891912224f23cfc9bf137626dc81b85090f3e1592374c4030dd12a3e2ff8d52812f084c04b490d8bda36e23fdc0ab17751fae2438c128dcf029c373472582f61c92092c0a302491f662058d928c5b00d431647d180ae371a3d3c5731a1d1e8e2f08d2c8db7027c36d47a1814e458a3c6c4b720dd1dee1fb8f268ddb131c6bb469b863240d2337c4bb17cd180e04c866e83133dac7b483871c6900063d080010312019403580691d663b2413382691d7e185476645938a9a0e020c4d0610fd61f641de87d1031215b21bcc3b7076a10b41a7830884570edc1da802506b624341224189a0c21f642ef806b00ca0624115840b0fb508ae00090610fb20ef403280691d6a0ed41a783551d5e0e0c7584189a0c21fac34d87d9077a182c303860300d601940348265128a08ac20585930d9a0f241da86ed06aa0622115d0610fd61a6c115826900d601a42cf86250ef62a3c048422ba0c21f641de822b20c21fac3e880010d361f641de806503c609a41da859f06aa0de43c68ea71d460e2c6f2478d8f4e3c5a1bcc5df00d601a47a3422b804a0ed20c4c5450ab21dec048c50f0ac9000683087eb0f4238ec000408b8b5e1272000c69b0ff61f641de856d0fb2182c3038603077a0214024803f010e051c2ef808b00020244033806b00ca01a41158f6d1e223cb4719815b0f4e3c6402f863d099e062427087da84570ef40428047009200fc00e808704ca091413382690f461e9c78b83790d9a08aa1bcc3bd010e021401f8049008e1e8c887859f06f20c242e9878d06151e8e0a3806700d63c2c7978e191db63ca479a815b0422404c78a437980d6019403487a71e2e15343bd850f0f460de42b24e3ba0c21fac3ec83bd0fa2375e0428945803e0ed23fac60b0fdb04e43eec4550ba60c3a3d1c7a306c61f723d1c1c50f451e9e0e181bf0f4d1f463fd869b8fb201ac03280690d351eae03380690f851e863f590610fb201ac03280690f421a6e3d5869b0fd91e8683087eb0bbe01940348e8d0f421f440dc84b10fea41723e8c06900d63cb40328eb30bbe1f6482f83bd128a022402387d0928b01ac03480671e220194759815d0fa30aa476f478d82ba0c143c647a1a0c2177c3ec87eb20be09947469089077a01ac03289450f42077471d8eca8f4301940358ea51bae3adc1048f171c7609a42cf8267198601ac0328ebf1d6e3a7c1a083350fa21e8271dc06500d615342c8877b0af23b324a2c2650fb20ef4033806b010e021401f8049008e099c3c68f0f1e1638ec8458f168f1b051c035806500d2056c76e8e3b21161e543c68f171289422e2ef806b00d208ac7a3c54d1d2a1dea78bc795038a1e3271dce3b1c3208447974e3b8412083471d4edd9e523d1c76e8f3d1e2e388c10b90129d1b41843f585df0fb2417c1de806700ca01a41da83b7004a007c1ae8355094e3a340428e8e9d2b143c4fe4e8d80ce0194132824504ce09a4042830b1d323a5474685c70a52152c3bd50898bbe1f6482f83bd0ad9417e2b4905f0fdd41763ec806b00ca1fec82e87a68ff71f6403580650ad241743f747ab8ff615a43d55081862640d23d1c3690f451fae83087d900d6019484087eaa10b122c27d47d1838a1f42840c5b520ff177c256507d891241de0ca84fca0eb0714129469b838a094c82d869aa0e7064c68d506f82723faa547c5df11211f6e54784ac8fb31f6c2ef87d90ace1fbc3f6889100d601a449e494584a625143e0506785360b32831c1c30a311f6e83185df0fb615ac82f87aa8fb7177c82f87daa0c7177c0328069038a27fa830c7b30f6a176c82fc8910f8141763e0873b20b718841b283caa0a7141c689504f838219741b2851ea09b1424689503d8042006c0f050258352081280fc2bd20191a362e88546811f0af410980af005a407c843808f0d1a07c280fc2130dbd404e0168744a0230a54185500d8336082c0f55005833e07ca6e8c36917c536a625e84529b270e2c6e846699b2639943348e689b2736a46c94fff85d223aa7fbc5f708d20b42039c02b00e53fce28f84a59996162a061c0c309493fc60cd81ea90332064410836910353fae21684549fa7144c0134fcd8bce3f3430b4f4388fe410a793c349077e0ea2408c535070101ce04c807300bd0286050805e9007129c26c48019002200c40881c31041200e0df81c110612006400880b038a200a6cfc4c11b3d3c2601680a300bd3bbe2f985409dd3012c0404eb985163f5a755c52903d93a76263816a9cbf130c1844e41884a111a715c71709d5366e0cd8d9a9c1719fc0f64df5a07213aa6f9c4a7027d378e2de85b708f113d627a860c9bc305bc0538bd29bb743a43498c089baf01940358eaa9bab05f43154dd19f4e0e447da4dc780d2067c00c405d807601726e0c4c308560c226dec3831c0919c616186708c5b093c03b44178c5a105a6dcc5750a5536de2e184789b6715d418c8bf49b63028c108865117a618dc001805e9b5b36641c88d789b530e341c58fba9b4b067c3404c138bee304a6d0c24f202d005600a837c9b3f15a43064d9b84121a026cbc5e106e90f0e72f83c31bd9364e7da83951f6d1b4e36990f3201e43ec006862a9b1f173c2e184749b17178c7ef45498d2219fa2a2c5490b8615126c3c4c312d9360e738816f1cd935fe6bf8f09029a))) (q (ReplayFast.packedGroup 6 0x17dc28285070a96221a35fc231073e1afc2ef8a810fee2a623e1c36708951afe09387c30d7e18a43ba8eb69017076c120849d04622a342ef876b12d21b741898317067a2b32048c5df04d2099480d8231073e2a4c6dc90eb101629fc43581270f861af43028091163e15142a688f290172a4c1cf82310bbe36e4875826904ca406c21288cf109e0a34548887f0a8a153440582e711092a4628785ed1e69233e1cf82310bbe36e4067902b04d20e7c54e88cf22462a42875cb3b05ca34b45644c13841614b2549c231073e304c5498a8110da049c3e186bf0c5223f458c8ee1897e34fe20c8d3e9527304c1348231073e2a4c446859d08322f9c43c4a93873e033c8158a990b3a10641e783bb1526008c00f84cd06ce03b4770502b824e1dd481587c2a1d3188c3934c13968a0b946968acc893b09040ed89a68117022c2d285a70aca34d424e408b8ed627f4382808a934f08c41cf8dc70bba1dac38290e91b72304c4d389dd024e20c2874c9ab13be20cc09387748b9f173c2e1846ea1cb15d482c50e3817e04fa870c3191339437e1728abea1bb16cc22450db85ae298286bc2df132d232e4fe88cb0ee14356244846ea1a710948468448a19f343c23d846e919716bc46550cb88fe343a862d0af1689233e850842508fe233a4c4c989214143061728adea17306140ab50b78c46112a859c50718b51fde1b380cf084a1fdc22550af9fb24282295c3850a5542ae3a58588a15314248314b27964e2cb2852c18509d12c9e2ba8b26a147428c17182d71189428e47182d9143d2ca62b98579165142862128ce697cf1094673847f17cd427621b85d4a1370b844cb50298a12427428b502386ce299c3ae4be78bce2f9a7f0c05106e93c665a984cd16893c5e0c2903a9d9b0b8c17289129d930eec011813e9d630b945604ea385c223825f3d0290bf52a9632e8d24948b10643b349898a12262438541db876212e40ed807f0e2a4264696823f024604dc3cf87d3954a177c118839f0fa62912552c07f0462098c0d5802703aa01445f386ed08162a925f3c5df0fa52a962ef8aa514de3b344684a458bbe36e44488a9a913311fc226479f876212e403f879f047f05a422a843b047d1e7e69687152132048c3cf488997ce27e23cfc2310f3e3cb4118839f1ed51e7e4ea89bb0bba2264522423f847e1e7c01346c58d8a0ce23cfc04d04c51c5603f83b104620e7c84c879f024604dc38a909b004e099c13181d5067a22246e385df1b723b24758488993aa2b0417188f48f3f12e47f047158762426403f84b90bfa08c41cf8123026e426c013826704c6013402886ed08320cf430687151112428238ac7150f3e26ac75189ec911317746dc8f190f861afc31888891e2d3c6653582e515391c56376840b172e06048118f190f861c54444c47d1111408e5498aa708fa179c2fd902309d51e7e4da847d0f3d42862ee8c12a13b2d842b2509b8356098a84cc4b902723f867f084549e6b3cd40485091a0c22c927b5cdb91ed6158a847c84708a9076e0ed9088a11b188c3b29036a1172144370c28d0dc1422625c84550b7a2902837c57320b141861728abca0bf177c0678c1ca0bb2b8416b8a569aef0b946bb501395d63db616b8a5e9ed715cc4f74f698c0a1e0430c4f4785be26620edc7e503b53a3676e8ac090a70b945af47e58fca09047468e330bfa12e41cf823102463c9c133826910a6183275bc5df1ed13ace44780cf1661214e2ef8eb31b723adc7a380cf10a53ace2ef8eb31e8e033c7b4c7d315013d1e6158c1b0c2a30ca79ac6650e6d3cbe0ca84fe8fcb048c118839f048234b43f24f2d8bb217744ec4f298aea2fd23f2cdc70bba1f92793c4191aa53c665a982e515ad3c467888f17969a3c561728ad29e23177c6dc4f0f85b62922785cb5305b6292a5dbc055176d3b7e0c28df49dbb0b94597471592d21c52609c4b1095a192c3028c1291e723cc1738b249db70b9c4704ecd84f62aba765c36717c53b2617188f29d7f033c4464eb78fa6213a759c7d310a12eee0c2815083b7076c25484b9076217f41208e8d1776212c74fce8d0eaa3a7c2104eb18bbe1f4c5324ea785b620fa752c2db14313a7e23c8263035607842c98e9e9d470c5c1b38d5c9d3f09a42cd4e8d803604f271dc2db147138ce05d80ec9c330b6c4214de5830a2bb2608c9bd133e0b7c4fd4bbb83b612e41fa83b106e91f96256876b0c0a25a46098a451375076e25c83b104ae0f4c03e87e5024617f4118839f048e18342eb82411776076c3e98a7c83b7048c2eb82311a5a076c06787d31099076e133826904ca2ddc0cb8c331822303c6158c251836305c605840900ae05fc055833503b534b6133833c9777278c6dc89e48fcb01b45dd8d2d0fc924f68a186188fcb08c41cf87e51b8d214e2ef876b0fa6156449e8a828fcb177c133812304620e7c19e87e51aa612c442987d30c861e6453247e5950221b4560828d0fca1e626e3c9d113aa364e2ed8db89a5b04ec6964bbb8bba01b40918231073e2eec6c9813b1b8d214e3e9876b10a6156449e4dc798fa1f4c428884f1b7314244fe4d939a5a04f263ec5dd019e31f26bbc2db1439354e134859c9a5b090c0134c138aca16c428482ff134d2eee1348bba948b29144d54bbb8b3a1774118839f18262eec687c62f150d304e2ee847f1775) (q (ReplayFast.packedGroup 6 0xc8c03e82651d92212c432c833104b20944328881038a32d2425c231073e212c44c84a3097642dc6c98ea690270b6c40948998bba34bc2de85b70b76115409c8d931d2a158c59b887e909708c442584bb2051212e69785bd08aa04e48144323909201f48c189451bae08c40a380ed0646212c44c85dd11953c464ad8a2d038a2d26145870c913308c41cf889895f70a2c1554899819e17746dc84af13fa188c2d7844b0892226425a836315f522666978981160a01c45e2484b873e46142ee839f1b7227c2191c26504623b241cf884b1e22033c2ee8dd71d920e7c5a48323096a128c7b5836905b642dc44c8a4aa16f0a6c192830a9ed7177488d8d0e98570c9460dc5f520cd0c8e19782f31a5e16f46108c2b178a11542588059080a019409183050c86054460d82db02e6026c1914b4992fa2c0c03884b1095e3a1c5e286430c4234bc0ab83c9096a13845a44f11819e08c42ee84af13fa188c2d784810891212e8c285dd0ac627f46dc856f0a0a443488e484980fa375c13282311d920e7c4248f110bba212c4468b0b16ba12ec09c816906d2115406384af084642da425cdb913fa158c44285050a1e15bc25d813910962d62788c84904ca08c4764839f1e223dac337885e9ed717746dc89fd0ac62174282850f0ade12ec09c884b15b53c46424826504620b94764839f16c219bc4194b618bba158c4fe8db90ade1414418911d097604e4425c54b0b8a1152424c07d04620e7c4258849156e2bac4df8ae112aa254e28483690eee07145b0851c909301f44259183128a051c07685dd04620e7c74c88491197262c58589ff16b92126118839f12a6212425a8f109093033c118839f0bba36e45a68f6b1092232a7b5c981160a12c4038864302ad254e0c284db073e08c42ee8db9019e051c6eb81971ce226040388b04909701f4118884b073e45742ee8f6b2312254c5598add13ff071403889fea31317741cf8db91e22253c55884b5230f01c48af8b78909701f4172839f1d9208c48ae85dd04ca17fc8c28db913c612d442551858bba4602425cdb90ac627f488e856f0a0a212c2a5518380460ed28c0c92513da27241b4807122ff12bc31083caa2fb0b944e0517991e63d1e4ec8d3b9a762b12479cf4711e545ce39387290c92188c8b0d16105551fbe17287eea2db0b5c527407d80fa3a5c120916ca2e30b9c46e516f8902343a4d3c2e5134d45b61da825f003e020a8b4c25d22cf097c8b2c0490105458e321830f02461e64036825ea2c316cc225515f824631f244cc4af0c4622628aec47f0bba343a8adc51722b33f5481b51578c4611328aac3cb0372454e0368260a29b17d407f8478a293299c54351478af203e2746ce8d13a9451655b914185ae28ba453c2e1114d3b6e1728edaa27f0b8c477513982462de289bc2e510ad44d617388d691530ba4454443b887604ec22a512f8cba344a896c2db107144a688f8618a24315e45fa911f86260cf288ec9ed1d2a27aa88dcb0b08fe2bf288ac2e515652bee582847f15f5444e1728ab0a1332b741728b5ca113103c6fa5029905620c41b490289ed726dc6dc89ba978317fc14d8bc09d930d541da4e9f8ba60c2a74cc9f11b2627e274bc4bb1d2304e422a85bd1a5d354e16b82e5147934ee16b8a3c934f0b8c48247ef85ae21123f2c2d7148d1f7e45b82dd13411e7e048879f07b2097a3e9cd0f15891f26091849a8f6b27344d88993139e2764266831913091e7e048879f061e16fc697479f80fa3b223c3c2e3101d1c56266911884b317fc12e825f07b209641dd85bf004604fc187407d812212e43ee813b076201f2336c509216101f603e825d04be06b41e982c5047f09bc2ce41db9a1e26fa03ec02700fa097a09bc5ff0c1a16fc19382c481f3142469d4091826e024403f81db00ce0194120826901f2099c0a28e911d32185474b4137812201fc26381db00ce0ec438a90991a5a1e7c11f81370fa50246120878703b619b4118839f01221fbc4d340918f0e076c120866d04620e7c04890888f0f1f940ed8067048201946a983d309720ec42fe860d0b7a16dc74f8bcc8cdb019c03287b50f0e1f7c3e488150cda1eaa6a9c1db04620e7c6a991131ed61fbe2ef8db911221fba889c06700ca1ed43c38c7d0fbd42266c987b28fcb1f94844510f89860f3c186842f085a0eea886c5f30a95441e2f08d2ea20b06e4155510385b60b9c462510185ce230a87ecea520b93b367668aea825f0c34229834f025d43e656982df149143de16d8a54a1eb1cdc32e8d22925311ec4944f6b9ed6364c2ec89f0893b17642ed89f083b7076c80d849d098e01fc12080f9028a05a40b390eb8206044423b50d795da0b8c48a508b85d222aa815c01f03c13d1e17282db14253a961728ea49e6b2b7c16f8a549d6f0b6c50a4acd820611da54cc435004d2a4e22684470552110a548c1230ee92a3616f89b8950317bc18c861893132764479c9b105be264a467cf47136d220e86b89b490a30b7c4ca484f86c2348a3fbc9f1131227a235fc1fd0a89184e2d485fa893b076c1208231073e127404886130fee1afa405c5f308dd1fde2ef8db911222c8c441902b15351afe2ef8231073e36e44488b388c27076c120849d04d2099480d8231073e202c35f886d084a214414685df1102422c18f876b10861c1424b86131fae) (ReplayFast.packedGroup 6 0x2572377cf6b12b9166603e85690ace08ac2b1806f0c16181c21d8599095224d416d89808b332604172894e80df00042b4839f0fea1424412836900de1664411406f86d215a430582f3073e033c377806f06d2177407c84ad1b7212bc2bc855d0c461ea46e8844b037a2f2c21384290ff120962ee85670ad2451c4ac47f58bba15a4424897a8ac701f42b4856704560e7c2b187f513fe159c89b89ca8feb271c41880710bba2bc22cccb691d6112a62fa85ff216e2e6c254894503662f04013456380fa15a42b3892312a6246a115c60b04561fd2191c2e5108901f62b18323097201f4412841909f611ec1cf85991756371c74b81c51d9645fc5604ecb88320e7c2848c450e3e15642af856f0b393a5e20c917f1579371e20c917f12912eae20c917f136116665d58edd1d960b9459281c50a12311438f85591d62157c595856f0b32153417188f6975724744ea89d113b2168481b875d0e421cd46228eb10382274c2a688aa904b01f42b18e971756177c6e3912d227220945975139a272464456051398bbe423c58bc483162d44b62ef912d1a1e2cba896c5df104a44762ef8d0e9b8f259c8968d0e97570e7c03e83230ac612e474b89b11a5e371c2df8baa9d2f447474b512d92ce257e241895ea23b3b7476585df05ca2092765c2e512cd3a5e4e789d91e5a3a462418d0e98330a6c5a4c5f505a1217e2ee8c188ac7158c5a48323097201f442f8e911119217e25c8e910972217c41a90cf104d217e748888490bb1774256855d1d95158e5a483230972158c42e8e9708323a44172917f10bd3a5e25c8e910bba432c43c485d9d2e158c5a4832309722264748885d1a5e44747534e9785ca158e5a48323097217fc74b856310653a5e5a48323097244b420c84fb08f6426474b512d897217fc2b18e97105e11fc84cd1591a493a5e74b88309a7f2e6c192906696930c8c03e915f2132033c2ee91371a7e2d744c581c51692297a69fc4b91a7e44b45754d3f897234fc06785dd16a6061425886432272054286ed0dd0555464e2fb80ff08e545fe8bf8d2ea3130d9c226517f8b7e1674193917ea1330c8c8af85dd213222048c4905d23230c9c19e518f883213fa8c4c899231146360e28ecaa313033c2ee91890962190c57090b7064a2db60918b6d02a1462625c80cf0bba0e7c25884ad0c8618141718eb112162d648c4854d231710642d05189969a44e45dd50998646457c2ee90991102033c2ee84b91d4a34bc2de84552307048c2588643207e054284cc5dd11020a6c1cf832322be12e48969098927f106449f50998bba0b9425682e70c0a237c758909915b5457e8af9181a26e27e28afc89922bd45fe13482c497570c9c5d5516f883213ea8afc9f1226f17748b7512f8af227d288ecb9b064a4472833c26520cd44b65cd83251a5e447613285b720cd446e23d8d0ea13303fc435c1fd0bee0b4240dc3cb19f6147240cc07121311fb62ae8d228deb0b7c4db432386461fb403e86f5103220b440d886b10da44562ef908ea0c314240e28518903301f437a881912c62bd403889d5073e2c842ef905ba0b612ba40cc6f5064601f440c89d90bbe259c412d08f164920662ec8819104a20ac5cd908f20530b6c51a482b8bb2423c830482585ca25245cd82db125d20662ec89c113a21424409d12f0ee11bd619187ed00fa1bd4415882500fa0c8c3f686f510560e7c409882b073e206488d89ff1109208614580f290331774410881916c1204e3f688131d2a2e6c89689ff1d4d3a5689b89ff102f0b9442e48138fda0b9440b8b9b102520ae419882b12a620c24ffc3690bba12bc3b88db90c4219741e5824d1ba11fb625d87ec8deb01f419186f51d2a3b241cf90290bba0e7c4c589ff161542662ee836922fd40a606785dd12b640a403884af0c420b6c1e5836914a62e6c84c502996063c445cd911492b7033c2ee895b12fa0da425782db0c4624e4226844b08f6108c6774e958bba0e7c8c049ff80e22bc2424c4ad0c0a3ac237ac849064601f44ff46ef819e0f2c37786f50dfa190c22588150846048c22a49ff8bba0e7c25786211d2a40a488d807113fd446e2ee908f160940a64ae895313013a562ee84af0c4212c432180cf073e0b6c81484b509460b24187831305363a548678a291492261403883c909c2055a74ac5dd1d2940a616d9029219e446c5cd8a290fba01c48af511ba19e461c88950cf8bba423e0e2866ca053177416d902917363a5649a8e95125940a62ee8f6b05ca3a544a74f6b85ca251a758c50f0af2157a74ac36916c3142462d4849909201f42ee839f095e18844f889cb124e0da459bc07107952bc6257862113ff0d8c1e54849909212d444c85dd2196278a424cec91091254e1b485090bba316a465c65d0a2d22662ee8881954a1dc2424cd2f0b7a16dc2ee90ce8ac704e4847432380fa375c19185631092220443684bb0272059c597818f1d612206118839f1d2e364c435484984620e7c4e089d513a214243bb912f0e6d158e191807d046222042ef88490bbe09941188ec9073e158a440c39f04620c8c6e3484992c62bd44ff8b208ac7364c578896100e23a542b184b1095e2c7c2b786470c42151412983cb0a9a06fc473432380fa09941188ec9073e0c8c74b884910ca3a5c5b08867110a254c413484b8cba3742424c8491d2e)))) (q (q (ReplayFast.packedGroup 6 0x25c41cf87b512f22bfc40dc1c500e20d9440d47b5885a12dc22a81230f69273616b893a84b301bc3c687c9085a12dc22a81db12e2177c4c089cd104a2b843c688850bbe10b425b8455024609645a649cd95c22214091812f160a24ac5a6497182460e7c24e892712e2209441a89f1137e12744f48771095e3a640c2865d0c2205440a980c7049a0c241b08be292e320d44df8123025e272c4f4892b80e212bc30887988ff317cc2ea41db80de076c49582e512e2176425b842d0ff126262ec8d0e92e312dc4b1882515a5258e2ec8e90925701bc494c42d096e206443fc30d1512213e1a7892a9033176488d4155895e01c4308862102a9076e2ec806f085a12dc3c681db10621fe628487710ebe19742f385fb1252145a0edc7c900de10b425b84550ff220640ed88251369076e2ec848303b520662ec84b70ee21d7c32e881910fe12dc2168971109e0c3243fc9e3104b106484248198bb212bc308842d096e115409188248ff31764091839f025e12bc308862110321fe4412cbbb018e446c22947f9935e1fe448c412f876a009400f848b025d206649089c50ff301c40aac3cb02aa1f4e1b080c706111f262b4806f096e441a3dac5df04b312bc3088bbb018e121c2294091818e2a2203ec4b7085a0144026830880df01f404888250ace27542ef806f16260e7c59782590f6a1fe458c84af0c5223f409190b71c751ed603e80911d190966037825910491afe2bc8eb120f22fd2048d19101210ee62b3859c84b3159c49f824104b10bd62b4859c81231afc037881900fa0bd41dc80910f6a12fc27d847b0bbe1f4a3dacaab0a12177c4094091877201bc35f881905ea1ed41db85df00fa12b4048855d20c2259a3dac2e505e902462b380908d7f01f417a806f073e0ee428487b515722b1455d84cd15ea2afc3e4856f0d7d1f262af90791af51afe03e806f20360b6c1738a1311b2153435f47b58bbe406c1cf82e5162a2c742668af5095e1dac59586291f96339c34d8423229a28f21dcc07d21220bd603e89d100de0bd440c83b90ace12fc27f887f12c50ee6284807d00de0bd440c89d91e5a0e7c1dc89c106b6451c4e989891782182427d847b06ca456a17ac07d139e01bc4e684cd13b2179c796839f13a244646dc87b5095e0c4c118829b0c521f2417a487f8ad221fa57aceb120f220aa578c36707912516648872680fb01bc03e8567076d08ae0e2900a80fb01f4115894500de206489b891b11192516115806f073e2bc489b894516a52bc65a2915d16652a461b4885e948b11f4644497d8bfe3f7a3fcc81920e61fe24bdc827211e22123cfd08f12a908ae3cf822b00de209425f841909fe258e1dd8767003e2a3c6a5892d8b7e19d248dc1911a351e7e115806f076e1064048c0910f3e1bb403f834f1fc20982415c5790bda185a307c42510bd08ae2ee806f073e246c115892d226e20ac2848963084a3f6485084970eea048c85b80f90ed6293c307828b0955258e2ee908f12dd256e16d893292b30da45334957864a252e0fe8c1a925b17741cf894b13e227844f487f70a12109485084cd04621c243148b9b0f06268481a85ef062624b4332494b91320e7c4ee8be713c51fb645882e113310f263f686ff088d08ae48d806f073e0f244a5822b12ae2514867894c92af17748578ad2845710942ee82e51056142407c8d930ed608c438284970eea183c115494b92ae252c8678ac892af0e7c2ee82e512de423c41543c992ae17741e490af13d10f2621285dd0bce25144f1850913fa1dac7eb82310e0a0a241e449578bba276c86589e0928b1774857493f84823382496c2890589246e03783b710ff1e7c0488ce0903310641db407d80fa01bc43f9181019e17741cf913713162d745a28819084a1dc48628b0b0dfa2d4c22484bf127d21fe03781470f3e0eda436c1230591219623f8a4880fb44dc412807d019e17740378865097e106427d847b110217746118b3a90cb1774440839f105520b64b790a112f120ae2ee8b4d215e2cea412c06f076d208e17288de8ff30eec00f8081148901f644c807c8fbb0d9c24091488f5312fc8b743c995220c3a115cfd702460a24187407d80de0edc2ee839f0ed61c144ee90a11dc2278a037c06f00fa159c2b4860b073e08ac3d487f915ea21b44b18071164207142ef84ad095e06942da861104a60f24118840b0fba048c0a9818109fe2c643cc834315811fe63fc87a900fa01bc59291150ad2259a3fcc7a900de01f42ef860b0876159c2b486070ff2423c30385690ace182c21d87f90a12177c40989568ff3177c1cf89610ed61564758882b163e12a481447a980fa15a42b3822b00de24744e0882d00e227442ed856713820e7c82d456384621dda037c07d0ace3b242b4839f045601bc43285670ad2182c2ee8563230a033c3d481c50feb12b43b8855d204e0aac2d885188f53256c4c54563960627b48c3897c80df0e7c03787a913fe01f42b4856704561fd42b1806f0c16181c442839f0bba12b43028eb110fe10ec74a84a91d4d1fd63d4856300de01f42b3860b00e231f4091845506b60ed23d4c56300de01f42b3860b0c0e433c2ee843b073e12b43028eb1160a0b6c5808a290952444a377c0cf22e62f8a2ccd1570e4d01be2cc895300fa15a42b3822b0ac601bc305860708761bbc254892d05b6) (q (ReplayFast.packedGroup 6 0x229c3cb90349e2b259c88d8f1513b141e62b9906120f2158278ad115165d3ade78a89e293670b944e8497192e227a2428c9b305ca21424d9ceb7136546664aa89cd124d3db67b689f8a1b7436c4fd5197a02627e28a0d141139546563f289e08c83193c320514986d2212c8a4844ca30f25643ae51858bb618bc3b5866d0e9615642c5824922b1457e16f8ac0a1eb43d48ac4ddb833e376a425c5db10953f562fd8fd5188943a62b3897c994b43a45f14749994a1d22624c5db189203e2252c27b094a311232cc5090efa1e0439086590e6a18cc5f182550abe457c2c6407b80f63a728abc4bb02720ec48ab5181899644628bfd117188945be8ac90790c3935a61b28d68a2db0e8c4ff5149818e06e41594ba3899a0b141878313024644642d5849890db13342ee862f10da1df45d14be7899a14242b9861d17ce185a7dfc27b0b1521b6266862f0ed61df438285590c3a229c2b0831310d931261cf82770bb612c4323825500da3efc256855d17c6156c1b091491891457e0368361073e45228aec5db16c11bae0e286ea9ed33da48acc5090ac1094e0e2825322b231128adc10308e9455e8ab82a2a2b3191c394515781b601ec0b4514d88fa0d9c720514988160fb28a3c4151a1642aa89cc47d07930d9c21283c898af12b42848c56a25b04e433a41e983d214b269ac7751a6a157a895c3670c1d212e425877095e311f45784fa98bb619b2762c3631f563ea41e08ec4a23b10441e34bdb97b6163a88dc2951709312613b8c48a20f09d42c550ff886a1752857d0af0ee141162668425052a11fc85787090efe229c822812306264042857c6fd215e1122865cfd91ed543163828498a15f031c158503386c6103c23e90331c814286788804b02d1424613b858aa10b09341e55067862630d2830c5730bde185a82dc62f0efa187281dc6010a5940a64c2833320753fa614d85f7061e09948254fc5884a0e8c23e8363081e111c1e385b50dfd3dae21284989e2302140b44ee1884a3f3a61cc5ab10bd229e2128c38914b229416f88a6914b2294174898e9dbb17ac2f48a369d9717bc30c4eb184ea2aba753c27504a13a6623e8a4e9d2f28f416c88f69d2b0b9c16d88ba9d230b6c45f4e8d82063fa271dc4831575386670c89e908fa276270cc4830902273a6e3c4811465322664482d705b2239245cc2e505ce0b6c45c4db985ca0b9c46c4d9384ee2aba6bdc2a3058934fe28785710ac1346e0fd854699df03a415847df8fbe26fa648c1350ce90a8e15082a3004d322646382e31441320611882c898471dac3828fce983715cc6bd47a787461e9a272c40f090613925d9c50f0af22ecc5fa4be78b560c4c2b0849910db08c4436477981be1de25e5c5f522552eae211830c96670c9461a4b138aea162257ec97105b60b9450b47c98ed61c142568605099a23f467381230b5e16ac2b2911904621f22443c29b16251ed62b9855f0b5218623c6c325173617dc83346eb8bbe1dc42569027034a0aac129806d190112a618980b0887735a46658fc4825f17d469f4091864a0cfa037cb3300de178425b8091085a11542ff86eb025d055623d8a88812301bc25b842d08aa048c3c680770bc20e7c3da80911a5e15a421d88331392249424e81548877177c25b842d08aa1784697856902461e341cf8afd08762c2c4468155131510ee25b842d0bc23b2421d878d175612a423d8cef1c3112a62ef862f0eba412416d88870952210a5d5c5df096e10b422a85e11a5e15a47648123073e447423d8a89061a031c1b08bab095e1844310815109c60f1a5d5c5df160633bc788409180de12dc216845502461e3403b8bab13f226ec41989e50bb212bc687861108f602445dd4bc18ad234ba5d5c5df00ee01bc3c687b5096e10b422a812317562c2c4468aeb16a612bc3088bbb018e2a2423d840f1dbd2eae25b842d223a11ec1868b69869e0ed257ecafd10f205544ba47a38bfe1e8a3e9c1c50fa501de03b8b338f6a0eda58fca4706322b42589d067058925ee2fa85130ba925c68b68ad88fcb1f9456849298bb227744db89e3133213342f3887f86324462412c6750b8e152c132826b0591206e16d82e711811f6e7ea85fa8f470a6c3d147c986260b223dac06f0f3f17842b384c31a5d01de03785e1073e10b425b878d08aa048c69785690ace1e7c03b849d106a272c0aa892680ef1e7c037842d096e01dc2f08d2f0ad21e341cf85df0f6a209c44281c50a121dc46c987c904620a2c5cd88448f6b1e7c03780770f6a1f6c2f084b71a5e15a42b3895d0bbe0e7c1b2905112f21a2e207868a8fb701bc3cf91150f691f4e3b887c9a04e197415587d30a391ed62ef84b70bc234bc2b3856913022c140388b05073e09642458b4d081e1f6a3cfc06f096e178469785671251096625b842d10fd076e16d8a26819b01c43cc407780de1e343e4842d096e11540ed89710bbe09643da897b0bbe1e7c1cf84b7085a115441283bd02460bcc03b911512f101de2ef8771095e364c32e86110f322eec06380cd08a60c2423d83611dbe2f8c04f81c5179643fc03b47b584b201bc3c687c9085a12dc22a81db12e2177c3da8867104e07143b8865d06ca2f8a3dac06f085a12dc3c6845504b214243e481db12e20e7c3da8ab7103625523dac06f085a12dc3c68455025e096428487c903b6) (ReplayFast.packedGroup 6 0x1d0409742bf8bfe04bc26085bf0c1a43a414d82950bb60afc7a383c9202614242528425091e208449d44a592de2c7c57c448f838a29741b4914481e703cc0c943c9939627e4493916d13c103ce14d8289025e094c55080f30cb204bc12983c9094903ce2ed8b2f147a2cc458a850901e615cc2ed862f01f21df42479060954304bc129829b052a3d1c550912b0fc92a864fc866f93f6467449342bf825e04e40c88d02832704bc0c982530cde2a845a28425057d2a86337819315412c7e0e2884a954304bc129912b15412aee2b6860c9543176c4b78af90ee2212c37e81c522922782337c193025e259c57b8b2f04a62c541d185090bb60d9425689fd0aba16d48428be284a7135c3374193a25a064c32c8b2e8327446c129912d025e2aec0c9841907922a82588c98d038a27ea550c4a5168e2e6c1b38573046243d20c9c12f032613045504abb8bb6259c84789d8894b2d1c5238573094a102c692886d8e4242aa252d07309964184436877c84a744b412984a50cb344ac5a244a5a25a094c252812f0832159c2ff8d8b157644ac32c4a5d994a390232cc06d15a225bc4f081c506ce2f8c38f87291f9615643238bb319b22d0452e88fe894b094c8968659225a094c2528b112256094c89689e1168e071413b857306ce3fca252c4a50cb30f244b744a5894a102c588912b168e09dc2b98d2519961632252c5db0cb22c442528425215d12962fb85e3192204bc26085ff168e15cc25288ff0562406433a870b02ba351c35283ec8cb304bc2608b1122562c7c5238b470bde1962588c3c915a1094e896812f12ce2cbc1298419233a2cc2129c967165e04bc26085ff16222cf459885670a06362c4ec8abb00da056c1294b3d92ce46745974b11891204ba252c1c109492bd6862876a84a70c3c11882528cb315cc13b8619167a196255dc567083224a63b39002919f15cc624485d93062a0215fcb2f15222c2a097c12f057e2d3442e829505363c3c4f1485d825e0afc5a68b8513c60b6c1728a490f1a2b4a15fc91f057d1f2616d89dc857f217409788cf200e2174097912d157624a42fb85d9057e2bd423f8b11095e179c26680ff0c5244645d183130f912bd62ec82e513ba133481442bf8bb22b242f384cd057e4462494cea512512aee8208abb05be28d48228a3e95772af48228ac8919f0a6c14a85a79d4a233a24cc4cd0bde1a6c18c877d22321c1c2d38498825f2aec14a829b15ea04bc78589e4825f401c788911515763c440978af50536256a788c12f0a122bd455d829b052a0a242ed8997139e17ac78890ed13b53c467888aba9e2b461c81b47d38bb61f4a55dd007157530ae2f985d5166714447e94abb98562bd40978f1515760b6c5998a4a9e2b2aec0978c2b15ea44543c6895a957704bc6158af505ca44dc55d4c2ba00e2e1457a89cf226e30aa5d5c361175533be1b5830898572bd461589e8990301441b9802503bd30ae677812e95eb21742418af497cf16cc24c482d818e20b257ac93710b927361898942926f176c68748db815641aa436c7211a492176803812e905b0d841904825939a25523e4c26505a91c2e0e781d7004d1bae46d82df11790b0646c82df11750afe1898886825f04bc5a68b2516ba177415f85d3051216fc2e8829b14ae17bc317877d05822cec21287c922f621b2160ca570bde2d7409c84bb126e0e9c265882b20c2185c5ac8b5f0ade43a47648824857f04bc5a68b250bba12bc314912d1676229c0918674825f04bc4bc911b13d207145a9885d1e2904be88d8f150bb61bac15f89271316142409785d30b7e171c2e8829b12760b044b784250fee1c2439b877f105a2f9c1d1898d21d22572160c98b0a1204e425d8937074e132c1cf8af5130e0c9c16482690462099483c854b131a43a4764412f931644b44b78425099a0b0409188a70e121c2c31486050f062ecc4c387f7025e24ea3fbc28b0bde1992160d0b7061624ec189828b0bde30b481a42bf8dd63c5488d82bf053616fc14485d30bb60b04317877d0fee433c5a28a5f099a419c81a47f7838a176c25886490556031c09c84bb217d0b062ed89f9134214242f782c113c2109426686650e121cdc3bf849717ce0e8c4fd90e913950b064fc8509027212ec49b83a709960e7c16089ff13950b0687489fb064e320483c42bf8dd63c5488d85db225a0afc5a284cd0c5e1dac3be8705114e048c85b830b2102297a15fc509057e2e6c13290cf216e048c5cd823113c2229c38586050ac230ac89742bfa19e14242ed89a113c217bc21284cd1fd2048c453919b0e121c2c31483130cca18143c182c5057e0b045d990610c2e08c413289f513f615bc3fb83a3139643a42dd8c3f1a1211a48864fe9899a0c2c18990350efa1bec8a646eb9e2a176c8ab86eb12aa25bc266862f0ed61df4382869b114e3fa449d46eba2ae3c5488d918d05120a6c8cb91950bb61dac38288a70246109428491a51fae131c3e4886d0bde156c37589a0a31b176c78a911b0ed61c148ab918d13f22bac5a282d7114e297c7f4c1231fd1463678a911b22ae176c3b584ad0aba1c1433a8123114e46344f051a5a32a45b48a0d141156d455e8968f11897604e42e985c7074e455c1da8ec9003e3c44042816722b704448ad51a194be467e2fb904a8ff310d428887f8a33b15cc8c2519b899a))) (q (ReplayFast.packedGroup 6 0x174c2e384728a5710441b282cb8b12332c28b41ad909a21dc404885b059606b4295883c903f039415a452b8ad2207c43a88790af220bc3be852a909b202416581ad109a15340fd8228909b202442d82cb035a20f643e887b10ea179c43c8573107a15ac40f882f0efa447c5ba482f8e421cd46229159038a08cc4178291109920f643d88790ae621f443a85e710c60cf41898b750efa1e0439087350c6647020d6c85b198e21d4890882f10fa0b6c41e81ad225221ea0d6c5f503fa15a41a1854d045a010c08481e3035a0b42663c87710b606e46638874a24321f489085e710ea06e47ea8878a243182c8f74cc7971e1c7c7e5852ba24221e2165c85b10120b2c0dc91ed105e21d42ed852b22ea21ec2cd854d198e21da8bac875225306e48ba912910f946163ed851e8a5715bc43a81d3103e06e429588770b0221ec2b7918510f147be23d848110d203944b6452b867a0c4c295887ca3db216c43e82db107a47ae194833c8a57141c2f3861920b21df43bf87210cc614ac28e51298bce44a43be877f0f021c843af86330a3e17ec1c78588a3d303fc08e51e78536250a8bac57310f10b2e42d8875101221f48f3887b0bce176416581e703f207ec41e887705b6141c2ba882f0a5a406415a872d0c020a24072872122ea1d8c4348517087e4122165c22723d220f419482caa3d321f416d882f056a0a44072884d10d20c7c240906f10f1479e8f3882f056a0d0c19e826b021e089a8f3c87d0bce0b6c41e91e30a9a21dc8f3822705960c4c192884d10f215e47b482310466097440f42cb8596042419d51e78a9a21dc28381e723cd236e1fd817f11b5479e2f388790af214b430087812241478e8f1859aa3cb18043c0490d8c66145c48683830b11478e136822897172e2c79451c784ca08a228cc5090aba18148e38518a3c325a417d4d5b8bfa356a62bc5db18ad3ee620083fb08123ee28efc2d71c31477652d8ae705ae27d28edc241025d47660ae813ea3af14ec7f34723857a1c8a8eac0bf1be5474e277841c9fd712dc7f546f18ace1bc28e0c5892382348a74fc1391d3d474625b860ca39f033c22651cd8996224a8e5c5d10b860b428e4c7210e6a2e3c8e3d159037208c412e51c58ad2166a8e1c08304c547061df8a5ca32f1db40f045278bda149a068c2bd01a11d4e03f8752994b12ec652462d813a18b275cc4b5232d2dc625b8b70893b177c24e46d38bbe3ae21f7c0550da50fb61f7860b07d93fc615c8ff0a1df14a460390ef03e146fe341863d03db017c00281ec9adf019c6b751bd8bb618ba8ddc1d320310dc602783709417049c50551b98372147a8dbc48b1b5146d60e98290a0ef122c83b44e7830a139a8d9c4d7236312042418b189127224c81b51af899a40d2080c101070211d2862c29f2189464e07f91930ba60b3a2e2c22d04da166a062c5c50b8e0312441cafd110546b6212844a9d33044c1164dc79b8e3a628d5c42d086205128d4c43506bd469e14d919ea1ff17dc87f513fa27e272a89ad135135d46961198250a32f135c5bc518d890622ba8c3c5ff189145ee205839ca13b17cc84e4ffb862e0bea7cfc34b0ab614a43744f9b8c1a3fec0b34f2184660be236dcf211f3613847cf4037806e1b6a8b8c34f004d29f6241848114f918ae057862aa2af433c4934d079a0e002a8a4c35b076545162e982b09b8f120c6e34f2d8bbe3cb2897c0ff233e09ac1674f819c7a3df41c38f80a25b0e04878512b876a0e9a6abc5fd1aad43d647b847d120942062fa829f0ba93a967529080a1db0d3485b508b9b72422c4d850e9958a0c5c54250cf935a08cc4fc50c58bee427285fc0d7004d42de14b8299004d0a7e14e829ea15f25e423e8966a15710cc4d3429f853e009a464c319063e2322846c26f0015421630b861d0bda2a8c18b8ae69b63015c6d8508194e60c7c5105073881e13aa479caa70af22a8a467c8f3119d419e70c82e51e8d41160a28168a05303fc8c98477086a0e02811cecd1589404e30e8bf5168213345a74c8b80fe322a7f9c0ff05953fa606e82b49fa738647a382e505ae3a6674c8a3c9e8f38ec562847d15b138ee2408e3a9e2306442804f0b862e0be277bca65063e284a766c8f705c62762752c319062e283a644c2b50fbd2abe0b3811102d11d4e2638752934f12ec1d248f3934e45c456c48cf93d222bc17489b49173104455748a5881e22923efc66f0fbd22961b1847d1f55221e18c919a8fbf32243ef485d937e27ec13d88b68cdf22e445243c9879219bc3f2c5f70656221a247c48f158519be079847b025e13043378567083243a428185bf225a19d40ad87678ece0fc2337d007223619bc07987d3890223ca337d11b2332465c284812f09821f94337885d051610ac3e9485da33a29823f2d1970a12176c09784c104a63d1c42e81c50fca10943b887f71442233c530485d937e27ec4d0857310b90f461e8860c9aef17cc2a14d039df637fc1c58ef699b30b6447f4bdf84622f7a652c139074d03ce80380f2992317fc0978c49898218325efc39f0ac92e8e4c381c513e92cf676689f8963f07140e188a29543155c2a04a5d8a12157a32cc3670cb1208681185fa8cb3423472044a5894a0b7c172899c894b35dc4dd40f3926e03ca247c2e513ad0afe3859018832715cc5ef903681e7064c07982bf0793) (q (ReplayFast.packedGroup 6 0x4246988cb902d612040a785c52166222a82ec47b0b6e16f423a4d1d8b6e16fc2f085e31a3a36342228d3122f207e41684d1d8ece17842f190c90446417468e82a9136212044df505d8b6e16fc2f085e319a2111469882d122f134762df85e10bc6467c68e844522f134762f085e319ea34f41549179066e120465189a102120af4627487787260e546c047678ece0524103887720ba347490f80511fce3c1e0fd82269a3b36342a7853b0a4233d468e86270c6e3c2469e4d1d9e0e1fcc6ae82671a3942161c68d78a0bb031c23d81490ece04842db85bd072a0e346cc8ff508dd34ee31b805e90ef031c23d88768ecf11ec0638767174a21de2228d3102391d9e2f0836f1a762e445de814908f6031c2f18121055238643b3804b10ed1d9e2a787671f3f14ec11347678bc20dbc30485b70c0e16f42378ff509ae1d9a69dc149177a153c290820708f6031c2dd85b70bc2088408e8b951a6211145d280510d5a0dd45d4854b068a0d3c5d683ff06fa1b5484187f304d22e62698c5e10bc603fc8bc4a6d87c20dba43bc6ad07c22ea41c48bb08da70f843b445c58bc627c406788848883178c86d42cd8bc641744f84149859a4144166847b0c1216dc2f085e30b7a21dc698814908e613f43d484fb02120dbc2e2859522f211146c48d910c2a35720a4c2cd09963e7c43b847b018e17842f18d31029215bc2c08a6d21c634ec4468885106a21bc4458845088217b43694d3b8bc2178c842877d0e4234ec4f889d91a4a27e269dc5e1019e34ea536c4d70b6e16f40c88a6d20da486c23a4149818e182416686070b3a13cc7cf84d708f6166c08d906d02ca106443b8d310bae178c09087572192052413190e3110a20d4446908f104d438e2f085e30fa53e7e23d8877059a031c2df860706160b147cf84d704d209042ce841909e6046c8718759007e04827cfc6090b6e178c2de847309fa03f40c8813f00de0e92698c5b70b7e44c243bc877192f16dc2df8c6d84d6412a43bc5e10bc61f4c166847b018e18242f0860710ee13f4281826f0832166c133836f04d6153408d846923ea325c22285e1147a132c18985d718d9325e68e8cf51afa35e46c8855b0a522d8a43bc1910b6e16fc30385e30b7a0cb433a826f0b3a13cc239806f0e86438a166c47b018e16dc2de8d310a9a21dc239847507022dbc011834d023618242dc80b7059a063c19e832702790b362f086090b6e16fc30385e3032e056c1f9841d0b3a09b413782cd1fa521de7cf85e101fe178c7e986070c1234c42a6887716de3f9c2f0859d083a0fcc23485bd074a164c00f80ff1b8e178c70c832f0686063c19e81090102099c66381b9192e44b416d8cab1e3144b62f185e11c32033c23e91ec995717842eb866d1649325e6c48393177121de69880ff0a9a181c9158cab1f3e167420e887704ce325a7cfc0ff04de325e19e85e10bc63f4a43bc0250b7a17842db847b08de03fc2dd85e31f3e0d7c64b887704d6488264bc6070bc203fc07e86090b7e16e42f1826f0b2a02dc16283f1027a056c90e4877877a161430385e30b3a325c1f0810904be21dc1134f9f87621362655c5e108f603fc6e380fd0bc6386430485b70c0e16f46558f470686063c19e8109064e09ac137813d0b3a44b461b841d079e477c90a8f9f070a33d290ac3851b21477e5d483931af13e7e29482db242a222a655c5e101fe371c2f191de992f329c65e8c9719263e7c655522b8bc6178407f8181243948a643e80cf163934c62f08d31068632e47a386071aaa166c19a92289a63081c30385c50b360424134826d04de31946988d0d0e4a35c22e2c6070b8948a61378d70a44f178c2f08e19215e0714912cb2508fa2d3258bc481162d488e02286aca4430cf47e9521f8bc21ab290ec3431fa5486e304819109fa4866234811aa42f063c09052158bc2178c59580cf13e941a60559068a4270a3411982fea423155c6bb520f8bde0c7c626517fa2fe2dd20f4c5f103d11b4e28486d2a013176c804520d96ee1dba905ca6711394826121830e8d9300743644f7f87223dfa862d0c5004d481e25c83a48d0b0cd434251c1a2ea085c8e05205885617dc07f8474a3a317842fe91d0807f00fc042520380920212900cd07069e002a488c42b122147fe69284810fb547f663f84bd090a47ee027830ca3f30c7c14782f89e8315cc2b04cff87a633fa795c4c506113c1e15c81f094db18240b2498394da0c7c50d45a59e0e18142af87b50b4a260a783c781095a168c30c4e9b9d36082c10a8f409d373cc41078f2a98d707f41144bcd8bba18ba0a4c14918d6053c5e64149829a05245e84e939d2605340a48e9a9d273a4c0a78f069dab39fc76c814b1da947de73e83851cfd47d626b83b6a3e7242c45b81c5114506fe0df81c113e145d60179174a3e317845be51ef842246fa8e0d16b04fd45d610b805ea2b3133c0c64e0b8036382a894c28f05f53a3e03480671d1d41a683487fa833b06741248186a24339e473981e51ced382e01183729997148409640178022005c340477b8b121dec52e47d18fa2382a663c56904b930b66168a1105ca2642616c2df05b626ba43dc0ff023d21e6431829f233d21de02881e290eb42dc01380d30561218e288837f0a8d2136149912e907b176c82185a92161185e2f485790c2d20be616861a9013) (ReplayFast.packedGroup 6 0x63c57682d10881023e0a48141136214b42f882a914ce0454085848905a2153c2ab8521011e30140c7841515f930162f084152451023e5d88cdb18b208840478d0094cf05240a089b10a5a17c415485bf1b76353466e85871b9e299c137833d128635ac64b8a21057208846824a67829209bc6024603a296180a2f8c5e313f606042f889bf14ce36ec6a68c050b0e485a533c5e10bc627644f884891baa27a22f8c5e313f6175c19e8327065226b44d089f90ae6483a296c6070b3a14b42e2c26f067914b60a48141136217142f189bf0bc227644f886070b3a0d9c61f854d0be23014085852c8be3181c11f452d8bc627c44fa85070bc227642b785bf128626842f8844503ce14b4533872c980b35341988d6a8b8b050460282a90b893016303859d028216dc2df80cf180a22140c782cd04da412a602c2a90bae19b40678141111a181c2ce818f180a0b5c5754c058b7e09b48d049bd995627624d8c6070b4205040a491e90bc63a5a0a0c1490c0e178c0a08c0518c226c42d08dcb1b8626d64de8489082a26d24d8cc05028231840a485b70b7e30fc62185e3136e17844d88e2b931e17ac4104c6d89963f32630cc05028206040a485e10bc60b7c630858518da0b448bc899919d212244cb8dd5882a342c7154ce99b7635342c3833120b10b462ab854f05a2042c6dd8d4d015647b2636cc6105d230140a48c6d19d134262448415132d33a62f18dcb1b86105424488ae98db05246364c6185d230140a486070bc631842d088b518db372c08a90db037208ba630c2df180a16dc2df85e318c2267c398c731209531860a08c3f05be30142f085e30a9a31848bc8999133617a48ff899c98c3050461f85b70b7e310e0fc904a987f16dc2df86070bc61f7c2a98557209614dc2ce4c0585ca0b6c0a085b70b7e30146368a18980b0524154883c85a316dc2df873105a105060a485b70b7a301408a810908e6050423a4c058c0e0cf490d856f0b3a05241978c3f0aae081c2a78c43021636ec6a68bb501563012621c521188635245ce8c47011e0e2c676853b1a81310e10383130292310c5d88c5923be1b8c31b90711882438a621c14901561fec351863b21761b8c5c38dd5112530fe6e58d551b8604540558bbd04363016371916b0ff51cc62ab81fd0a9d050619e845d04ce485c193814082f316dc2de909e8283181c0c7833d06260cbc30481410e6209ac0bc80870102006c00f804b027a30141f541798c0e15bc2ce88930812342463086070ade16742048d090b6e16f40558c3f1a5634142398bf700d2015c1078755049641ac0bc8c84987f042c08a8c3f18ca2ef4686817d01a130fe05584090c0e15bc2ce85570a9e081c29087fb18861a9c6748c3f00d2353a684cd4d1aaa352468a8ced17c2042c2ab854f00d2067c04f8c47040e14840be868098c336ec6e18d01021604542a7820f0a42310a398c33d062647320a0c18f0c0e097c12e804901060cf4189832f0c1216dc2de826b239a050422a909f0c12181c80d921f07d5050630485b70bc616f43aa8731028204f423983d71a2e40f408a8521040e31846218b951a020e4467a4c438812015c6218b8717622e745cc817d00d241a2621d1df0dc6023c31b8c430c4e1fca630cbb918c2023c684521b867a0c4c0a49058a42f09bc6e752158a96153a8f6c521040e16dc2df82b703fa341416881f10212189c5da86370dc547a66e582a9022a436e6e18ce3177a41761c5839120ba368a84dc38b1b453a5e4fd8dcb1b86105424489e89bab02bc6ea4c4b870e3612222c44519e20af46254cab86d2272a222c2bb057230fa0a4c149088a436c6554e958bc2178c74a8e9713b13a562f08e950bc2178c455c99305c222aa68ec2e7213532ae8f4819723da17842f18e191a3a32aa8f6c5bf0652250a8f4c5b70b7e178c0c787df18db31b44a151df814a028c6a45131a2d60a1a896c48311e1438e05780f6a1b711140ca8149192f16fc2f187df192e250a222c47b018e11140904d3193e222dc0e0892699f70f3467d851e888b031c2228d30a11f0b9c45d4d3188f6046c1a18d309957371c16c82db11ed11160a4844520ae328c22280c70c12181c2f19095123a05ac82b8cd119562fa2400c14f100134762f085e31c32033c23e848110f932ae0a78263100124762f1804303c206ac0ee8607212a097a2e2c5e1195505262e281490b7e17842f1891d1a3a414470c908f0a9e14ec864919f0686371c08482a919820af461d508f9a3a4144030921f1b1a10841c78dc29a3b11ec06385e10bc6485c09081951c3247a46e38d1d177a0aa4671839320bb3634028921e9a3b17842f18e19065e153c29d912d044e06e416d8cab99562cba48ec5c51a3a24741a14d1d8b8a052423d80c70b7616dc2f085e30b7a04840ca8e19055211bc7fa86690a9e0cf4137910d04422e445b0ccd30716336a48ec47b0b6e16f43b3c10908e917162dd85b70ece171411180611a3a487c0a4854f0a9615bc2f0836108f618242df85d70bc6247482e8109233e3f4c16685030816402c5b08c69055227da82ec76700c2347490f905c923b11ec2db85bd090234c423a45c58ece018468e921f0bc20dbc1b086070bc6368c1c48dc307c22ffc2e2821f19c6355413182a9049e247424089268b8b2ffc06386090b7616dc2eb854720ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc4742923b09de108474490c91ce639e410a80151ce239e405385951d16101c8648e730b0a01648ac8e7504ca39dc0348249202d456673c85951d1643248d18e729fe33a2473c90c91ce6434473f80151ce2029c8ba9057040e088c73a833723463a2c13785951cf610840b88ff109b6456434151a3802a39c419b819b014e3aac3418b73099e1a8c37382871cee493413384db1cf605c40c65175a3ee434600a845d243140561a68e7d1d0611749234bc3a46639d2054c0151ce239b40b79244814b02940548bc29a77101473f840908023a2c74083551021302605380a3178739c400a8ddc8dcf09243734bb7814645d236fcbb700d21a061328e76800b1a0432880051a751ad61c58e7e8a473f9c5e743d18576066c10581eb0d062dcc80790fb001a421a140c26504b503d615d8e6c802b3a2407a8e7f0502005473d40f581ea39d41119243003e018a07ac0f51cf60424736817b248900569178e75002a48b2140c26b01ea39d211cc6df21a1072e1238280802b432473982071fe22dcc3518e790662005474581cb03e709a473b41cb802a43247398bc304920a0413f80ab18d103d607a8e7f002a09bc74540f584ce39dc8648e73039639e40cd820703ce03d40f5867f0e7e08e41378e8b0ab63a0480d843316de14841aa81091cda1ad473791a3022a11c20e5c2671cee4324739819b022a415c03181091cfa00a473682bd041639e412d81eb049219fc25981cb14060d9c44b40f59cea0af48e640139d16161c1fe80ab0a4244f4736805502f6003c73a82651cee3024291857f0ab618547408e8707a2406a007c17b00aa0b0c00790fb01f62dcc00981f2801f003400780f48f17161c055826b04ce39d473b91ed242e39cc3f990150f15127e034819f1b3647a434043d186fe15ec2348e6d076a129c7378e79093e2f1c5e291b307a23a0a8d9c0ab1add1ad635a81f28af73a2c2038409080639fc7438e8108ba3a1422e8ec92036361c26b857b23662d4c23e8b2ea49b16142c384211d05492e1c48e84a4930e2c6ee5247871e3a12922d2451d12432480f8e72a48b1a0c80782bd21a1490e29d8380a4830e2c1c68e8309de3a1291fc1710ca148f603490fa979f0e4473e42858d4a2f3a10fc05907ee01ac0548383071239f474280451cf248ec32886730d3e48dc20a8337050e0a141078215048e39d410f8e72a47705bc0868e6ca47319cc91bc337031948d60868e84a46714ec744523184463a2200ac1091cda39e400a8e75245f088c916c1151d0a415c1c28e7c802b101c90b8529057a07c43418687201e1b5c00a80f68dab082487185290daa420c096478b84920824141431b8ab601a411c82490e7e1a843c5831b050948ae1c18e7c9b4b01a46d2522180d248761338e76a43743247445217841247a61088e8923d239ca8f6ce89071647a68648ddc96d30f3c5b451d5879e39f28e6c1091cd9468e253901aa343468c736514b830205bc0b68e6d1cde3a748ea421f843e0e8289ec4690c2a3a1a871c529068e101c1be4faba1c6394c1c58faaa1c70e0c1c38e62a02718642f3901285a315a416850db9412286418f8a6a94130c6418b8a069307260c18c83171411116e231845b0ba914be283852ea1372e7419a8ba0a0e32b1443080cf137d0b3e14f82cea0d3020c12d5059898e0faa823ccdd0292303a81dc1071fbf023c5c148b1815e03ea411c82311613b566ec8da30a52343274bc04701d92a7e02585e1153d38b62f08a6c9c57013c0764e1b8722313a6eac0ed170536e6025921e9aff0d3c1ba4933932e24cc0e28a488183030409e4d3987160e0c72b4d09804a0dd2674c55b0c3132ae067844a993f06148394c6180e2033c0ab419d8156067262fc8a1208d310e89e860c81f3176c07c4c3f8ad63f7a602c5c70ba21502533cd7f1da91a362e3868c937312d41d349b59c36156c71649b188660aba4c7c1d31fd124760118439027a1dba3edc7db1a450fd61fa83f106c20e7c6754801831e037c5cb473181060982183c3070ba90b460e9825c859b176462f408f85a20b3417382e5011e031c30485e1068620046dc80cf0e6205ac4034801811e031c16882cd05ca052415482db0686200441e8a18859b0b44154808f059a0d0c2f08ac517da2b82400ca671002338a398c5e30fbe03fc84a8116859b0b3416882a9011e1cc406388018b6e16fc82580ff022e087c48e473199920cdc64742cd85a20cbc15485e10bc645e45f682cc85a3023c0a487310bc6181c1a189bf05a226c4400848913d210544fd859d131e09bc64f498f866e09bc69c48019a9a0cdc6594731811e0d0c06386070bc61cc44db82e905be26c4458899901fe299c08d85a1091227bc20a89e28e63023c0a48343018e182430385e30e621f7c07f8117123a425461f8ce302d6098c5ff880119711cc61a186070bc61cc42d08d551972370c6e5833713691cc61a185e10bc6299c8bc898f1c561cc44d8498f8686178c303859d0a9a15bc602898f1372141c2f5903720b21d8c15c903a980b15bc168905894cf16dc2df904b01fe088c08b473185be178c398899f05be178c6848ce88e6316dc2df8730936332bc19b8d488be30da4691452d977a426c6e14441821a372a168c3330662326a0a0cb8d066e2e72047c52d136205040a485e10be2023c59880cf111e) (q (ReplayFast.packedGroup 6 0x3ec1378e7a802b001c73f84691d0e0fec20481751d05001e0b6800d1bba0e347428017000e39b4230810b01fa3a1a003c007015207aa003c0a91cea005474181e5001a377473c821103e2189c31b86870dae302402f800706f907962948174802f005c0b6c3ff080a3a040b68e86802f00547418e79015239d4604801702eb0314745416d802a3a0c0068ddd070e49048ea841c8267128409f40a9801a37740548e830d6a02a4741800d1bba3a248eb8bce81533a241328e7700d209ac73d826d1d1639e40068ddd178e2f140548e7f0a760e045b783591d02100c2ad81330442409415b90ff058e39b40bd90cc826739dc604800d1bba39cc10b833103c902a609980a916d23a02054c26b1cf6099473b826d1d1639e4604855b0152081c1108331224102a61328e7704da3a2c2ad813302ea101c1358e7b1cf230240068ddd00a605b40f98e7322420c6c19a8585015107ce0d48051232e4092099c00d026637720bac26d04ca09ac73d8e79001a377429c81fb040607fc0ba8e8116d204ca0bace8b080e39dc034800d1bba156c0b688c3070e39f40ba8e7304b6092444f4175981200346ee8053015a2f1c5e28051050a07840ef8295048e2344198831d20d505b6006821b1bb904ce1c38e7c815339c40068ddd071a108427c8e84814b2dcc80240578a42148a00ac00d249100461248282801b3a2400a8e7100ae39b402a816f00223a0c05280a9040e088c1128e791cea39cc19b82bd201a1a0c5b99083201e133c3519087043e0a1c006840d212d02a60088e83014a005473880571cda05bc02a8e7901523a2c0998e7f0a6a20445b790151d023a1c5fe84e1247104ce00881751d0502a673c80111d0602a473f924b1cfe004474181f31cea485c09940a980223a0c1fe8e79014a005473880571cda05bc02a833721a23a1c270821f0cf219cc35386510ff601a41078e7704ca39d2008ce79018a3a2c02b8e6d002a39c47f88e8708124324739816f00aa302400880a9044639d415e900d07a22dcc73d922121f502a602b8063003e490c05440119812031474580571cda00547388ff11d0e10240b78e7f0022007402283ef1cfa438c1a38e7506fa088c29086df056e081202bd23500ae3a0c0628e8b1fe23a1c0b690c91ce6005473884df1cf2085410f86790d4e1b9c73b861504ce39ea10fcc09246d00460628e8b219239cc0318207044600420b6c0151ce205cc7f88e8680af005473880ad178e2f1402b817302e205b47438e7b1cde11a42358e7f043e3a048a584a7076605141818d4680af39e411c8015014a102c1618e7f021a4344743850107f600547388337031a19cc169865100ae1f3473a826b06750b4e03487cf1cee099c19d42c3871248d211cc0151ce2138c91a41f3a46205d682b922a826739fc00a8e7102ea39d48f685291ce604b45b986a3026505d600a8e7107f20164052923102ea1a9c0868e6d02de0cdc84b83430f2105d600a8e7102670cdc3fd40fd82e639c207dce6d02f64682054c0a91ce903de2ca812a818b3a2473c80c51d0a3024137826904da39ec73b8e7505720cc4107849516e61a8c13f82491ce643246ee8393071a39f473f80f5869a2042062c595084239e460484ef09f23a1c7388d3b02e609b473a8057041e09bc1348e7b1cee0ae4169923c816b051473740ad81fa39b407b8e7f016a39bc0568407080a0ffc1fc8e8b1d0e3a0474184a71fca39c4136826f1cea39e473d8ff10ce23772056c0f51cea03dc73f80fd1cda031433580ad1d1614a40078e7b04ce39e473b92170f161fcc74186870dae301c8718e811fc639f2056c0f51cea03f473680ad04de09a473d8e7702f60b0c26a40c581ea39d40628e87016a39bc07e8e6d015a129c740806b0cd603ec745826f1cf605ec24840fb8cd602d473780c51d0e129c740848d01ea39d407b8e7f01fa39b4294800f075e39ec2ad921c81eb39e460480fd1cda09ac73d817b04ca39dc03480fa818b031473a826b01e903ee0568bd281eb19ac73d80ad01fa39b407a90bd2176031473a817d00aa48f434040c59cf203f4736817d015a30240628e8b17a601a40f940c5981203f4736817d01ee39fc00bc529242e1dcc00b837c816b39e460486551d1608e473a80fd02460314736817501ee39fc056826f04d239ec73b82c305ee02d407d8133080a0fe42468e871d06136421b8c668cab08e473a80fd1cda05d403380f71cfe14a42038e791812366c32a8ddd0586199c73d42398cd619dc07e8e6d04d608e473d467781ee39fc203826d1d1519ae6048e788cab03dc73f840701f703f4736806702ea02b407d423982ea019c02a80ad0caa403c07a908681ef03dc07e8e6d047207aa333c2671cf239dc60482111b4908e69198023070107ae15e8e7481ef03f4736802300360e0429080f71bba0054738806302de081c0fd82391ce903de73c8c0900460e0429080f7201e47bc5e141779d0e117480b40f781fa39b405680f681eb03f407a40b58cd602d4349866716e6067c161867703d609cc0bb4d9b981214a46cd921b1ce545662348e86876b0eec1da84b908a9405e1ca8e84802339d40cd8e7f1d561a1c5b990830dae101c2948057002a39c41be8011202e3a1c7f88e83014a0e2484b923b1d09405e00a8e7102e643ec0538e789fe3434473f80151ce2) (ReplayFast.packedGroup 6 0xa744bd47a38bb2177c4f0478b90a246523b9c4bf0a050f5e02a817b212d057e025834f07ae0dca099c09d1b4102ee05d815f02651d3e25383ba829b05347d5838d07120e14728414d829a1d3c1c9838f1cb11d3e7d183951c9905360a68fa48e7f0da423f920a8e33039405646138bb21dc4821865d0b52344a24bc483195a1c5c38c87210ebe184c68943ad884a12bc3078629075a125a373c40b073e416236bc6d7025d1b7e5c484e68daf15ac4be46b9824e229a0d9c1b3131227e234ec5e9208512562b4849504c506ce0d989e5090627e2340c56723a10cfe10081b6836706cc4fc43398bba30720d9c4890d3a27540d989f70672132c19f89bb0caa0b7c4ce829313e615d4340433f8672179c2ec84cb032a0cfc18991188d3b1a740ca89bb05be267432a8687891612f421582930d0e481234ec48b0d3a41444dd82df10f6267234ecc7f01c6018c34e899d05be1b5a34ecc7f020a122c25e85f7085611d414986879fce0c32326c48b103913b6198874e86731a7419c89d509161ae219cc6df137606cc4fb869d09da177424484fd030212c43b584ad0c9a3f2c319868706723ca413d89f3116627e416f829313391b7e83e869d89da1a7436bd05113751a760d989f7097a27542ee876b095a3f2c31986871e5227cc34e912513391a76244829311111a1e0d989f70626438418b89ab13f20ba45898687116513b60d989f709da102c27d847b091627e47968d0e8d2715ac69744ed897e10444e441b38d3a27244fc81b308f6122c27689d4836727e434981b3131212044ea86b998fe10ac292c52516f51ad62ed850710251a764fc81b310321ea2349c4bd097e27544e4848109d91a1e4a589f28d0b12f483b4679891613f233bc4bf231d06ce33b8419139206cc4ea867913f213b678a89ec8367178433b84ef09da135c63f842b061a0d8440e89f90cee10644e489df0cf213bc276840b0bb206cc41982c319ee24945e089ab024e321c30646798cee10644e484ef09da102c4fc85d9036612044ea84d718fe10ac80385e113be0b0c186883306c233dc4928bc11356049c6214677836616744fc84cb0ade19dc2b789f9099619e44ea868189023f3233cc1b3097a1784215830d0b3a09bc900860c8cef11ec7e6467389023c520d9c9ed0bb6182c26584d713be06cc88f8672836726ec317877d0d3626740d98673930a27e20d9c5f706260c5c4d5829b058a0c2c132812305aa005c05f81b313a905360a68fb28ce309ac13282c48cd7014468481e282a3033c0a8466786de0dd402590028cab2cf476d88b305d226ea328cc110ca2287c1728a608ca30b5c16d8aec8c2b18545b2857916cd18562b9857516c515fe032805321b115ee2b9886d1a4503ee2ba80fa8ac3130c186453989f210721a9c42d18fe121426b8743069e2da423881030a0106ce2f085ff0bee10ac24287a323fa0c340d983528a4b3a3427e4523851a0aaa27bc26b044d067e0cf87d089c70c4c265919289c312e468f44d583723fa21d0c76d0e2603841d0449f88fa0d9c549449b86ce2cfa24ac1dd03c215a48a744918efa1ae43838be705f5103672883c11c9d101620288eb06c6239a202c36711cd0fe683083efa22e348a1e8c0a301420cdc89843b3842e1d121d6c3bf205d0e06029821120c90cd61198d3e863b3eec7d783911cd102f605e8a98863707e41948ff285ef12f407284530ba610bc218870b05650b4e2b08c6305f10b2e2b491d0858f2ddc61b42c3817604fa023c04701050a4e2f981fd209603fc2e985cd0b7e174423a837f210201840f28226850b220c4b8423d804a091211cc3e30d99087e2098588840b159c7e8416d81ce05b20ffc36d1cbd07ce2d58c1c83d714441bf854083cb0134021811c82ef0a4c8cf41758ad6098a0b6c1d9144905367d583911cb504a62b4856b083d03f61d18ba7093503ee28382ca818b10b42f38a89061211ec1b087da816b0a340e29213046641d40a682aa815b121c4b640a9846647e202bc3612371005e2ee90ca802b15ac645401381764762006c14f0d09001e1e98dd6800b004c0028e83000e39fc0068ddd002a39b40be8176802b001474180071cfe00346ee8465202d004e0028e83001a37745e780151cee001474180071cfe39e41338e7b04d2004c0038fe71cfd00560028e83002a001c73f8e79015239d40068ddd0422302402b8da4800b03140038e7f001a377473c80a91cea084460480ad0a423f9c73e8031000a1a743724005800e39fc056852107020d1400b8e811d16001407d82671cee156c7448015178e2f141d583bd083e10742cb80b51d0e05cc27b8e70816b11a42798d82815b005c7408e8b000e39fc00280fb04ce39dc2ad80a91cea067c00a8e79001a377410880ad0fe619fc343873f0d22149411e857f05e6161420f83bd075a123409480b4800b005c740806b000a39e40548e751812005c740806b001a37740298015000e39fc10885211fce39f40189064800b005473c80a91cea00346ee82111812014c00240fb9cf605ec0bf91591cd9005e0038e7f16de148474580171cf6001c73f80151cf230240548e75001e44f47364017800e39fc00a800d1bba39e40548e751812099c73b8b6f0a422da424f8e7d07263a14232845d1cda05f474340158af639e40548e75181200346ee8211002a))) (q (ReplayFast.packedGroup 6 0x41de2e983a4a0d70b440e991c68a4b135c29242ff851e08cc09382fe9fe33fc454450698ad61cba743c4870641253e4a78add015229aa73bc5d9143220fc5248483030a422451484871b0d23ee2458e7691a33a1c6e3480d92022344406849111f5415625a89409dcf178c5c280dd1fd217347734a9b95360cf2475c1d305a223ac80c504b89022af281ac48114691bd616d86f495370cb482885811ed110de6508a9a820310dc0804e719ce21dc258dc4831635080e2fa85810406150a080c5f702014076022811ca02f17148e25015897a178406f81910916030c2b88503178244440b54e758bfe39d2424c3a31091403625a860ca00b009400f81de9ff344ec08f4ff1896e0b1a7f7ce2b022d17561d286090ba93f8e121825c81d7181c2d040d981d60362190c4c30642114c186836b11110c86261842f1f8e22241b6832083c309740f0825e95331fdc54c4fd1a3f6114a7e4c60b0b352a661b98a9880fb10b403e40d981b2009a7dbc32906751b1e86089ee80fb17842fe807d0d8d205e40b88309f672dd456e45238372031c29149eb95b60b944f54fab941a0a5480c81cf03ae178c2ff8fa5817a034c6154fa38c160c327ccce1905b6371a7c3c43518553dc62b58e850959087e2b9821e89230c7c8d784cd024e12427b4c59b0b3e159c20e42f789160bda7b1c5672315149621584bd0a493c562428a988a4b31fc2428524979f135c5e74ee98ace356a3b9c4190ee53b9e0c887591b3e08149014edb824612ec5bc4ecf80fe131c0b34e9f8ace362a747ce890ed53a362b98e8b84663da2744c31f1f9625a481a84cb2252048c7f54e8785be3d1a742c5730a3137ae260819102ca41b408d4da9897e350a6c1c4c103221d640b2909520da04620f0c04903c1316e2ed8c5a81e71784079847b1b5109c60fc827092d701447e3476d81ca25aa218c0e50ed90c261848d83086210bc0ec8fee881b207c15881d903a2174c42c8874878710341e183bf078a37aa6d4c4c501d221042b88da900a234a2741c07f2089030e262864d01be122c0c884fd01860592079cd9f01e53a060dc8fa89cff3b241574e7d81ba059273dc5a9208539e606e8b9692b3086c70f494586d21cfc2d485ab128a145a44ec959113939de20c84bf0df10eee4948ba70776020273ac5e304090eee00f83ba9ce70c4c8734e71a04e148a737c5eb1e8539b62b5807f04c139a61898ff29cbf07f40bb4e5d88f6390272dce9f194939662438a889ca3034c15f4e4f8ace3fe2726c36b0ac1385e07390be881b10346f44de5870e3d326eec483107932de1b38cb69baf033c8c44da582220d0a6c1cd83056536860d09068908303a442085d308a508261048b949b37159c4a04a63896e298a6c1c5d3061135ce03f81749a7f03a48a28f2a9a77083c70b4d398ad22502689c5db2165343e2168fc8995b18547d045478ba2171c2a3826d18092076243881c9703155c2a3481d81ca0ad45c085d30622014487684530986182c40e91b7195a343c69c8bfd1a2534e619e85d10b8e174c13780510e6634bc135822d0ecf1d9c1a14d2f84424852689c60b00a2077c19e82670ed2097a687c33d083a08fa684c36523091f6668487d91a723972684ce651f5a0e1c7da4cef8b02154a656c297170115c626283208abf15c42af858899133e847cc855b1ec501060fd82030082018e135833c8083321c03180411911322e59d84cd16992c6e5aa84811635321e021905498df3ebc7db83831f7516962b985a4983b17dc23a8d8f0b96174c60e4c6784e609ec4c64c438bb617745924c1da1fe431246fc889062120de0c884c102c9201e4038a5711820ba450c4807900e242c16e8ae0900f0b8416f88de900b2014403883705c22182403c2dd05d22112402c805101e0b7c4034c11a27e2ada50fc2e1143d302648a88a304ee2392603c36522392ff60e982b486070c0c0604bf58146014c203906496032bcc1b38b008abf0efc2af4be782e605f47734bcf886611ca5e3c1c517152eee7b88ecf04963e1a450c8a117752f161b4859919312f0e2e385d10a852e9e1f88ee907d51e1e3c3886093f318b4861910a815b10ac056848710a222241a6830c813f027c4fc4b89882a3b7a5bdc023003e03b235bc127084a1adc8944b69a03a452423a482980a21ab2191c32310512cf60e681d5004d2c4e04c8c6e93f30f044fc4a9988562dea4fcc3f7046927de18b876b223225a42d68ffa93e70c5489449ed979a1c5c2ee8363081e11f459f84eb029e33ca4f2cfcb17e9271e88989c693bf242c57082e313e122a689a82e51151275655f8579158127262738b89105526ee5a7882b16a526ae4f18831030a26da36fc6df0d3511c626b84708f53135c3d4499d8246132c38791432069265e616914092fb2d546f2888e88e310cc5bc875508e125ee23e8a9692db40c48e7485395be214c4f7494b93de43dc5af4925862e44ca48ec483132d23ae2e885c704ca09a42a148e7827a0e9a459c31f2069227e20a8cf68de31784378488981aa038c013488387622472297c5e90a5d21b61ff8d7290c715ac6ad41eb8be607aa42cc4c319dd21462439204906717cc4314813896e21620acc15905851fee0328e8e8fef10ac8fe45c98b8217242c185470bfa406c846468b8bba1a2a3e8c56904c51f3e2ef87f68f9b) (q (ReplayFast.packedGroup 6 0x1bd42b58d8306a61f4c38c864c8e8f1d1c5bb464d8bd62b0c326878116ea0b846d98ef68fa715ac2f18419125e08142d08cef224d1c662f591fe8deb130c38c43539a52401c4c785eb05c2201c7f488dd11b206e423f8fd4861b0c341a982db0ca21bd48ce891886a704642b5830d0bd61f4c16d86510dea3a142b987810c320c7c4d18b57090e10ac26184531d0e0d4c5634561890e10ac2b047d38bd6401c5d5464d97be2af2186c85b0232159c464830d0777122425f84190f520eea186c64d0bd6121c21584c3061a0d843e948c98232401c2af864c90b704642b3885b08321674134825d03723ea437a485b90b619362f5864c90b70464243842b098623241864353898610ac18683610bd60d4c3e9c2850dea120c3ed464d850a3d0c8bc455f8912348a08cc2df156a046442d864d0abe2a0c2ec84ad0aba0b843e988d7089225244ea8ab1233a251a08cc2df0866216c26b84890e863b24405864d0abe046450f81b90bb212c4256876b1f52192c3028fcb129d04662448191098203743ac8165007e0464003906d24062892003c4890e86135c0038f10956b0b7c2ec885b0c9a2a0c77387710cba17ac170904309122ad446b8449090225224eac5f11592212456d4949957a25244ea80f8956b12d426b8b79096a1d0c26b8ec909fa2b3450648c986c238ea2afc2df0abd07a6287857903d1157e3268e4f10b617ac2ec88c9208618bc3b884ad05c21d2c3be865d0c0a235c22491b5125e46ec3e98289165a14248ae8fd7087e2aac2af8abe91af201c46c85f111ad232624488c8943f12d426b829116f1232660d898f01ba17ac1708a1f100e3fa450688c9037245fa3e9cac315be17c455a464d932e393c2f586f50fa61932727c85b1e2a0d845418e3ba2ba1bd2620cbc1129b0cb4005485b85be0bfe6208f471c9e38ec620848310b625342ec84b1050a192c072902d1cb20bfa71dc2df1882401c71d4e4f85be360e6c18c411e8e11ec0728bfd14060d848ae88069b6746d446c4d839882120c1424d39850a11fc8bc4d29832239e260dc77b0ad2178c06e898f230e360a497c92f1835348e0c887729963037c5638888988715cc6584c1b8bc615a45fe81d3040a03848e14bdf9d0a2b0a5d5c6f516af47fc8bc4b3d8a12145c5d584aa958f0a8412182c3061d2ae60128b3d0ad23f8a326c3650fb515c60c884c102d601e45cb864d091634a42b841ff83fe0ac246dc42d22551dee2fe84b51a71015e02b87a48ddb42dc80c45898ae61dea00ac6ed22e200520c9c573032641bc60d88db0b1129965ad8db316ad252655583a315710cd64a48ac3157e0cd4532494f95b643044a742ff958e0bfc5344b518bc631220ffc5d303fd2c6e14a8e50928b11fc4a24a9b8832393a420c4c51081266e2ec8c4290b310bc42c48798bee21e22d1c05320c90e06051838083e7168c0f9468b86c61a2a1e8c21b07a10ece01783b292bf029c91f48eb81464702468c99b23b9225644a90ae8ea739b45ef8752912b12044af46738ad247c2224c673089222545fe81d3034209941338227021e0cea44ac67317fa038415f81d311d646ec2e385d3018e46d440f889506fe23442448475020a3c1a224c673089223ae2a688ea889319cc8da8bfd018e074c40f8895153641448628b1b08912a6e33981d3103e46ec2e8836f112a46d42e385d317fa038406388d1057e0dfc54d91a891a323448628448953747d486a4a958be6174474590b68a8b09a42a2492f8b9a46ea339ce5f125e19cc19e83270a9a2a6a339cfab125e153454a82f71ec626242ec84ad0aba12045a890350ce6288a5a8c5d90ed625a47d94a95952a2d2e4688988952b03942f9848708563964501881f0562075c53ad0ed21e128ee1b38a228ce719cc1b28d23147125961b3836514e904ce0328132925f397c4b2905112ca20744978a9480af015c69f4965925e17647d58a3b0bce1dac82189690902259254acfab0bb21dac4b485e712ca3d0c54a4a3b925e121c0728a0315060ad41b081b9201639ec2418b4a92cb259451d4a9592ee2d4452680a9152911262ec877120861bf42d585eb089228ea73dce7b0bb242c479a492f9cbe24ba746c26f0a953a2e1bf854a9cef17f42198c2a85a71424169492f9cee26248288a831f5612042f38e8b206a28044978a3914260c5c7464e8ba2be179c2b9904b05be29944a48ef71d15412e16f904a9cef3eac73b90c58bb218bc3be898914fa371c8d885e7218939de2439007103a039415a8a0303720d8480590f91cee120c62040d981b21c2c15a41ff852e03640ff90b69ee73dcc3618f5c9f670b7c84b4b2da1b63eca15fd0b7057d07de1708b2c836f07dc0db50cb81be13140b250c5863e2dd2596d103133d0afe43a8021057d2a0e0728c7e92cb2cb44b280a9150539467288a0c943f3f0450f88e2a187075c5fc4d7b821e140a0dbc243036d2a46526847f14752a360ae8116945715a48b38cc68037008c00d82411af5286e2d585eb0bd23b745158a9114a1266e4cd82db1519266e50d82e51335430614a8bb2a17f018c1164b7988662de41d287551d9211da181c30316ef2ddc15850bd81ce075c0e78e16a157132c85540e7a0320ad407390b69c2f42dc70b82b0a12f252453280a9158142261b48cf6a10f007c04050818b5e14727e4c5c51f91) (ReplayFast.packedGroup 6 0x38124d1c9351c4a37dc7068e231bce017470f49018d96083c48c464d850e1a8c353863b21761934480838f1bfe39541fd8d4e920338140598e108d971b2c4808393072a3df2480ce3d071e38e2365c9011c7d15c62b889128cd319a4365831c92d7268c1c78e311c72092c6f4496192d625841c383911f2925ae7c68e4507163e22002ca671ada0e1c749800512d6052c76949b5a13a3e1c01349a39c7a37b41258e3492d73b5c1c38ed8863b0c74481c90307260e3c73249039cae0e547d645978b2e13d21eec56712820f742d080f50b3923b640788c7120a23fc24888d491d323a4207841511d923a6481841111d107fe07481fe908324241b786c901d221044b5845292131314263836e8327064c48449619c8e0e0c724494f8a6e089a4a3cb5d111a2a9c4a38b4492930af43afcd030ebe252249ac9351eb125266de8e00928f176c6414939a28a0c4249ace2907223d4248cc9191c4a0e4c7a64919872a0e3c70f44599e26116477e48a59f7a2c3459888a516a9241e51d8a289137013c1ba4897901a226c440889692033dfc7c248f5a0a20cf41378f689187081c197859d0ace0dbc36188c305d60af45eb8f029187381c13fc2bd04fd20ee2fe90548d87389c7a783911ead0bae10986c305d6146c31e8b131d5e0e4475a480d901a230a04ac20f042602523d4c7a9043620ea470c8e1041e084c71f48e19c4e086c79f48dd91ba0af415c8ef491bb2e4c7a442398ad2099c137825f22d208e417a48db8146084446bc28722d6017a464c2bd145122ee86388ba90cb2cbc1b18b0a90b7216c43246b7920223d468589068d6722345978aa70d6e2d12357c2bd1e0909fe17586c30d5e37f43598e0e83db028c13f86a30c762dcc0f648c19e0a3d7415e8f72894b259c2528980917744ec15a489d843608641098f2490cb389470f83831c41025604a8e430ab638ba42dc85b07220e2c7a5485b9bca3d4a421cead07223aa241fc02d0056001241dcf3919763cf23e9ce371cd6156c73047a9936a388a3afc391070e3bfa39fc4f706791c660278051056919361c9839516263b0a2fccb130dc60012227c44f03ff0dac0ff45998ba20d7a2b8c8ef074623fa255ca7f04662582252c3670b323492224c23312cd10fe2078b0c881b1774256855d06ce0f1628b85af10bd0eee2838bc485ef17dc24480ff179d0b0e06f857083e710b446d834f074d033610b85a281830efc1e28ec6800f030400381f3019a287417488c305ee0eea066c0cd000e030450e8a4b03e61bd451c847f05d2230c224869d14b103360608007145a0c344218a4b143a17645298945147207cc07282c3127210ac2438e590622290c1b084b12016190c0dc80cd144a282a161ca2d1496251451c80e517fa0b0a186c00701820c340f98a83077744dc51c430d800e03045259007147211fc52981f309aa20f2161c2e9118507ce06084a482ab020c3e840c18586001c2ec80c11432201c2248a510a1e15e462a8c0d04620c4c3e28a088183055416181f3000e3ea40dc82911fd245742ec876b12d2142480c828901823ae418683bb087e17e4255430d942620ec5008a31024e3fea161c1f322f2169c2f391fe83e7055454185a702aa45741b08f1482ab0c342ec81550c5e1dc43ae865d058634941868155000e1764317875d14260ba40f98dc70bf50eee7d49043037216ac15a80c70671055618686f502a90c3618691791a7242642d3430d8b4e05548ae82ff86c215820f9c0071176112476e415585fe17643b8875f02aa07cc161c007100e0c34224904914a107ce17f800702aa0eec1748fa903720ad40638dc7000e410c50d81f3089222ea0aac5d9000e0bfc16187710ebe12bc30880e5205a10343268719107e29245148807126a281c22480cd14a2049c8248155147d1c667d481b9103d19362ec84ad0aba28448268a18881b03945fe881f1d02201a1ddca17142228644a28a1285870bfc00385d901ba0b0c25681a505d22e147f48a0d051206e47d48a0711822ff449a81b506a70cc48d2430d90ca28d2161ca110586286217fc5d9095a1574616904d0b4d0b0e50b8945200e284a003c2df000e2b7417f835305860c3437a8ac1077610345378bcd0efa0b84470844902322b8c574831f1e5110362ec82950ee20b8432e901911c206e42248b8f15c50eee17f82c306a612fc1e4819101ba0594091800714de176461e430d800e0c321a9c00715660b0c2f5830d06a62b04240889c86a7001c17b8ea2861b17ac6468ad685ff0b7c00382c3061a0bfc2ec835314de0b844708449125e2b94907430d85be001c161830d0bd62b5c1dd8f4315810eee072840c86a7001c16191b51d450c3616f800715662b7418682c315062b041b482e111c211246898ae2866b145c2d7844a861b001c5598add0bd62b5c39f8ac1058603945fe8ea285ff0b7c00382c3131e3a8a161c4a5000f0b7c00341198ace0eea003c35302320c3437a85eb000e0bfc161864d05c20cd48ff8adf179a1df4596433591b2112484b8c630669193625f84890bc6159c20c87a9065a183449490871a0d0b0e08c82ff000e0c3414a8a0d052206e433a82c30e860ec458d8fa9100d001e1a9830d01ba0bfc24481910eb2001c88d8dea86a7046418683530bb2360c3e9864d15be201c8da8573241e29aa326c30d0232)))) (q (q (ReplayFast.packedGroup 6 0x34c063804d01b2266c40c8ea507ba06aa181ca9d036a26020efc3b512cd06ae06c804d056a40642e988191d4a266c0898289018e0cb41b784b10c9606ac0ef812306060fb620e89608607117473f41df85f62a5c42a88a114e506ae80c804d065a0ad408980d903be173440c8ea506de266c3b886fd0c5e1df423d80c70bc613240c4830312c2064c80985790355077e06c82b5018e034c0709019052e20640268ea508f60a24196899b03be0f760fd83c3024a129444083b483bf0ad4088811308f6406414b80e1018e0dbc20d896108ba077c1bf887483bf106c2a786db03bd036607282b10532171c2e9881f03ae073c06c8379090e29d449c437990b212dc1bc88e68777321c34643b5965e06d4542433b800e3a9218ec5fd20190c5686d89832012141c28b905306ce2594511831515550c0e366822e85d7176c8584239827e19d20fdc883004d077e58e8aff169a0eec5a741ab968231dc5954087931a2d9c5548a6119422cc2026d051009a247c043404d8686013408782b5219223d2043c04d010e22ec0268cbf17f9021e02681df218e01340ef8c870086442419782a5040e08940fd8a0d0562174c14485c7216e20cc40e899b067a0c4c13382390842021c5b783ed0686042408a88c1112a06ac4528bba84730d0c10dc109022a11d20fdccbf0099077e0268cbf0569039e07381d103b2385a0d7cd4707da15b2026c91f009905865278b5516a60fe45a6409592fe025452a413d96420d8c5814095964610dc5ad405d890a3c541a68a98809b414402685cd056217f42e085cb06860444081907a809b213402e85e3027a366c19e8fc9047204f402e8d9b1f9201342a9813d00ba013419e85671ab6207439f809503722834158828913360c4c0b08895035648947d48188835746c40da8a7c82c3266c4c481891f5205666068b58824b221459d8a9d1906295a04ac81d027a013485f899b0e7e074c0dc8207024a2dbc02e833d0ace356c1a1831303020f742c2832f054a031c088816107da16541938267012a22546e38159244a0624622871f12d202a44bd8a8482b312042418a7d161e317c434409593120bc432b851b0d4618f40c487d3162645dc75d404d80ba04f419e85671ab60c4c092881d06fe07ec135804d056a283415890b70b02099c0ec901b012a371c10d854721e902560ac8095131206260ef8a5e82b3266c4068897035e16ac82188c711ee328446a404d80ba04f41a1881d0222040c0c482ad009a159c6ad8159067a07ec13581250be60c4c2f184d9200211cc4da8423035640842e2901b035e23846e3821b85c2077c04ac0950f51077e78c86b2835f20340d78547131106be47b890515e2242a0c4c5671ab6406426c8808827b049440e813d084206bc15a82b1010e086c2aa902517e206220d7c21b0aaa077c02686ad035d077e10d85552032021c21081af9b4a0c7209ec05d024a0dfc0d782b5141a0ac42e98299010e42dc38580490aae10841bf83ed063a117409e83b4835f049440e8303009a1ab421082ad009a0bac1bf85e30cf6155c0ef81af08b60c72181c37f06050bae2f18193009a0ab40e789b50a6614f411641939f3e08ba0c4c90308b1049602e8125031210142aa82eb0326014419d464d8bce461222cc98908b1064e175881d031210142aa819306ea0cea0c9d025037215541979005048e2fc422c8547206e1d743b1875b0e421adc3198fcb188a1e4c3ca81928a8f12048964459922a23dc482890b0c2a451a175c2b52032174c2e382ea880b062410d433b88421f620c4c05d031204962b38d5b0686136409241fb867a1534135822c831317cc0fd833b03120ac40268359035e06a45c04189831207ee78381cf03ae0d6415885d1080a07ec34644058be6171469743c3928e297a1acc5e3055a3e9219dc18920310ca62f1845b06b221d213fc27f08f10c0e80c80e1216d02de1b787d880bb0174181821b0606081c40e805d08360cbc15285f31f560cec15a82b117fa075c2e8829906de335485b837f0fb205341108d2f04d20ca409e810b016d0cee2f1833b009a0ab40e78fa4867717cc80c822f044e174c29d82ea8607017440e8302865309bc19d43038aae0c0c0318bf08607106c1b7840511d23eb2175d15b068509fe083846e8437153c85f41898aae151a092d0eb0562174c2e3909e81e317cc599854a816f216c3af82bd05d609fa043c71921d9017619e8329103a0dbc8c88343067a1074137859d04ce28ac043826b060620742c2832f054a116415a8189021602dc41f812508ba3b2402e8a0911b63bc41c88ef280bb03c449a88431f7201740be8d6f0afe086c786405d9da2281c7758eed00ba3b92092c85b1292049205bc60b054a193405b83c31346275413f82bd012a28b2326cd651d92401442d875f040e09fa0c4c14d0d9604742348ec90c9a062441f88da831306246f78e631cce39847298e1300ba37e2326c9190d85116620e859d1456021c3fd860b0b3e16141978111020605343658ec9058e02dc22c820711860624078864c88b3053476486cb0ff6154c290896b01e21164480864c88b32384361840508b125ae0c488e10fa620320c4c96b1129049642d818907160e447b381251ef506260c481251f01282615282bd05d5281e78083911df127566f88e031c1237fc6ef8dfb00ba) (q (ReplayFast.packedGroup 6 0x42f205bc005217a09a404480d905a20134186834f1a7e0cb42f18ea5170a3fa42e682891336077c06980b702530d9c7c840d9800a013485e830d0762008c1368129009a0cb475280d91b1504a626383db01ba411206cc5cd0b9208dc11290188113013400280d901120c34752832d009a0c347f4800b0bc602dc0a68d3f03f63e4205bc591025224243064089800a3fa405b841b1082022205bc47b000a3fa45c2814d016e160a0a6d00706dd02de0268d3f016d03660028fe9217a0d3c06c841d0111036623d804d000a3fa40dc8b850b8e03744c790bd069e34fc1ad832d01b20fb401f8115021a058c401847882531654112896081b3436c75281cf01830d9c32640b7883603041dd80b6818306e4196822512c2062486d40bb8bb60362044c14d044a06aa002c005052a17fc2f18b1b01761cac1ab80c10112008c11c84b908ce0e9205ecb17244902ee06080051636008c14a8129000a430c5068b1b01820224063902d236a013405d85c30bca46a44cd8361017a044c0828477099606bc6e3887f1e8d06be0038b3f052d02f602690c3000a46d458d80890176283401280bd0182008c14a81af047212e41d2846b065106be06080051636430c8da80890176283401280bd00460a5422f92070471030604480051636008c14a83b1047102ee5068025017a0a542ff85e30d4a09fc33a80bb0c1a02042b38421035d022604480051636008c0608355052a04a63a1823881830014816836f1636283414a8129018204140118d8f08ee46a46f98674818303041ac41298182001450682950ce23a62060c08901820014816836f052206e458d8023141a0a542ff85e3044a0884094814d0bfe1b3425a823882530dbc063847b020e165c09440c1800a40b41b78089141a0afc8da85e30182107c0d5cc6f03563eb41c48fa6818317fc08987d90ada13d2044c04d000a40b406091b52186022450680c716360a542ff85e31f5619c418183d916de1cac2f2846308da10742cf856f13360f741f3836f1d8a266c3178b3f0eba11648248b0087bb266c1ee83e79b8e3d1c18c8c4c87bb266c62684ad0626157446e8a23146a414c51b43d986060014060902d06de013450683d9022610742cf8c6f1b8e3d1c0d5831904de3e421ecc30306b3001414a867104590c0e0028b1b052a0304816804d141a0a440dc85ff2186178c11283030e56118c2368329832e047a181c36f060605342ff86cd099219d425184a10b9e46a2181c0250ce20dbc063847b020e02f419481298606216c3af8129057a113437f86230aba1d9481b851f14ad0c0e1b78302865317fc36684c90cea128c2508db723510c0e42d875f057a288c51a8613147906ae1c783851f6904a642d875f06ce0d8c46440c18836001458d8025052a04a4338902d236a430c0448291037228342ff804d057e0dbc1818669020a03046e38f4703560b7c91240c186de31bc7dd8faf1eba2dbc06086af120d0c0e08983290fb10afe094854e852f2c744378ac50dbe28f2094cfab000904962b98b30800b001409291bb0b9a36a40944159929e08ba094c125000a24bc092800503a6207c026836f000e07ec094854f0c2a160c7d8412997fa074c0aa860b1e0e04a40898d7a82ab011c1314125800a2ff40e991bb052e171c2e990c302aa04940ac82d104ca089c089810520f5056600291bb0b9a05540268d43218615ac15f81d3103e2ff4063832d02b2001c18183e704c50c0e0e9830306b20f0e2a78cac86b317442e981d306fe2a541af83d905010c0e2b5826904b9056686d8ea5039e0c0c1b3844d0dfe188c2ae87650bf616a428b4155800a074c40f8bfd009a0cb4861800702aa3a941b7841b02b207ee21b8459164905667c688a51f7a04444be8f1c81a7001c75280d2800b01340fd8007000a2a0c4cd8ea501a62a0c4cd87710dfa19740038ea5097e05640dc8fa90786220c244847082b3266c15a9019018e0a240ac81de83f701340fd90db000a2a0c4cd800701a50c0e7528481039d07ee0028a83009a176c00387710dfa19747528437192a176c15a9019018e0a2419a81de839f3bdc18b8319140106ae80582df086d06264c48437201505661b3833481b3177468c84ab1641034e54e8a5716ba0a3c18140058356075c0e781b9009a03641ee8ea5000a034c092c88310e9034e4cd8124800b013406c81ab03720f74752899b0ee2197406981d7039e00142888874800b013406c81ab03720f74752899b0ee2197406981d7039e001443a40d39336034c0ac8b5c81a710dc5c78be316c5001621a83dd009a03640d5899b0ee2197466a836f1d4a034c0eb81cf03720cb42f1854d0be620cc1bf8c8706be08dc6a38359032e0a243a381df000a11644428be31119034e02681ab01b2266c0eb81cf03720cb41ee8ea5010e09141fc84050562034c0fd812583123ea4092440593361dc432e8ea505120a6420281de87f30dbc20d8fbd1f1a3d84432843708b212aa1eec04d01b22d2a0d5c1ab20320a5c14482b501c2034c063804d01b20cb44cd83dd1d4a09140ef83f903f60624181849b096222546e3847d0c9602a454b43f986de022422c8f331d7a3e3c1fc8f5e88b30d8c1b38b04886f0d941b38af6880b07ec0c48d2502490fe6126889487bb01345a543b599422d720d5c47b20320a5c14482b501c2) (ReplayFast.packedGroup 6 0x107e241861287b33ea40d941dba3d6076a14bc5070cba198c6098b8e83b7076c828804d05030afc4c441db8502179c821848308f641440ed8435000a278c16d829714910a0682881db086a00144c4848313c60b6c1a88a4883b72624241841f20a20a0418d81da85030a0420f905107b2262423d84350bb20b6c317874b08860a5c6218a4a888711ec526829792ae0d62140c29707b2153c11782290eae0a0220fc3d91312120c0029051138a279c0d985090ae614aa14bc98909060a5c16d9051083e0c6c513441f8bb218bc3b8874b0cba41441ec82971ad225dc6218974852f0f644c48483000a41442ec84af0c42081c19789c5035a24844f38071138a0d9414b43d987b21f443ab873e87b32624241844307b210d482882db144e107c1a844439312120c1ec90510886256c20f86b512e5110e2ec84ad0aba35a41ecc00520a2110c1ec89c4888726240029051086a06cc8ae836108f6110c2158fa28887179c00285d9067a4744189871503d50f6600285d9095a15741ec4435886a414421b4435a0a226242ec84ad095e188c221855d20a2262421a8207065e1124241855d209a2c62224c47f06d232640d685af1955110e240848315dd10de05e8988886b4144217c0051c32262220fc54d18d5101640d87ec87f3071458341f3896e07ca0dbc513036d04060118100867f144c19f43ed885e3932079ce7501e50fa6697855687cf177484443df898e3a0a062c4b7018906de15081b687bb17f42ea43db915230421ecd04d03650f36428853b233d0d560c0835486bb12041b1835c8787437c4e943c18bfe47c21ddc42b090e237a1dac4bd0fd50d762ec862f0eba30e42fd41638902058a1adc0ff09120472166c57305990d6642883151d923fc21abc4c50ef10c360ca80ff061a12247fc435581fe045a19fc29d067d0d463f58329896e0c5621584870bee03fc83d430d832a122407f811a86070b6c49080a913490b468478992852f10441e641f783ee0a5a160cd1d1d2222ba15fc2c105ce0b6c15f42c1a31a0b8448e42bf890622fa14bc8c505b622d212cc9d713ce39bc4cf42458906293211bc48313cd07fe24189c483d7120c4ed41df83660b6c2418a4a83af180c58941d385820ba41708a1282c3058460441cf890e280a0b0cc6715da319c0b041ab956e2bac1d18ad083130b7452d416184ea25520a6c56904ce45a412f83e30b3904f65a68885030a2b82094cb1d06d22bfa078c89512ce10344c040d98bb61b02045c3a30115015e02b8b5c81af104467d40d3931645744c04005800a07e40bb40bb84b23fc205bc82b0af247243be409584ca1512044cd7f200501ce78f83371eed015e54e82331301001600280571dce01cc14a8b85000901ce0398583000a0134186832d1d4a0f0a039c0050bc601cc2ff82950522283485e81d701ae3e1a039c005170a17cc02b80050ba601cc3a184d7217a0d5486a407381ba12246f54057800a446c00290bd012a0224835804d000a01cc04a830d1d4a0cb405b8361069a0d4407880571336034c0c48fa080af24240748453089e0ac485082890246015c7d040b7804a0914026830d065a34fc75280d3029a07ac0948160812b0224039804d065a00142f1854d012a263c18680bb098e02dc1b081ff069e0d344cd80d300161b3406c813d031323cc0b090b3130e2d8c6508a5a816f022405d8567000a131c012898f009a01cc122830d012a153419685e31a7e034c0a6816106ce357c366905906aa3e244b080b70a52088c7a24161965e15e4595414d9f263d941b381ae81770014044898f009a01cc18680950a9a0cb42f180bb069e0d341b78909001603a43d286cd056242841128289024604f402bc05716b215e45ae405791e6015c8f0871e827b3e5c7ce838b1c9502ee1868d3f1336034c21b90b3016f45745b14095809a0cea044c073009a0cb40028089016e053411e818902c20d840ff813d017606ac317877d039e02520d5c32d1f4105860398005016e05840e94095835602520e9c04d065a0c341e141cf89aa402a0d7cb2f08922a120d5c57315ba29945294189816e153a0b1cb29164d0586026800521b602dc69f81cf06ce04f20a6c1d31ae504f686d85db2166260a05bc073016e07aa078cc05170902de1bf800500e6007c01180f104423fa2044c161016e0d340a680051a7e0134044802500e6058c4c7832d048a3e447d08c89027a0d9c5934163809a0c520b0c37f016d053605b837f0a9d02de002804d065a02dc005814d0bc605820a6c0b7000a05345c2416192120dbc0748bfd157505362e98598816f00141a7835d00e601341868ea5065a106c05b86151f2e3e741c18f9281b308947f440b79dde17cc6978fe880e70134196800500e6022400580d9217a3a7c05b40d9800a42f4002807301120d3469f80d904d20b44026830d1d4a09a41a6801f065a07ec7c58f5f083a02147c68ebd1eea0f04125895c81b301cc05bc37f0b0502261aa90bc80e701341968005011202dc0058e9f00e5034e54e8a5713020ed45924087895a2cfc42f855d088501ce026832d016e002c0028089098e051c1038d431b160c3413485831d4a034c1b081ff07d20f7c0438b8501ba3fa42e985c70ba20a6482289a70996346c1128161082a3d847bc8ec11c92092c03940d3800a2e142e985d106be))) (q (ReplayFast.packedGroup 6 0x145c2d4911886b3176c11590b313e90b3e20a80fa844b0714115882d0501080611581b283b7076c026822503b6080418642258402089416742cd838a0a02112c22500f90a062ed87f484030c6c0edc22503b605dc00283a083b708940ed807d226e422a0f1c1f509120bd40c8855f10f6153c03081e306b5076e0ed848905ea112481441f5853a07d20edc22508c601f603e83291d0e0a74100919e80fb401c21885f700ba076c03e8314844b213411241e590a20dfc24380ff207a0794013820110f108968f5822505020b3407f835909120dac845848106ce372c7d7836d1136013c012837f18390db682b811c86d71fdc25e8879040202b21acc2cd119e0894140848306b2422c6858a8686b3233c24185e10856121c4888dcd09961f3424b8e8707b50b3614081fd044a3fcc8cf826f17850a0614082f7091203fc2fb8225059a15a42cd8f630b422da4814908d04de3fb42df8942859b0a041da82cd1a261f741e142cd8bb60d9c1e1848f131215d41c78c6883f333840fc82cc860706e41ad429f8b9a16fc61f42818502401c833893685030c0c140832906b10a0614081db090e0a7a1adc1f904510c0e4c4906706060ca626187ea8607076c0e68329015908964268303044a0c3411282ff06b3422c2f391ff0ca90c0e426822505fe0b3e8f5908b20ce0d9c2f387db0ca90a7e07f819d03ca0b3c14f826b233d0bfe07f848710a2154c1e6837f053a0a7c1dd888920390a9e1338a2a85030f6c46789452115089615382ff0a9a15a42448101044a0ed407681db1e4e0972112c48903220a0443d8223233d03b62b4800503aa0884112919f06b60a0407642ff8a9e0a9c17ac48905250a9e18d82a6859b099c7f942a7800a118c15384c30ac2214448887eb06d60db429d829f1fed0a9e16682f50ad215342f382a704ba099c1328ff2854f001483385fb0eba1bec39081b91a120a9c28e85af0a0e111c57942a7854e0d9c8be42f58a9e07f407f8b49239617dc7f982f5044e018414f837f1d190bd62a781fd1692472c2fb81d5053e0dfc13783e8859b401c00281db03720884166906710790b3624391a706b10a9e1b3836515550a062e685bf189109660898115172d08de02681de83ff001406e818f1fd201ec5cb873283bf077c0f5d0070189077e0ef87410189077e7cc898880f7036c03d41ad989636720cec02520550316003804d04b207fc062879f05e607ac0ef82db03664144170832f033a08da062c1eb03be0314828832f05b60b842ed81ac83d7077c16d81b304b2179c17a81fe83bf41440ff82590986179c2ed87710ed6410c32e847b123a077c2ed8fa9054e2cf20d6c1eb090606b464189a484b30bfc12c804d05b6179c14082cc84b3013417f85e7059a47fc12c42ff800a26248288f98818b031400342f585fe1f6a168c20f0a4d0b3616882db11550a068ff81b284b344040d940c5a32203120cec5730bb63ea41668c57033a31a2122c4d720f90316003804d089e0a0417a81ff0972001412c856b048a0b6c82881b3085e10b4062920d131211ec5b8910f07ea08da122c25905ea07fc181824503fe15ac2f385db131212b45488e8508bd096600282f503fe12e4227845305b606cc12c842d018a48344c4847b16e2443c11b83d507eb057c1fa425985b606cc2ed82590ae64674907891688a70bd42298245931211ec7f88b71048a0e7c1b0848319d6292a22fca4b1e8628e2229cdc71311113e0ff8303931211ec44184b908e10bd600381ff1dd20bd414084b908320ee40ca86f90ade13fc23d8c6c85eb07fc2b384b90bfa0c0c19e90170c1a0c4c13785bd05ea099c663825f044a0f4c1d2876f058e132c3aa811d08f6224a181c1ff1dd2176c227845305b606cc2f384b12086192c241830288a7113c0ff8ee90bce176c25690430aba120c52589331889113e0ff85c50771110e21186d0886b0e7c2b143b988320ee20ffc007009a07fa20fcb8f13ca1c7a0ffc43503fe107c16d81db037237745134435883e30b40ff841f03b606e42f391bd0efa110c21a85b105d5110e34284cb1ce6186a21ac2db03b606e42ec84430e1907fe20f8c2d083e41444c885eb03b606e40d981ff1fa9107e0ed81b9160d079e2a6901683b7076c0f3835d1562107c0028ffe883f076c0f389c706bb117c20f82e503ce0d7420f85d91062278c20784831dbd0d761ae81e703b601742d3435d883e079c172835d13a1107e21a8005083e079c0ed876d100d07d60fa919e886b076c0f3841f0bb2169c48884cb00ba2b4c81c84e4883f076c0f3835d1579079e22f81e7083e10d422781db090e22a41498350889f076c231841f886a01740ed81e7083e113c17284811381113e2408aaa883f076c0f3843505ee107c17289c10cb2270a20fc857155626bc55680cf21a5079e21a8713083e114c21a81db05d20b94231885112220dec2658989231a17644c2862f06260c5c39689431fe60a6c0f381fd0a5e26a220fc43508a6076c2278911099626141898ff308ce107c467446790a20dec2ec862f0e5a079c29781fd083e2b52231d0671311114e229845f8e2610d222dc3690895114e21a805d089f076c2ec87710cba113c84585f10ca9113e21a898908f603fc89788090893132c224405d80ba2142224c98503f239a2221c839019e288a21ac1db000d) (q (ReplayFast.packedGroup 6 0x2ee0ed80b303ca435c2ab80bb042b0b4c81140bb806e02cc05d83db08220d942bd865481770dac19440a583b602cc0f280bb0f0e02940ed80b303ca02ec01b84bd09160892052c0a52045079601b80b3061903c62ed876a806f07948f580b3006e03240ed85db200e19542848fa922ba1dac0dc836101e226f20f2d1eb0166076c01b89bf116e233c2ed8835030a085414d89430626079210ac0b323d6233c0ed8037137e20d40c288b70bb626b418b81e58caa032e7d482150d8900de06491eb019600da0d7c4bb02720c3c21a8c36819702cc32a850903b6176c80380cb1d9a0a4c1888fa90ed60d841ed81b901e315643a940cb85a2239201bd1eb016600dc0648569119e076c2ed87870caa3ea425881b903860aa432188e5217201b413140c98166076c06491eb0166076c05d91150ca902ee45182e312a9029606782cc812306bc44640799656033c445403783b600dc4fd89e9016622dc2ed8acb042a0f6201bc0790166029401b81db012202ec7d48654817706e40e188f7052635cc1b483da8123401c0524079814a063c0488037014a01e40ed80b3031e02ec0e1900b0502031c5cb81fa8177176c47b88d509620a4c324836911de35cc2918b9680f3063c1ab90cb100201e405d8fc7048646aa05dc0df0166076c79585570d920f0c20d91971dc60aa479b40a5819602ec05988cf03b6176c05284ad0ee2070c2ae86fd01e102ee05980cb03b6435c01b85db017617fc46790690c5e0f6c3a5821f0ca902ee0ed80b30f0e176c258864b0176070c1a840bb8166076c47288d506060a347858ffb121e08c409382ff090e23fc0f280bb067e0c820d2c1c30501032e0ed80cb0bb61dc437e84ad0aba069443e849f10dd06960ed85db095a15740d281c321520a040d7c0cf165d06960ed85db0ee21bf4256855d01662414078c49f11ed032e1a8832f0166076c15b81c3122a0bbc35886910bb612b4302862f0e96070c18a848d122616248ae403783b600dc05980c9916e249c0e083d8806f076c05981dd163e00dc1bf40a5850241c476682e3019e203a01bc3590192076c19780b3163e0adc07891bd1f52051c2ed8281095a0bac805803b034a142c286850701962d9c3a5868904ea3a9c2c78255006e0e4432280a50439032e177879b0f3a23dc35880cb003103c60ed80f081930d640ed832f01660adc0648b9b04622c7c0d785db050212b475981a51d4e203c1e2c0cf11ed06be1b9828081932c7c2ed828101923ea425681a506e63acc7538ebf035d0dce4b380cf104d0d660ed80b303ba0d644fd88b7124e09d40e0837286ff05841b9c5571e610d660ed80b3163e0d46140900b018e0dfa064cb1f05de1e6c3ce88a3101e1ac4115828105d600ec064850b0a1a006219ac28d0bb6447c0da431186d20a4a181c5db06d90b460e18fa8852f17b42ba82970e9a162c10a82d085db217c2d78c5a810f176c043421988561f34056420b8416227469d8e148417085410582191c390b3e093913283c715e434c41018da20dcc18840b386361f9405940ed891204042b491231ec609a4076825c8167076c1a880b303c60b3c17683030ad2176c5628b2b150a0c5c2f686b515ee314489142ed859e0bb40ed8303800a0d9c2ed90b3052627d2176c54f06a2076c5628b2b16622a1418b830317150b4e1b382938bb6402c3b882a90cba1bf419a422987de2dd20f1c1db06a202cc11482f5023207ec1494119800a078c08c4293800a0d62114c0b3000a076c11489bf13f6249c4d6831705ea27d42ba85ed052508a60ed8351000a0b3c1148ac516562cc44b38a85062e2f1a167c2f501650a4e3a4909084530d9c1ac40b3863602ca05bc367059d02ce05b80b303930d9c68940b3816e0d9c0ed80b3040600145a781c913e9080e07f81fd0a9a472c10140b786a2076c0598b1d05da07ec2b3829303aa2cac11480b7165d0a4e169800513b203fc4b38293038a2cac1148b8f0bda18d2176c1db06a2457459742d38626479c8744229899613342708b1483ab07f42a6887903aa08a2149c1fd0a9a306443591cb1aee2cbc54290e9035e0a242b782d283df105410040b3816607bc1a881db05da0d9c149436d8bda15d425684ed18990a4e0ed8b1d165610542ed82018aea31a2059c1fd03de02cc1a881db0bb6467c17685cd0b7e0db41498c3f08f60d9c562820116390db617683670bb62b1458e8acf12cd0bb61b38b30859f176c3b886fd095a157428b85af148907be1a8800503b607bc17682cf06da344c5a7436d88fa0db2167c1db163a0b3c59542ed83de02cc1a881db05da176c256855d078a11ec14942ed83fa00142ed8ac513b22c7420a843b12ce467c149829f08f608065c4886e839311f40e441ef83b62d541a88b3108fa00144fd81c98bb62cfc154808681670d440ed81fb06de106c1e181c90166402a0e4c54f1f5902ce0ed835103f60dbc20d83c30bb61dac4b48201048e081c15b852103fa0a4c7a6847b033603fc7f991a703de3bec189867f0d0612cc807851b039202cc1768b3f22662a121b6c5db095a1dc42ae86fd1ac62cac54989f484030d440ed800503f608021a8c68706a1090e1218b9a86a30db41a843c39f7a10fc5aa43bb9572009a1d0c3610a3d08068ae820101a50dfe1b081ce86b3176c1ac90b3130d0db6243829286b7) (ReplayFast.packedGroup 6 0x2d645b18079043e2d9455287370eee08c466381b9009a0d9c4fa86ef0686063c445421f80162cac5ac858516c62a9439b861514b9002e5ac800b0bb600cc1198a5a80172d8c5ac80790ad20b2c5a0821f16120edc1d1800b169e01e41658b410bb600cc52d82258bde0c7c38a400b8bc22df40058279011a1d043ab421f96b2176c10f88fb169d087e0198a5b00f20c7c2f782cb0e2a2d0203cc03314b608944459051169e01e411f821f16121e7c551824313ea177c248876b1d122d02121c079047e087c584879f154641445a78225111600cc52d8ee909222d0210fc21f16b241445a7840f0bbe0d944c3822519ee222a11fc23f130d01e603c821e847f2d945ac919d16c501e65ac822500f200cc52d828b054a2cac2ee8ba30e1908ce2f7831f0c2a3132112c741130e2d8c0978aa3043e0cd45ac40a98bde02a20abc0710962190c81f8156831300cc0c4421f809a27d210ec367235908660198806842b00cc8bc4203908a033c51e42018066169a0fec64100e907e64df90a5106907d6019894a83cb29840ef8a5483b70dcc49341bfa3e6076c0df8b1f124d076e48581bf130107560628b1f1a6107062bc841e815302a418f893c835f272c16c8a2e823300cc33740ff80661f7a079c237000d03b601988d081d3177c2b985a50c5e1dac3be89690c3a124c49240c98a123f3c4658708817716fc18740ad92a602b451e40b3887a371a056c0ad12761314074830906c229e428480d8815b142404480b3147a374438f87050ab202b452383a31dc231cc2b28123141e08c453840b3800a231c059904f0e6d02ce12380ad148e31cc8ce8a0f14c217fc079812e815b297c05980ad141d02ce14a81ae815b02b40268a20815b02b41198a5e815b0c5c05980ad14ad02ce34a89690dba0be44d08289170902b604485db04a209cc46380050dc22682052d093148e049c63c4089838a07044d08005118d01f61cf89b880af0714146823317c61c7c39489690c8e0d4c17c403780460402019c84d006600dc8f5808913bd00ce03e803700660c6c17a83b5226e02ea019c03300fa015c24e803705ee0bd459d8b59076a03b40f2407d814a01f40198057006e47ac75b900703aa07e424180bb13d6271c824840f06c61d743b187650df615dc318844d073a41cc063805b06a902968f5807d006e015c01981d513d6205c75b848320921d743b286fb0c6202944e38c9f09ca26dc265891101760d8c8e740a5806e00cc8f5807d00ae07544f58eb7090641243b286310eb63f2c07f88170bee0ca405d80a50972345c265861709ce2b7203ec07d028e015c01b8b4d093a02cc0fc847d160a103c5ae8fc50d1640bc59d839f215501f601b8b4d110a47ac570818513e2127403e8b05019202ec05e81fb0159032601b8b05081e046203ec0370066015c0ea8b59169a2b840c289f1065202ec05e80cf00fa2cec25c8d1f16ba132c4e4407d81922a2a019c1db063600cc01b86c709120bd40fa89eb00fa02ec2ba848121ca138c7e641db80660c6c01b8ae1093a214c17a836d16b100ce019803703b610da056c96d193d00ce18d80ad006e03fc4298b4d160a104c24e8057048e0adc20d81fd016610f423e845906de3bec59f8cf3006637d20fec03715c22c1424e8185023227b405d41199222132c27440ad863600dc0568057169a03fc24e8853053e21ac0f78b58815b00dc18d81f51d0e12744298b4d017a105405640c9a06231da05dc0bb164902b64428edf15c1015e01b80ad0232022402b82f5023202b401b80c913d6120434e411980ae0c6c18640ad815a015c186803713bd02b618d8057093a00dc17b8b3b05ea2d64056811903cb2c144248b5c815b00dc17a8b5915c20db45af407d897a02b202bc07d00ad076e0ed8314814b205c81b87650c6207944d580a483cb0b9406790d31591029654589dc8113208c17482e7136d015e01b8b4d006e27c402b82e30bbe022401b8981037e2b843c68a9d051a076c59281e5110a30d418980a483cb177c0678e708113022401b8057093a27c459d82e3099a2b8418a8b25017a40cc58285670f1a2a740fe81e5110907f606788f90d71015e01b805713e10226044803716bd015e01b890b006e02245af85df04062d645ae8057181a0a6c4e6405780ae2d74287857918a9076e2fe85e1096e076a0f2c4250c1e40bc7ed83610dcd022601b808903ca0b9c4f181e50906105404482e7006e248c81b827517b5079601b8b4d011200dc20a849d1d6226020edc2190fd50226044807d806e01f421b4089811200dc5a6408992c6022401b890a819300dc03e80bb93662af2059c885200e2c92044c963011200dc20a849d15c2364c4c04089893a02244ab81fd233e3fcc1448313006e258c4c08a9d014b06d45ae4089806e10544b1820116b101766139106806f213401b40418ae606ca01bc1db014a00dc4ec836722ba06ca01bc0c900ba076c0598037014a0c3445b85db0aae27ec42e829713ea17d41b589d9179a0d9c176877118b61d2c23d86fd0a0a16bc2c5844b0ade03fc06385430082047203dc569202a064403f841900f6022454d40a583b602cc0f280a5006e02ec80a9023042a0c441ed4215806e02942af80ba814b076c05981e5042a029405d805d8ad200dc059805d0916106419085a1053a08fc2a985f51a65))))) (q (q (q (ReplayFast.packedGroup 6 0x74e2ef81eb0f5a12c432381d283d707e40f587e283f3019c0328c7c83d7177c035806905961ffc44887fc83a7019403490750fe106ae002829c818300cc11b80c10bce06ac10a82ef08fe2082060c1ab006608dc00281d3090200cc0628fe9037206ac11b80050182074a0d5c03303d5057e6128c170b0e30ca080c0d50a4a15ac78a810102be0f3c49441018066035483480e38bfe253206ac10101ca12740658201050a077c2578621081e0d941e3839f0202039401990070196080414281df018a1ad407685f3081e12743b8902701aa038c063832b0bc206ac2fe84b7058e30dc4098e771666132c175828903f2441412d41ab820203941008285060a13340199007050a032c207849d000e06ac257831b0c420d941e3420182020394065849d00663c5425e8361109e1d0c1008297095e18840d5911c840300cc2f08c410ce5040663f842b090e39640e7833502420114080834d09b211bc40585c70562032c07686b503bf08040ef89f0866b31fc80381968657401c1959007008d0cae3b481ce86372d3409e84e88547453c13141a1804e0a8c904417586de0dd40258174810702040d0808284270c6c705420f86ce083c71c82131e75083e10789588653002c019823701d90c8e0198a56863700841908198806f2a246878037027d0bde17b8f28861b133482d42ff863e3b2a0e6c2ff039a22d217fc91505fe013447142e380660c8a05dc2e30175074e01981d2861300cc40241df806643f20e6c033214504660ef8118836f07340db429d853a27ea183c0331d290c16019878a819b00bc066414d84de0532181c0331fa507b610881ec83ef24540fb88e305ff00cc7e041f7809a07dc48a42f78a0e15d43be877f0f021c84331890c850b00cc14242f593d20bbc4f142c180660b02177c033046e0a12176c5df095d0bae3a8830685ab2bb414b82a5000a02ec48a42d380660b4c4d282eb05aa2332169ca0505a60bae5028005134a0b6c54b42d5809a29a416e8a0485a70b6446642999b460e1c6c64089811224ea13dc3bd06b909c62ad81b284ab0b644f041ff8af207a48f28a808357001c0d5878b132e0e8c7b641d5897a19e20d7c1af11dd066e2bc81b28307080c4d040e78066297a065c033132d02ee16e80a48053159c01484b90bfa04e40734029805217f425c85671282032c098818301761d3c07340bb819600a42fe84b90ace2504098872f0175060e2fe84b90ace250403782548177159c7f0818307e500a601480bb0bfa12e42b38941026e0c9c07f41378c1a16fc16240bb8ace478c2b38029097204dc01481d50176001c0cd40bb8ace032c05d84b903fe16541958270817704e405d8c908337075406585670972066c1f883eb00962e9c54785bd194902260448a56833707540658419025e17f425c8567128212742a686810336132c12ac8470749066e3b58fcb001626ec415819a83ab00a42fe84b90ace250403784a7017618320cdc88d165e2bac23e8f16805317f425c85670052039c2fe84a70c1a178c03740298ace12e42fe860d0196159c25c848d077a16f42f185e10ede32941d2813b060a00a41f98e2b04ca09a42cd81d50b0a081c2a68fe704f633246ac8d4519da35040cd82551d5509ee13d8cfd17b233e4660886d0c8218b213dc27b053227e45f5429983360a6433f86a11d56442c60142998d2242d4436862d17dd09ee6728cd719a6101c36741d58b7616dc2df85e30aa64434234845d05aa411c0df81d5080900a62de876f060a3294065910904f6106404086d304ca09a400f802905320cf40cb42998ace166c1a08c970b260a6465e8ca31936323c65386d519250a662c282070b260a6469e8b9d070e350214cc2991ac22ea46d38d9519f205c4035840307010a661698299070e2e42169cba51b2235f46ae8cf5080e01ac0b8838085330a641c38bbe8533016436a840719fa33c4035827884f716f465280cb097207fe2b38ba68197159c25c85fd0c1a218c37880cb048216fc2658567058a0c4c137859d0b36102c20c832b064e07fc2a687de83ff3f4c003800b0bda1a3c4b840e7925a1832065c0cb09720e942de85671481032e431806e814b00cc52b80331342231c176893b014a283c14881b905d502b65d9800a814b013401985db014a29840568a2f0ad612b47428a5e815b00cc510827b0bb622e2052c033144202b442282f30bb60294517876b12d2032c51e80e5103e0ac40ec85d305120a6485b8ffb06f2049c52340cb86d20b4a052c2f300660cb47528a21015a21142f180cb149e1dec05282048197176c01981850196297a056c5db006603745c280e7141a174c14c8a0f015a0f7c263807f03fe0ec40b48a21134e048c26589f6815b00cc51780ad14bd0bb6019808905d73ea452f42d38bb6402c2578c5b0372188c64e429f84820c9c16441f7806607da14ec9ef04a3094414bc0330ca10a4e58e803314660b6c17089cf000a23c213cc7a112be1a7a13ac24f03ad09ce6188c2f0c1909562a4886c83bf00cc0ef840484a300cc0ef40e9862e03a2121c091036508fe75989fa84670e8c2d241898b561c52005c00b006623440c48005121d0626005818915cd002e00591911545087e00d813f00f30904164400b80f2002c5958b6316b22a9435d877f0066296c18f85ef19d247e203cc00b1656) (q (ReplayFast.packedGroup 6 0xdbc1f083bd04ea2fda01ac5e106a22e745d08ba900b20e145d2836f079e0f841de8bad16fe0ffc01a809d049e08d40b8817f171a3fd45dc43518bc20e4c1c68d791a820dbc1f08217077a09d45f5422d9722334c1c68cdc83bb003407b81dd0326155a092c125165d07b62f082e1244d07765de8dcb009f18243038353243e013c0a48272801b0774210854f177a35c46e9800d1b960e341a98fe71b4500366aa8bbd01ee338c10b84f9197200345b784651b6a319420081a4801b2ef407b8ce31b46003414c4099814602645f041dd8a9e2ef40ee8d8d05320e4c22e8dca83c307144df403d86a22e9401e8b9083bb3f9c2a780f719c635c46d18ff5001b2ef40178d55042e18242f08607197205c40ee83ff1b6a2a7c1a783cf17fe0dc4006827283bb2ef46aa80a3058106360f081dc81ef06e4205836b045a07b45d280f706f60d7430485b70bc2178c0ef82150a3e1c9c30f8623072e11ec1818149183e46b41828bcf09ae040c27e40f79a7a028c2f180bb0b7616dc2f082991af208842a783e9071a33d4290856f1b0a03dc8df83431946133c14b81df042a0cdc8a38285031a13bc0b98d8883db17842f18051243e07b45d4836d0262091c1b780bb077a0d520f6c1ed00a2487c2dd85b70bc2181c2f1836f1fc20f84098825f177a09a41f441ed8bc20dbc2f1822d06da04c41238051243e02ec2dd85b7077a0f840eb8be1071a2ffc5fb82210a9e0fa407b8bd90a422f4419b81ec86db01446cb42a380a2178430385e303ba06743b0837707c20a8a116c5e303ba16ec2db80bb01fe046403185c51216155c116854306510dae2f085e304020d76828842086b317842f1820086af17842f181df042a0da4065435587c2075c5f54353872636321a8c031005e334218dcdb906350cfe7528d7485770aec51043358bc60a12198c5e323310cae08c81be86370e446c6430d809e1ab217ccb95175214a45df4271862e13342588fdb0e2a0c3432585ad04e20be217bd11f0e290b8624082e085df02ec48542eb82ce42b40b541759fc205d2039c07306620ccc78d424582fa0912174d0950fa10b9e3c086331f7d0b9605d88d9000a0852170c4830525056e0ad86f284f316ec90a4001800209e216fc0011161033600080cc85bb00045fa42db80020f5a16cc00107010b1e000895e858300042d142bf8002378215ac0011b61096e0008416848b00045e94019800200620d7c0010ca50696000867c81c302ec01988ec8177091402681af05c20b742f78033034a0994122826b017603840dc87c51d4a2bb4575917f15c103860d782e105ba02ec0d2826d00660914132826b0f8a0ad47f480e11b4209565768ea514e625545cf8aea848b081c07f80630349083e25a82448417080c37681d110e9080e0ec8bf8834b02ec10385571d362fc410390c6817702ec02681a4838722145a684911539069605d8207034a039440f86f501aa32040e741a5835e0b8416e8ae1158a226457540bb835e069417082dd137e06bc0d280bb05c2081c4f881c3033a0774165806313b23f84863820e8387070c103833d0fa209ac84a820a838706940d981af05c227c424e8207037e19b20d7c1af040e00cc0d28119134106be1038033054a013400380a4834b0b9c16c803314ae0b4452f40bb834a0b6417081af106a401c3a082f513b202ec15f89f0835f09540d282e105b202ec1038147035e070c6c383210ac20d8482882f50406124412d420393e22b1c0df900a838741440d282d905820bd20d7d051040e069417081af05b20bd405d840f03861e0c318903f1ff9070e88f91ae834b095410381190066069448f8844834b081c052803314ae070c0a381a5018e305410141a5840e029401981a514ad095610382c705b2122412a82e7017600cc52b8487147a10945788a5e858f122417a8487058302ec103811913e2276415fd1390365095601982c1149d02ee15f82e10176013412a42bf8066291c01980bb05ce01344ca40bb840e00cc15f8a1505d202ea15fc2e105ba2b4215cc03305ce0b6c45e424d85b628fa125c24b049a093c68a424b998a092c664422d857e08b45f882b9202e07dc8288905082a10847ad42b980660afc1168bf1118e08b45f882bf202e07dc15c82f712150afe026822d17e2405c82880330686060415f82c10bd207dc2fd87650c620ac620a84ea853f0f1445b425580660954523425b8066283c4d682d911a906be01981ae8403077c1b3821483d7223c2b9888c83d3177425841d383d21cb430087350f022eca035c04d01a901a64e5883500e2249a000c03300d601a400082e505d21ebc002878e80d7000416f806980d201340198001046e1ef416d87b280d3000401980690f761ec417080050f2101a6000803305b61eea033c5db096100060f580010fae019c3dc800501761e72033c00105ae1f5a032c8fd0f2e46ba000c7f100021ff40e987c10e7a1cec325806700ca1f2c1e087e280cf019c034911f05f90196100878903a6019c03580650c2218a440a87750f7220ec3f342018e82074e0e987e704021f8c12d8067002d096e0e987e9099a1f9a100c1d30fd220743dc85df0fce019c0358fd911f90006026800083a701343dc87fd03a61f2c3d586bd0c0a1f043f841d383a61e2409781f982720a7a0f5c0330f7d074e0e9804d0f71) (ReplayFast.packedGroup 6 0x9ac37b8b9482b32e742f08db9069a3f845bf862d172105065ce85e10bc6060419b8343022e0b940ef8367061a2e92017cbb9002a18242f1802f176a05245c1802502062e3427e84df050900be083810b068600ba055c0c520e100be2f181df0bc208540a08b830c121224060836720e22e94536816a802b005401780ab170e40ec5da40ab801a03ac303859d005e02ac00a81591b76041c0478c2482b3003407586070b3a00bc05580150b6e16f41c5839102b203d413f808f184105666c28465014102ae62c8de301ea386a050cd791b020e2c5d2402f814202ac017817d1b7e0e445dc40ab9a920e445ce402f8c0e003401780eb0a9a03bc6f18b6f0b3a0284408834500aa16140558bb117722eb402c83bf07f606bc12d8093099a0ea2055c3911b7e36ac200826d056a3402050c00d0c0e167407580ef1bc603d46c08ba51a7a36241fd817d056a09b467a402f81de0034303859d01d6378c29a8552802b16dc2de847b002a03bc2394015802a00ba02cd1df01562e72017c00d176200bc028c149184900be303859d01d616dc2de887701ea09fa00ac60908f613ec1ca8bb9170e00540a48b83004b040c1a1401589ba0cd2006c02f00b2089c2f0815901422e940cc836f001a182430385e31fc20144012834f02620fc400a8e971fbd02860068159176202842f085e307062ea45de854f0a6a2efc2c38033052e07d448f8367018a2cc20acc02f040e0164006817f1a0205646c08877070e36ec6cc8dc30a9e14846c0803123be017c31b862703e20af42328c5882b3003402c817f1a02477c01782070c12178430385e306de06646e1854f0a4205647f08051004a0d3c09883f1002a095c7158d27184a1fcc29886e282ff0284017820700b217841c8838b02fe343467a8cf906de36e441480f5077a2f646608d110b0e27e20bfc38b072a0e44050802f040e00342f085e302b241742a7852102fe36b46c280330a6a36442c3829703ea247c1a180c5022208fc60f417f8c12178430385e306de06647f08051105200941a7813107e2005412b8b7b1a4230843f98531034505660178059044d0286017820700b200342f08d49173a33b48ef80a10c6e189c1c8838b1a7a35046aa88290a9e332c66440a1872234f42f0838b1a820d346dc889b0bf100be006802f014205642ab8dc282b3155c82e402f805e02862ab8bbc805f003405085571b860c6c017409d813a05645c882111981056610b8208813b2e74664820d19d9016630385e300b202742a88265025a338c12e832a825b181c2f181a90319027604e80590a9e08ba07bc0f704ee0a5a095c91f010103de2f181e115c10276019822100b216fc136826b0ce242fc0038615067d016600685e10c0e178c02c809d01ee04ac5de8bb10a7614dc1108ba9177e098c5c883830b0e2e9414e82970332012c154891f1ba904ae07b8247013a016400685e10c0e178c095853b0a6e08841318b61025a37146cc8407070e0e344758d81176e0cbc1b78175153e18dc10a83bd068a36ac327860f075104b62f1838b1b4e161c475832f052d04ae006809d00b2370c0958dd90a7e14b2095c2070b7616dc2b7812d0a8103de04e820700b2003409580f70a7614fc6e18dd9025b04b482e8ce2825b161c2f083911b1a0dbc6dc83bd13f22ffa07bc00d0256027402c852d0a6e08845b080f71b4e0e2c6e240f78bc203dc6cc8407070e36045db836f0c6e18e41de864f216a18b45f98a9f1b5609941a583ab0ab6349a07bc5e301ed04ae04e8059001a178c5de8bb10a6e08845df8b9101ef161c0fa80d384a22c42050c00d0aae14b204ec0a100b2003429d853f1b8602746ec40a1801a028429b852c814316ec2db8aa0813b161c05d81f680b300346aa8d49173a14ec1c58d40806b092c5f08bd504922f72017cce30c0e178c131832a801b003407b802f006a153c2ab8521040e01645da809d174a0e140c98ba8813b2e445ce85e106de0f841de8b7f0c5a19145b9812d00e709ac5ca405981ee00bc01a85570a9e064c10385e1045a0d446a680591b3900d65de8ce31b96013c1a8402f801a03dc095803500e6155c6aa8ce31972085c017809d0532034c05085210c6e189c096826b1a19034e6aa845d16de11946e98db517ce09ac20082d91a1902766aa82170bc20dbc1f083bd04ea2ffa039c00d01ee13da01ac00d01ee2ef427b8556801b00d40958035001a11ec1a085e1171a426c17285e3081a077a006c5e3001a0cf407f400d801a03dc117400d813a00d400680f70aae01cc069812b022d034e08881930682081c2f085e302b208040bf8d4101a635e20bfc17f193635646238407034905fe0298bb70c6e034c6ae8ca31b22101c16340d38bc2178c1b7819907c238ac0a38bb70c7242d401781a717ca1d145e840738aae081c04e802f006a003407b85bf1796042c083833d044e064c0ac80d3000e01cc1c38d5d1a7a3644651817105b901ce19e85e300e6308415489be81a70cf42db80f7081616ec2df85e10bae181c2f185bd06c20dbc0cc83cf07c23a7439c826307ba001c1328239052e034c6c98254813b00d400680f70bc2338c6668557040e064c669838719a20dbc1e783e119ae2f541ff809d1876042c2bf8171191d02760bd857e806b077407b85e1045a00d45da8d4d1b3a085c02cc3871b0a))) (q (ReplayFast.packedGroup 6 0x2e0c012c025060500560078b870002000c2f0836f174a0e142348ba8801f003c008c001001a181c075859d17620e241c78ba901ea2e92007c0ef000211ec08f8033000617842f184f30606371c19e82bd00e50006001800d00022ed40168ba9001e2e941c18347177a2ec42ca8461170e02ec1ac8343067a04441338b8304d62e6401d80af172a0be40cf400f80022ed4001800f08c22e1a007c5e106de00040068607002a00c401e800f07c22a7c2ce8bb100b201245c88bad07ee081c5ce800d0b0a09a45cc801104de1a9c16d8ba0809317840258375001a181c1b783e10b3a00c410381990bc604c4110807f04ae2e541378e2b17322e843928b82801f00f400080150062081c07785e106de0ef45da802d17522e7400685850c0e178c5bf800f0b3a2efc1e78bad13f22e447f081310442097c5ca8267088a43ba007cb7f0bc20dbc1de8b9d001a161430486070b2a0fc41a78fe1001d00f60008bbc8063154c5de4015806202ec00a40318bc20dbc006860707c216042ce40158bc2181c1b783bd00022ed4016800d0bc600547f08131033a097c2a68094802b2dfc5ce800d0b0a003e4fc8b9080031784000800f005a35346c2836f1b720d347f383bd17ee3f8400a827519b900b622e8002801f0004001800f08ba3532007c001072200f4001800d014600b420c845d1b9611a462e800f16de200c29d8c85012e3412007c00300020e4401e800d005a11746e5846918ba16546e783bd014600c42c28daf06920d64197800f0aa6081c068400f880600342c285210a761ba4682855b001e34ac1338d6a807b000c22e8dba805b00c40018001001a1614661845d07a232ca000c003001a1614000802b072200c41c38d991a82330c1e88ca6805717841b7802d0006474c0504001800200ac006858501760e1c6a0803101a20cbc1ac402b805a0a64001800d014234f46bc84ef014616546c88461080e313c6b78c7b0056081c10b821119a233d4132812c8057313c69e800d077a000c2c2802b007a334406881a513f20cbc651815b17d100ae69e800d0146000c2c285e10bc600ac5f4804900a6091c03f82831c661a8c60f863b1e11014e02480811a962a32015c6090c0e01b440183f280030ef42f085e3000236746a0802b07c22fac02981d7048e093c3358cd280a7350410382170546334a015cd410146181c001800d0b3a1184629826d19f20844469826f1ac100062f081990c0e014c001800d0716017c015841909e20ee403a86671b560ffc000809319b500066578d49001a16142f1819d040e0002049ccaf1a92014c0068585042e0006000809280eb32bc6a485e1069e2a7c44d8fe117e6309466d826f029e0ecc6b3402b8bc206641c5805f000611840158c5907160034303859d01d601d48ef855304da081c68088d3012709bc6b340758b020032015c5e10c0e06641c5805f0006118400683cf07c2026403a859b1aaa2ffc6328db504de00ac1ff8d7102f60334160809d19c501d62f081990716017c001800d00ea00a426c407587c2000c2f08461033218242f18075028a3f945578fee80eb0f8404c83cf0bc2000c23081990c120ef42de848d11ce051c0498d4517de00ac03a86450c762edc5898cd7013b081c15140938132014c1ff834b10da1b9404990f30c7606bc1be85210aa6081c58985f9179204440b78bd080bf0ef4001800d0c1216f46dd8d4d08320f3c1f080a31b5e2fdc01584d9091a00a4473886d028e07f2017c529001500b60d683932109005610b809d0a76338a001c003005e00342c286070176017c00a832f20a200941a1818f0b8a042c2cd80ab0a9a0304016814901a23532060cc1f1fce05e2055c0bb0bc2178c08c880f21ea0a7c61440158bc20034017800300be00541b780ab0216040c05ccd850292307a055cd3d1b1218242f085e3194605cc19b80ab183e041c27e83031b0902ae2f181df017600cc2f0802d0362051c0554015801a0054017800300be18242f085e30b7a106418180b91aa234f46a6810703320f3c1f0810b074a35140b58305027e124c63a40b98bc2178c00a800d08320c0c017800300be02ec07080c10172041c6c28dc919660f847158173066e2fdc0a386968183005401780030176178c006805f0832178418180e1018200b441f83e1183d03062f181df083203042f082150b0a18241e88ca318160f8444c816b0485038605183bd0216040c6c28c29032e0f840168f09028e1c045fb405f86b200c405d8585065e0d0c08580d107263532001c02f002a00342c285b70b7a11cc6f1805f000600c405d8359065e0cf41a18267022209ac0688c4719da305c68a817d0c5624c439140d18146235a001c00d002a00bc2db85bd08e6378c02f80d1000634f2068c5e101c20dba001c0a30176313c0be80d119ea09b46c88409048a000c16040e1802a16dc2de84731bc6122430485e10bc63f9c1a68fe1079e226c0c983a5022e03fc08c818f2322038202fc5e11aa202ec0a083bd00be36246dc834d1fc22fec13a8cde80bf178c05d8d51014616142f0803100be18fc3538287065e08020a0c5e106de14e40ac8d88805f16dc2de802f028211ca0acc34306ad05060178bb9002a378c2448b8702fa17842f18141171a044420e8b83077a18ac32d8661216a420c0ac8ba5040202ec19e82671732) (q (ReplayFast.packedGroup 6 0xa041b080c71b81009600889e1038a21cc57c836500e2035a011c01316762c5405b90511669005600a8b47018a2ce200dc3692102116a009c01b0025005600980150037031412640158026291c59d801519b215a400887a3168a12b40f385190af2002a00ac96f038a3ea45a240138022278406289dc80230044007c005001d00460268033000a02ec375400f817623fa006c04d000a000c01988c70ad20a5418781230f8a0c4c2ff825f001a45945a88a77120a23fc2b88064801b00cc00288e5118e15a43e28313052a39d40148ce1120a23fc40791af22c61e12001c569052a0c3c512826102ba004c01480468003004400680010bc2181c001859d002a003c02286ad004a368c1c48dc2802b000c0088001071e0d641a1810f00a1003e0068607000616742f18d811b2234f4011858720a20a5a001c033002200042f085e30036000c015803d06b208542408149002a307c6518105066e313c0078a21057a09ac67a402b80360004008847b001a16dc30385bd06860cf40c7905106ba04240878327015610742cd8593110641ea00dc01108f600042db85bd003600ac3b3835880370004008800d0b7616dc2f086070036321c22b85430b363b5400581631bb1006e716800120ae17841b78045002200343038263005a006c0f683b9004a3552016c011001a00042f08ce519a6338c01282230c4a0ee466082e1005d00ae00680010bc635e46c680250046414407f82230a9a33d407685291b21008e00880010bc2178c0a48303197e307a00dc033002200342f086070bc60dbc716826303da41441dc800701ee0cc2008c0010022043400686070036166c0008011020a43242f18d4d19ba30a401982a9021232cc1a1833703be03cc4df401b8022000400d802500060424086834306b2361200dc01108820002008c0111b96006c0088c5d1a9a00346e780010b7e178c2ab80250a9e088c43580031a0a361415e835906ba07942c38dba803700340088d4d18ba000430385850b3616748648cdd0062081c1118d05203e01845b986a322162fdc7168d8506b20cbc0e5812a802300ac00686070022166c00d800d0c0e00043048dd918ca35546e183fd022a044c65c8273015e0afa00dc4ef08410046016802b0996003400086090b7e178430380250b0a167486484ef0226474c0188115040e088c03083430a9a467c011837500360f4c0b5801106b2334200dc5e106ea009400090c9000e006c6b9812f065a00d200dc607000e18241f980012212020c133803500360eea01acea506b23572011c001001a181c2ce840b00b616ec2f185bd000e002c011835f06c20e7436c87211ac6077a011c0230c1216fc2eb860707a60ec4131816b047208f401a8979104e3c5c4aa4025801a0092016c45d005700b40158001007604546e5403b801a181c2cd840b000216ec2db85e10bc60d0c14b80ff06b2077c03080fb1b1a0ca43568540805b000486480310446003401d802d1992339466e8c3b19be33046078115057a05f42048049191d00ee2db80010b7a062a016c0010056432401880610446081c01d8e2d005a045462e8dc91b0a30a468282bd02fa0d641978142805b00ac00090c90062018401d8e2d005a088c00685e3068600f407683591b2233d46278d89183e328c2be82bd02fa012605382de807700048648031005a153c2c282070c12178401d8115068605ac00886ad1bc5004601e801106b22fa201ec3591a7900464fc83bd04f6004201dc001219200c4016854f0b0a081c0068dcf1a9a31746e48bf7081201540be81328063000484a90570c0e098c2f180330176046407f8307118e242c0df8063196d00b6000802b001a16ec2db85bf044621ac2a6854b06f6000c1ae800100b600ac205839b0aee1d8c36c87210bc2178c1ac81df042a349467a8c4f206e0af452f402b801a000430385e30b3a00ac08a81130686023c0af8296805716dc2de8472804b00042db8557044609e2006c56f0002016c30485e10bc600cc006905106b2077c10a80250902031481b8fcd03221d8c265857722f613fa012c0010bc6003482880ff00c217841ac85b70b7a00940c8802b02260414137800f0d5a11d2015c001005604340068025032218242f185e120a2077c1ac80330b72181c137800f04d20dbc136813704b21114507833114be268402b8a208057003401281910c1205942dc860709fa046c13780bf04d2135c09b8144804b00342f185e120a2000407f80610b6e16f401286ad0436003482880110912178c00690510ade18242eb85030ee6102c6348296804b00342f185e120a200041ac8d3d002a328c19b9071183e0414137800e802b00540004011800217841ac836f0eae2fa40088ca3002b045408780b8802334f400085e301fe01842f0833720e2218460f814b1c6631ea007c0331a7a328c6278d5d066e0aea006c5e10bc6171414281df016e0852001c0010bc2488a000c003000211a400a400180220004007838d07260e54006802b0832366200ac0110002003c23d8003001a0054279811e802b181c075859d01ea21da008c001001e11ec001838d00220474000800f0b6e11ec2f085bd00060e340088475009e0b8400685e301760c0c08f90f5031e2dec2c94011829217842f18469004a3082007c001001a17842f18011001e2e1c00a84190292) (ReplayFast.packedGroup 6 0x41e00387d4820b001c1784103800e29ca07fc00715b103ee0038aec81ef001c57b40f5800e28ba079c00712b903c600389ca81df001c55b40ed800e2c32075c00715fd039e003880e81c7001c43340e1800e223a06fc007137d036e00389ac81af001c4d040d1800e2762066c00715d503160038a5e8187001c51040c1800e28f205fc007120902f600389668173001c4bc40af800e2552056c00716a902ae0038a4e814f001c53d40a3800e2aa2050c007141d02760038a848133001c49d4097800e298204ac00710c1024e00388548123001c46a408f800e23ba042c007124d020e00388a28103001c41a407d800e239203dc007118d01d6003891280e7001c4224071800e23da036c00710dd014e0038b3080a3001c3f04021800e01d403981b300a2177c01085ef05ee003a028c00701cd0086003806d003a01440388b2f00422c2c1488311036500860038071165e00742fe802100a602dc5a94071800e00742ed80510bfa00841658b6700e22c2c0298b53017607bc489800b036e3a1a038c007103a06cc01082cb003a176c033877120fe192432e85b50c6600cc8288a5f16a60a2c038800716ce104c00e85db0ee2197c2468021048e0cbc1b281ef180e163c1d788eb073101c615580c70742298a036c00700da12dc0dc801d20160d84012406d800e06e400e85db00da01c403981b280e3001c04884b10066192457d8a5e80db00840fc8051800e01445538b2f0bba1dac7e589690066297c82888b316a6132c0364051800e2a9c0198a5f1d1203c400e4021800e00cc52f807300e22a9c4c581b3003a07140108051111a177c6418055841e003a028c007111a0a342ef8b5309621dac32480330556297c048849100a90086003802101ce0adc0284021800e01cc01081b280a3001c52f85ef00e2014403981b30bbe2a9c88c8c3d09963b6c78c4071800e01c403ad05116a501c6019800700e2001c03a84db025e02440038a5f0516177c4c58771204e01f203ac00714be0a2c2ef85ef09b604bc446898b0962192403a8b6700f6031c03ec2ab038a007203dc007090e073c6c38361113e2c2a03ac0070bbe1e7c19e8b0b0626055c88c80c71cb23c62038c071036501ce0038071800a02ec489406d800e10cc3878e8902462cbc22a8c0109762c2c4f6888c80d7001c52f857314c10196003849b0039018644a8367038a4582020c0410539010e84a804322a1001e0198006808b130c022405f874a003a02cc1ab0399013e5308a5f0f4e28ba01fc74100420a9401f82c3042900fe010803f127e0a9400e8311019500fe15280c3042a00cc7528021003a00fc507819109820a942ed876b0ee212b44b486fd0b6a44cc091883702ce3b3c063806d01960da422d91ad0796108c03e800e807f00cc75282a50bde0b5c0108033003a0d9c01f829704522baa01fc049009e01ec1db80e2806300cc41240218042007424482a50047008c0c8875902420f2401f40238046094c00740238e82037c10a80c70bb61dc437e821c8043122401987410322130428184fd0042000401580311bd633fc07140218322130426b82eb1bd60f9406d8084803b016457080230e82017c00788850042007454e85df19060c8a02fc06500450156744800e804700740198a5700aa070c0078433004612e400e8a9d063e017c1d2899d074d008e0198a5700aa00740e1800f00462c944428b4d13da2c1202fc39f0bfa007454e831f16ba16940318b5e8047007454e80210bbe3a3a00ec01d004301844f8401d80460154442801d164a033c02c8ae10066295c152806b00522d7c02f862f0efa0bb430885ef16ba41845ba84cb06262db4600401d80460a94035907f0c0a017c317877d086617fc743801d00420a845ae803b0159008e030805915c2008c3a0802300b22b840c7849d0f1a295c2f780708047003c442807300462c942128b2513e202f482f407380b241445704071801e01645708b4d10e21c5202fc05900be2b82035c055110a2c140328b4d00d627b4592406b890e0154442849d00b22b845448b71018e460c0f9406580b2083c5704055923e0152031c5670055018600282ee80bf266c40e849c80b7177c3b54025890e1c72011d0070046121c18a8a570bde17fc2158c8b004a130c2b08e870dea3f4410982a1093a00ec00581e316b900962438025093a001414a80e5056632045014025969a2c142079007191613a48c8813c8047322c00780330046295c3be81c30d3600945704023801e401c0198a570386016c243802280b701ac24e862e80b30cbc02ac219000a077a027c569009d014e2b584bf0055014652f831f154d0006000831c809f00046ab404b80021fe2024c0011b3d011e00086d6808b0004349403d8002081201dc001185500de0008c3e806b00048c3403180023e6a017c001189100b60008bc0805700043064025864e087a009c4b9001d001e003823720a2004c4b18f0e8027013411b89990bd6410c241905105e900461738a80801f003c0198011002608dc51f40138026001401982370f91004e05d82b9009a22b2007c013001e247c18240238642008400e83ed196200dc0d04015800217fc1024013802600460088304802700cc00a8013167600443d18023168a14242b9852b1ee22be2011c01500262cec011801113c225bc0e280250456)))) (q (q (ReplayFast.packedGroup 6 0x56400080210a12011c01084cd009e17bc14581650f4e41843be8707200e3dac07b416581da0e8c38d8425200e014a0acc033029a048c49f84cd0042013c0b5877d0e0e3dac0b2815882d7133434d9061009a03ea0a6c123001224fc0b580eb01de053418c919b02b105ae00e85db00423f640b2c3a311fa3b84803829282c30b240afc23113f904c609880ee82b3401c07b41538246056a08ac367003901d6002856f033601d42cd40698ae603b2033c123001d017e02c80df00be12fc83e405f8002017c03480f100b2037c2058cf30d0a019a02fc05901be000402f8115097e3cba017c041005d0456342806901e2021404080d106c6065428084ff08f601dc72086ff0e0616d43218b3702a6124c7508ccf1e45017e00080850102060402f80f1003a056427f850100ee12f423d80d1022a390437f85b5166e0e8c0d94159803a000402f806901e2102c1b28cf280cf03c41b180d080bf016406f81810cee1dac7e5805f1f6e035a02fc5ef0082186202cc06700021dc437e8059003a017c03480f1030207541b280d119e6102c27f85011cba01da033c059003a0004042805f01e2020403384ad0b6a190c8de877d00d2054c091803301ae1a6c1b28b37073e124c03b815a80bf016402f829d003a46f43be803301ae2a042b783b880bf16143b58fcb00822a040ac4059865e020417a818502be036c0b081650c5e1dac45087170e0a031c05d816b00b2017c2668a8b114e2bd423d844301a1017e009806f008a017a0b5c00102d602120b2c08105ea0004042892b01e10586091816102ca004c0b7c045001d05960b282f482d72b3c17a41658c5e1df426681638d3605620b0c00101020bd40c2862f095a16d438b812301e201a40b0840f1ff9058617a804502760e7c3e3415f80020bcc258864b0066035c08d8fc282bb12341db400f88aa003a0adc451001d05261d3800e82770abc00741398276003a082c139001d033621c800e815312ec0074077896a003a022c433001d007e2fe800e801b02ec0824001808a0a7400080db004202a4007849d0ed625a425685b50c5e1df400e8509001a01dc24e87710cca0a3c0ac400d808a0a7400480df062e00342b4801d0b5616cc30d82fb1e16132c09182310ab630047f580f1022a455400f40a9808a0a74004849d095a157406f831701520bd40c482708153011414e8009003a040469280d0801b011414e800901be127400e800d001e02a406d8021062e18bc3b58c4d01f21df44b485ad0c3a124c7fd40a9808a000414e400d8042011414e800901be127400e800101b60c5c317876b01f231343be8969073e0032022c5850082007401080f9073e142424e84ad0c0a18bc3be80a90066035c2f7906105fe132c06d804502ae12e483b400d8c3a16b4265800d05f502a6010849d095a003c00e857301f20e8c078856b1d0901de2f78158808b03c40ad801c805f008406d80a902b100a676580d6800300842ff800901be007424e8509005e020431784ad0e2e181400082310052003c63880f1007a011417a81851c322a2a014c009003a008424e84ad0aba037c0148149019a17c406840018012127400e84af0c2218bc3be87710102142406f856900060b24162812305120a6c06b85ef06321a6c33284cb00ee057400788130052000400f82f50372454c3cc415d8bfe1c5421282f50ce60342017c00901be15a400185ff005e0bd406680d102ba396c007815f05920b14091829b110e035a0afc5ff0ad200bc8ed415d800617fc2b4802f00de200c8ed82c882b710441b2857b0041056601980d682af3d045d78b74829f0b3400e414d806603d20a5c6a901e20a2c0a14149829204fc0784149854a46440654147851605162ef8771204e050e15581c50039050600280bb01cd04fe00280be827b0b5c1714137817601f2099c0bb012104c616b80f4825b457401040d580620212025c28d05160282021c0a105ae040a015c7ef0129009e07881c501e5003609189b08007000c022800300120352001c2670ad20974004800d000606e4010801f803a032c42582148007099c2ff8313052a000c18781b903b2074400e801f026a009c01081c10096002a006c267005602ec006402b8056010a05fc0bb011d023605d80be808700a40078009008a12743b886fd050a00748a68214806b03bc54080f4805715a401a801f829a00b2004c91f067a0a9c096802b001201342b48175003e12543698130805700240968043009a0074015836701a201c41688020808701342b4804305d100ae0968569047600ac04683e30263167467785a0811b15a4696825e801341441658569025a00242ce85a10aa614d426c808c801304b4165891f00120cf2046c42b090e202a004c00f09b210748349093011a254484a8008825b0cf448f8569214e0534015412b817601c2066c045065e0352062c2d7014101d62a6800a804300cc0628021019a02ec16b8075000a06ca003c0072451013e003804e824b001c092403f800e00fa018c00700610076003801c801b001c0064069800e01a2094c0070305048600381ea8113001c044411f800e0b52052c0070149047600381da8017001c005411b800e455a08cc00706e5045e0038eb2822b001c4de4113800e04a2088c00703f5043e0038160821b001c838410b800e433a084c0070f6d) (q (ReplayFast.packedGroup 6 0x4400190110272048c3e28231052a007401085db0bfe011401880c7114200f4002807d052a17fc01d800b0ce205dc0e980c280630acc0ec803b001615e462b40118006404409c804500220014073809500060a540108031007b076480c4031802217fc01d800b23ce07fc039402d802e011401580170036009414280110002000c016809505ae479c039402d803a176c25786310962190c000802d007a139c0c284cb0062085201ec5db0ee21bf46eb82e4806301bc0a88123027500b623e8214803701dc01640178066006c09180210056000c00b87c5046200c404580ef00061f14118801d0bfe022c07a849901d619cc088915c8063005c00282a5014a00ac2ff803d003a006c0918021004a226417284990525005e00d8123003a008401585ff00020094018803d15fa133400b8214806314242ed87710062109410a40319846032200dc0250056004400e8003202202c400085db0ee21bf400d821d042900ae0128033023e007401085090bb6004412382f3095a1dac3b884b10aba18143198fcb204e1bf432185731e8203e41188047000200ac831803100ea033c15581c7037a018418982c90246054463e81710666026c0838187013e1632030c5db189a16ac3e14047800a0a540ab85ef009d00c66a982e48037019409440078092001a00ac0050255001e0238007002a006a014c28b054a177c16b8771015e04348138ca8803700740198029054a0094018813100c204a4060808906d2006c2d880d880c30a2c16b82a5015e043417281c5003500c68288007808e00cc01485ff004a00c40308007003a018c03d83f9017901ee1b48cb5038a04645a180b880370da415591730d56188c00d4063854a177c054814b01e5001e01480250bfe00cc023803100c217fc0318013000e01ec00e8281038a02e203dc5df00f5001e2ef800700f717bc17b4061854a04a403980c100c203d40318013084a02cc19c40618132177c2578611207e3182018c02500520a940198031025203042ef801d011212bc3b88623204e018486e403180520a94012803100cb0b5c0864031805200c40a38028808f011c0148033004a045c15285df0ee2409c03d4047806600a40238031004a00a4152804700ca04a40a740658bbe0a943b89027004a0a2c16b810d0285011e023808500ca0082023c0850052009405e8099051617bc05f8055008d02fe05e84250bbe12bc3b88fd70c46409c8d682ab0a2a0072042c085004102a607b80cf01c502160148025054a04a42b985df0bde447c62640658052177c317877d0ed6156403280758b620a242d6815680cb05140144047912a0192020c4cb02b500a601480a9052100a6020802501a2020404280290ade02fc00e804700ea15342cf856708160f9c078404781a2011c00e40bf804a034400581c9003900a60128f2d0ed63f2c05f80cb06260c9401440cb867a02fa023c32b17d9010602380bf004a1e3406b85ef1e5a1dac7e58181008221c430c4047817e414417a80251e5a12bc318829d0562009402340bf804a3cb406f8059099603445e6877d02c5009e0dc8026804b0094054c1b9003a3ea40104027a0160072012c02501521582012c0a9039e009406380e50c16009c8038154804f007401383650259009e013828101e102a61b0812d003901ee00e80d3053a2bec04b405f854a0a5a017c02f0109008e00080850ed625a403d801d00be130401180db0042042c8b689ff05fa0e7c0a940a7803a12b42ae835a80f70c4c03d833d01bd01ee02c83170046036a034c123020a27cc06d4051827a025201ac069098a1304054805100f63cb410a8035050901ee03484c7019501a62638005017e02a426084c500a201a403d8005062e03f203dc2e501fe17741129041018501a602880a90092131426380a7013a1774034807a81fb01ec2ee812a80f744642d5807a80a3130405484cd00a20014046405189820144054407b9fba008203cc005026501a6820833a80a31334142404f817601ea024c011025e008e88d801d00221224011404788fa034201ac303075900460108079008e1d040278267020a048c2ff8049003a00cc137826b19c2057403481010a12091c179857300a200d407a80ef1f96004402d808f000a0002028c573074603f469a8f831ede3d5426984d105ca014413e8dda80d301e40238741009e099c0198ce104d617fc024826f062604d408280fb012e03b41d182d70d7e0004005800502da2ccc908404f809e0904162404f809e011a01ac069006903263e780f480f3011c0c880470982059c0238079009f0a540274079808e0c3c12b9019009f00fc0004047808e013c0828079009e041406483010ce9032618980210152041418785d30b8e17440a4839f1d9209bc35f826b0a96002a027c04701920074010804f0012000c80880b10002044c1d18130822714242ed8160809f00740108509008e013c06485db015a03b41d18113012e0a6c0af830e822703b41d184cd003a14242ed85ef02ca16cc1448ce7061618a41898783235d013e02380c9003a00842b9804f01d60e8c07c404f804215cc00e85090bb613343d3900701ee1094027823120f245bc25480f4809f13342c282c9061e0c4c144829b105e17bc02740c9829a048c49f9007003a03ac0898293084a0324010414d829a048c00e85db0066) (ReplayFast.packedGroup 5 0x840078015002202542b9800501be009c00f803c800b00840088573002a1774001800500fa005c015805d015d005e2b98103241e011a008c0150022003c001801f0046005c0a08080802f000c0078011002a007c01180210bba15cc317877d1502005c00784b10c9618bc3be83170b4a313430e839f0b5a132c7fd80590246049c09f801302b5008e2ee80210962192c317877d004615cc01e8027819e1774257862300c20072011c021012604840718317124a03a42d2861d0246004c1cf80408023004400ac0150429004601085dd0ae60044011801f0c5e1df45408016803f000c00f40238022000c081801f8056001a008c0210ae6177431781e916d61df4325860505fe011c010862f0efa15cc18b8b750f6a08cc30e85ad073e132c7fd8123008a04ea007c0330092003c15282150006003c02580110676007c2ef8023013206d4010402386760b5c2ef8022803f0cec001800f0bbe007c011c0fb0036030a00fc33b00060044007805f05ae008c07a8037003e03a401040238bbe1dc437e801d06d201ac80582a900c10046021800f801e012403c80da801f003c0028011026d006e2f78c4d0ae60082008c00f000a013c0078011027e001405d8fe900e206e465a801c80230bcc007832d0676000c00280350022043c69b87110d8a048c0c08e7c802300d403f899b0e22048c6b98169055a2e12007c00101be035c796876b12d23f0c179811a8007006c7968029001e000c17a862f0ed61df44b48011006a012406d803301ae089434d80690059004679680590996058a001c02900360144001803b01aa00c400e40038052000c008801b005200ec796876b12d20a347858231004e331a007c01b042a00a401d801b1e5a003c01f80db062e008c078841901b60c5c05384cb12360162011c0230996029a01fc001000d00c602b8020801f00a4028803b00363cb418b803f00b612bc4b48623124a048c018844b235a108c2d580772302003a028c02905ae00cc0508003000d00a600e801b01be00a4081803b1e5a1dac4b4803306761b74118900b003a06e40e28cc7015d00a600d80df000600740248029008f00cc061403d80660cea01dc11500360852018c0cf00a100b6265816e8037001405d807d0036020c03885dd054a029418c84b10c9600b40038090805b0a3c79080208037001405d80710bba0a94052807d063217bc00185690416024400e801b005a0c2488c87111906132c0918013019a003a016c4c700fe03740b481230e21006e0028203011e07a41b4864b23f208c480581b91fd21cc200bc0330141004601980c480174644001c02b002e006c0168005011a))) (q (ReplayFast.packedGroup 3 0xcc317877d000a02ac2f7831f0011003600e85df000a161420a80b7024a31a2004cb75004100160018013001a414400e8367002a000c00280091c3208ac44a4013800a000c0048007123e005400e8f2d01a202f4036809d0ee212c481386470c9602d4010400d800a000c00e83670012247c00a832f167e0474043885f007207140dd84270852042400c86b100190016002800b8016001a002c0050146014c00b80e1002202b42ee876b0e0a1ae4009862f0efa12c43258033012e0114459870f0996019a00bc91f00050056026800280234144001400581da008402989530039000e0018005023d003e05b801c800b) (q (ReplayFast.packedGroup 1 0x13400040098012002c00882d3001e0272004c0170bbe0014019800900e60c7c00d40098006002473980090bbe1dac4b48003059e0152004c5df001a) (ReplayFast.packedGroup 0 0x128015001200142c28001000e00ba000c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41033 : (runProg 6 (evenMask 217) (s41033,get4 s41033 0) p41033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h107 h114 h117 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4904,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,Z5421,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z6096 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6757,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5043 u114 114) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1204 u23 23),(R Z5547 u117 117),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u36 Z2256 36),Z6272,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3501,Z6895,Z3501,Z3501⟩⟩,⟨⟨(R u107 Z535 107),(R Z5174 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1484,(R Z5738 u114 114),Z1484,Z1484⟩,⟨(R Z2505 u128 128),Z6430,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3713,Z7278,Z3713,Z3713⟩⟩,⟨⟨Z758,(R (R Z5301 u114 114) u124 124),Z758,Z758⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5956,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u87 Z2858 87),Z6610,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z3884,(R Z7713 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4931 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,(R Z5441 u124 124),Z1000,Z1000⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6142,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3319,Z6811,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),Z5070,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5578,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6316,Z2325,Z2325⟩,⟨Z3546,Z6943,Z3546,Z3546⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5201,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u63 Z1569 63),(R (R Z5775 u114 114) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z6466,Z2613,Z2613⟩,⟨Z3776,(R Z7459 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z825 1),(R Z5325 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1873,Z5994,Z1873,Z1873⟩,⟨(R (R Z2930 u88 88) u128 128),Z6644,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,⟨Z4203,(R Z7796 u52 52),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4961,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1051 87),Z5483,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨Z3372,(R (R Z6837 u52 52) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z5096 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1353,(R Z5613 u117 117),Z1353,Z1353⟩,⟨(R u126 Z2390 126),Z6350,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3596,Z7004,Z3596,Z3596⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5227,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5830 u124 124),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2660,(R Z6506 u88 88),Z2660,Z2660⟩,⟨Z3821,(R (R Z7586 u52 52) u88 88),Z3821,Z3821⟩⟩,⟨⟨Z877,Z5363,Z877,Z877⟩,⟨Z1928,Z6028,Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6680,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4369⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4989 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1127 u94 94),(R Z5506 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2222 107),Z6222,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3428,Z6870,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z480 76),(R Z5123 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1403 28),(R (R Z5641 u114 114) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2463,Z6392,Z2463,Z2463⟩,⟨Z3661,Z7149,Z3661,Z3661⟩⟩,⟨⟨Z689,(R Z5271 u114 114),Z689,Z689⟩,⟨Z1712,(R Z5863 u117 117),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z6574,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3861,Z7655,Z3861,Z3861⟩⟩,⟨⟨(R Z914 u114 114),(R Z5395 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1963,(R Z6058 u88 88),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6715,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4581 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4914,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z971,Z5426,Z971,Z971⟩,⟨(R u7 Z1997 7),Z6108,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),Z6761,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z298 u69 69),Z5048,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1235,(R Z5560 u114 114),Z1235,Z1235⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6284,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3509,(R Z6899 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z577 76),(R Z5180 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1495 u94 94),(R Z5745 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),Z6438,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z7300,Z3737,Z3737⟩⟩,⟨⟨(R Z780 u12 12),(R Z5307 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1823 36),Z5964,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6618,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4115 u124 124),Z7769,(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z4937,Z35,Z35⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5458 u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u57 Z2093 57),Z6154,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z6815,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z343 7),Z5077,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),(R Z5584 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2339,Z6324,Z2339,Z2339⟩,⟨Z3566,Z6963,Z3566,Z3566⟩⟩,⟨⟨Z615,Z5208,Z615,Z615⟩,⟨(R u87 Z1584 87),Z5780,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2632,Z6476,Z2632,Z2632⟩,⟨Z3783,Z7495,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z840 65),Z5335,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z6002,Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z6652,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4233,Z7804,Z4233,Z4233⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4968,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5488 u114 114),Z1077,Z1077⟩,⟨(R Z2159 u46 46),(R Z6192 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩,⟨⟨Z446,Z5102,Z446,Z446⟩,⟨Z1384,(R Z5626 u114 114),Z1384,Z1384⟩,⟨Z2396,(R Z6358 u88 88),Z2396,Z2396⟩,⟨Z3613,Z7024,Z3613,Z3613⟩⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5839 u114 114) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,(R Z6514 u88 88),Z2664,Z2664⟩,⟨Z3826,Z7601,Z3826,Z3826⟩⟩,⟨⟨Z885,(R Z5369 u117 117),Z885,Z885⟩,⟨(R (R Z1948 u46 46) u54 54),Z6034,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6690,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5014,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5514,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u107 Z2233 107),Z6232,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3446,(R Z6879 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z485,Z5141,Z485,Z485⟩,⟨(R u28 Z1412 28),(R Z5647 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6402,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3668,Z7207,Z3668,Z3668⟩⟩,⟨⟨(R Z703 u94 94),(R Z5286 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5878,Z1729,Z1729⟩,⟨(R u126 Z2813 126),Z6584,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,Z7662,Z3868,Z3868⟩⟩,⟨⟨Z926,(R Z5401 u124 124),Z926,Z926⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6723,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4921,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,Z5432,Z976,Z976⟩,⟨(R u36 Z2042 36),Z6118,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3229 63),Z6774,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z308 7),Z5057,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1254 57),(R Z5566 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2308,Z6296,Z2308,Z2308⟩,⟨Z3522,Z6923,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z585 76),(R Z5187 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1499,(R Z5762 u114 114),Z1499,Z1499⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7337,Z3754,Z3754⟩⟩,⟨⟨(R u76 Z797 76),Z5316,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1831 36),Z5974,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2905,Z6626,Z2905,Z2905⟩,⟨Z4139,(R Z7774 u52 52),Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4946 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5465,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6164 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z6821,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R Z5082 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5602 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2346,Z6332,Z2346,Z2346⟩,⟨Z3582,Z6975,Z3582,Z3582⟩⟩,⟨⟨Z624,Z5214,Z624,Z624⟩,⟨(R u28 Z1611 28),(R Z5786 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2638 u52 52),(R Z6486 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3789,(R (R Z7520 u52 52) u88 88),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6010,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z6660,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4263,(R Z7817 u52 52),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4975 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5494 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2183,Z6204,Z2183,Z2183⟩,⟨Z3388,Z6858,Z3388,Z3388⟩⟩,⟨⟨(R Z461 u12 12),(R Z5111 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1391 u92 92),(R Z5630 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2415 63),Z6370,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3645,Z7040,Z3645,Z3645⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5242,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5847 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6522 u88 88),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3830,Z7609,Z3830,Z3830⟩⟩,⟨⟨Z895,(R Z5376 u114 114),Z895,Z895⟩,⟨Z1953,Z6042,Z1953,Z1953⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨Z267,Z5031,Z267,Z267⟩,⟨(R (R u87 Z1177 87) u88 88),Z5518,(R (R u87 Z1177 87) u88 88),(R (R u87 Z1177 87) u88 88)⟩,⟨(R u107 Z2237 107),Z6244,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3458,Z6886,Z3458,Z3458⟩⟩,⟨⟨(R Z514 u12 12),Z5150,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5711 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2487,Z6414,Z2487,Z2487⟩,⟨Z3675,(R Z7240 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z713 7),(R Z5292 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),Z5898,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,(R Z6594 u52 52),Z2826,Z2826⟩,⟨Z3876,(R Z7680 u52 52),Z3876,Z3876⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5406 u114 114) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨(R u57 Z3033 57),Z6731,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4687 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4926,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z984 28),(R Z5437 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2070,(R Z6128 u88 88),Z2070,Z2070⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6800,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z5065,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R (R Z5573 u114 114) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6304,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z6931,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z594 76),Z5195,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1560 63),(R Z5770 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6457,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3760,Z7428,Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5321 u114 114),Z811,Z811⟩,⟨(R (R u36 Z1841 36) u52 52),Z5982,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R Z2925 u128 128),Z6634,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4175 u117 117),(R Z7785 u52 52),(R Z4175 u117 117),(R Z4175 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u23 23),(R Z5469 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2126 121),Z6176,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z6831 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),Z5089,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1346 28),Z5609,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2382 126),(R Z6342 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,(R Z6987 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z5218 u117 117),Z635,Z635⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5825 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2648,(R Z6498 u88 88),Z2648,Z2648⟩,⟨Z3806,(R Z7567 u88 88),Z3806,Z3806⟩⟩,⟨⟨Z864,Z5347,Z864,Z864⟩,⟨(R (R Z1922 u69 69) u117 117),Z6018,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4307 u124 124),Z7836,(R Z4307 u124 124),(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5499 u117 117),Z1121,Z1121⟩,⟨Z2188,Z6214,Z2188,Z2188⟩,⟨Z3422,Z6864,Z3422,Z3422⟩⟩,⟨⟨Z476,Z5117,Z476,Z476⟩,⟨(R u28 Z1396 28),(R Z5636 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6380,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3653,Z7075,Z3653,Z3653⟩⟩,⟨⟨Z679,Z5263,Z679,Z679⟩,⟨(R u65 Z1701 65),(R (R Z5855 u114 114) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z6530 u88 88),Z2731,Z2731⟩,⟨Z3854,Z7624,Z3854,Z3854⟩⟩,⟨⟨Z907,(R Z5380 u124 124),Z907,Z907⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6710 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4531 u114 114)⟩⟩,⟨⟨⟨Z290,(R Z5038 u117 117),Z290,Z290⟩,⟨Z1198,(R Z5538 u117 117),Z1198,Z1198⟩,⟨(R u107 Z2241 107),Z6260,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3473,(R Z6890 u88 88),Z3473,Z3473⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5167,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5730 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2498,Z6422,Z2498,Z2498⟩,⟨Z3696,Z7266,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R Z5296 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5926,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2836 63),Z6602,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3880,(R Z7700 u88 88),Z3880,Z3880⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z5413 u117 117) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u7 Z1984 7),Z6088,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u28 Z3081 28),Z6744,(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R Z4709 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4905,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z961 87),Z5423,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z6758,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5044 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1205 u23 23),Z5548,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u36 Z2259 36),Z6276,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3503,Z6896,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z573 76),Z5175,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1485,(R (R Z5739 u114 114) u117 117),Z1485,Z1485⟩,⟨(R Z2506 u128 128),Z6432,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3715,Z7283,Z3715,Z3715⟩⟩,⟨⟨Z762,(R Z5303 u117 117),Z762,Z762⟩,⟨(R u36 Z1819 36),Z5958,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6612,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3885,(R Z7722 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4932,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z5454,Z1006,Z1006⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z3320,Z6812,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R Z5071 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5579 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2330,Z6318,Z2330,Z2330⟩,⟨Z3547,Z6952,Z3547,Z3547⟩⟩,⟨⟨Z599,(R Z5202 u114 114),Z599,Z599⟩,⟨(R Z1574 u23 23),(R Z5776 u114 114),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2626,Z6468,Z2626,Z2626⟩,⟨Z3778,Z7465,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z827 1),Z5327,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨(R u57 Z2933 57),(R Z6646 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4215,Z7798,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4962 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R Z5484 u117 117),Z1054,Z1054⟩,⟨Z2145,Z6186,Z2145,Z2145⟩,⟨Z3373,(R Z6838 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z5098 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5614,Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z6352,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3608,Z7011,Z3608,Z3608⟩⟩,⟨⟨(R Z650 u69 69),Z5230,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5832 u117 117),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2661,(R Z6508 u88 88),Z2661,Z2661⟩,⟨Z3823,(R Z7587 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z879,Z5365,Z879,Z879⟩,⟨Z1931,Z6029,Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z6682 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4377⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5005,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5510,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u107 Z2223 107),Z6224,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3441,Z6874,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z481 76),Z5124,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1405 28),(R Z5643 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2472,(R Z6394 u52 52),Z2472,Z2472⟩,⟨Z3663,(R Z7165 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R Z699 u94 94),(R Z5273 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1723 36),(R (R Z5864 u117 117) u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6576,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3862,(R Z7658 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R Z915 u114 114),(R Z5397 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1965,(R Z6060 u88 88),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6716,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4583 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4915 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z972 28),(R Z5427 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R u126 Z3207 126),Z6764,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5049 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z5561,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),(R Z6288 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3517,Z6900,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5181 u114 114) u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1496 u94 94),(R (R Z5748 u117 117) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2515 57),Z6440,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3738,Z7314,Z3738,Z3738⟩⟩,⟨⟨Z782,(R (R Z5308 u117 117) u124 124),Z782,Z782⟩,⟨(R u36 Z1825 36),Z5968,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6620,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4121,Z7770,Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4941,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1019 u88 88),Z5459,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6158,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3326,(R Z6816 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),Z5078,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1313 u30 30),Z5598,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨Z3569,Z6965,Z3569,Z3569⟩⟩,⟨⟨Z620,Z5209,Z620,Z620⟩,⟨(R u87 Z1590 87),(R Z5781 u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2634 u52 52),Z6478,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3784,(R Z7499 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),(R Z5336 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z6004,Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z6654,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4239 u117 117),Z7808,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4971,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5490 u117 117),Z1079,Z1079⟩,⟨(R Z2161 u46 46),Z6198,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3384,Z6855,Z3384,Z3384⟩⟩,⟨⟨Z450,Z5107,Z450,Z450⟩,⟨(R Z1388 u92 92),Z5627,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2401,(R Z6360 u88 88),Z2401,Z2401⟩,⟨Z3619,(R Z7025 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5840 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6516 u88 88),Z2665,Z2665⟩,⟨Z3827,Z7605,Z3827,Z3827⟩⟩,⟨⟨Z887,(R Z5371 u124 124),Z887,Z887⟩,⟨(R (R Z1949 u46 46) u54 54),Z6036,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6694 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5015 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5515 u114 114),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u107 Z2234 107),Z6234,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3447,Z6880,Z3447,Z3447⟩⟩,⟨⟨Z486,(R Z5142 u114 114),Z486,Z486⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5648 u117 117) u124 124),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6404,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3670,Z7219,Z3670,Z3670⟩⟩,⟨⟨(R Z704 u94 94),Z5287,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,Z5886,Z1743,Z1743⟩,⟨(R u126 Z2818 126),Z6586,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3873,Z7668,Z3873,Z3873⟩⟩,⟨⟨(R Z938 u23 23),(R Z5403 u114 114),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1971,Z6074,Z1971,Z1971⟩,⟨(R u57 Z3022 57),Z6725,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4675 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4922,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z978 28),Z5433,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨(R u63 Z3230 63),Z6775,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z311 7),Z5058,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1265 121),(R Z5568 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6298,Z2310,Z2310⟩,⟨Z3524,Z6924,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5188 u117 117) u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R Z5764 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7373,Z3756,Z3756⟩⟩,⟨⟨Z800,Z5317,Z800,Z800⟩,⟨(R u36 Z1833 36),Z5976,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2907,Z6628,Z2907,Z2907⟩,⟨(R Z4165 u114 114),Z7775,(R Z4165 u114 114),(R Z4165 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4948 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5466,Z1032,Z1032⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6166,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3335,Z6823,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R Z5084 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R Z5604 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,Z6334,Z2347,Z2347⟩,⟨Z3583,Z6976,Z3583,Z3583⟩⟩,⟨⟨Z625,Z5215,Z625,Z625⟩,⟨(R u28 Z1612 28),(R Z5819 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2642,(R Z6488 u52 52),Z2642,Z2642⟩,⟨Z3801,Z7531,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),Z5344,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6012,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4291 u114 114),Z7823,(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5495 u114 114) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2185,Z6206,Z2185,Z2185⟩,⟨Z3390,Z6859,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z469 76),Z5112,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1392 u92 92),(R Z5632 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2417 63),Z6374,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3647,Z7060,Z3647,Z3647⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5243 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5848 u117 117) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6524 u88 88),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨Z3833,Z7613,Z3833,Z3833⟩⟩,⟨⟨Z901,Z5377,Z901,Z901⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z6702 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5034 u124 124),Z268,Z268⟩,⟨Z1193,(R Z5519 u124 124),Z1193,Z1193⟩,⟨(R u107 Z2238 107),Z6248,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3469,Z6887,Z3469,Z3469⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5151 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1447,Z5712,Z1447,Z1447⟩,⟨Z2489,Z6416,Z2489,Z2489⟩,⟨Z3677,(R Z7243 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z714 7),Z5293,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5902,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),(R Z6596 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3877,(R Z7683 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R Z943 u23 23),(R Z5408 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6732,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4693 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z987 28),Z5438,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6134,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6806,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5067 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5574 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6306 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3533,Z6938,Z3533,Z3533⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5197,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u63 Z1563 63),Z5771,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6460,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3762,(R Z7437 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),Z5322,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5984,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6636,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨(R Z4181 u124 124),(R Z7789 u52 52),(R Z4181 u124 124),(R Z4181 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4956,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u23 23),Z5470,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z6833 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z5092,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1347 28),Z5610,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2384 126),(R Z6344 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3593,(R Z6988 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z644,(R Z5220 u124 124),Z644,Z644⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z5826 u114 114) u124 124),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2649,(R Z6500 u88 88),Z2649,Z2649⟩,⟨Z3808,(R Z7580 u88 88),Z3808,Z3808⟩⟩,⟨⟨Z871,(R Z5348 u117 117),Z871,Z871⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6020,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2951 121),Z6674,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4319,(R Z7844 u52 52),Z4319,Z4319⟩⟩⟩,⟨⟨⟨Z141,Z4984,Z141,Z141⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5501 u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u107 Z2217 107),Z6216,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3424,Z6865,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z477 76),Z5119,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1398 28),(R Z5638 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2454,Z6382,Z2454,Z2454⟩,⟨Z3654,Z7089,Z3654,Z3654⟩⟩,⟨⟨Z680,(R Z5264 u117 117),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5857 u114 114) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z6532 u88 88),Z2735,Z2735⟩,⟨Z3858,(R Z7625 u52 52),Z3858,Z3858⟩⟩,⟨⟨Z911,Z5390,Z911,Z911⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6712 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z291,Z5039,Z291,Z291⟩,⟨Z1200,(R Z5540 u124 124),Z1200,Z1200⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,⟨Z3489,Z6892,Z3489,Z3489⟩⟩,⟨⟨(R Z519 u43 43),(R Z5168 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5732 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2501 u128 128),Z6424,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3708,Z7267,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),(R Z5298 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5930,Z1765,Z1765⟩,⟨(R u63 Z2839 63),Z6604,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3881,(R Z7705 u88 88),Z3881,Z3881⟩⟩,⟨⟨(R u87 Z950 87),(R Z5415 u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u7 Z1986 7),Z6090,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6748,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4711 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4906,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u67 67),Z5424,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),Z6759,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5045 u114 114) u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1206 u23 23),(R Z5549 u124 124),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u107 Z2269 107),Z6278,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3505,Z6897,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z574 76),(R Z5176 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,(R (R Z5741 u114 114) u124 124),Z1487,Z1487⟩,⟨Z2507,Z6434,Z2507,Z2507⟩,⟨Z3733,(R Z7288 u52 52),Z3733,Z3733⟩⟩,⟨⟨Z774,Z5304,Z774,Z774⟩,⟨(R u36 Z1820 36),Z5960,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2878,Z6614,Z2878,Z2878⟩,⟨Z3886,(R Z7723 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4933 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1012,Z5456,Z1012,Z1012⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6813,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),Z5073,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z5581 u117 117),Z1288,Z1288⟩,⟨Z2334,Z6320,Z2334,Z2334⟩,⟨Z3548,Z6953,Z3548,Z3548⟩⟩,⟨⟨Z602,(R Z5204 u117 117),Z602,Z602⟩,⟨Z1580,(R (R Z5777 u114 114) u124 124),Z1580,Z1580⟩,⟨Z2630,Z6472,Z2630,Z2630⟩,⟨Z3780,(R Z7490 u88 88),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z828 1),Z5333,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R u57 Z2935 57),(R Z6648 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4221,Z7799,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4964 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5485,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2151,Z6188,Z2151,Z2151⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨Z436,Z5099,Z436,Z436⟩,⟨Z1359,(R Z5615 u124 124),Z1359,Z1359⟩,⟨(R u126 Z2393 126),Z6354,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3610,Z7012,Z3610,Z3610⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5231 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1659,(R (R Z5833 u117 117) u124 124),Z1659,Z1659⟩,⟨Z2662,(R Z6510 u88 88),Z2662,Z2662⟩,⟨Z3824,Z7597,Z3824,Z3824⟩⟩,⟨⟨Z882,Z5366,Z882,Z882⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z6686,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4389⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5511,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u107 Z2224 107),(R Z6226 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3443,(R Z6876 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z482 76),(R Z5125 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1407 28),Z5644,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6398,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3665,Z7175,Z3665,Z3665⟩⟩,⟨⟨(R Z701 u94 94),Z5274,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1724 36),(R Z5866 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6580,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3863,Z7659,Z3863,Z3863⟩⟩,⟨⟨(R Z916 u114 114),(R Z5399 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1966,Z6066,Z1966,Z1966⟩,⟨Z3018,Z6717,Z3018,Z3018⟩,(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4917 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5428,Z973,Z973⟩,⟨Z2038,Z6112,Z2038,Z2038⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6766,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z5052 u117 117) u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),(R Z5562 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3519,Z6919,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z581 76),Z5184,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1497 u94 94),(R Z5750 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2516 57),(R Z6442 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3739,(R Z7321 u88 88),Z3739,Z3739⟩⟩,⟨⟨(R Z783 u12 12),(R Z5310 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1827 36),Z5970,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6622 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4123,Z7771,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4942,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5460 u117 117),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u121 Z2115 121),Z6160,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨Z387,Z5080,Z387,Z387⟩,⟨Z1322,Z5600,Z1322,Z1322⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨Z3570,Z6966,Z3570,Z3570⟩⟩,⟨⟨Z621,Z5211,Z621,Z621⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5783 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2635 u52 52),Z6480,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3786,Z7506,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z845 65),(R Z5338 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z6006,Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z6656,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4247 u124 124),(R Z7810 u52 52),(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4972,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5491,Z1082,Z1082⟩,⟨(R Z2162 u46 46),Z6200,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3385,Z6856,Z3385,Z3385⟩⟩,⟨⟨Z457,Z5108,Z457,Z457⟩,⟨(R Z1389 u92 92),(R Z5628 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2404 63),Z6366,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5841 u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2699,(R Z6518 u88 88),Z2699,Z2699⟩,⟨Z3828,Z7607,Z3828,Z3828⟩⟩,⟨⟨Z891,Z5374,Z891,Z891⟩,⟨(R (R Z1950 u46 46) u54 54),Z6038,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z6696 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4441⟩⟩,⟨⟨⟨Z247,(R Z5017 u117 117),Z247,Z247⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5516,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u107 Z2235 107),Z6236,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3451,Z6884,Z3451,Z3451⟩⟩,⟨⟨Z491,Z5145,Z491,Z491⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5650 u124 124),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2482,(R Z6406 u88 88),Z2482,Z2482⟩,⟨Z3671,Z7222,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z707 7),(R Z5288 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z5890,Z1756,Z1756⟩,⟨(R (R Z2821 u114 114) u117 117),Z6588,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3874,Z7675,Z3874,Z3874⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5404 u114 114) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6726,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4679 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4923,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z981 28),Z5435,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z2047 36),Z6124,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3231 63),Z6793,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z315 7),Z5059,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),Z5569,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,Z6300,Z2313,Z2313⟩,⟨Z3527,Z6925,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z590 76),(R Z5190 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1554,(R Z5766 u124 124),Z1554,Z1554⟩,⟨Z2570,(R Z6450 u88 88),Z2570,Z2570⟩,⟨Z3758,Z7405,Z3758,Z3758⟩⟩,⟨⟨(R u76 Z803 76),Z5319,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1836 36),Z5978,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2910,Z6630,Z2910,Z2910⟩,⟨(R Z4167 u114 114),Z7777,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4950 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z5467 u114 114),Z1041,Z1041⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6168,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3341,Z6824,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z404 1),Z5085,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5605,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2377 126),Z6336,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3585,Z6977,Z3585,Z3585⟩⟩,⟨⟨Z631,(R Z5216 u114 114),Z631,Z631⟩,⟨Z1614,(R Z5821 u124 124),Z1614,Z1614⟩,⟨Z2645,Z6492,Z2645,Z2645⟩,⟨Z3803,Z7533,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),Z5345,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6014,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6666 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4299 u117 117),(R Z7825 u52 52),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4977 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5496 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2186,Z6208,Z2186,Z2186⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z470 76),(R Z5113 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1393,Z5633,Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z6376,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3649,Z7061,Z3649,Z3649⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5245 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5850 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u100 100) u124 124),(R (R Z6526 u52 52) u88 88),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3835,Z7622,Z3835,Z3835⟩⟩,⟨⟨Z902,(R Z5378 u117 117),Z902,Z902⟩,⟨Z1956,Z6046,Z1956,Z1956⟩,⟨(R u121 Z2964 121),(R Z6704 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4461 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5036 u114 114),Z269,Z269⟩,⟨Z1195,Z5532,Z1195,Z1195⟩,⟨(R u107 Z2239 107),(R Z6250 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨(R (R Z516 u12 12) u43 43),(R Z5153 u117 117),(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨Z1459,(R Z5713 u117 117),Z1459,Z1459⟩,⟨Z2491,Z6418,Z2491,Z2491⟩,⟨Z3679,Z7261,Z3679,Z3679⟩⟩,⟨⟨(R u7 Z716 7),(R Z5294 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5906,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2830 63),Z6598,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3878,(R Z7697 u88 88),Z3878,Z3878⟩⟩,⟨⟨Z945,(R Z5410 u124 124),Z945,Z945⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u121 Z3059 121),Z6733,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4929,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z993 u52 52),(R Z5439 u117 117),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6136,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6807 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z5068,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5575 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6308 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z6939,Z3534,Z3534⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5198,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1565,(R Z5772 u124 124),Z1565,Z1565⟩,⟨(R Z2585 u54 54),Z6462,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3763,Z7453,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R Z5323 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5986 u88 88),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2928 u88 88) u128 128),Z6638,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨(R Z4183 u124 124),Z7790,(R Z4183 u124 124),(R Z4183 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4959,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u23 23),(R Z5471 u124 124),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z3355,(R Z6834 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),Z5094,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R Z5611 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2386 126),Z6346,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3594,Z7001,Z3594,Z3594⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5222,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5828 u117 117),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2655,(R Z6502 u88 88),Z2655,Z2655⟩,⟨Z3809,(R Z7582 u88 88),Z3809,Z3809⟩⟩,⟨⟨Z873,Z5349,Z873,Z873⟩,⟨Z1924,(R Z6022 u52 52),Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6676,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4985 u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5503 u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u107 Z2220 107),Z6218,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3425,(R Z6867 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z478 76),Z5120,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1399 28),(R (R Z5639 u114 114) u117 117),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2459,Z6386,Z2459,Z2459⟩,⟨Z3656,Z7101,Z3656,Z3656⟩⟩,⟨⟨Z683,(R Z5266 u124 124),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z6570,Z2738,Z2738⟩,⟨Z3859,(R Z7628 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R Z912 u114 114),(R Z5391 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1961,Z6054,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6713,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨Z292,(R Z5040 u124 124),Z292,Z292⟩,⟨Z1202,Z5544,Z1202,Z1202⟩,⟨(R u36 Z2253 36),Z6264,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5169,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5734 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2503 u128 128),Z6426,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3710,Z7268,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5299 u114 114) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),Z5942,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2842 63),Z6606,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3882,(R Z7707 u88 88),Z3882,Z3882⟩⟩,⟨⟨Z952,Z5418,Z952,Z952⟩,⟨(R u7 Z1987 7),Z6092,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6752,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4715 u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4908,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,(R Z5425 u114 114),Z970,Z970⟩,⟨(R u7 Z1996 7),Z6104,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3204 126),Z6760,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5047 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1207 u23 23),Z5559,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6280,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3506,Z6898,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5179 u114 114) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1490,(R Z5743 u117 117),Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z6436,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,Z7299,Z3735,Z3735⟩⟩,⟨⟨(R Z779 u12 12),(R Z5305 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1822 36),Z5962,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2888,Z6616,Z2888,Z2888⟩,⟨(R Z4107 u117 117),(R (R Z7725 u52 52) u88 88),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4935 u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5457,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u57 Z2091 57),Z6152,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3324,Z6814,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z342 7),Z5075,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1290 28),(R (R Z5582 u117 117) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2336,Z6322,Z2336,Z2336⟩,⟨Z3550,Z6954,Z3550,Z3550⟩⟩,⟨⟨Z609,(R Z5206 u124 124),Z609,Z609⟩,⟨(R u87 Z1581 87),(R Z5779 u117 117),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2631,Z6474,Z2631,Z2631⟩,⟨Z3782,Z7493,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z830 1),(R Z5334 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z6000,Z1888,Z1888⟩,⟨(R u57 Z2936 57),Z6650,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4231 u114 114),(R Z7801 u52 52),(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4966,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨(R Z2157 u46 46),(R Z6190 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3378,Z6849,Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z5100 u124 124),Z440,Z440⟩,⟨Z1381,Z5625,Z1381,Z1381⟩,⟨(R u126 Z2394 126),Z6356,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3611,Z7023,Z3611,Z3611⟩⟩,⟨⟨Z652,Z5236,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5835 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z6512 u88 88),Z2663,Z2663⟩,⟨Z3825,Z7599,Z3825,Z3825⟩⟩,⟨⟨Z884,(R Z5367 u114 114),Z884,Z884⟩,⟨(R (R Z1945 u46 46) u54 54),Z6032,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6688,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5513,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u107 Z2232 107),(R Z6228 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3445,Z6878,Z3445,Z3445⟩⟩,⟨⟨Z483,Z5138,Z483,Z483⟩,⟨(R u28 Z1409 28),(R Z5645 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6400,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3666,(R Z7200 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R Z702 u94 94),(R Z5275 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1726 36),(R (R Z5869 u117 117) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2812 126),Z6582,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3866,Z7660,Z3866,Z3866⟩⟩,⟨⟨Z917,Z5400,Z917,Z917⟩,⟨Z1968,Z6068,Z1968,Z1968⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6718,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4919 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z975 28),(R Z5429 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2041 36),Z6114,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z3228 63),Z6767,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5054 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z5563,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,Z6294,Z2306,Z2306⟩,⟨Z3521,Z6920,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z583 76),(R Z5185 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1498 u94 94),Z5761,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6444 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3741,Z7326,Z3741,Z3741⟩⟩,⟨⟨(R u76 Z796 76),Z5314,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1829 36),Z5972,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6624 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4131,Z7772,Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4945,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5462 u124 124),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u121 Z2117 121),(R Z6162 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,(R Z6818 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),Z5081,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5601,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2345,Z6330,Z2345,Z2345⟩,⟨Z3581,Z6974,Z3581,Z3581⟩⟩,⟨⟨Z623,Z5212,Z623,Z623⟩,⟨Z1606,(R (R Z5784 u117 117) u124 124),Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z6484,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3787,(R Z7516 u88 88),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z847 65),Z5341,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6008,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6658,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4255,(R Z7813 u52 52),Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4973 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5492 u124 124),Z1088,Z1088⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩,⟨⟨Z459,Z5110,Z459,Z459⟩,⟨(R Z1390 u92 92),Z5629,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2411 63),Z6368,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3644,(R Z7029 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z663,(R Z5241 u114 114),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5845 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z6520 u88 88),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,⟨Z3829,Z7608,Z3829,Z3829⟩⟩,⟨⟨Z892,Z5375,Z892,Z892⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6698,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4443⟩⟩,⟨⟨⟨Z265,(R Z5019 u124 124),Z265,Z265⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5517 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u107 Z2236 107),Z6240,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3456,Z6885,Z3456,Z3456⟩⟩,⟨⟨Z493,(R Z5146 u124 124),Z493,Z493⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5710,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2485,(R Z6408 u88 88),Z2485,Z2485⟩,⟨Z3674,Z7223,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z710 7),(R Z5290 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5894,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2825,Z6592,Z2825,Z2825⟩,⟨Z3875,Z7677,Z3875,Z3875⟩⟩,⟨⟨Z941,(R Z5405 u114 114),Z941,Z941⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6727,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4683 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4924,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z5436,Z982,Z982⟩,⟨Z2054,(R Z6126 u88 88),Z2054,Z2054⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6795 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5063,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1270 121),(R Z5570 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6302,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,Z6929,Z3528,Z3528⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5194,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u63 Z1557 63),(R Z5768 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6452 u88 88),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3759,Z7417,Z3759,Z3759⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5320,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5980,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2916,Z6632,Z2916,Z2916⟩,⟨(R Z4173 u117 117),Z7781,(R Z4173 u117 117),(R Z4173 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4953,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u23 23),Z5468,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6172,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,Z6825,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z405 1),(R Z5086 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,(R Z5606 u124 124),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6340,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,(R Z6986 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z632,Z5217,Z632,Z632⟩,⟨(R u28 Z1623 28),(R (R Z5824 u114 114) u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2646,(R Z6497 u88 88),Z2646,Z2646⟩,⟨Z3805,(R Z7559 u52 52),Z3805,Z3805⟩⟩,⟨⟨Z859,(R Z5346 u114 114),Z859,Z859⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6016,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6668 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4305 u124 124),(R Z7828 u52 52),(R Z4305 u124 124),(R Z4305 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5497 u114 114) u124 124),Z1108,Z1108⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3415,(R Z6861 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z472,Z5116,Z472,Z472⟩,⟨(R u28 Z1395 28),(R Z5634 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u107 Z2428 107),Z6378,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3651,Z7074,Z3651,Z3651⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5258,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5853 u114 114) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z6528 u52 52) u88 88),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,⟨Z3837,Z7623,Z3837,Z3837⟩⟩,⟨⟨Z904,Z5379,Z904,Z904⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨Z2965,Z6708,Z2965,Z2965⟩,(R Z4463 u124 124)⟩⟩,⟨⟨⟨Z270,Z5037,Z270,Z270⟩,⟨Z1197,Z5534,Z1197,Z1197⟩,⟨(R u107 Z2240 107),(R Z6252 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5155 u124 124),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1461,(R Z5715 u124 124),Z1461,Z1461⟩,⟨Z2495,Z6420,Z2495,Z2495⟩,⟨Z3689,Z7265,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),Z5295,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u114 114),(R Z5910 u88 88),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2833 63),Z6600,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3879,(R Z7698 u88 88),Z3879,Z3879⟩⟩,⟨⟨Z947,(R Z5412 u117 117),Z947,Z947⟩,⟨(R u7 Z1981 7),Z6086,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6735,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4930,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5440,Z999,Z999⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6138,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z5069 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5577 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z6314,Z2323,Z2323⟩,⟨Z3545,Z6940,Z3545,Z3545⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5200,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u63 Z1566 63),(R Z5774 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6464,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3775,Z7454,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z823 1),Z5324,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5988 u88 88),Z1871,Z1871⟩,⟨(R (R Z2929 u88 88) u128 128),Z6640,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,⟨Z4197,(R Z7794 u52 52),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4960 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1050 87),(R Z5482 u114 114),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2138,Z6182,Z2138,Z2138⟩,⟨Z3357,(R Z6835 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),Z5095,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5612,Z1352,Z1352⟩,⟨(R u126 Z2388 126),Z6348,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3595,Z7003,Z3595,Z3595⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5224,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5829,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2658,(R Z6504 u88 88),Z2658,Z2658⟩,⟨Z3820,(R Z7584 u88 88),Z3820,Z3820⟩⟩,⟨⟨Z875,(R Z5350 u124 124),Z875,Z875⟩,⟨Z1925,Z6026,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6678,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4987 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5504 u117 117) u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u107 Z2221 107),Z6220,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3427,Z6869,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z479 76),(R Z5121 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1401 28),(R Z5640 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2461,Z6390,Z2461,Z2461⟩,⟨Z3658,Z7112,Z3658,Z3658⟩⟩,⟨⟨Z685,Z5270,Z685,Z685⟩,⟨Z1706,(R (R Z5860 u114 114) u124 124),Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),Z6572,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3860,Z7652,Z3860,Z3860⟩⟩,⟨⟨(R Z913 u114 114),(R Z5393 u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1962,Z6056,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6714,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5042 u114 114),Z293,Z293⟩,⟨(R Z1203 u23 23),(R Z5545 u114 114),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2254,Z6268,Z2254,Z2254⟩,⟨Z3500,Z6894,Z3500,Z3500⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5170 u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5736 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2504 u128 128),Z6428,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3712,Z7273,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z725 7),(R Z5300 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z5954,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2848 u23 23),Z6608,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3883,(R Z7708 u88 88),Z3883,Z3883⟩⟩,⟨⟨(R u87 Z956 87),Z5420,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1990 7),(R Z6094 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6756,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4723 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41033 ok41033)
