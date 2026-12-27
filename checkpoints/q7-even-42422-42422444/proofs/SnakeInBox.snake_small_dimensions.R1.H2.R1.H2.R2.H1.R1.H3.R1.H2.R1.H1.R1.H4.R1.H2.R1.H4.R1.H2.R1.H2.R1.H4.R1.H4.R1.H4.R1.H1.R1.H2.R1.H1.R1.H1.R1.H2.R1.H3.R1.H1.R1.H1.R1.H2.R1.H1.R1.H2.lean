import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14582 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 882790198755753996) (lf 548899) (lf 548899)) (lf 12886466746) (lf 2056419) (lf 116559775957036)) (node (node (lf 11879456909) (lf 8560199068592405823526) (lf 11879456909) (lf 11879456909)) (lf 99135754527527676485861384) (lf 3359067) (lf 123158187999296)) (node (lf 990878240020267148) (lf 122610110881943) (lf 1138788) (lf 1035940071326974024)) (node (lf 1044928033423917192) (lf 108203214782563847118798918) (lf 810733699665920028) (lf 999889286356828168))) (node (node (node (lf 1089541) (lf 891797398547382292) (lf 1089541) (lf 1089541)) (lf 14161584323) (lf 2015448) (lf 954857687458938924)) (node (node (lf 46731190542357) (lf 936856487383924804) (lf 46731190542357) (lf 46731190542357)) (lf 121509793800333) (lf 3285391) (lf 117661435084876)) (node (lf 15235113123) (lf 15101272279) (lf 702645109585575960) (lf 1080976068272013388)) (node (lf 35737416605737) (lf 108807456308923179341512744) (lf 85770363502620) (lf 882809989696618504))) (node (node (node (lf 1368199) (lf 936856484699570244) (lf 1368199) (lf 1368199)) (lf 116561454579844) (lf 3260711) (lf 119858847760436)) (node (node (lf 7822230220957885309074) (lf 999917877686108228) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 123159329734800) (lf 756688309341978648) (lf 119861129461846)) (node (lf 810742502202318980) (lf 14832853205) (lf 116558433779736) (lf 8456585316)) (node (lf 132504104607889) (lf 827437) (lf 119858042454056) (lf 7674755336560062316552))) (node (node (node (lf 1663115) (lf 999892586905026598) (lf 1663115) (lf 1663115)) (lf 44535120453641) (lf 3408201) (lf 963869283015376948)) (node (lf 119307280490633) (lf 1531272257522401300) (lf 954855489039663144) (lf 131956428636256)) (node (lf 57727649128485) (lf 123710025179345) (lf 918817893578801176) (lf 7231790284410349322248)) (node (lf 99517749035156) (lf 7584161873) (lf 92367433039912) (lf 6493920523659648335884)))) (node (node (node (node (lf 1335429) (lf 891817189219811340) (lf 1335429) (lf 1335429)) (lf 1581121) (lf 1728691) (lf 126455380754476)) (node (node (lf 14027202705) (lf 1044957170481561638) (lf 14027202705) (lf 14027202705)) (lf 120410282221763) (lf 3318163) (lf 131954281152576)) (node (lf 6510092317) (lf 1777753) (lf 1106046) (lf 1008923970718318664)) (node (lf 102266058326154) (lf 135805324288199) (lf 116558702215196) (lf 7453232278088559411208))) (node (node (node (lf 9463472261) (lf 7305793440084505690132) (lf 9463472261) (lf 9463472261)) (lf 15235342531) (lf 2056379) (lf 8855446056262632734764)) (node (node (lf 99516071190675) (lf 972886383914582086) (lf 99516071190675) (lf 99516071190675)) (lf 990906280989720716) (lf 3506547) (lf 126457528238156)) (node (lf 55528894308389) (lf 15101272217) (lf 8264898033328603856920) (lf 1080980466318524500)) (node (lf 1369129474381414440) (lf 15638257833) (lf 7527046293573482151976) (lf 1044939576282251272))) (node (node (node (lf 1188989885655097348) (lf 6494001601647080685604) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1468229558448218178) (lf 3326257) (lf 12080463924)) (node (node (lf 83573018345606) (lf 999913479773749318) (lf 83573018345606) (lf 83573018345606)) (lf 6107603027) (lf 10201686040) (lf 14362165334)) (node (lf 1035920284480454790) (lf 15101305037) (lf 10201366552) (lf 16845881494)) (node (lf 3959857203) (lf 69826572574827) (lf 11275157544) (lf 8560226073697495678984))) (node (node (node (lf 112711552868493) (lf 8560081975002093977638) (lf 112711552868493) (lf 112711552868493)) (lf 48933703852101) (lf 3244369) (lf 1080962874132430900)) (node (lf 118757524668552) (lf 121510599237781) (lf 1035920282332479528) (lf 16107044964)) (node (lf 7046832169) (lf 123709823844560) (lf 8265105198911463276568) (lf 84672462782472)) (node (lf 3557105689) (lf 132507192074417) (lf 954855486690852904) (lf 7453151215494289850380)))) (node (node (node (node (lf 1335431) (lf 7674737324360576057356) (lf 1335431) (lf 1335431)) (lf 1581246) (lf 8523800663) (lf 7896071249239915102252)) (node (node (lf 14161191059) (lf 972881984928546864) (lf 14161191059) (lf 14161191059)) (lf 1679437) (lf 3514795) (lf 14362001480)) (node (lf 11208532131) (lf 53332287348809) (lf 1035944471588290644) (lf 126450951569480)) (node (lf 97318390292621) (lf 9076870067985174806694) (lf 126454307012636) (lf 8560036922513145774088))) (node (node (node (lf 10000375941) (lf 7969885233938512265236) (lf 10000375941) (lf 10000375941)) (lf 46734412161093) (lf 25636626550) (lf 94566456524844)) (node (node (lf 99516071190661) (lf 130856783429742) (lf 99516071190661) (lf 99516071190661)) (lf 62128917192781) (lf 3416479) (lf 117661971955796)) (node (lf 99517413499043) (lf 23220412498) (lf 774702705502683160) (lf 1080981565830152278)) (node (lf 106114751766697) (lf 925803) (lf 7527082322370501181480) (lf 7969876220142187741192))) (node (node (node (lf 6198790635083801870468) (lf 972881984123240484) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 126458200121478) (lf 3309881) (lf 954862082686779444)) (node (node (lf 1253401) (lf 8781623065464292442182) (lf 1253401) (lf 1253401)) (lf 14295916691) (lf 83571944226840) (lf 14630551642)) (node (lf 2751782949) (lf 14832738461) (lf 10201579544) (lf 138001461313572)) (node (lf 1482805) (lf 16108085478) (lf 7896071247040891846696) (lf 1044957168468295688))) (node (node (node (lf 6346382602072256233604) (lf 7305793449980110340134) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 48933166948361) (lf 3391829) (lf 12482838586)) (node (lf 981886983751221386) (lf 990910679573217428) (lf 12886007872) (lf 15436071014)) (node (lf 128104984289447) (lf 15504007331) (lf 1080947480969642008) (lf 972859992011636744)) (node (lf 1405158271601672216) (lf 132506722107568) (lf 1080956277062664232) (lf 8559955859918876213260)))) (node (node (node (node (lf 1335443) (lf 738675011216506900) (lf 1335443) (lf 1335443)) (lf 5033730115) (lf 16577781975) (lf 918828889097732140)) (node (node (lf 12013756563) (lf 8560226095687728234544) (lf 12013756563) (lf 12013756563)) (lf 44535388872717) (lf 3457383) (lf 868424)) (node (lf 11476983971) (lf 53332287332377) (lf 131950724382826) (lf 8456585288)) (node (lf 96768634470540) (lf 62129454243913) (lf 8855392004271011168284) (lf 7231916385199915925512))) (node (node (node (lf 13221666949) (lf 122056931983398) (lf 13221666949) (lf 13221666949)) (lf 117111747289283) (lf 3293449) (lf 12080185396)) (node (node (lf 117110136348821) (lf 8560181070686570725444) (lf 117110136348821) (lf 117110136348821)) (lf 1513271053890756680) (lf 3441023) (lf 126458065109076)) (node (lf 810742502202319010) (lf 122610245001371) (lf 7527082313574408159256) (lf 126450951569508)) (node (lf 132504104607917) (lf 925797) (lf 11274879016) (lf 7969885227341442498568))) (node (node (node (lf 756688309946753158) (lf 7969930278730879074340) (lf 756688309946753158) (lf 756688309946753158)) (lf 57729259987013) (lf 3547567) (lf 8486421107193269551156)) (node (node (lf 729113) (lf 1044957173300133968) (lf 729113) (lf 729113)) (lf 8043744303020015894674) (lf 954848891969896476) (lf 14630764634)) (node (lf 2751782921) (lf 14967062742) (lf 1008889885857742872) (lf 7453115184498247565320)) (node (lf 1387137825643986964) (lf 1974385) (lf 954855485617012776) (lf 693635715870916620))) (node (node (node (lf 1187979) (lf 7674737338654227218470) (lf 1187979) (lf 1187979)) (lf 57729796874249) (lf 3539285) (lf 112163071557696)) (node (lf 121506572230797) (lf 12618104419557713788998) (lf 14228185172) (lf 8855355995265201438784)) (node (lf 128104447385737) (lf 1892455) (lf 8264898035527627112476) (lf 6493992579054663139336)) (node (lf 105015911211163) (lf 1666396739890462770) (lf 98967589650476) (lf 936831195261042700))))) (node (node (node (node (node (lf 1106053) (lf 891797398010511372) (lf 1106053) (lf 1106053)) (lf 12886466746) (lf 2056403) (lf 117659287601196)) (node (node (lf 14026940557) (lf 7969930279830390702118) (lf 14026940557) (lf 14026940557)) (lf 1663051) (lf 3391835) (lf 12885721152)) (node (lf 120956816359564) (lf 135804250415303) (lf 15436144742) (lf 963886874261880904)) (node (lf 1044931881915957384) (lf 108203214755541699262988326) (lf 8486313007608072929308) (lf 6272640657369000624136))) (node (node (node (lf 872488965) (lf 936833394821169172) (lf 872488965) (lf 872488965)) (lf 15235326147) (lf 16510681304) (lf 963864884968865836)) (node (node (lf 46732801155093) (lf 972885284402954308) (lf 46732801155093) (lf 46732801155093)) (lf 936861435992506508) (lf 3482023) (lf 119860458373196)) (node (lf 1351717) (lf 14564384921) (lf 702645111464624152) (lf 8265105231896812109908)) (node (lf 62125695672361) (lf 13282160193960214593576) (lf 8855473069064303984668) (lf 891817188951375880))) (node (node (node (lf 1630343) (lf 122058945249348) (lf 1630343) (lf 1630343)) (lf 116561924366468) (lf 3309863) (lf 123157382692916)) (node (node (lf 7822230218758660702340) (lf 8560262135479863541828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 131955422757008) (lf 774702707851493400) (lf 123159664394326)) (node (lf 161630893957154) (lf 14832853197) (lf 117657945423896) (lf 131949851967588)) (node (lf 1080969475564863656) (lf 630829) (lf 123156577386536) (lf 8560199052099731406856))) (node (node (node (lf 42334217805837) (lf 8560054953404329705510) (lf 42334217805837) (lf 42334217805837)) (lf 57730333745223) (lf 3457353) (lf 8855401024664405458996)) (node (lf 84122707067016) (lf 119311307530389) (lf 963862688294420520) (lf 15033417824)) (node (lf 2751766537) (lf 123709890961617) (lf 8855355973274968883224) (lf 7305577260705321746440)) (node (lf 12148048020) (lf 7583965233) (lf 7822338313941447966760) (lf 855765302456254476)))) (node (node (node (node (lf 1597573) (lf 972881982512627724) (lf 1597573) (lf 1597573)) (lf 532529) (lf 1126035161941164210) (lf 11543593004)) (node (node (lf 10134659219) (lf 1071978768245833766) (lf 10134659219) (lf 10134659219)) (lf 981896882577490058) (lf 3375457) (lf 12885934144)) (node (lf 6510092313) (lf 53332287348821) (lf 9060515912) (lf 117654858416200)) (node (lf 1417261) (lf 131407143526567) (lf 117658213859356) (lf 7674593206973476683784))) (node (node (node (lf 10000343173) (lf 7674728321559367811092) (lf 10000343173) (lf 10000343173)) (lf 15235375299) (lf 2056413) (lf 1035922479141126188)) (node (node (lf 99516339626131) (lf 1044943977952641094) (lf 99516339626131) (lf 99516339626131)) (lf 1712209) (lf 3252619) (lf 13691076684)) (node (lf 55528894341157) (lf 1008925627905638552) (lf 756688306993168408) (lf 1080980467258097748)) (node (lf 1369155862660481064) (lf 16175145129) (lf 7895981175048344272936) (lf 7305793433487435923464))) (node (node (node (lf 1188989886728839172) (lf 999890387747520548) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 1468229559387750471) (lf 3522869) (lf 131953475846196)) (node (node (lf 963853893275631750) (lf 8560226107782356140102) (lf 963853893275631750) (lf 963853893275631750)) (lf 6107619411) (lf 83571943997464) (lf 131955757547606)) (node (lf 126455112851590) (lf 15101304989) (lf 126454038577176) (lf 138004682424430)) (node (lf 12550840499) (lf 69826572574823) (lf 131952670539816) (lf 8781587002582412951560))) (node (node (node (lf 95118293049477) (lf 882809991709884454) (lf 95118293049477) (lf 95118293049477)) (lf 57729796874309) (lf 3293521) (lf 98964503035956)) (node (lf 837755303000948874) (lf 119311307415701) (lf 12080701492) (lf 1032292)) (node (lf 7046766601) (lf 6913040483) (lf 963853889852588056) (lf 104463672082440)) (node (lf 4362412057) (lf 132506789224625) (lf 8265105207707556298792) (lf 7674512144379207122956)))) (node (node (node (node (lf 1597575) (lf 999913475881435148) (lf 1597575) (lf 1597575)) (lf 1581232) (lf 7986798679) (lf 94564711465004)) (node (node (lf 10403111059) (lf 1071961176730878000) (lf 10403111059) (lf 10403111059)) (lf 44535388921925) (lf 3457381) (lf 14630469704)) (node (lf 11476967587) (lf 53332287348761) (lf 126452897726564) (lf 1080990361923141704)) (node (lf 97318390243469) (lf 1908841) (lf 131951865233436) (lf 8781397851398063046664))) (node (node (node (lf 11074117765) (lf 999907978860085268) (lf 11074117765) (lf 11074117765)) (lf 55530505183301) (lf 3318163) (lf 1080958476085968940)) (node (node (lf 117108257235077) (lf 7674737355146901635140) (lf 117108257235077) (lf 117108257235077)) (lf 62128917192777) (lf 3359103) (lf 119860995244116)) (node (lf 99517413531813) (lf 190221619183690) (lf 8855211858086892765208) (lf 123152416669792)) (node (lf 97318390276241) (lf 876645) (lf 810740298614734888) (lf 999906878543134728))) (node (node (node (lf 684626317392527492) (lf 7674737337554715590692) (lf 684626317392527492) (lf 684626317392527492)) (lf 1035945575395639430) (lf 3359035) (lf 98962757976116)) (node (node (lf 204821) (lf 8781695123058330501190) (lf 204821) (lf 204821)) (lf 14698602707) (lf 1035911486239457304) (lf 126458467762266)) (node (lf 22542605918217) (lf 123160269373654) (lf 918817891968155672) (lf 16846143678)) (node (lf 3557187621) (lf 1966319) (lf 8265006128515753967656) (lf 1071978766232567816))) (node (node (node (lf 7526974222789667537028) (lf 7674728331454972461094) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 57729259970569) (lf 3424597) (lf 116560715481146)) (node (lf 1286173) (lf 972894631594852500) (lf 1105992) (lf 16107044970)) (node (lf 128104447402121) (lf 6778806341) (lf 1035911484293300248) (lf 122055858126856)) (node (lf 21072666674) (lf 974899) (lf 8855473075661373751336) (lf 8781316788803793485836)))) (node (node (node (node (lf 1597587) (lf 747682210471264276) (lf 1597587) (lf 1597587)) (lf 5033746499) (lf 16577798361) (lf 8855355984270085161004)) (node (node (lf 14161240211) (lf 1044957171152650288) (lf 14161240211) (lf 14161240211)) (lf 121510062301387) (lf 3228009) (lf 16107044936)) (node (lf 12013854883) (lf 48933972287513) (lf 6198808653873847435288) (lf 131949851967560)) (node (lf 95119165653132) (lf 57731273269289) (lf 963856088875843612) (lf 7305703361494888349704))) (node (node (node (lf 13221798021) (lf 118760007712856) (lf 13221798021) (lf 13221798021)) (lf 117111747289221) (lf 3244301) (lf 112162266251316)) (node (node (lf 117110136283269) (lf 7969930296323065118788) (lf 117110136283269) (lf 117110136283269)) (lf 132506252353741) (lf 3473791) (lf 14227947604)) (node (lf 774711505958748292) (lf 9224371956933029609626) (lf 105563317338136) (lf 1080990361923141732)) (node (lf 132503030833297) (lf 925773) (lf 112161460944936) (lf 999907978054778888))) (node (node (node (lf 1155211) (lf 999913477492047908) (lf 1155211) (lf 1155211)) (lf 40136939708425) (lf 3211591) (lf 8855355988668131672116)) (node (node (lf 84122774184073) (lf 1071978771064406096) (lf 84122774184073) (lf 84122774184073)) (lf 1531272257522516036) (lf 11275395112) (lf 15033204832)) (node (lf 7046766631) (lf 1843297) (lf 83569595187224) (lf 7674476113383164837896)) (node (lf 99517816152213) (lf 7584211025) (lf 963862685005971496) (lf 6051198665889813790732))) (node (node (node (lf 1187975) (lf 999907980068044838) (lf 1187975) (lf 1187975)) (lf 57730333745161) (lf 3359063) (lf 116561118134336)) (node (lf 121506572181645) (lf 1540295949653041234) (lf 14362402902) (lf 8855401031261475225664)) (node (lf 128104984289417) (lf 61029942616135) (lf 7895981168451274506268) (lf 7305649318299359805448)) (node (lf 1126004372998078634) (lf 2056439) (lf 810742497637990444) (lf 738675010679635980))))) (node (node (node (node (node (lf 1138821) (lf 936833394284298252) (lf 1138821) (lf 1138821)) (lf 1573055) (lf 2056371) (lf 123156845821996)) (node (node (lf 11879456905) (lf 999913477626265638) (lf 11879456905) (lf 11879456905)) (lf 1486237360156401730) (lf 3490139) (lf 126456722931776)) (node (lf 4362313753) (lf 122609976533143) (lf 15436177510) (lf 1008922871206674504)) (node (lf 1044931881915941000) (lf 128108608643271) (lf 105563585773596) (lf 6494001586253917896712))) (node (node (node (lf 2483101701) (lf 7231862348601457147924) (lf 2483101701) (lf 2483101701)) (lf 13624729795) (lf 1900760) (lf 8855401020266358947884)) (node (node (lf 46732801187861) (lf 1044942878441013316) (lf 46732801187861) (lf 46732801187861)) (lf 990906280989769868) (lf 3391859) (lf 123158993305676)) (node (lf 29140078370853) (lf 15101272277) (lf 92369177608216) (lf 116555346903124)) (node (lf 62126769446957) (lf 16175145191) (lf 94569274638376) (lf 936853185225162760))) (node (node (node (lf 1122313) (lf 936859783234453578) (lf 1122313) (lf 1122313)) (lf 56630687899719) (lf 3244337) (lf 12080414772)) (node (node (lf 7822230220957683957892) (lf 8560199086184591867974) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 131956429430928) (lf 810731504870522904) (lf 14362116182)) (node (lf 1324114368224616482) (lf 14832853149) (lf 119856968712216) (lf 131949851967594)) (node (lf 1080961228892078224) (lf 1957999) (lf 11275108392) (lf 7969930263337716285448))) (node (node (node (lf 1206988891270258692) (lf 7231916401692590342182) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 48933166964745) (lf 3195211) (lf 1035926877187637300)) (node (lf 118757524684948) (lf 121510330785989) (lf 1008898684568207400) (lf 15435874404)) (node (lf 7046766629) (lf 123709958095064) (lf 7896161310237346398232) (lf 7674512142180183867400)) (node (lf 4362510377) (lf 62129454063665) (lf 8265060171711282511912) (lf 7231790286609372577804)))) (node (node (node (node (lf 1138823) (lf 7674728317161321299980) (lf 1138823) (lf 1138823)) (lf 12953567408) (lf 2023543) (lf 131952938975276)) (node (node (lf 10403094675) (lf 8781695105466144456742) (lf 10403094675) (lf 10403094675)) (lf 112163810721930) (lf 3408225) (lf 13690830920)) (node (lf 1335331) (lf 48934106603593) (lf 126452897726536) (lf 123152416637000)) (node (lf 26941055131685) (lf 135805726941351) (lf 119857237147676) (lf 7969741112153366380552))) (node (node (node (lf 11074084997) (lf 999906879348441108) (lf 11074084997) (lf 11074084997)) (lf 8338874188302428700867) (lf 2048220) (lf 94565114347564)) (node (node (lf 117110136283283) (lf 122059750883408) (lf 117110136283283) (lf 117110136283283)) (lf 53331750395977) (lf 3449251) (lf 131955086458956)) (node (lf 88253503491431971867082756) (lf 1794139) (lf 94568200896536) (lf 117654858530902)) (node (lf 1369155863667154984) (lf 131957033582760) (lf 774711501595705384) (lf 7453367386077380771848))) (node (node (node (lf 84122371432581) (lf 8560036937906308562980) (lf 84122371432581) (lf 84122371432581)) (lf 117661100425350) (lf 3227961) (lf 12080627764)) (node (node (lf 117657945956486) (lf 999917877820325958) (lf 117657945956486) (lf 117657945956486)) (lf 14698586323) (lf 954846692946640920) (lf 14362329174)) (node (lf 126455045701766) (lf 14832804045) (lf 10201415704) (lf 16845881498)) (node (lf 12148170915) (lf 69826438324327) (lf 11275321384) (lf 999917873659576328))) (node (node (node (lf 112711552835717) (lf 891817190964641830) (lf 112711552835717) (lf 112711552835717)) (lf 44535120437257) (lf 3342673) (lf 8855473082258443518004)) (node (lf 981870491076804746) (lf 121510330671253) (lf 98965106786356) (lf 15435907174)) (node (lf 97318121824421) (lf 7181492323) (lf 8855446045267516456984) (lf 882787999464062984)) (node (lf 171527303921688) (lf 132507124957392) (lf 8855401018067335692328) (lf 7969660049559096819724)))) (node (node (node (node (lf 1204363) (lf 8560226075896518934540) (lf 1204363) (lf 1204363)) (lf 1597507) (lf 2023655) (lf 7896125292435443646508)) (node (node (lf 12013723795) (lf 7969930285327948841008) (lf 12013723795) (lf 12013723795)) (lf 44535388921869) (lf 3506533) (lf 15033172040)) (node (lf 12013838499) (lf 48934106505241) (lf 9329000548) (lf 126452293746760)) (node (lf 792728653582860428) (lf 57731273498697) (lf 10470015004) (lf 7674611221371986198536))) (node (node (node (lf 13221601413) (lf 8560181044298291658772) (lf 13221601413) (lf 13221601413)) (lf 55531042054213) (lf 3227913) (lf 1080958477025542188)) (node (node (lf 117110136316053) (lf 7969885260326791331908) (lf 117110136316053) (lf 117110136316053)) (lf 1513262256791060552) (lf 3383707) (lf 123159530176596)) (node (lf 99517145063557) (lf 122610379350171) (lf 98966247473176) (lf 1080987063388242016)) (node (lf 132503030833321) (lf 876621) (lf 810740300359565352) (lf 8560172030501967134728))) (node (node (node (lf 756683911430455428) (lf 7969885242734605287460) (lf 756683911430455428) (lf 756683911430455428)) (lf 44535120453701) (lf 3522875) (lf 7822338320538517733428)) (node (node (lf 5972893717) (lf 999917878088761418) (lf 5972893717) (lf 5972893717)) (lf 14430134467) (lf 1080947482513244184) (lf 14630600794)) (node (lf 3288670247) (lf 15034212570) (lf 954846689523990552) (lf 5460866824533992112136)) (node (lf 3557187605) (lf 16108085478) (lf 864783495888109608) (lf 8781695088973470040072))) (node (node (node (lf 7527046280383705464964) (lf 7969876236634862157862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 57730333810761) (lf 3473749) (lf 12483117114)) (node (lf 1946329101) (lf 990909030104334484) (lf 1138760) (lf 1032298)) (node (lf 97318121808009) (lf 57731139018789) (lf 92369446043676) (lf 122056126562312)) (node (lf 105015911276715) (lf 811059) (lf 1080956277062713384) (lf 882787999732498444)))) (node (node (node (node (lf 1597603) (lf 104463940616212) (lf 1597603) (lf 1597603)) (lf 13356277955) (lf 16510681304) (lf 8486457131592242069548)) (node (node (lf 1220629) (lf 8781695110963702595632) (lf 1220629) (lf 1220629)) (lf 121510062301381) (lf 3309929) (lf 1032264)) (node (lf 15235080355) (lf 53332287234073) (lf 6641530511643681980440) (lf 112157300392012)) (node (lf 96768634421388) (lf 57731139051561) (lf 8855401011470265925660) (lf 8560081958509419560968))) (node (node (node (lf 1122439) (lf 891820488425783364) (lf 1122439) (lf 1122439)) (lf 116561924366530) (lf 3309861) (lf 116560312827956)) (node (node (lf 6641530511650192507012) (lf 999913479639531588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132505178579089) (lf 3506559) (lf 131955623329876)) (node (lf 810740302977712260) (lf 9224362949183415074970) (lf 10201137176) (lf 126452293746788)) (node (lf 106114751733905) (lf 925741) (lf 116559507521576) (lf 8560181037701221892104))) (node (node (node (lf 1269899) (lf 999917875538624548) (lf 1269899) (lf 1269899)) (lf 48933703852103) (lf 3227975) (lf 954862083760619572)) (node (lf 119307280507029) (lf 1531272257522515988) (lf 864783496492089384) (lf 126458870415456)) (node (lf 57727112241161) (lf 6510288977) (lf 1080947480969412632) (lf 675621317092999176)) (node (lf 12148162724) (lf 62129856913489) (lf 1008898681950765096) (lf 6124985642184786214924))) (node (node (node (lf 9664807046) (lf 8560181054193896308774) (lf 9664807046) (lf 9664807046)) (lf 99135754527527676485877828) (lf 3473751) (lf 117660629778496)) (node (lf 86321998758028) (lf 1540295949653041222) (lf 15033491552) (lf 1035933474257403968)) (node (lf 792726454291169416) (lf 57731273252903) (lf 8486276978811053899804) (lf 7674584199774221926408)) (node (lf 1126004372998078618) (lf 2023635) (lf 11543314476) (lf 747682209934393356))))) (node (node (node (node (node (lf 1204357) (lf 999890386136907788) (lf 1204357) (lf 1204357)) (lf 1564858) (lf 1859763) (lf 11543543852)) (node (node (lf 14026940553) (lf 8560226090190170095654) (lf 14026940553) (lf 14026940553)) (lf 1486246156249423938) (lf 3539291) (lf 12885770304)) (node (lf 6509797401) (lf 135804653068439) (lf 16107233392) (lf 116555346772040)) (node (lf 94569476931722) (lf 128108608643239) (lf 10469572636) (lf 7231871349203642138632))) (node (node (node (lf 4630585349) (lf 7969732111551181389844) (lf 4630585349) (lf 4630585349)) (lf 14161600707) (lf 2056411) (lf 1008900881242652716)) (node (node (lf 86321931657363) (lf 936857586895552582) (lf 86321931657363) (lf 86321931657363)) (lf 990904631520952460) (lf 3473779) (lf 13691027532)) (node (lf 55528357437477) (lf 14564368537) (lf 7084306412609045069848) (lf 1080980466318475348)) (node (lf 62126769446953) (lf 132506789404841) (lf 774711499716657192) (lf 972881982244192264))) (node (node (node (lf 1188972293469052932) (lf 122059750555728) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1468220762355195970) (lf 3309873) (lf 126455917625396)) (node (node (lf 7822230220957885309060) (lf 7969930297422576746566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 5839167571) (lf 10201653272) (lf 126458199326806)) (node (lf 92370185240710) (lf 15101305045) (lf 123155503644696) (lf 1130484879725854732)) (node (lf 1080969475564830864) (lf 62129856929895) (lf 126455112319016) (lf 999913475612999688))) (node (node (node (lf 1207006483456303108) (lf 999895885439959078) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 57729259986953) (lf 3211601) (lf 98963160858676)) (node (lf 118757524684936) (lf 121510599237829) (lf 92368037249064) (lf 868452)) (node (lf 3288670217) (lf 123709958062288) (lf 8265096191712208519192) (lf 999880490263674888)) (node (lf 4362510361) (lf 132507192074449) (lf 918826689671823400) (lf 7305577262904345001996)))) (node (node (node (node (lf 1204359) (lf 8560172032700990390284) (lf 1204359) (lf 1204359)) (lf 12953567408) (lf 8523800679) (lf 11543756844)) (node (node (lf 12013707411) (lf 8560181056392919564330) (lf 12013707411) (lf 12013707411)) (lf 119860392116362) (lf 3490145) (lf 14227767368)) (node (lf 2617548835) (lf 48934106603545) (lf 131950455947336) (lf 7114358856)) (node (lf 97318390292645) (lf 131407143297191) (lf 10469802012) (lf 999890385868472328))) (node (node (node (lf 13221568645) (lf 7674737328758622568468) (lf 13221568645) (lf 13221568645)) (lf 1613893) (lf 210015244697710) (lf 1080958476085919788)) (node (node (lf 99516339658901) (lf 122060287754328) (lf 99516339658901) (lf 99516339658901)) (lf 62127843418185) (lf 3219847) (lf 13691240524)) (node (lf 99517145063587) (lf 190221619183690) (lf 7527046284777389129752) (lf 1080981565830103126)) (node (lf 11216124835161333661736) (lf 61030076604459) (lf 98967321215016) (lf 7674728314962298044424))) (node (node (node (lf 92918464454789) (lf 8560081973902582349860) (lf 92918464454789) (lf 92918464454789)) (lf 126457193447558) (lf 3277113) (lf 918833285130944564)) (node (node (lf 117657878806662) (lf 8560262136579375169606) (lf 117657878806662) (lf 117657878806662)) (lf 14295916739) (lf 963853892201398296) (lf 123159932829786)) (node (lf 1384489) (lf 14832803997) (lf 131951596797976) (lf 138004682457198)) (node (lf 12148170899) (lf 1648379043718709350) (lf 7527136365566029725736) (lf 8560262102494514708488))) (node (node (node (lf 112711552966797) (lf 972881984257458214) (lf 112711552966797) (lf 112711552966797)) (lf 57730333745221) (lf 3375445) (lf 1080962874132480052)) (node (lf 8043618171440365453450) (lf 990910679573217476) (lf 954862086109429812) (lf 131956831289446)) (node (lf 92919941079177) (lf 15504007363) (lf 1035911484024848408) (lf 936831194992607240)) (node (lf 171528109228056) (lf 1085498367650955440) (lf 92366091092008) (lf 999880490532110348)))) (node (node (node (node (lf 1335435) (lf 104463672180756) (lf 1335435) (lf 1335435)) (lf 4765294659) (lf 2023639) (lf 918828888695078956)) (node (node (lf 14161207443) (lf 999913478297354288) (lf 14161207443) (lf 14161207443)) (lf 42336231399437) (lf 3539301) (lf 819272)) (node (lf 15235063971) (lf 53332287332425) (lf 131950724382820) (lf 131948912394312)) (node (lf 96768634470564) (lf 57731273498665) (lf 954848888547246108) (lf 8560054936911655288840))) (node (node (node (lf 11074183301) (lf 999913476418306068) (lf 11074183301) (lf 11074183301)) (lf 55531042086981) (lf 3260681) (lf 105565196386356)) (node (node (lf 99516339626117) (lf 999907982081310788) (lf 99516339626117) (lf 99516339626117)) (lf 1513271052884082760) (lf 3408255) (lf 14227898452)) (node (lf 99517413499013) (lf 121510733439179) (lf 810731500642664472) (lf 1080987063388291168)) (node (lf 106114751766673) (lf 876589) (lf 105564391079976) (lf 7674737322161552801800))) (node (node (node (lf 756688309476966532) (lf 999907979933827108) (lf 756688309476966532) (lf 756688309476966532)) (lf 48933166964805) (lf 3350935) (lf 918833286741590068)) (node (node (lf 204809) (lf 999917878491414608) (lf 204809) (lf 204809)) (lf 14698569923) (lf 810733703893778460) (lf 131956025983066)) (node (lf 57727649128487) (lf 15034212566) (lf 963853888912949272) (lf 7231754255613330292744)) (node (lf 3557072917) (lf 1958118) (lf 918826688061177896) (lf 675621317361434636))) (node (node (node (lf 7527046286980775231620) (lf 999906880556400678) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 48933703852041) (lf 3490133) (lf 12885491776)) (node (lf 121506572230805) (lf 1761367) (lf 13691314252) (lf 16107159664)) (node (lf 128104984289445) (lf 13134550210374361710628) (lf 7084306414808068325404) (lf 6125057697579801018376)) (node (lf 105015911276699) (lf 679987) (lf 1080956278002286632) (lf 909809597496770572)))) (node (node (node (node (lf 7158066364012550996100) (lf 882790199292624916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 13624713411) (lf 2015464) (lf 8855392013067104190508)) (node (node (lf 29139004497941) (lf 891820491110137924) (lf 29139004497941) (lf 29139004497941)) (lf 121510062301325) (lf 3244399) (lf 116561923440716)) (node (lf 12013887651) (lf 14564384981) (lf 85772107743256) (lf 1080976068271964236)) (node (lf 1450033) (lf 62129453998121) (lf 1035913683048103964) (lf 8781442887394336833544))) (node (node (node (lf 1237127) (lf 909834886935298116) (lf 1237127) (lf 1237127)) (lf 112163408068740) (lf 3227943) (lf 117659824472116)) (node (node (lf 7822122132367603810436) (lf 8560226106682844512324) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 131956429430988) (lf 702645113813434392) (lf 14228111444)) (node (lf 810742502000967812) (lf 15101305051) (lf 112160387203096) (lf 131948912394340)) (node (lf 132504104607913) (lf 827469) (lf 117659019165736) (lf 8781541966586139164680))) (node (node (node (lf 1400971) (lf 1044957170347343908) (lf 1400971) (lf 1400971)) (lf 57729796874311) (lf 3293511) (lf 8855392017465150701620)) (node (lf 119307280507017) (lf 1531270608053633044) (lf 92368037019688) (lf 15033253984)) (node (lf 3288670245) (lf 193520556769360) (lf 8265060162915189489688) (lf 6051198663690790535176)) (node (lf 12148162708) (lf 62129856716849) (lf 92365688209448) (lf 6272559594774731063308))) (node (node (node (lf 9731940489) (lf 999910179091333158) (lf 9731940489) (lf 9731940489)) (lf 99135754527523827993837576) (lf 3490135) (lf 119859653066816)) (node (lf 120956816408716) (lf 119311441748167) (lf 1106020) (lf 105560230625344)) (node (lf 1044931881915957412) (lf 61029808136231) (lf 98966515908636) (lf 7969732104954111623176)) (node (lf 1126002723126591642) (lf 2023603) (lf 112161729380396) (lf 104463940550668))))))
set_option maxRecDepth 524288 in
private def p14582 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x269e1a782ee8097012c23449a5805e015a08dc11b028d08ae16a822b081513be0478009039a02f226cc3b507661c7a25fc4bf099a029426244d789de135c05184d889df028404f84ee934710a4216474b87a21d2a4d0c1330329267e1938420933b11bc23d82fa92c3028416e47f980b601744b047f5933a1fe414987f4933b0a5414b884087cf0f9c162499b875205324ccc2070421265e190897e932b11dc16d42a586a20a9228cc05b00ba0d2c07f42dd858e0c3c16e4479889611e228bc023008d145628a83b90766146228ac5150762145a40ec1330335114622884388fff23ac10945e981ea20122f1c81d01ea1ffa119c0150192246406741218bd2178c11985d8823f047c090840a825b054c087812c8f3b02c40f140758102064403a47918f221e740ac88688f2305a40aa81670f21264e14a82930fc910ee01b80c280cb10ec03249918132248a4c7c37b0491263604980ce9317020403a4925924a084a4c4c329084924964928368930f0b1c18582dc88e70b1c23944b9891e12f2239c30b12720b7423984b886cb0d2c1b24985815e077a4c1c3ff03bd26061a3842c818f0d1c17740c1818e001c06042cd859a0bba121c225049d08f611e800b048525fe20b842092fb0ff4210497b839607fa4bcc2cd05e925de213842c92eb072c0f04973837e084a4b8c1b90425083e0d8820e92df016c07f433d86860cf24b6c34b020525ae014807292d302640e580ea8e9b0214017874c92cf0324067830101d1259609c813b039a077a47dc03911f5258e1a7842c845308a4113840a828705440a14961869e03fa3a6c17b00a9019e044874c8093008c1368299009210ec033495f869610b24aec07d000a01524adc00500a525661f582c492af0d342164955817e031c04781dc92a7021402949518116033a4a7c02d00a908861108240800305140008248929b0d34178494b803a04f24a4c01d047d251e10e825291f70bac12048e9807e01f2473c305019d04fe00c813e8957022c06444a988fe0fe2111c07f00a9088611182210815128e247835e894300b402944438886092224ec02b00a5126e05888e6893300dc47d4491808623a222cc4ab09351136255844c88ab116422a444b88b2112a247c491091d1216248848488ff124423f4477892211da249c4a30931118e251846288db128c249445788ae11b2244c489093911462448450887b122421e444f8942113a1fcc4a907f1129e25383f880a301fc0148050823b105c08e4945810e0b1203bc05b00ed01d602d8074828f01040a3428d80c20a320a6c041029905260208148829701040a5418980be06220c3c05f030d07f621481fc8677109c19d433d884e0cf2127c043049d032601f80c8819b00fc06640cf807e033a02cc03d00b101ce02d807280e3016c03840cb807e032a0fdc42903f5026e02e809a81db017407640eb80ba03aa077c05d01dd09460218250883b105420e4943844a09324a0c087088d237602088dc927f00a403f805284a7010c12942d386aa0d5c169833c82eb00b40ba493d8036001c120493b810a015601e805491d700b44754937822204ea471c02f11c524d6042807c924b022403e48e982f601523a9c17b07d60eb2257c3df056d119625784648ea3017c03e44b1810212c22fbc42711f117ce2f985f5079a17da258c04100f9050e0878142886b0f1c38c400d802200340c4404b886a012a0d6c20b0359129625884a507f11d361f581c68dab00fc18080ca8ceb04f40898198887710d421d44b5924a0234081414180b602040c988e881e305040788936890712c424140f181e210a41048201084e0fec0f5854d08420c8c19483530ea511c623f84910979114e258847081e3172422980f10e9a114e3a7814104221a1c1fd8675126a109c36a840507f607743a8864903ae074c0f381f30a9a114c2108327096a0c2435d846f121d19d6214867492731044218474982821d34078c0f10e9124de1088686926b05dc20f493387ce0f4a494c02b00ad10fe255843e886b12ac21a48e9806601c22c1c57d0b0604ac2cf445d89561172221c4430912117a078c05d01e1111e01688e8886710cc2234053807a014a0d4c20b03511d3e214892880a300f402841418852081a078c429084e03c209cc139001205023a5c429084e1d3c3a5893180ba03c604980f0925f05dc109492d808204440a34057807a015a495c3fb083d24a61098202924f00bc47249258852109c491c05d01e124861a682ee823b0c7c210411b82360474205491f837e0fc248ec413048a0be248dc115003d246620b83230841245e05789158396077a489c35f08e212c42464911816a077a487c2c905b912b61a1842c88e712b4239490d874a242e20a841e890311bc25a8480883b0e9420e490985f2241e237847b896a11ea482c1c100f9240e1868901858e0b6a47fc1ff11fb017c089818682eb00f4042817500a10a3e0308225051d23ee05e8019027907fe21481fe822f072c0ee4115822a045c205424d8086093247cc061051d23de20b835291eb024416c48f3882a108a478c08b017d23be1d688ed882a1082475c03d010a05d402a48e9807a05e402a48e7815204c400f428b80c20a2a472c03d010e0152471c03d010e014a470c3510859237e1a4842c896712d4259409b813603b246ec1190299) (q (ReplayFast.packedGroup 6 0x73c0ef49d18266045a4b7c18903351f3e02e896e8bbb09ec3d885dd0f9d26fe1058890887726fc07e4431820603fc046843a87e70fcc21849cf80ba017c0ff43ef87ae0fba25ac0af02050cee21684b501fd0b4e169833a939b024c06449cb8812077a2eec2590f7117662ec84730bb9025e04b840a939302ac00f49c7839a073c00f49c5859624724d6c0e101f90a9603782a48aaf02bc0f143138aae0c4a3c8c79102d605a40ad87848bab12dc2d74091811e024420542a786a20a9a2dac5b5135a17524d9c8410eda098441e499d87fe10820bfc183094205fa2b4c56903b9266e194842088331064205828586de0a12384c23905e91c0e00e813a8c5b11c417d448f88a6123a2b4c12f026a007a18fc31f0845159631683b1076e0ecc317453b82fa266c0c244b78a76079c0f28524863b26cc1da431b858e2672189c31d0e060c4c2aa430f86361c241878558891f123425b848e86370c3418d8568863b0c4418e856492070c5c48989029387107c21284170655233e11882ad062e244c288448f8822123a198c2c90661035606a88ce93830ac4159864e937f263407148ad86ba22b2080c05d00b6040229dc53b03d216da479c54703ce1a02319c3a911e50cbe164832e8c5b18cc1de83b90c5918ce39f83c10c6526f61a389a2932b22f4464825b0f8d01c6018808100e112564ca8494936f03e40cd448f885e26dc1af4489862e08d416d445f879a103c21743818912117a1b6c36d079a0e02240c48f08fe11dc20882c7090126ee191841708451486051852093730aec1f649b785561c761e283ec8c3300cc03b449787fe107a225c3ab083d0ed61da844b07820efc30c444b8c5a0f0c38e43f7867e10b21dac3b507660edc30b42df892a125c225847703b20fdc16f4083810601ca4dac1b507e10e4620a83908e2f002c09e470f8e2e0ee438749b386a2268a4d8c40f079610ba4d7c1b10425071e04481c683fb08140fe49ad83ca1732389c3c9079a1c4a4d5c415028e0e422abc3190aad120616d82f904aa0d7a197c32f09020b6a4bbc3b30c89236e46d80e6870309141c0496b814a261a38ac23512051c4638887168cdf09341c84119823206222abc3170616155a333c34312ed14362868667076219a2286c3b9076619ba248c2ab0e2909be133826e84f7143413d412d804a04b2111c085092100a6014822292b3028c16e49078752242a47fc111029105b60b6892c91b703344a880e889b3136439083bb07721c72390c4d90e7e0efc39044d987621362467c0d70ee11d761a382f081ab035c06a875c8e2b098427b44358e2210d438a471187960f2438848c383fe063c47f48b9846e08d42eb40478046011a03fc07f12d520e6089813a850b0dc400f421984320a4c142406583fe081a023c065008d20a606b8046900704440a64035806a01c23cfc08513551e6e02b800b04991d8e1bf81448ec30d44081475b869a0bd2289c2550f8d144616482da8a1f0ce4076436386c610b227bc4f704da09cc46544f7916609e445c426f84be13da131c26304de1eaa13dc50f116a09ec45c450f84e209cc467450d84b6099c13288c289fb1ef412b87b4852f1f0414b875a89ef09643d744eb81ea200a26ec4dd09f913a611a82c709d2247226dc1eb09b5138602184e104c209b441444e1808600f43b182550ec10f9e01f803d09590b0627983e7058213f415684f7069a13563a4842c87cf0f9c26a44dd8566141a26ac0130006090427c84ff007e00f427982350ed90f9e16084f304da004c0018241008600fc1f3883c89a7004c00182408917105c20f43e784c213ca160c2c1007e00f41f387730582108416083e7082a109424584db07561354281448b80f601040ac8167110a256443343e792fe0d5a160c3e709160b02256c0d701a61d72245c355084e01ec25684e288fb0ba421642c188fa1d2403d82c1007e211a23ec3e701a20cac20b841f08fa01ec27182c507d60eac10984dd02b200fc01e877288fb010401f883887cf0f9c19184c687cf134c2458043008200f41ab84d507560f9c442878f10f60fac433816709c10f9e24584d306ae13541d5837907260c2427583e707d61434287847d064e1302286c3790612133c193847c89d7010c01e87c71192056427044d586f201ec0218041058a0f5444288c906fe236a269c48b09d6134c1d284d489d7122c03d8327064613ac16289ac89d70e94281448b898e0c8c19383091216122c28144d78862128e25184bc897f135c25f44e9920e0b6a160c9570581139e1a0842c899f134c2658245099d139626384db03d213aa26ec4e502161372271c03f007a035c3b744d589aa0ee4268448b89e613f427d848b09f11386271824509bd12b625682c088fb004c0018241007a143423e85110a2613a411a815502b21e6223ec03d08fa0dfc12284e302aa05643cf447d8a1e138c27084e7058e08d448e827d08c611f2287c043007a05540ac879a8a1b010c01e84df0a1a05540ac879f06fe1e6a285c50f0772142a254c41309522472245c2c7123a0d7c23d848a935b00f4009800309e613ec27c89ad135e091428183a909b613fc1208159046a1eba4d7c4f909e6010c009800309fe090411a88b2935b13cc0218041007a004c00188790f16096c120887287cf01ec1f349ab82f601624d4c3450205) (ReplayFast.packedGroup 6 0x91e11a886884770c94178423786962492115c34905760da2087c10f118d08a6189830f0e0a159c18a8722844b26740ee4223864a109210dc675027108663d782950f5906a63fa883e824306a409085e6842b14f40f58676839f08a412641af8012006405f41ad8ca606ae32782370ca1048609081a90462177a0d4c8b902410636154834311f20a8a076c08d01d9020e0188082830f073c065417387f610b20b7c019000e04ea0b0c02d00ad05764e381e082af08ec3ad41458036002c05e412787b60f8c1f0889c8223035c3b9410f8af209b43dc408981120b12086c6db01bf0f04302408f826e02ec0f0407383ba078c047803101f601cc1a680be812f0a8c14783430551012e19a80ec800300040d44027804e09b40254093887a10e2000c16f01be049c3f980010fba0e341c582150fe202143f080870fd6024c3f3825f06f21d1c3eb821b057211a422e824b05ee025a000c0930fce08543f880870fd602143f084f502ba000206fc0930fce08543f884f501be1f740b78085010e05743f087eb0003000410d87d681bf037c0a54093842a1fc40c687e102de021c3f583e501261f6c0b0810c8127024c10a87f1031a1f840b780870fd60f9408887dd02ae0436086846b086606b2086c093042a1fc40c687e102de021c3f583e5030e093a049c2150fe2049c3f9818d0fc205bc04387eb07ca13d401e809306f20e3c3ee815702e61114224843f08ae0514086810f0fb600b400f8187843a08943f287e904d60ada0b9c1270fe606343f082150fe20e3c3ee815702de021c3f583e50359049e09381870fce08543f881ab0fc202141ee80df11d6149c3ed816504b1037e06f87e1042a1fc427a824682df08540b940df824e1f5c04980c904321f74105816f0fb608543f883e5029e034406f87ed04ea061c3f3846708d211ac2268459086607c41d1812b035d061e0c387ee843308543f8814f01261f5c10d80010fce239c3f7400184be0df415c846908ba10fc00042158fae0854093c7eb024e1fba10ac37501261d1c3f787e30fb20c1418387e704321fa410a83390516248c0fb822a8437024c1ae82490fdd06a604987d712ce1fba0cfc42d05860d24162409381261f5a0cac38904a505760ab815d0fc2091c3aa409381261f620c6c247000a13d411187f0824f049c10d87ec82e700f42e94127810e00f42e98087007a049c3f0817b12b9049e4a087db010e061c3f38127124e053c0b987dd0602043c01e8763087e11140d4849e824f061c3f387e504ae067c4a087db010e00f40af81270ea205cc3ef8195031a169a093c12706030f3c3f94187830e006c47387d6830f093418287d68227044c0c78186823f047c0c441a9831a06a215ac1470032032a12cc7e5042e096204bc0cf012a025a123c03d1269086610c825d0fda1fbc10dc7d70fb2037c18080930195086610c87e1048e11a43f787d70fb2024c10d846704931fb406f86d484370f641ef83d30fe508663f7874d13261f9410d837b0492116c22e846508d2086415a832d06b60d521bdc2ab05061d341518993010a05ec1bc844700aa175c3ed800902a205243ee424788ba091c17b87d706eb26343ec4111822205bc0a442b987ca0ae212cc37b0fca0dd412c898f07020e8224fc7510fbd0f3e01e808700fa13d449987f0842b1f5c3ec87610a1d06ae0b483df042a06ac1bd84af093e0f3a257c3df042a06ac1bd825f08b20f041d0421584be1114224845d08ae263c257821504360a4414687e88ba71fc427a807c8af315e43d88261117515e612a825b0f8915de01b80be8a5f14c4294c3c30ac10c0e1df852e85ff0c0c17f840a8097012c15b446786ba097415c428785260adc1d7846708ca0a1a062c03901890ade14982b68a4f00bc02a451b843e0902247c48f0217146c08581070aed146e2e981050af1123e29485270212146a075c09901d50b6e163848f05b51ed613082550f692076194832306a50b4e004801d0481040605c834f0201017e02d805f10390186213806100ba0b4a410c97b1331141610981b10a030c744cc44f78726099c27b44eb89d6208227ac393083e10542808505072a13d24c1c983083d256e03c895a86eb1f6c1ba87e48f071e0c1d7879292f7017c02e897a801b066c0068750867b006c16b80eb067927be36283b90d951cbe39783c10c4927b636d89eb87721b824f4c3c10bf1279e1dc86448a730efc29c494b8076252c1204853829a05f20d9c1b303391df63be826510a5252600489488c5b07340ee44e7884e139a185c2c7082224e4185862c93cb00e417748699202213e1638908909b0d3c17a47fd81ea1ff2400c80102d205940ad8848900320040a8815f10d12006427815510991dc61d58424888703d440041278fca1f743f3810f042e095c2214125824e19140928606824f04a409385f881b3035c06c877093c7006405e49e1800e006c11f49df810a084a457c08700b122b645688ae8a3b075c06980f50a390f3e1de83b7079d277649f817c8117022c0654497892e07724edc9c7003e02a40ef44bb892612ea2dac5b50c9a079434542478436091a287c0930a1d1186229846093b30b1c17c48bf84b622fa4ebc0a505c10c8620b8320854f01bc15342cd86820b32221c37f08861d8a211c1b502660612190c3210845275609981dc93a7))) (q (ReplayFast.packedGroup 6 0x12a413c8267102112a625482611029134e3e18797075e1f5220cc4190ac9134613d84fc8953234c46283af111d08e625080530176078a056c2eb047202b21b7c92902c2078a0b6c16d028e077427781e2854b25ec0e589150952101c1b782a4899f230c10944cd88220db2265c7130e35131e1098329044a23ac46d44c5876617c2261c1dd03be00dc47844c18e161c1c38c84730e1912fe4d7856489631cdc398872908e61d1214dc91905660ee4392872d1226261a116c2bf04a20a6c11644af807223ec00d80be89530b8c205445b88b6078a24fc7110e31126e0b9841e89230f04300404380861442243c0290e9a06720aec13102b902b605681de890b17bc1dc85f486cb0d940ee4481834218920d1c1a30c2111e6156865a88d715241c7c3bf0a7d09fe0da827e843308641c7858088d30ecc376427f832e067446e89dc815b10240564025804a09fa0fac1f501dd0a3e167828e88cf0bdc232c3b907621b9a22ec0b903be10144b1445b8072255222cc08b13a6032a08cc9d10362046220cc9d513a204cc0d880ef032d06ce1dc86ea80d301a40d9417d91561ea412d88a480db04cc0fb89d5039a01044aa806d12dd01060c48040823304cc0cb811913aa04cc0be893f01de26821b8c2350d3d0a961b88418815b0734056815706c900fe1b2803e845f0aac1524043845e010a01fc37d003200fa1f3c3e708af064c4c5445592ae1362226c1350f391126480859c888f0f2439e42c183960b0448a44458ffa206a0c1c1bf030a200c0c1443f887a04d40978010887b07740f180b706c900461b2801103bd10e621c86070766182a21cc3b707821b9a0fdc2050396045c47e81fa886707740ef816f0aed06be0e681ae84df006c1be426b89ee09bc3d5826b0f6d10be1b28419815a077a1fbc40512bd0fce04880be87cf00cc01b810287cb06a42eb40638a461584031853087c70ecc2b943d787ae26e21f0c01d07bf002c09d43db81ca039c01588e486270bc400f40ad817602b2035c00700d60c4a178c9e505e102b6056801e879f0ef431542c1858207721d1c42707ed0a6634c83b30d2d00b64b980af03c625c401680e881ff0efc346406f80de0d4407f42378a3208da14bc2e903bd0a4e0de807c801f003c14b829305321d621cec1e90c710e5e31c81e70a790e3e10c8520835f06bc0f042578d2e0ee434d40038006095a11bc003046d0576001815c850b000c1424381800610621bec00313b50d9600189c686c3000c3a8433380062412160c003093501f6001807c803f000c00f42a7877e154a10cc0a5014214da0bfc1670f0d030e1e085fc80870a9c1418332808301bc0cd403f800615a201ec2391241004e04280588023000c05b89c8801f08643ab4003800600440f182c1044a0c941be838080070b044cb82c10e92003c001837d002600f4192839706c2030c269838f12be12fa01ec2c106fa131c01f803d01b1004e160801307fa000c007837d00820d9405e823b007e00f406a84cd097e105402184fb02fe133c186883080830b041be8011008200f420d818109c9004e160837d0022010401e800f0006108419280c307ce131400984c1071a1d9c0eb878080270b041be80110026010c020803d02fa241c0d884cf09a2130c0958856872f0b041be817e871724bc1d64011858200440cfc74913010046160801100260e741cb807b8422072c1034011873a0b040bf80110e92257a008c4d300060e7400780c30e9201ec25f838f00220e2c0cf417f8582132c27681e909be05fc28543a184b621ca1cec37d05810e5e0ef84d5068e0e021c7c043007a1384417882b04b61d921c6c16302b2212a008c003002204f21c5c97300250df6194837c82ff004c03d80410ee206fc1d5832902fd0e261a08978870702e44e5884c8027004c1c1832905810e0e009837d807e00f4073401389e614241be84f10086131c26d83ab07520f5428383830a06265c1e584fb062a0914009832511a10e0e26384f300f60b1426e84e2802713cc27f8043007e004c001824109f208d441e43818e92003c001895f017d0df610284ff09e6107c20a84170a060e5402188ab048a13ea1bdc1550ef10dd606b876c86bb18bc1e1871e85530aa43e488bf11950d5647580e2867b218c0ac8796867324441ff899e866b0edc30942a989220aa43de415386d60e740a940f581ea20620d6c1ad0cba08c432b40f581ea1fea000c0630001047e4eb80a5023d080e4bd820283531fd40d487f70532211213fc1631051054e236846309260ddc13f8153070507de09981e281d707dc075431f8d2a1b7412286c2860f0dac0948306814f029c07e402d805a2592187c30f01f90c4e07e8103068a248a187c9a912610c1e1cb8376860b0c4416584a886030ee435b41f3890e121422a84bd07e607ca15dc2bb07e10bde37482c387661bca0ecc5610772158a08fc47903b1025604a80ce81df0ffc2028409023d026604c80ee85730c3424042b7882210ba154c25f0f690a26144833c84770d1c11d4173869205ca14ac0e109390a3e1a6870880b7016c25842758372065a06dc0db0955096620a866e844f087411382f484af00dc48d404b811a03dc025410f821e15e4132825d04ae1eba087c10f04b209c413487b684b322cc13b87aa821f043c45a424b882e0c7a124c1bd0425) (q (ReplayFast.packedGroup 6 0xd2c0f183e712d9046600180b70226084c1a5811508ae0cea08ac3f703b9044e001802d0156117419540ab884a089400b88ed0715005e00b8003015608f4088c74911c102ae05580b9072102ae1a783510479005e26a8003005a0d3c1a5832b002d00b605784e2802f10943b88049044a000c016834b06a20d141a7842b015602dc109897103820fac1f0813b05b2005c08a819506a6043c04888e9022102ee2ae855305621562007c7a304aa1e92001c0030672003c11c824906dd026604c856d055e157a024c99d03bd003e007819f0005003e00781dd080a000c4ab8049076901ce0ee81e3080a11f2007c073121a003c03bc3ab0305003e039890d07b2012400183390226109421083fb07fe116447f83e112ae077c12980bb047e01dc41c82cd11ee0a2c08c810f001e0f92089c003022601cc024812d0005003e00783e90425003e0b6878f001e1eec3e9837f0e0105b60ac887b10ee221443f888b10c2085c143412d88361d240968009022a0b8c4b2412d82760014199821282330fac10940738aca0126001804903ba073408b896f00e6065c0fa820c80e707742028339036e01cc216404992e20124001833902320eb40968424828f10d424f412d8006044e495841f085a0ffc14b4099855a0acc2b140498426000c20a842100920bac17383908093050400181b9036e0ce408c841508420c9416284e70262051c3a4842d054a0ba40ef809900060ce422c8353095a211c024877502b217241d9852a809311143c788770092201a078c0f10f1609c443940f184ee09a43c340ed86c61092075c7d102b22222054c55b07721572049c093025901760a8878e80471ecc28987ba80430dc43534003804625cc001836f000601740d78023004206fc0c283a710a5008602e8021092d026e3bf885904c22152010c05d0006008c10481d108b2084c10881dd03c6116c1f5816d080a03ac4aa842d00160084018822506560e941288349067e0a2c04d81a90d19026e200876881230a9c2ad405d80ba084448a82068007000c24b80031306017601182130382024402e807c8123008c108897111fa076c03240038046000c3ff81e3005625cc048400380460eac00140978f1a21d4136888280070f7c1098023037205bc13c80230372131c04d83a5013a00dc09d8097003a094c26081b9006e04ec00e801702de0fac087841b015217dc2168003066e23d2054c1b902820a8c1da409b91b6084c04d80a902de09e2054c023074a026c496803701ba04ec04b8213003a0fac0a08253031a0a3405483b3066902a61d083b3001e1a9a04dc9710047008c05480ed0136107c1ff824909420772076c0a90046026c0bc82a88153130c011409b8046044c3ff8023897e008c01dc8ef0849008e01d81dd07fe107c1d6803b0046078c4aa800b03ba0ffc04d403b804600ec054841f07fe10ca054c0230076106c21983ad039a04ec005809b880e101420483d304b100ee1088023026e081c0e58915017e023426740238076078c04e802301360ca4260409b80460ca404e830909620ee414d8732812f1c0c120403b80461c3c04b803b0482087411e809b00460ca420f8667125a20741fd83ff085a077c14e809d096212141cf81f10fa1026e04b803b00460eb4120801d003604ec04d80a9080a076c0c48279033102a620a80f10441025e05480230652107c1ff81df013a0844109814101da1304135809709b102a62b283ad1332026e20a8137085224544bd81cb01520b04142840b04260b5c04d88c284f3033c1aa426791be08f212fc95503c5087e1b3818f867e0d62089c1e3005602464ef80548047106426280910046084c20f83ff03ba077c01b80bf011a230c4cc4023841210642628091083e0ffc0ee81df006e027448588ff07a203442638211042605040768023031e087c4a3851b0226099c26984a904be1efc1ee85f284cf134c0ad84de843f0944135418f87a210d426587d502b61e4a011c037013a0f440e884db031e23f401141f182d6056443e8261110d063e0e8818f004707c44a38241043e099c19e802309b907c61358943067a09e422881f0867b05ac0ac833d111a0ebc44044db87a210d4265816b02b22232076c2bf040e03b446144c586de130e3ff84da82cf059c0b1815910910e861d08121136510061d080d709b9096608d8258812302441efc211022e081a1c8c1df0163101421640918832138405883d3125a0e4404883df03be025425683b10ab90f7e09b841508420cac05f801b04b2100446f84d8872310cc20381cd07be0962048c41508420cac04881df080a025446f84ad0762158c0e7c3bf0ae1024609b8415125a076c05f84c30036023412081cf070a1d2404841cf882a1084195839108020d8c3b483a1098902c610984e3016202a42708419039e01e40db8285126e04ec00e83d304b1073e1e982130832138c05484e103b6073a262c3b10989073e0e28137125a1d2420a81cf0722145414244e383be02540714199847a10b4150819889c310641d643a182b20e84136826110e10e861d08878899717842ec85da886b10d426544df8f061e22076c66701d90aa60f1802b12a909ae13582a889bb07c42278437105100ee01c803b03c509e628b84dd04da09e440744dd902a09cc40644db844a03840f144a98f961f041d7879484cf) (ReplayFast.packedGroup 6 0xeac0c183fd030a014c24e815680870b240214025845a081403887a701ae0092038c22d040a0324012c525015e081401287a701b620ea012c205045a089c116820503a2088443780251016145c21b844f03d900960a0807110a2062c0498024845b0884102822d005624ec102822110de0554448422d90de05643d34227937e16da02cc97f00aa0164003802b044b033c072422191da052a10ec4b70a69083e186819281df03bc1074219843215542cb809f0ca1085e18a891c841b128c15b420b8012278a103c17b0849080e196835283fb14f40f485b883f70d2c218409b81361df413b825d0ef5032606880c9125200fa064c057000e03220cdc361033506ee43581590f41005e12780168347068c2d585d1034a17b20d1c1fb03461bea025c04b06cd0146028805903760672055c00d125201440fe897503c20d1405541fd80a2040a0fdc1a7090105160a2825283ef05e40ce41f5816213ac12a85e91045008e4ca802304c209b445b41d78622075a0f9c2b3035d078e23889b083b7104422f84bb06d9076612888cc83af27140b1c47f02c5074e1de8630839f0ae40b141cd877a188a0d7c35f097226c20b1c4bd127101760b1838d00b906a61e58740833f055444d419783e60cc20b3c715048a104c0b34147846a051a0c9c71502cf054c23a4163871a1e020afc15f02ce0dec3bb415f82be05440b18784828b0514113418d877e08d432a4181846a05220aec46f096624e20a4c317081e0914434414788ea11dc236837703a60fe209fc2ad120504d60eb82e08267007438b412f8766192205ec037027e02f208bc00d06dd00f6167803c817f104426b40bb817e02ea027c52f009e0c0a077c1b10e9d034e1df83c10bfd02fe1df83c10b5102ee2d683c30bcd007e0ae801e806700cc22b40b9801a052447f862c81531adc1dc86bc8083010405440b18886207a04cc099017502a639a83bd0c4d02361dc806987821832031c3451321017e4e681fc8097012c0fe405b864e1dc2020c3c1077218a201fc0d3102d006e06580d4801b006c006808d007e237a006c00d13aa1592006c01b07ee003200dc00d0036072c4ea831c8037003400d843f0f9e0d443fc805b09b1006e006801b0081016e3b8844b00b60612020c00d09b200742b281330081016e1ff8984807f0fec225401b8ee2112c1ff898503be02e40c240158e560ef4310400d801a2744097400f8d3e0efc35b400d887204cc112843913aa0ffc225805b07a2006c226808d00be00fc0fb81cd0266020400a8069080a000c100832301c220742168063080e10241008251001e0a84006400f845a003a02dc01b087207dc4ea8133075218cc07780e1032e066c02d8180811b10e44ea83ff08961362040c329044901ce0bd819c80db082c4494063828e22c2030c14d030100560308289002a0df2027c3c10a51006e00d8081009e02c412f81330036020402780b104be05e40438085120e0fbc2b2401b80da000c00d81cb022e245409a89bd017e02340fe401b8036018c099822480c7006c036877108420fec031401b8162006c0fb813312aa002c22d89d5080a064c001806d132e241c045825300e602a20bec1d901230eec0e7401b80da006c0ef83ff08961014031c8df0201006e05884af00da241c00d856507560f5a00dc06d120e265c045800301620804080844b07560ffc0ee81350c3202fc00d825300c606540484063840205f40ca818d0ade018c2b58245101106361ca83e281530804054416f877e0ee435640b1833e01b2039c36302dd01b6001806d00f2080c0408233032a1322036c073026602c44ea81cb031a064c03684d8816301cc4ea83ff084201cc0fb82e901622752039c0730ee21592039c073030a1592097c00303f501ce2b2877100e604bc09a842f03320a3c1da419985d21352054c0a9032b035c3b54193826609fc1d38422831b020449f8189810a06720c2c32b082e112a0b7c201001d05b6008852c80c30a241a18061003d04ee1e38446820304041de83bb0772185a080c35d077e0f0430d4011877a0f042b840038022000a040c4a100a600b601581e28023101400887ff03b9000e0088003098a004401687ff0aad00b6410843f001600b4008407b91320554443400380221ffc008800303c6077401583ff080e246408e83f2802300442148998802304044b888210102000c080848b002204ec00d800b05aa0eb403d8380802310f40988137002104ee040843f026606c400e853a825b153c089c3b90a91040604088e1076902063a4808081e31b5c1dc86d0816f0ee436d4081816e000c20b841f01e204041d6800312fe105c20f807b0101040608083de81e303c40898212822b0ee42e241138006047448c89990396245401b80bf011a230a080c003082e24bc20f40f18006105c20f80b701e20eb40ee8407123204740d783d3135503c608e891903c6255400281af052614ea05bc21310420cca04bc0f1012d02b61df86ae8157264407e4081870a0bfa00bc5dd04f6098c268400f802e003c12d826d114d005e45087a104c2227a001c003002e1ffc0f14003802e000c05780b7125200b61248052802f000c00b80ab022600b4056832b022a084c0808193010207140bb8119883e0fec4af41018006044c1a8833a815b040405683828227000c08981190426)))) (q (q (ReplayFast.packedGroup 6 0x1d421283ab00360744007842107fa08dc0638971014e030409c88250ebe09c40fe40ad813601bc0948075084a0eac00d81d1001e10841fe897f015a08dc0638971018204e441340ad83fa07a42a185510a8e0efc0e7853f12421502037c09b00de109204dc4250756171403a81e90a9101d64b881d1084a0eac09c80ed018601d405688ed12fe1a5c362809b0db5030e03a84250756074405688ed12fe25c409c806f01be0f0409485fd0c06026e122831104a22152037c3ab12e2060a034c6bb077e255c355401b80de01a400d842480d3109403780690d2e25fc4768947075602b44b886c503a2091409c80ed0a920c5442a406f80d204143744069820a01bc03489af020a01bc2e581e9029a153a037c971042625fc21283ab00de23b44a381d1027203b41f5809b01850536212897f00de236a082c1b307b2095c0828421015a07cc1dc86db077605cc353410592fe0412059c2130f3e0bcc10980b302f624ea00ec253003a0532056c8ed08d21b92053c075084a0eac009c013042501d621283ab12fe01d4051c18f045901d6476842512fe0d9c109875311b501be3a6821280370eac00d40658cc60ee433040598b360ee42ce401b92fe236c109808500b1003e0078065003601bc052859308420ffc04e81df077209d2037c075001e02a2032c0a700ea003c037897f046e019435886bd04f21ad2032c237013a003c032801b00de25fc05185430616151a053c0750036003c04e88ed0d720294051859100ca152a03ac00f013a10841fe88ed129a01d435483bb0ddd01d621083fd013a253411d800f00de25fc127872107760904350401b88420ffc04e81df001e192c21083ff03be279a007c42107fe02740ef840d11da10944bf83ab001e18fc32385af0c721914122801b00ea18f200dc425075610841ff81df07fa25fc4a682f3014e14e44f089a50035003e21283ab013a10841fe897f001e253417989e1014e269406580d508d5029e21083fd129a0bcc4f0897f0449003e0378421081a23b44bf80a70d621ae43478245001e08ac35a831102c60bf2007c00f014f10941d5842107fe02740ef840d07f623b44bf80a7015a1a841df86c4815b10941d58421081a23b405686e5077e1aa2056c0ad01ff03fc34b40ad814a02b42c786a7046e04fc36d40ad861a0914163836b077e08d42dd815303aa129a053c0a511c215d42c8858b04ea161c1228075861a08d40c9406f88420ffc04e81df07f60ff432686eb00de1afc05283bf0b2a2384357406f929a02b2032c42107fe10944bf821111b6084c072822502f602144c68007014e0714037807500c909e60f9868e84eb1914052858e84d71bbc12286ca84c707ac12fc3b90d0506962a781eb0d1105fe2d481a50b9d0236046854082ab05543cc815910c905560aa817e84b30eac4da424f8d4a0efc36d424b87661b7a124c9eb12e2037a092c3b90d2e0acc18881250dcd09061dc869703e70c440f9421d801a149210bc52d03a2013c1d589710439078e16581e3042d08e60018534827f08c409f4233932e08b6194836911b623941ed8007019d089e194823680a30584028422391fe237413a422185ce08f2021c4530906010a10cc5c3036b1a040f28642812312dc0488636824b0f24106403d807a094c466866706a503b609285af0b4a04ac2e2409183d61752038c03d0625013e000804f00e2024447986810c8607ac00685c281230004038809112e227b2048c001021a01c6027807101da02420c1c3c10b4902460488683001a07ac2e2416f8b96003432540ed883e0fec027807100020efc0768957138503261dc8688811b19ec0f585bc80e3000c0278183036a107c20b83fb077201c44b880c90d9501c61e0804f0002028404680d3037e0fc415e807081930ee44b8816f0c96255c06486bc83db0e742dc41b5883e105c1fd86c50006191406486b712c6041c2c741838dd6107c1fd800113860efc4ab86ae82830f0430740c98632104406441198d16079c0f5864d001a1732076c67903ce07ac31d800d0b75032618d8958812718fc00685be812319140f38682809f15342a4804f0a7a15441258543083e10542a5839503b5013e4e180018002126c02780010446024424d85530ac208f41dc80c90ac5024604982910002088c11e809101920efc2ad40c98642107c20a825101920fc413581b50025032620f83fb01d902460008090812700041e183bf0a61000619080930232088c4858003018200042c385910b1616242bf82450146094441a83950b1d000604980c912e600044f7410587721b12000c093121603244b98001013f1bbc1dc86e48003024c48580030232088c0608001013e109420f840d019225cc184824504a220d41cc86bd058e242416e40c98446024c001809f1216000408c80c1083e103421283090192191c31f85af073609141288834819307a42df85c70b7a03244b040a18b4a07a42fc409f8142027c31e40018232000c060825704320e744b885b90bfa06fc0c182bb127e0004346409382321094111841f082a0c242068141001a07b408281eb0cfa19ec2c2868b0d0a024c4b0847509260db434341058aea04142db41ed842a16e20a0c141072e19da0a0c14103ce04142bf41418c6e19f433d868512b2032616382451211024e2db839b0d0901c6486844b0ee2) (q (ReplayFast.packedGroup 6 0x5843cd88af001602ac04b81f50a3e07ac2c240218e92000c040807b010a053c0218325011a080413388df037608c401040858006010c040814f00f60c94027841b017224341c381a5010a1d24056840903ba00dc4af83f2815b053c040807b009e106c08d4085932e0ad4256811280f7000c1008043132e0204053814f08420ff420a807b018e1d744a38025062a152c122814b010901ee021842107fe000c4cb8081014e053c03d808c8103053c02180810652265c46d40858f4605644364081931202044a08329132e087c11940518086053c0288003023215444cb899b06520ce436683ff0d7e01ee186802503bd014601e864c808700f4028864d00a21b8c00181190aa20ce435f831700861bdc48686f10dd6246411a81670d990146021807b00a20ce404286e10d6a243436e840f0db6246411a86c3063e083a042c07b00a2021402182f70672243448c80ad0dca1b1c35c80c182ba1c52056c9190672030419c8667077e1a7c3508021029101460428051015a07ac2a48667071d0216028808501861a0c1d98686818707ac05ac54907661532053c54303d619f2042c07b00860ce404286e10d6a243436e840f0db62464361831f014d021603d83390142014402180850d121af418b82c9119e1ab4374823509120cbc2298283091a0f04084835f0c1a08bc2c94085814201ec48683391232021436283b30d9102ce47081090b15021616581d70dca1ae40ae848880f7014401e8043004e06d429a864b121a191c48c807b0c7e075c050407b8c8a0efc333863a80a300f40218003001e009c32185350c960c8c193890d0c7e18f432381810c89010e0218003007a279a021c39f007a010c1318112808724640218415133e02dc0d983b90181010e0a7814b00a2000c321864d008618fa028c3d9029e0eb402887911002253c1ea8087024e01ea028c3d9029e070c0e3825103e2014401488eb010a066a028c7bd0f920acc18f404383e6191a01ec03d0166010c37589710281010e0e8803d00a2010c05a8697077e199c34640b5813e00f40288069123202d4060c6c5039e1ada05ac09f007a01440348919016625c41e08603039e1802028c0b3121a00f40f481d1029e14f42a480b50a8208d41e0852d0372088c02881551296057a05ac1e9009e15441c9890d0a9604742a181db0a9902ce0f4812d013e074401e804300d2246412b80b30dd21b1435b82b3027e240c3338020816700f404f81d1008601a448c825707721b2c35e813f0cce1ab201ec1e50d0603240f2809f06b6053c25b868b0cee1a0c4868685123219f41888245039e0efc33d8679064e00f2056c683077e199c33c409f83ca027c0e8814f0432265c33e84b7133610543428677048a103434180a70cf60d1c11940a7861a091a04fc1e903a2027c0218547001e07a419485490772153c1e08216813f07a404f854703d2029c333897102f9029e0f484270a5a0f0c46f853e813f003c1948667049d01a6193800e8087003c0508309013e246419383290086092c36d4043872601a412b80a70d6e1ba415988cf077a0d7c3538607091a114c0218275121d029e1dc82c280d3243405380690c7a191c31c84e90c8901a60348697078225c42fe4069921a029c05686b90d6e0dac18281c90ce60ecc2148068815b243405380ad039e1baa056c2350e2a11d41e0846d060e25c430440a78d221b14363863f0d6204a411a836b059212541bb409f921620740a7814b014e056c0a8809f10bd029e444816502d605a4425878f11d6219a050c0f10142003c48686d30db21b443498003004e151448c8329064e1b0436781810d65028605085450da202b436780a7133502b633f80f1121a1b4c0f286410db202842a280ad07fe105c36081df013a02d423986b2815b1b4436c899f0d661a4c48c823502921b02053c3fb077e1a8c05388df0d9d029e050854507fe19fc0f28641130a04242c640a183d619fa04fc0eb111223ac0cf409b864a003a04bc1e1087a25a2037c00d004d0176013853480a7000c013c02701a2013c02983ab0752027a029c053004e171c48681150b95009e068805d03ce026c0378997004e013c1c98053012e02842e685bf0b7a258423a8493099a1722050c0d103ce01bc4cb804f0756028437486eb0d8a078c1d186d081430344027839306d60ee437b86cb0d7a103c4b082c7028d01be0278325001e12dc1d5806e81370344027802701360eac08389ec8137009c02981070b85025e068804f03da0eac12b40918d02092436d402781a2013c01383ab00ba079c037804f075612fa03ac1410dd5009e02980270aea01d42e283c112e2028203ac0530b9a0de42e583cb0e9623841dd85ba80df097c344405d80a616bc068804f0756279c0b7405383d225dc324402781a20242011c93f0312014a00dc4130b8d003e00d8003001e25c400ec9e90c89006e001800f0c8a0ee4001800f025e19a2007c01d001e006c08288ed12fe1b2c35e869b0dd209ac186823504a222d200ec00f00360414212842107fa23b44bf869b018e0b341a9892101660afc0118243003a025c02e87cd11ae230446a8159004d017602e827104d21f1a02ec8bd04ee1eca007c01b03a210841fe88ed084a25fc1d5807500de02b4007822905e60b3405989a709320d4c0a5805c801f02b404d806f0252) (ReplayFast.packedGroup 6 0x5e00f80690756008c0938169001e005c00183270136047400c8145069a1362011c199001d00661018018803f084c034841f07fa241c00b800f00060c9c04d811d037a06fc00f893f12a609440ba849d02ae049c0138203057e02640b088130a3a216a00fc069037e107c1fe800f064e026c08e80cd0046049c3ad84ad04060afc04c801e804701a44d78907002e003c0018327041602f4030401f917a23640a887c6803300643d987c702b21eea00cc019018602d445b4019917a054c4644017869e1352006c08101be1792004c027000f008400680070012246429240098006008400f800d021600340018007023a00241008019002e1d2401088e1085a088409080d70f4100664bf80078046001c067895113a5001e00680210032149419c801f002e001c07140238006008a00fc997002e000c00f899b082a0ca4004820100420fec19c800d11be08f409088a30f420324128889e803f007c011c0090401007e4cb80f1003e077c0c3803e803f03c44cb808b0033065400bc00d002e021c00c4017822e00340148017015e018c07e4017801a005c00cc94f005a015200bc919001a005c0518356802f005c19c800d00060d9c00c801f0d6a0084012808f0bd5007e0018009040222b200cc017009a01e407280cf003209ba00bc0e103be038400680290006002410089690bc6003401085748013002400f89bb002d007e011801f06722454003c09d000d007e00f80210006003424740238012028200fc917002f0024027400b874a25fc12840098016002448a84ab1232245406d88db0955002e004800b002e039c00481cb03ba245401b8003001a23940254017922a002c19c8009013a108420b800680170024010811701b20872004c915013a072c001841b0016017c004400b8646266c19380068013000c0108117043a08140ca4007804200340e885cd0126170c23985bc800b1094004834d0672002c00b83ab08420ff40028007047e0bb4099848701d1005e477800b08420ff400382ed069e0d34074807f0e9a07da005c0c1068e0474007800b002e080c0118681001e047433e8347069a053400f841d04a21bf40a788cc803f003c15f801f11ad008e08e80c1068e080c007834d005600bc15f81c30046046446b8897029a068a017c11d01820d1c1018339083a094409c80ed10ae217406481550f02014442d402b868e0ce4007821880471ab400781c3004604140bf402381020ef444a814d0c29007e08c80810df1005e1a680d280170d3408a4009869a002408a801708420ff4179811d011624a4005401785da002421083ff03be04ec1a681008013005c17680490011005e4be800680130d3408e82e505da2524002816f001204f40bc83ab01aa05f2004c34d05ca001408e816f05da008c06a80970119001e08e80c7134e24840048017084a18cc003807f02f201ca00bc771057d002649082f3134e00140048083023a003c21288e500ce067410d83390116002a004c2ef018e0024179400b81b20212004c11d00120ce408b808b01b203c2004c11d0182080c007820502cd001e128810e800b0bc41a38009000a001c038800b023a007c179802b049a005a00fc2f1005e0bb40048005000e01c40058421023a003c1ff801f01d2032c06a8535096e1dc40be4017801600e401b8031021e067415f83eb083a005a0b7c34d13c2032a075c90108c203aa0b5c14f05f103ae0a780eb02b905a61d48068828f051c4d14167915a08620b2c14f10d1057e006802702be26bc0b64161906620b40ac883682bf0eac00040ff8652003a034c06901fd057613e829882b70a0414c415984aa0a620aac25d0531054e12d829882a309cc14c414f848a0a620a6c3110531052e18b829882930cb41ac40c1868203020a3c33f018100960068024828300840f74071869a01c209fc0270a9d0206159829880a310e44b8813f010e0aac14c88af00aa26ec002800b084a0ca40288080827f0fac4a080290339020601085b5043202042df40bb804202ea09dc3ab011904de193808c8263112c04640ab872a0a62053c0a7015504a62248598802f005c14c41278712030208dc9af044e03fa047c30d0531007e047801e82330ab414c411587560402087c10f0531042604580cb05a20bd2083c9cf133104160d081a70c3503fe001808c81e3003404240eb87320a6206fc2af0531030606f86d10db203c401089190b820a64360805b01821aca06fc545004e003401085c08193099414c40c384da0a6205cc0210b9502d61308298815b08d414c40a7814e0f341e3874281571ce409d873a814f06a439f40a19312000204fc61f07821c9a04bc3ab02f9023601080270a490216010852481030c4405f407b84ae270423c404b809608ca031c985122e018c25a4057923208e2028c05106ca04c41be4051826e1e72021c1f9061d00f60c681aa8043010c010803d06721a3c028869d12321a4433380a10e92237c34a8473032e027448a867080a3008407f4043807a00840018214807b008401e86388043010c1ad80510042009c4cb809f0a6a26244cd8393082a191c31f81db0c9100860218749004226041334021810202d402b8021010224540018043132e029c0a781eb062a0094192808d122a12ac0018683046a0dd202bc0810086265c001814f0052256c4d280571252))) (q (ReplayFast.packedGroup 6 0x2b40118901058e11bc23d83b90b96243400e801b02d500060018329000200141d5800306520022002c00306520062001c97f001a001c4768023003a00bc212800b029e000c002800f011e009a002c02f000e00344bf88ed084a002c001808d000a08b2013c8cd0062009c45440318292051a001c01d0046053c001814d007100be006803a803b00842e3400d803a00341dc83b1005d0076018897f0c660074006877107aa01b41dc80a6803b081c00688db019a0364089400d8ee2001c00e813f001a10944cb86cb006600d401889bf02f6236a019c0070ee204fc006899b07f600ca006c0070ee204fc00e8037001a00fc08e894511b500fe01886e10d7a052c04489be803b1dc400e403792fe0aac3198771006e0d9c0c78368806f00fc01b86e0807f00fc04086cb029e05341ab81d8807f1b7401ec0810ddd00e61ab88cc806f020405b4035811e02a2019c0050859000e00182188063000c102402f80061bfa016c0030cf9009e0018200804b000c37e401d80061a22008c6b707661aea006c00d004a007418086bd04b20042012c01d002e016c233401d8006005c003800d001e0c9c002801d06d2086200ec003000e0034007811d004616d40a680be801b0084003800d0b5e009412c801c804b001c286800d88ca008401280270b9600342df4027804a009c00682590d8a0f043014027802e009448c86ca804b023c1638017004200944c48027005a1bdc370841108e607541af848d08a6129448083730dd100b600b898904b2043404783ed078a083403a40278006005c4c48021000e172c2da82190e3a0832012c08f0726009c2e5890d0b8a00942e340278726023c1d583a90dde1ba4012c0ad029e2404230815c802f001c0468009002b0eac0274009801204b2008c4910d6d003e01085bc801b001c20b89190261000e008802d004a000c006800f030a001c00a80270ae10056001802d001e0094006818500220f0400489af0a6500461dc8014801b00bc0068011015a1ba40068011015a0056018802d135e074c014800f061200ac1e74011806200b44d780030022000c016802f135e027a006c02d135e00bc001800d013e00c40068003005a26bc008c02f002a000c014800f061200ac1de861c801b00c401689af005e2464014800d001e0c2400b8033083e103400880350b4605942ce4035801a020401a83bd0af500d6014800d001e0c2407583bd0af9004601880170066107c206802f123200a4008800f0612275c229848d006a02041af40358dde05943654033805e00a4008800f06120e4c01980a5023e0b7c1fa83770dd61b9401586e8806700bc48c8003005200340078309006a168c0198128806b00a4006800f061202041dc859f035e168200bc02d135e00bc48c8029001a00440078309000e005c2c18135006711bc23d8059058e104c0b540178022003c18489d708ea118c0528031005a26bc0178919005200cc2068013083e005c0408036802f0e4c0918919005a0094007830902b6011400b803506ae210a01ac02f123200b4012800f01ba263441580b113320afc14f89a2802f00b44d7891901a200a400680070006082449e82d3018a214c07181bd02e2263401a8016806f18d4095874280670044007830913ae11bc23d802d135e00bc48c80330e5e0ee40e64033801e0c2416382fa806300b44d7802d004a0104017c973005b001c046802101fe170c016802100520034008800f0612000c2de85c70aea006c0a7884f12d500b601089190b7d00a6483890d01720ee4483801f8042171200bc0f5088a050c220844f0281004e20784110d8d003600b82130222004c019801f057e004c10981110066007c4758017004200a448c85050b96003421d800f000e037409c8749000e009c01080f3031610b407b876f008e2012014c007000602340bb89c2803f001c00180ff03f5004e10980070a0206c404680130a02084c3a48919003e064421680f901f6038c04a81ff1331007e00782110a02004c00f80dd002e044408d821303620084001823d057e00b200fc10301fa038c02189b68027084c28081b7036208440078013052a00a402a801f020601ac0fc89b6805b172c090800d1081005e0888016804700842df401792e2005a00fc0291359005e00b83ab0175005e10981c1083e0ffc083807c80230044003802d12e60194003801f01fe190c00b802d12e601ec4838003001e0c24011802f0cb619540758658805f001c011802d120e000c00783090776197c336841302c900b60108017000e16c41df85b28047005c0038003007a06b200cc0070119005e00b8007005a243433483d9002e0044003866b0032008c321402d805a005c0078309000e1994335802b0032190a016c02d002e001c4b88668805b005c00385fb000e0edc324402b810206ba012c0ff02bd008e33081250cd1007e003805c80330d2426a4017800e04ba008c007004e015a001c01112e211540078003064e03bc0464011801e005c00183270022238c013808d003205b2008c00f00060c9c04680110046003c193806f003e14ca011c3d9001e0c9c029816c8023000c0138011003f0eac48f4011801e0c9c0084019920e01da00bc00f064e007c00b879f0425005e00f800f064e026c08e802300d20eac00b82bf069a1d6c0848403095a003c193895702f9) (q (ReplayFast.packedGroup 3 0xac0a78869015a1ba2003c6e500060c24056803d000d001600480290016000c00b8323002600040028309001e00b40488011015a0034012401187560b6a007c003002e002400780ad000a0c8c000802906120044361890108ea0f0423186050dba0c7c12c80ab05560572008c003002e002400780ad001600141d5832306120b6c1df86a10016003c001801706460c240048005075602b416d844b07f602ca007c0090052002c00180170646004c18486c50dca00360a7816313b100260088003064e001400a8003064e0022005c6eb07661bd2003c913120100160018007026e000c184800700420234007801f0646) (ReplayFast.packedGroup 1 0x3002e0c8c00289ef0002002c00280090052000c00b8323002627b40018309000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14582 : (runProg 6 (evenMask 217) (s14582,get4 s14582 0) p14582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h3 h15 h16 h23 h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u13 := (R u16 (R u15 (R u7 Z707 7) 15) 16)
  have u11 := (R u16 (R u15 (R u7 Z710 7) 15) 16)
  have u31 := (R u16 (R u15 (R u7 Z713 7) 15) 16)
  have u47 := (R u16 (R u15 (R u7 Z714 7) 15) 16)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s14582 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6924 u13 13),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1601 u87 87) u91 91) u127 127),(R u121 Z2958 121),(R (R Z5212 u27 27) u91 91)⟩,⟨⟨(R u71 Z363 71),Z7621,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1844,Z3733,(R (R Z5436 u27 27) u91 91)⟩,⟨(R Z703 u94 94),Z2222,(R (R (R Z4348 u27 27) u91 91) u114 114),(R Z5658 u100 100)⟩,⟨(R Z1020 u92 92),Z2634,(R Z4940 u100 100),(R Z6803 u47 47)⟩⟩,⟨⟨⟨Z35,(R Z7061 u13 13),Z35,Z35⟩,(R u65 Z1694 65),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z5276 u127 127)⟩,⟨⟨Z453,(R Z7771 u31 31),Z453,Z453⟩,Z1968,Z3823,(R (R Z5455 u27 27) u91 91)⟩,⟨(R u65 Z856 65),(R u124 Z2274 124),(R Z4739 u100 100),(R Z5747 u117 117)⟩,⟨Z1193,Z2689,(R (R Z5046 u114 114) u127 127),(R Z6848 u31 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7267 u11 11),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1762 u100 100) u114 114),Z3503,(R (R Z5319 u27 27) u91 91)⟩,⟨⟨Z489,(R Z7812 u47 47),Z489,Z489⟩,(R (R Z2078 u100 100) u103 103),Z3978,(R (R Z5473 u27 27) u91 91)⟩,⟨(R Z916 u114 114),(R u126 Z2380 126),(R (R Z4803 u27 27) u91 91),(R (R (R Z5859 u114 114) u117 117) u127 127)⟩,⟨Z1228,(R u62 (R u54 Z2790 54) 62),(R (R Z5094 u27 27) u91 91),Z6869⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7575 u47 47),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1825,Z3653,(R Z5384 u114 114)⟩,⟨Z587,(R (R Z2162 u46 46) u58 58),Z4150,(R (R Z5491 u27 27) u91 91)⟩,⟨Z983,Z2485,(R Z4853 u114 114),Z6740⟩,⟨(R (R Z1339 u94 94) u122 122),(R u54 Z2890 54),(R (R Z5137 u100 100) u127 127),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7002 u31 31),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1606,(R u121 Z2963 121),(R (R Z5217 u27 27) u91 91)⟩,⟨⟨(R u71 Z370 71),(R Z7630 u47 47),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1902,Z3756,(R (R Z5440 u27 27) u91 91)⟩,⟨(R u16 Z774 16),Z2242,(R (R (R Z4366 u27 27) u91 91) u127 127),(R Z5673 u100 100)⟩,⟨(R (R Z1075 u87 87) u117 117),Z2647,(R (R Z4956 u27 27) u91 91),Z6812⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7145,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1701 65),(R u126 (R u121 Z3157 121) 126),Z5295⟩,⟨⟨Z469,(R Z7778 u31 31),Z469,Z469⟩,(R Z1976 u118 118),Z3840,(R (R Z5459 u27 27) u91 91)⟩,⟨Z879,(R u124 Z2287 124),Z4761,(R Z5783 u117 117)⟩,⟨(R (R Z1203 u8 8) u23 23),(R u124 Z2701 124),Z5062,(R Z6854 u31 31)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z7490,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,(R (R Z1788 u3 3) u39 39),Z3551,(R (R (R Z5323 u27 27) u91 91) u117 117)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z7824 u47 47),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u57 Z2089 57),(R (R Z3992 u27 27) u91 91),(R (R (R Z5477 u27 27) u91 91) u117 117)⟩,⟨(R Z966 u87 87),(R u126 Z2388 126),(R (R (R Z4807 u27 27) u91 91) u114 114),(R (R Z6200 u11 11) u31 31)⟩,⟨(R u57 Z1242 57),Z2827,(R (R (R Z5098 u27 27) u91 91) u117 117),Z6876⟩⟩,⟨⟨⟨Z289,Z7586,Z289,Z289⟩,Z1829,Z3691,(R Z5405 u114 114)⟩,⟨(R (R Z598 u80 80) u92 92),Z2175,Z4170,(R (R (R Z5496 u27 27) u91 91) u114 114)⟩,⟨(R u28 Z988 28),(R (R Z2506 u80 80) u128 128),Z4869,(R (R Z6748 u11 11) u13 13)⟩,⟨(R u28 Z1408 28),Z2911,(R Z5151 u114 114),Z6895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7017,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u57 Z3030 57),Z5238⟩,⟨⟨(R u65 Z422 65),(R Z7701 u31 31),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1924,Z3763,(R (R (R Z5445 u27 27) u91 91) u100 100)⟩,⟨(R u65 Z840 65),Z2247,Z4570,(R (R Z5698 u100 100) u117 117)⟩,⟨Z1105,Z2665,(R (R Z4961 u27 27) u91 91),Z6816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7154,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1723,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z5302 u114 114) u127 127)⟩,⟨⟨Z480,(R (R Z7795 u31 31) u47 47),Z480,Z480⟩,Z2044,Z3875,(R (R Z5464 u27 27) u91 91)⟩,⟨Z895,(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R Z4778 u114 114),(R Z5811 u117 117)⟩,⟨Z1219,(R u62 (R u54 Z2774 54) 62),Z5077,Z6859⟩⟩,⟨⟨⟨Z188,(R Z7535 u31 31),Z188,Z188⟩,(R (R Z1816 u100 100) u103 103),Z3586,(R Z5353 u100 100)⟩,⟨⟨Z546,Z7829,Z546,Z546⟩,(R u121 Z2119 121),(R Z4026 u114 114),(R (R (R Z5482 u27 27) u91 91) u114 114)⟩,⟨(R u28 Z972 28),(R u126 Z2394 126),(R (R (R Z4812 u27 27) u91 91) u127 127),(R Z6368 u31 31)⟩,⟨Z1288,(R (R (R Z2873 u87 87) u117 117) u127 127),Z5118,(R Z6881 u47 47)⟩⟩,⟨⟨⟨Z294,Z7605,Z294,Z294⟩,Z1833,Z3708,(R (R (R Z5419 u27 27) u91 91) u100 100)⟩,⟨(R Z651 u79 79),(R Z2185 u122 122),(R (R Z4318 u27 27) u91 91),(R (R (R Z5502 u27 27) u91 91) u127 127)⟩,⟨Z1003,(R u121 Z2548 121),(R Z4891 u114 114),(R Z6760 u11 11)⟩,⟨(R (R u28 Z1420 28) u60 60),(R (R Z2930 u118 118) u128 128),(R Z5180 u114 114),Z6899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7054 u13 13),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z1666 1),(R u121 Z3058 121),(R Z5264 u117 117)⟩,⟨⟨(R u65 Z430 65),Z7725,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1937,Z3789,(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117)⟩,⟨(R u65 Z849 65),Z2255,(R Z4712 u117 117),(R (R (R Z5704 u100 100) u117 117) u127 127)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2672,Z5018,Z6831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7224 u11 11) u47 47),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1743,Z3357,(R (R (R Z5315 u27 27) u91 91) u100 100)⟩,⟨⟨Z485,Z7801,Z485,Z485⟩,(R (R Z2055 u8 8) u39 39),Z3883,(R (R Z5468 u27 27) u91 91)⟩,⟨(R Z912 u114 114),Z2336,Z4788,(R (R Z5853 u114 114) u117 117)⟩,⟨Z1223,(R u62 (R u54 Z2783 54) 62),(R (R (R Z5090 u27 27) u91 91) u100 100),Z6865⟩⟩,⟨⟨⟨(R Z192 u100 100),Z7557,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1821,Z3620,Z5368⟩,⟨⟨(R u28 (R u16 Z565 16) 28),(R Z7846 u47 47),(R u28 (R u16 Z565 16) 28),(R u28 (R u16 Z565 16) 28)⟩,Z2131,Z4082,(R (R (R Z5487 u27 27) u91 91) u127 127)⟩,⟨(R u28 Z978 28),(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z4842 u100 100),Z6725⟩,⟨(R (R Z1313 u30 30) u58 58),Z2878,(R Z5128 u100 100),(R Z6885 u13 13)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z7613,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1837,Z3715,(R (R Z5432 u27 27) u91 91)⟩,⟨Z687,(R Z2210 u47 47),(R (R Z4330 u27 27) u91 91),Z5605⟩,⟨Z1012,Z2613,Z4914,Z6795⟩,⟨Z1487,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5193 u27 27) u91 91),(R Z6912 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6925 u13 13),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1603 u79 79) u87 87) u127 127),(R u121 Z2959 121),(R (R Z5213 u27 27) u91 91)⟩,⟨⟨(R u71 Z364 71),Z7623,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1871,Z3735,(R (R (R Z5437 u27 27) u91 91) u114 114)⟩,⟨(R (R Z704 u80 80) u94 94),Z2223,(R (R Z4350 u27 27) u91 91),(R Z5663 u100 100)⟩,⟨(R Z1021 u92 92),Z2637,Z4947,Z6806⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7063 u13 13),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z1695 65),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z5279 u114 114)⟩,⟨⟨Z456,(R Z7772 u31 31),Z456,Z456⟩,(R Z1973 u118 118),Z3830,(R (R Z5456 u27 27) u91 91)⟩,⟨Z864,(R u124 Z2278 124),(R Z4745 u114 114),Z5754⟩,⟨Z1195,(R Z2692 u60 60),Z5048,(R Z6849 u31 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7269 u11 11) u47 47),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1764 u100 100) u114 114),Z3505,(R (R Z5320 u27 27) u91 91)⟩,⟨⟨Z490,Z7813,Z490,Z490⟩,(R (R Z2079 u100 100) u103 103),Z3982,(R (R Z5474 u27 27) u91 91)⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),(R u126 Z2382 126),(R (R Z4804 u27 27) u91 91),(R (R Z5861 u114 114) u127 127)⟩,⟨(R Z1230 u87 87),(R u62 (R u54 Z2792 54) 62),(R (R Z5095 u27 27) u91 91),Z6872⟩⟩,⟨⟨⟨Z267,Z7576,Z267,Z267⟩,Z1826,Z3656,Z5387⟩,⟨(R (R Z593 u80 80) u92 92),Z2166,Z4154,(R (R (R Z5493 u27 27) u91 91) u127 127)⟩,⟨(R u28 Z984 28),Z2491,Z4856,Z6741⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u54 Z2894 54),Z5138,(R Z6892 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7005 u31 31),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 (R u16 Z1623 16) 28),(R (R u121 Z2964 121) u122 122),(R (R (R Z5218 u27 27) u91 91) u117 117)⟩,⟨⟨(R u65 Z415 65),(R Z7631 u47 47),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1919 u103 103),Z3758,(R (R (R Z5442 u27 27) u91 91) u127 127)⟩,⟨(R u16 Z777 16),Z2243,(R (R Z4490 u100 100) u114 114),(R (R Z5676 u100 100) u117 117)⟩,⟨Z1076,Z2652,(R (R Z4957 u27 27) u91 91),Z6813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1704 65),(R u126 Z3198 126),(R Z5298 u114 114)⟩,⟨⟨Z472,(R Z7780 u31 31),Z472,Z472⟩,Z2030,Z3854,(R (R (R Z5460 u27 27) u91 91) u117 117)⟩,⟨Z882,(R Z2290 u100 100),(R Z4762 u114 114),(R Z5787 u127 127)⟩,⟨(R (R Z1205 u8 8) u23 23),(R u124 Z2710 124),Z5064,Z6856⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z7498 u47 47),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,(R (R Z1790 u3 3) u39 39),Z3570,(R (R Z5324 u27 27) u91 91)⟩,⟨⟨(R Z541 u79 79),Z7825,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u57 Z2095 57),(R Z4002 u100 100),(R (R Z5478 u27 27) u91 91)⟩,⟨(R (R Z968 u87 87) u91 91),(R u126 Z2390 126),(R (R Z4808 u27 27) u91 91),(R Z6232 u11 11)⟩,⟨(R u121 Z1268 121),Z2830,(R (R Z5099 u27 27) u91 91),Z6877⟩⟩,⟨⟨⟨Z290,(R Z7597 u31 31),Z290,Z290⟩,Z1830,Z3694,(R (R Z5407 u114 114) u127 127)⟩,⟨(R Z646 u79 79),Z2177,(R (R Z4254 u27 27) u91 91),(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127)⟩,⟨(R u28 Z990 28),(R u57 Z2509 57),(R Z4870 u114 114),(R (R Z6755 u11 11) u31 31)⟩,⟨(R u28 Z1411 28),Z2923,Z5158,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7028 u47 47),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u57 Z3032 57),(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u65 Z424 65),(R Z7704 u31 31),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1925,Z3780,(R (R (R Z5446 u27 27) u91 91) u100 100)⟩,⟨(R u65 Z843 65),Z2249,(R Z4674 u114 114),(R Z5699 u100 100)⟩,⟨Z1114,Z2666,(R (R Z4963 u27 27) u91 91),Z6817⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7155 u47 47),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1724,Z3326,(R Z5307 u117 117)⟩,⟨⟨Z481,Z7798,Z481,Z481⟩,Z2047,Z3880,(R (R Z5465 u27 27) u91 91)⟩,⟨Z901,(R (R (R Z2320 u13 13) u46 46) u61 61),Z4781,(R (R Z5839 u114 114) u117 117)⟩,⟨Z1220,(R u62 (R u54 Z2777 54) 62),(R Z5082 u114 114),(R Z6860 u47 47)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7547,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1817 u103 103),Z3589,(R (R Z5357 u100 100) u114 114)⟩,⟨⟨(R u28 (R u16 Z558 16) 28),Z7832,(R u28 (R u16 Z558 16) 28),(R u28 (R u16 Z558 16) 28)⟩,(R u121 Z2121 121),Z4030,(R (R Z5483 u27 27) u91 91)⟩,⟨Z973,(R (R Z2448 u103 103) u127 127),(R Z4838 u100 100),(R (R Z6592 u31 31) u47 47)⟩,⟨(R u28 Z1290 28),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z5120,(R Z6882 u47 47)⟩⟩,⟨⟨⟨Z295,Z7607,Z295,Z295⟩,Z1834,Z3710,(R (R Z5421 u27 27) u91 91)⟩,⟨Z652,(R Z2186 u122 122),(R (R (R Z4322 u27 27) u91 91) u100 100),(R (R (R Z5503 u27 27) u91 91) u117 117)⟩,⟨Z1006,(R u54 Z2566 54),(R Z4894 u117 117),(R (R Z6761 u11 11) u47 47)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61),(R u57 Z2941 57),Z5184,Z6900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7055 u13 13),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z1672 1),(R u124 Z3105 124),Z5265⟩,⟨⟨(R u65 Z431 65),(R Z7730 u47 47),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1952,Z3795,(R (R (R Z5451 u27 27) u91 91) u100 100)⟩,⟨(R u65 Z851 65),Z2257,Z4733,(R (R Z5706 u100 100) u127 127)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2676,(R Z5023 u114 114),Z6832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7261 u11 11) u31 31),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1756,Z3375,(R (R Z5316 u27 27) u91 91)⟩,⟨⟨Z486,Z7808,Z486,Z486⟩,Z2070,Z3884,(R (R (R Z5469 u27 27) u91 91) u117 117)⟩,⟨(R Z913 u114 114),Z2345,(R (R Z4800 u27 27) u91 91),(R Z5854 u114 114)⟩,⟨Z1224,(R u62 (R u54 Z2786 54) 62),(R (R Z5091 u27 27) u91 91),(R Z6866 u47 47)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7558 u47 47),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1822,Z3644,Z5370⟩,⟨⟨Z574,(R Z7847 u47 47),Z574,Z574⟩,(R (R Z2157 u46 46) u58 58),(R (R Z4130 u27 27) u91 91),(R (R (R Z5488 u27 27) u91 91) u114 114)⟩,⟨(R u28 Z979 28),Z2454,(R (R Z4843 u100 100) u114 114),Z6726⟩,⟨Z1322,(R u54 Z2881 54),(R Z5129 u100 100),Z6887⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7615 u47 47),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1838,Z3716,(R (R Z5433 u27 27) u91 91)⟩,⟨Z696,(R (R Z2212 u11 11) u47 47),(R (R Z4334 u27 27) u91 91),Z5622⟩,⟨Z1015,Z2619,Z4928,Z6799⟩,⟨(R Z1495 u94 94),(R u121 Z2954 121),(R Z5202 u114 114),(R Z6918 u13 13)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6927 u13 13),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R u121 Z2960 121),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨(R u71 Z366 71),(R Z7624 u47 47),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1893 u5 5) u39 39),Z3739,(R (R Z5438 u27 27) u91 91)⟩,⟨(R u16 Z770 16),Z2233,(R (R Z4352 u27 27) u91 91),(R Z5665 u100 100)⟩,⟨(R Z1022 u92 92),Z2642,(R (R Z4953 u27 27) u91 91),Z6807⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7087,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1698 65),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z5282⟩,⟨⟨Z459,(R Z7774 u31 31),Z459,Z459⟩,(R Z1974 u118 118),Z3835,(R (R Z5457 u27 27) u91 91)⟩,⟨Z875,(R u124 Z2280 124),(R (R Z4753 u27 27) u91 91),(R (R Z5775 u114 114) u117 117)⟩,⟨Z1197,(R u124 Z2697 124),(R (R Z5058 u27 27) u91 91),(R Z6851 u31 31)⟩⟩,⟨⟨⟨Z141,(R Z7278 u11 11),Z141,Z141⟩,Z1773,Z3547,(R (R (R Z5321 u27 27) u91 91) u114 114)⟩,⟨⟨Z491,Z7821,Z491,Z491⟩,(R (R Z2081 u100 100) u103 103),Z3986,(R (R (R Z5475 u27 27) u91 91) u114 114)⟩,⟨(R (R Z940 u3 3) u23 23),(R u126 Z2384 126),(R (R Z4805 u27 27) u91 91),(R (R Z5870 u117 117) u127 127)⟩,⟨(R Z1231 u87 87),Z2825,(R (R (R Z5096 u27 27) u91 91) u114 114),Z6874⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z7580,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,Z1827,Z3663,(R Z5403 u114 114)⟩,⟨(R (R Z595 u80 80) u92 92),Z2167,Z4162,(R (R (R Z5494 u27 27) u91 91) u114 114)⟩,⟨(R u28 Z985 28),(R (R Z2503 u80 80) u128 128),Z4859,Z6743⟩,⟨(R u28 Z1405 28),Z2897,Z5141,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7011,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),Z3018,(R (R Z5219 u27 27) u91 91)⟩,⟨⟨(R u65 Z418 65),Z7632,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1920 u103 103) u117 117),Z3759,(R (R (R Z5443 u27 27) u91 91) u100 100)⟩,⟨Z811,Z2244,(R Z4494 u100 100),(R (R Z5689 u100 100) u117 117)⟩,⟨Z1077,Z2657,(R (R Z4958 u27 27) u91 91),Z6814⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7149 u47 47),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1706,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z5299 u114 114) u117 117)⟩,⟨⟨Z476,(R (R Z7788 u31 31) u47 47),Z476,Z476⟩,Z2041,Z3861,(R (R Z5461 u27 27) u91 91)⟩,⟨Z885,Z2295,(R (R Z4769 u27 27) u91 91),(R (R Z5803 u114 114) u117 117)⟩,⟨(R (R Z1207 u8 8) u23 23),(R (R Z2715 u100 100) u114 114),(R Z5067 u114 114),Z6857⟩⟩,⟨⟨⟨Z178,Z7499,Z178,Z178⟩,(R (R Z1813 u100 100) u103 103),Z3583,(R (R (R Z5326 u27 27) u91 91) u127 127)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z7827 u47 47),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u121 Z2115 121),Z4010,(R (R (R Z5480 u27 27) u91 91) u127 127)⟩,⟨(R (R Z969 u87 87) u91 91),(R u126 Z2391 126),(R (R (R Z4809 u27 27) u91 91) u117 117),(R (R Z6260 u13 13) u31 31)⟩,⟨(R u121 Z1270 121),Z2836,(R (R (R Z5101 u27 27) u91 91) u127 127),(R Z6878 u47 47)⟩⟩,⟨⟨⟨Z292,(R Z7598 u31 31),Z292,Z292⟩,Z1831,Z3696,Z5409⟩,⟨(R Z647 u79 79),Z2180,(R Z4266 u100 100),(R (R (R Z5499 u27 27) u91 91) u117 117)⟩,⟨Z997,(R u57 Z2518 57),Z4886,(R Z6756 u11 11)⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R Z2925 u118 118) u128 128),Z5162,Z6897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7029,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1659,(R u124 (R u121 Z3046 121) 124),Z5259⟩,⟨⟨(R u65 Z427 65),Z7723,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1928,Z3782,(R (R (R Z5447 u27 27) u91 91) u100 100)⟩,⟨(R u65 Z845 65),Z2251,(R (R Z4680 u114 114) u117 117),(R (R Z5701 u100 100) u127 127)⟩,⟨(R Z1123 u94 94),Z2669,(R (R (R Z4965 u27 27) u91 91) u127 127),Z6824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7156,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1726,Z3353,(R Z5311 u127 127)⟩,⟨⟨Z482,Z7799,Z482,Z482⟩,(R (R Z2052 u8 8) u39 39),Z3881,(R (R Z5466 u27 27) u91 91)⟩,⟨Z904,Z2325,(R (R Z4784 u27 27) u91 91),(R Z5840 u114 114)⟩,⟨Z1221,(R u62 (R u54 Z2780 54) 62),(R Z5087 u127 127),Z6861⟩⟩,⟨⟨⟨(R Z190 u100 100),Z7548,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1819,Z3596,Z5363⟩,⟨⟨(R u28 Z562 28),(R Z7837 u47 47),(R u28 Z562 28),(R u28 Z562 28)⟩,(R u121 Z2123 121),Z4038,(R (R (R Z5484 u27 27) u91 91) u117 117)⟩,⟨(R u28 Z975 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z4839 u100 100),Z6713⟩,⟨(R u28 Z1291 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z5126 u127 127),Z6883⟩⟩,⟨⟨⟨Z296,Z7608,Z296,Z296⟩,Z1835,Z3712,(R (R (R Z5427 u27 27) u91 91) u117 117)⟩,⟨(R u16 Z663 16),(R Z2187 u122 122),(R (R (R Z4324 u27 27) u91 91) u100 100),(R (R (R (R Z5505 u27 27) u91 91) u117 117) u127 127)⟩,⟨Z1008,Z2576,(R (R Z4906 u27 27) u91 91),(R (R Z6776 u13 13) u47 47)⟩,⟨Z1484,(R u57 Z2946 57),(R Z5187 u117 117),(R Z6909 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7059 u13 13) u31 31),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z1689 65),(R (R u124 (R Z3118 u122 122) 124) u128 128),Z5272⟩,⟨⟨Z440,Z7732,Z440,Z440⟩,Z1961,Z3799,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127)⟩,⟨(R u65 Z853 65),Z2260,Z4735,(R (R Z5739 u114 114) u117 117)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2682,Z5026,Z6837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7265 u11 11),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1759 u100 100) u114 114),Z3495,(R (R Z5317 u27 27) u91 91)⟩,⟨⟨Z487,(R Z7809 u47 47),Z487,Z487⟩,Z2072,Z3885,(R (R Z5470 u27 27) u91 91)⟩,⟨(R Z914 u114 114),Z2346,(R (R (R Z4801 u27 27) u91 91) u100 100),(R (R Z5856 u114 114) u127 127)⟩,⟨Z1225,(R u62 (R u54 Z2787 54) 62),(R (R Z5092 u27 27) u91 91),Z6867⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7561 u47 47),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1823,Z3645,(R Z5376 u114 114)⟩,⟨Z576,(R (R Z2159 u46 46) u58 58),Z4138,(R (R Z5489 u27 27) u91 91)⟩,⟨Z980,(R u16 Z2472 16),(R Z4846 u100 100),(R Z6731 u11 11)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z2884,(R Z5131 u100 100),Z6888⟩⟩,⟨⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),Z7616,(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,Z1839,Z3721,(R (R Z5434 u27 27) u91 91)⟩,⟨(R (R Z699 u80 80) u94 94),(R (R Z2214 u11 11) u47 47),(R (R Z4342 u27 27) u91 91),(R Z5638 u114 114)⟩,⟨(R Z1017 u92 92),Z2623,Z4932,Z6801⟩,⟨(R Z1496 u94 94),(R u121 Z2956 121),(R (R (R Z5210 u27 27) u91 91) u100 100),(R Z6919 u13 13)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6968 u47 47),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R u121 Z2962 121),(R (R (R Z5216 u27 27) u91 91) u114 114)⟩,⟨⟨(R u71 Z367 71),Z7625,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1894 u5 5) u39 39),Z3741,(R (R (R Z5439 u27 27) u91 91) u117 117)⟩,⟨(R u16 Z771 16),Z2234,(R (R Z4358 u27 27) u91 91),(R (R Z5668 u100 100) u117 117)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2643,(R (R (R Z4954 u27 27) u91 91) u100 100),Z6810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7091,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1700 65),(R u126 (R u121 Z3156 121) 126),(R Z5292 u114 114)⟩,⟨⟨Z467,(R Z7777 u31 31),Z467,Z467⟩,(R Z1975 u118 118),Z3839,(R (R (R Z5458 u27 27) u91 91) u114 114)⟩,⟨Z877,(R u124 Z2284 124),Z4755,(R Z5776 u114 114)⟩,⟨Z1200,Z2699,(R Z5061 u100 100),(R Z6852 u31 31)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R (R Z7284 u11 11) u47 47),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,(R (R Z1787 u3 3) u39 39),Z3550,(R (R Z5322 u27 27) u91 91)⟩,⟨⟨Z492,Z7823,Z492,Z492⟩,(R u57 Z2086 57),(R (R Z3990 u27 27) u91 91),(R (R Z5476 u27 27) u91 91)⟩,⟨(R (R Z964 u87 87) u91 91),(R u126 Z2386 126),(R (R Z4806 u27 27) u91 91),Z6032⟩,⟨(R Z1233 u87 87),Z2826,(R (R Z5097 u27 27) u91 91),(R Z6875 u47 47)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z7585 u47 47),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,Z1828,Z3690,(R (R Z5404 u114 114) u117 117)⟩,⟨(R (R Z597 u80 80) u92 92),Z2173,(R Z4166 u114 114),(R (R (R (R Z5495 u27 27) u91 91) u114 114) u117 117)⟩,⟨(R u28 Z987 28),(R (R Z2505 u80 80) u128 128),Z4861,(R Z6745 u47 47)⟩,⟨(R u28 Z1406 28),Z2910,(R Z5142 u114 114),Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z3029 57),(R (R (R Z5221 u27 27) u91 91) u127 127)⟩,⟨⟨(R u65 Z421 65),Z7671,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1923 u103 103) u117 117),Z3762,(R (R (R Z5444 u27 27) u91 91) u100 100)⟩,⟨(R u1 Z814 1),Z2246,(R Z4502 u100 100),(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨Z1103,Z2658,(R (R (R Z4960 u27 27) u91 91) u114 114),(R Z6815 u47 47)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7153,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1712,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5300 u114 114)⟩,⟨⟨Z478,(R (R Z7791 u31 31) u47 47),Z478,Z478⟩,Z2042,Z3868,(R (R (R Z5463 u27 27) u91 91) u127 127)⟩,⟨Z892,(R (R (R Z2316 u46 46) u47 47) u61 61),Z4773,(R Z5804 u114 114)⟩,⟨(R Z1208 u8 8),Z2735,(R (R Z5073 u27 27) u91 91),Z6858⟩⟩,⟨⟨⟨Z179,Z7520,Z179,Z179⟩,(R (R Z1814 u100 100) u103 103),Z3585,(R Z5352 u100 100)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z7828,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u121 Z2117 121),Z4014,(R (R Z5481 u27 27) u91 91)⟩,⟨Z970,(R u126 Z2393 126),(R (R Z4810 u27 27) u91 91),(R Z6292 u13 13)⟩,⟨(R u121 Z1271 121),(R (R Z2848 u23 23) u39 39),Z5116,Z6879⟩⟩,⟨⟨⟨Z293,(R Z7601 u31 31),Z293,Z293⟩,Z1832,Z3707,(R Z5412 u117 117)⟩,⟨Z650,(R Z2183 u122 122),Z4274,(R (R Z5500 u27 27) u91 91)⟩,⟨Z999,(R u121 Z2547 121),(R Z4889 u114 114),(R Z6759 u11 11)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R Z2929 u128 128),(R (R Z5179 u114 114) u117 117),(R Z6898 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7044 u11 11) u31 31),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u1 Z1663 1),(R u124 (R u121 Z3047 121) 124),(R Z5262 u114 114)⟩,⟨⟨(R u65 Z428 65),(R Z7724 u47 47),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1931,Z3783,(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114)⟩,⟨(R u65 Z847 65),Z2253,(R Z4684 u114 114),(R (R Z5702 u100 100) u117 117)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2670,(R Z4992 u100 100),Z6827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7164 u47 47),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1729,Z3355,(R (R Z5314 u27 27) u91 91)⟩,⟨⟨Z483,(R Z7800 u47 47),Z483,Z483⟩,(R (R Z2053 u8 8) u39 39),Z3882,(R (R (R Z5467 u27 27) u91 91) u114 114)⟩,⟨Z907,Z2326,(R Z4787 u100 100),(R Z5847 u117 117)⟩,⟨Z1222,(R u62 (R u54 Z2781 54) 62),(R (R Z5089 u27 27) u91 91),Z6864⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7549 u47 47),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1820,Z3613,(R Z5367 u114 114)⟩,⟨⟨(R u28 (R u16 Z563 16) 28),(R Z7843 u47 47),(R u28 (R u16 Z563 16) 28),(R u28 (R u16 Z563 16) 28)⟩,(R u121 Z2126 121),Z4058,(R (R Z5485 u27 27) u91 91)⟩,⟨Z977,(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z4840 u100 100),Z6723⟩,⟨(R u28 Z1302 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z5127 u100 100),(R Z6884 u11 11)⟩⟩,⟨⟨⟨Z298,(R Z7609 u47 47),Z298,Z298⟩,Z1836,Z3713,(R (R (R Z5431 u27 27) u91 91) u100 100)⟩,⟨Z685,Z2189,(R (R Z4326 u27 27) u91 91),(R (R (R Z5507 u27 27) u91 91) u127 127)⟩,⟨Z1009,(R Z2584 u58 58),Z4908,Z6793⟩,⟨Z1485,(R u57 Z2947 57),(R Z5191 u127 127),(R Z6911 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7060 u13 13),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u65 Z1692 65),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z5274⟩,⟨⟨Z452,(R Z7769 u31 31),Z452,Z452⟩,Z1965,Z3821,(R (R Z5454 u27 27) u91 91)⟩,⟨(R u65 Z854 65),(R u124 Z2271 124),(R (R Z4736 u27 27) u91 91),(R Z5740 u114 114)⟩,⟨Z1182,Z2685,(R Z5042 u114 114),Z6838⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7266 u11 11),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1761 u100 100) u114 114),Z3501,(R (R Z5318 u27 27) u91 91)⟩,⟨⟨Z488,Z7810,Z488,Z488⟩,(R (R Z2077 u100 100) u103 103),Z3974,(R (R (R Z5472 u27 27) u91 91) u127 127)⟩,⟨(R Z915 u114 114),(R u126 Z2377 126),(R (R Z4802 u27 27) u91 91),(R (R Z5857 u114 114) u117 117)⟩,⟨Z1226,(R u62 (R u54 Z2789 54) 62),(R (R Z5093 u27 27) u91 91),Z6868⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7564 u47 47),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1824,Z3649,Z5379⟩,⟨Z581,(R (R Z2161 u46 46) u58 58),(R Z4142 u100 100),(R (R (R Z5490 u27 27) u91 91) u117 117)⟩,⟨(R u28 Z981 28),(R (R (R Z2475 u46 46) u47 47) u64 64),Z4852,Z6734⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z2888,(R (R Z5132 u100 100) u114 114),Z6889⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7620 u47 47),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1842,Z3722,(R (R Z5435 u27 27) u91 91)⟩,⟨(R (R Z702 u80 80) u94 94),Z2217,(R (R (R Z4346 u27 27) u91 91) u114 114),(R (R Z5639 u114 114) u117 117)⟩,⟨(R Z1018 u92 92),Z2632,(R (R Z4937 u27 27) u91 91),Z6802⟩,⟨(R Z1498 u94 94),(R u121 Z2957 121),(R (R Z5211 u27 27) u91 91),(R (R Z6923 u13 13) u31 31)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14582 ok14582)
