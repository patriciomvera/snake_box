import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s40577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543863340) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1116978477548650524) (lf 12013854883) (lf 12013854883)) (node (lf 15906480325) (lf 112156226453562) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792527921200) (lf 891817187676307518) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1155211) (lf 918839886428602432) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 13691076684) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 112157300310092) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986864223) (lf 5682263784414951669772) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161240211) (lf 7822194189957278826520) (lf 14161240211) (lf 14161240211)) (node (lf 4362510361) (lf 9150449846254446313516) (lf 4362510361) (lf 4362510361)) (node (lf 1008927826794610844) (lf 138004682154094) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244331) (lf 8191246162823429537812) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 9150548929844295155764) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1130494776270176282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391851) (lf 8191327243009885143088) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138823) (lf 15435874315) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 126450951569466) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 1130534361642156102) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552966797) (lf 1008923973335646294) (lf 112711552966797) (lf 112711552966797)) (node (lf 131954281685164) (lf 15033172058) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777753) (lf 1008922871206723668) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 6125012663782550487052) (lf 3449251) (lf 3449251))) (node (node (lf 117108525703317) (lf 7527091320773662916632) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124085) (lf 1116987273641672748) (lf 4094124085) (lf 4094124085)) (node (lf 193520556818520) (lf 1130531058946473992) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244351) (lf 999907975236206614) (lf 3244351) (lf 3244351))) (node (node (lf 18143888187405) (lf 7084324429206577840156) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1080963973643714614) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930564976683) (lf 138001863180320) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 8560262135479863541828) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 1008900883859898412) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 12214288438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429406352) (lf 8855392024062220468288) (lf 131956429406352) (lf 131956429406352)) (node (lf 991351) (lf 666607513789169672) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 1117015862219309152) (lf 1187975) (lf 1187975)) (node (lf 3557072917) (lf 810742494819418156) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 1008923971389489238) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 84023517438318590189256710) (lf 8855301930079440338968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 8486322028001467220020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638225093) (lf 1130525561656688652) (lf 15638225093) (lf 15638225093)) (node (lf 3260747) (lf 909820588183601184) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 819740897981153308) (lf 4228112411) (lf 4228112411)) (node (lf 7047159877) (lf 9150503894947532996662) (lf 7047159877) (lf 7047159877)) (node (lf 1974509) (lf 1130525563267301412) (lf 1974509) (lf 1974509)) (lf 3408255))) (node (node (node (lf 581639) (lf 963870384875814966) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 868410) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530437) (lf 9150620994035402981440) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028512710705334) (lf 7969849198544423469064) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9731940489) (lf 9150287705672744402968) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 8855256905078282829868) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905638552) (lf 8855473106447699329120) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522845) (lf 7231817312605183361044) (lf 3522845) (lf 3522845))) (node (node (lf 1677893641) (lf 963853889181499416) (lf 1677893641) (lf 1677893641)) (node (lf 12953567408) (lf 9150449850652492824628) (lf 12953567408) (lf 12953567408)) (node (lf 56631493189671) (lf 16844587030) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 8191246172719034187814) (lf 3359067) (lf 3359067))) (node (node (lf 87046200935750735069642768) (lf 7822284264148849655836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1080963973643976758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 1130514568553513002) (lf 7449960495) (lf 7449960495)) (lf 1008889888475185176)))) (node (node (node (node (lf 155659) (lf 12214951990) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 8855473069064303984668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854107422429315212) (lf 1008922871206674490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177961) (lf 1130525565012131902) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 112159514902604) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 14227816532) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 8855446073854818779212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640652382) (lf 6272559594774731063308) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46731190542357) (lf 8486276976612030644248) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405158271735988248) (lf 918828889097732140) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 6510338135) (lf 1130488177992351752) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 118753161642006) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897477251082) (lf 112160655638556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 1116991671688183860) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1130511268944838682) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211631) (lf 7969876249829001691198) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1204363) (lf 1138794) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714439) (lf 1117024657037197370) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980976582794) (lf 1035945571368353878) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 16643981402) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 8486511196778003169364) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 7305604284502109274124) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 8264961083723387158552) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 8855473077860397006892) (lf 4362575917) (lf 4362575917)) (node (lf 123710025212121) (lf 1130488178260787212) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375425) (lf 747682203089240090) (lf 3375425) (lf 3375425))) (node (node (lf 121506572181645) (lf 8855211860285916020764) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 7896071254737473241142) (lf 127008023109831) (lf 127008023109831)) (node (lf 58830516477995) (lf 122053643190304) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 8781623065464292442182) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 98965375107124) (lf 10000343173) (lf 10000343173)) (node (lf 11544125578) (lf 117659958689846) (lf 11544125578) (lf 11544125578)) (node (lf 6107603027) (lf 8486466149786613104704) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 855758700152012808) (lf 974951) (lf 974951))) (node (node (lf 1695883) (lf 1117024658312331376) (lf 1695883) (lf 1695883)) (node (lf 12148162708) (lf 810742496966901804) (lf 12148162708) (lf 12148162708)) (node (lf 8120901657) (lf 9150621006130030886998) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 8560145011103226118156) (lf 3211543) (lf 3211543))) (node (node (lf 1253401) (lf 918817892907712536) (lf 1253401) (lf 1253401)) (node (lf 12886466718) (lf 918833285130829876) (lf 12886466718) (lf 12886466718)) (node (lf 15906709669) (lf 1130488178797658132) (lf 15906709669) (lf 15906709669)) (node (lf 3490125) (lf 999903577189629984) (lf 3490125) (lf 3490125))) (node (node (lf 6375858207) (lf 8264961085922410414108) (lf 6375858207) (lf 6375858207)) (node (lf 1477237858288320580) (lf 8486457137089800208438) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1941677) (lf 855775196517744678) (lf 1941677) (lf 1941677)) (lf 3539327))) (node (node (node (lf 1122313) (lf 105557411708935) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 116561118134336) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 8265096220299510841420) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496543863466164312) (lf 7453367386077380771848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187977) (lf 10201022488) (lf 1187977) (lf 1187977)) (node (lf 104465887019174) (lf 94564040261676) (lf 104465887019174) (lf 104465887019174)) (node (lf 1117015867454554264) (lf 1080990361923174502) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3277089) (lf 8781343814799604269076) (lf 3277089) (lf 3277089))) (node (node (lf 5972959257) (lf 1008889885857890328) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 8855355988668131672116) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 138000520839190) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 8560081977201117233194) (lf 3490139) (lf 3490139))) (node (node (lf 87046201075363972785569808) (lf 9150449837458353291292) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 113263389532298) (lf 8855473083357955145782) (lf 113263389532298) (lf 113263389532298)) (node (lf 16108085478) (lf 1130534359763107882) (lf 16108085478) (lf 16108085478)) (lf 10470121500)))) (node (node (node (node (lf 548883) (lf 12886040640) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 100067101294636) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 1117010363385823290) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 1130512371275055172) (lf 958563) (lf 958563))) (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 131955623329876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631495) (lf 1080976068272013388) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 6715425574329711493144) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064422427) (lf 8265096202707324796972) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340878) (lf 1130496974085505032) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309873) (lf 999890383049900054) (lf 3309873) (lf 3309873))) (node (node (lf 86871888846986) (lf 123155772080156) (lf 86871888846986) (lf 86871888846986)) (node (lf 14295802051) (lf 9150620987438333214772) (lf 14295802051) (lf 14295802051)) (node (lf 16175145191) (lf 1130525562596212762) (lf 16175145191) (lf 16175145191)) (node (lf 3457393) (lf 8560181067388035842110) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 116560312827956) (lf 126455045701766) (lf 126455045701766)) (node (lf 16175079631) (lf 8486421113790339317824) (lf 16175079631) (lf 16175079631)) (node (lf 1859795) (lf 1130534363252768862) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 126452897726554) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 136354475212896) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 9150621005030519259220) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 747674506507845644) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 9150404799263056248856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 9150666019036560490540) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095064) (lf 1130494775330652172) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227975) (lf 891797393312579610) (lf 3227975) (lf 3227975))) (node (node (lf 990878240020267148) (lf 7084360458003596869660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575865442438) (lf 864791191127326774) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13355938164155175485482) (lf 138004682096672) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 98965375369268) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 12214681654) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 105560230543424) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 855758700152094728) (lf 7986798647) (lf 7986798647))) (node (node (lf 927828394321723526) (lf 702645108646051864) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4228309043) (lf 8855247897879028072492) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930391) (lf 123152416637018) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326231) (lf 8560262104693537964044) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 9150503878454858579992) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592317) (lf 7527136372163099492404) (lf 4362592317) (lf 4362592317)) (node (lf 129757943185572) (lf 1130496974890811412) (lf 129757943185572) (lf 129757943185572)) (node (lf 3473749) (lf 8560081973902582349860) (lf 3473749) (lf 3473749))) (node (node (lf 122058542669978) (lf 864776894657544220) (lf 122058542669978) (lf 122058542669978)) (node (lf 58829174317131) (lf 963870381855916086) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211051) (lf 1130514568285077542) (lf 7584211051) (lf 7584211051)) (lf 774702708119928856))) (node (node (node (lf 684626317392527492) (lf 9060433978) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062946280693907596) (lf 126456722931776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217476) (lf 9150539935839179931724) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905708339416) (lf 7969885227341442498568) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (node (lf 135252682399910) (lf 1080958476085575724) (lf 135252682399910) (lf 135252682399910)) (node (lf 1558297154224275482) (lf 137998105485324) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 855765297221861396) (lf 3162407) (lf 3162407))) (node (node (lf 118757524668552) (lf 8486511163792654336024) (lf 118757524668552) (lf 118757524668552)) (node (lf 5570650179) (lf 8265096207105371308084) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 138001997414422) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 8191327239711350259754) (lf 3440993) (lf 3440993))) (node (node (lf 2886000675) (lf 8486457122796149047324) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710789) (lf 954868679756480570) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040902862) (lf 1130512369932877872) (lf 16040902862) (lf 16040902862)) (lf 85771235573788)))) (node (node (node (node (lf 1138821) (lf 14362435670) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 116559775957036) (lf 12148121765) (lf 12148121765)) (node (lf 1695947) (lf 136347495645242) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 1117009264881107028) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 126458199326806) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568621101266) (lf 8486466160781729382484) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3252619) (lf 8559955859918876213260) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 8264952076524132401176) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051498) (lf 9150548925446248644652) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1008928926440472734) (lf 1130512367248523272) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359035) (lf 999903577189629974) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295801989) (lf 100061598400566) (lf 14295801989) (lf 14295801989)) (node (lf 136355549880550) (lf 137999849668640) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424627) (lf 8781695118660283990078) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 94567328596012) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 7896161332227578953792) (lf 16175079569) (lf 16175079569)) (node (lf 991349) (lf 630578716770140168) (lf 991349) (lf 991349))) (node (node (lf 647199) (lf 136348502523994) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 16107044970) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 117654858448982) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 891789696731185164) (lf 3260685) (lf 3260685))) (node (node (lf 7822230220957683957892) (lf 7527136356769936703512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592315) (lf 7822239241346715402292) (lf 4362592315) (lf 4362592315)) (node (lf 1859779) (lf 1130507969470382092) (lf 1859779) (lf 1859779)) (node (lf 3457353) (lf 7969849208440028119066) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 8486313007608072929308) (lf 2214846487) (lf 2214846487)) (node (lf 4765294601) (lf 8265060179407863906358) (lf 4765294601) (lf 4765294601)) (node (lf 7315742765) (lf 1130507971080994852) (lf 7315742765) (lf 7315742765)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 100059450884103) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 14227767354) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486623812) (lf 1008911876761583680) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 702645110793535512) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 7527091331768779194412) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 1080990361923141722) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277083) (lf 6051225691885624573972) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346057) (lf 8486457120597125791768) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575921) (lf 8265006135112823734324) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 1130514567077117972) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 7969849215037097885734) (lf 3408215) (lf 3408215))) (node (node (lf 53328528777233) (lf 85769020981276) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979607107) (lf 9150548930943806783542) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211023) (lf 1130500274902138922) (lf 7584211023) (lf 7584211023)) (lf 864774700399067160))) (node (node (node (lf 106507) (lf 9060565050) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 117661435084876) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573102740) (lf 8855401037858544992332) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056429) (lf 8191327221019652587528) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 10201415704) (lf 10403094675) (lf 10403094675)) (node (lf 8120623157) (lf 8265006130714777223212) (lf 8120623157) (lf 8120623157)) (node (lf 15101304989) (lf 138000118751274) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 972858889278324756) (lf 3309863) (lf 3309863))) (node (node (lf 118757524668552) (lf 1080947480969691160) (lf 118757524668552) (lf 118757524668552)) (node (lf 14161584323) (lf 963869282344288308) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 138004279394326) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 8560145030894435418160) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 8486466129995403804700) (lf 11476967587) (lf 11476967587)) (node (lf 13758980293) (lf 1035933474257109050) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662171752) (lf 1044931878425788464) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 90117) (lf 12080701492) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8486511165991677591580) (lf 15235080355) (lf 15235080355)) (node (lf 13758931085) (lf 112157300195386) (lf 13758931085) (lf 13758931085)) (node (lf 16175194345) (lf 1130512370872401982) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269899) (lf 105562445135936) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 131955086458956) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1080976068271882316) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986864191) (lf 666609712812425228) (lf 7986864191) (lf 7986864191))) (node (node (lf 945853788618653843) (lf 7895981166252251250712) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8120705077) (lf 7822338316140471222316) (lf 8120705077) (lf 8120705077)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 8191327227616722354196) (lf 3260715) (lf 3260715))) (node (node (lf 50031738707987) (lf 100066027552796) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 1035926877187555380) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266164902) (lf 1130496975293464602) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441003) (lf 8560262124484747264048) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 15436177510) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 11543593004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 1080990361923141690) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1130522267282505802) (lf 2056439) (lf 2056439))) (node (node (lf 6346382602072256233604) (lf 1008923973604081750) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275011216) (lf 15435874394) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332287348821) (lf 1035944469373599828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 6272586616372495335436) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190661) (lf 7822239225953552613400) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124077) (lf 1008900881645305900) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457315872) (lf 1130534357481406472) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 999917870841004054) (lf 3277119) (lf 3277119))) (node (node (lf 10478020867438799962132) (lf 7822194192156302082076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393151171) (lf 1116992771199549494) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076801099) (lf 138001997414432) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 8781623064364780814404) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 94567328989228) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 105565330604086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429389968) (lf 9150539929242110165056) (lf 131956429389968) (lf 131956429389968)) (node (lf 8121147495) (lf 7969660047360073564168) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 1117019160754192486) (lf 1302673) (lf 1302673)) (node (lf 93091568025196665124454420) (lf 7084360466799689891884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120967257) (lf 8855446079352376918102) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 8560054939110678544396) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546404981246148614) (lf 9150449835259330035736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691372703) (lf 8855256909476329340980) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638225061) (lf 1130531059214909452) (lf 15638225061) (lf 15638225061)) (node (lf 3342667) (lf 972874282441244704) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 7084369465202851627036) (lf 6375596059) (lf 6375596059)) (node (lf 5973254153) (lf 7896161326730020814902) (lf 5973254153) (lf 5973254153)) (node (lf 16175177933) (lf 1130534359360454692) (lf 16175177933) (lf 16175177933)) (lf 3441023))) (node (node (node (lf 1122439) (lf 1008906381149601846) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 16107044922) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 1080969471202246720) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 8560145008904202862600) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 94568200896536) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 9150404810258172526636) (lf 65425170161687) (lf 65425170161687)) (node (lf 9150593986187843240088) (lf 9150621011627589025888) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3178785) (lf 7305604288900155785236) (lf 3178785) (lf 3178785))) (node (node (lf 5972893717) (lf 8265105198911463276568) (lf 5972893717) (lf 5972893717)) (node (lf 1581246) (lf 918833286070501428) (lf 1581246) (lf 1581246)) (node (lf 61029808136231) (lf 137999715434518) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 8191327237512327004198) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972919820312) (lf 864776896402423836) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 113813212455107) (lf 8486511180285328752694) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 1130522265135022122) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008889888743620632)))) (node (node (node (node (lf 286731) (lf 1105978) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1080949679992946716) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1035944469373550650) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 1044939575007182910) (lf 16175177905) (lf 16175177905))) (node (node (lf 24740152582149) (lf 1008918476045942860) (lf 24740152582149) (lf 24740152582149)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 9150593979034708475980) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640652350) (lf 6493920523659648335884) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46732801155093) (lf 774702705905336344) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405189058061565976) (lf 8855355984270085161004) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 6376087639) (lf 137997836353544) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 855775192826560534) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5704884293) (lf 8486511179185817124916) (lf 5704884293) (lf 5704884293)) (node (lf 7584161895) (lf 1130512368456482842) (lf 7584161895) (lf 7584161895)) (node (lf 3285391) (lf 8560172060188781084734) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 16107233392) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 12080070708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 7822338327135587500096) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130525566756962392) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980775231620) (lf 1117010364392734806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 126458870415456) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 1008922871877861460) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 8486322012608304431128) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575901) (lf 9150620983040286703660) (lf 4362575901) (lf 4362575901)) (node (lf 15101321437) (lf 76973665943564) (lf 15101321437) (lf 15101321437)) (node (lf 3547567) (lf 765696601867157530) (lf 3547567) (lf 3547567))) (node (node (lf 86321998758028) (lf 9150359765465805717532) (lf 86321998758028) (lf 86321998758028)) (node (lf 963883583311200390) (lf 864791190053584950) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355938164705535475786) (lf 138003608223776) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 918833289358835764) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 12214550582) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 963875880487796800) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 972852292208476168) (lf 974935) (lf 974935))) (node (node (lf 1302663) (lf 85772107743256) (lf 1302663) (lf 1302663)) (node (lf 99517749035156) (lf 8264952087519248678956) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509781) (lf 1117010363385987158) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 8560181039900245147660) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 8265060162915189489688) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550622) (lf 98963160514612) (lf 105565935550622) (lf 105565935550622)) (node (lf 15637979301) (lf 137998641659924) (lf 15637979301) (lf 15637979301)) (node (lf 3375445) (lf 999917870841004064) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 8486322014807327686684) (lf 12819095707) (lf 12819095707)) (node (lf 1477237858288304136) (lf 954863183674900534) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 15906480301) (lf 1130507971215212582) (lf 15906480301) (lf 15906480301)) (lf 702645114081869848))) (node (node (node (lf 13745036271621) (lf 105557411708939) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739076749) (lf 117660629778496) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 8486457149184428113996) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775456473) (lf 7969876220142187741192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1450129) (lf 105563317338136) (lf 1450129) (lf 1450129)) (node (lf 1107989974220161190) (lf 1008900880973905964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 1117019159479009382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 738671705165398036) (lf 3178789) (lf 3178789))) (node (node (lf 5972893705) (lf 1035911484024766488) (lf 5972893705) (lf 5972893705)) (node (lf 4765294659) (lf 9150503893848021368884) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 104461456883734) (lf 131407277777095) (lf 131407277777095)) (node (lf 3318163) (lf 7453340383171314171946) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 918820091930968092) (lf 1335331) (lf 1335331)) (node (lf 112163810721930) (lf 1080963973644107830) (lf 112163810721930) (lf 112163810721930)) (node (lf 131957436235982) (lf 855780694075883568) (lf 131957436235982) (lf 131957436235982)) (lf 774704907143184412)))) (node (node (node (node (lf 548899) (lf 14228185172) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 11543199788) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 126450683035706) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 1130522266879852612) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 963886877818667092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 136353669906516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653068487) (lf 1117004865827848268) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190675) (lf 7527082313574408159256) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576115739) (lf 954857686116761644) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926440472734) (lf 1130500272620437512) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522869) (lf 1044926379994693654) (lf 3522869) (lf 3522869))) (node (node (lf 85772310036618) (lf 126454307012636) (lf 85772310036618) (lf 85772310036618)) (node (lf 14295867589) (lf 1116991671688314932) (lf 14295867589) (lf 14295867589)) (node (lf 16712016103) (lf 1130531060154433562) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 8781541996272953114686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 117659824472116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079629) (lf 918839884214009920) (lf 16175079629) (lf 16175079629)) (node (lf 1859763) (lf 1130534363923857512) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 126453166162010) (lf 647185) (lf 647185)) (node (lf 12148170915) (lf 15435907174) (lf 12148170915) (lf 12148170915)) (node (lf 5973401625) (lf 1117009263874359380) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 765688905285763084) (lf 3178765) (lf 3178765))) (node (node (lf 7822122132367603810436) (lf 954846689523875864) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 819754092120686644) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 909811792090497050) (lf 3260743) (lf 3260743))) (node (node (lf 120956816359564) (lf 7822230220953321111580) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1130494776941264932) (lf 1941613) (lf 1941613)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 98965375500340) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1080969471202115648) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 972852292208558088) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 7526974227183351070744) (lf 1187857) (lf 1187857)) (node (lf 3691405351) (lf 9150395803058917769260) (lf 3691405351) (lf 3691405351)) (node (lf 123709622509721) (lf 1080987063388209242) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162395) (lf 81366008119316) (lf 3162395) (lf 3162395))) (node (node (lf 2214797335) (lf 7896161310237346398232) (lf 2214797335) (lf 2214797335)) (node (lf 4362592305) (lf 7822284277342989189172) (lf 4362592305) (lf 4362592305)) (node (lf 127558517031076) (lf 1130500273425743892) (lf 127558517031076) (lf 127558517031076)) (node (lf 3490133) (lf 7969849213937586257956) (lf 3490133) (lf 3490133))) (node (node (lf 53328528793629) (lf 918820090991296540) (lf 53328528793629) (lf 53328528793629)) (node (lf 50032947060803) (lf 8265105215404137693238) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 1130522264866586662) (lf 62129856929871) (lf 62129856929871)) (lf 810731504870522904))) (node (node (node (lf 79174032212100) (lf 9328869434) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 12885770304) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573217428) (lf 963882476483821644) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712007896) (lf 8191246156226359771144) (lf 16712007896) (lf 16712007896))) (node (node (lf 1812127763) (lf 10201284632) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 1116987273641410604) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558295504352788506) (lf 16845283350) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 882786895388737556) (lf 3211559) (lf 3211559))) (node (node (lf 14496768148) (lf 9150593950447406153752) (lf 14496768148) (lf 14496768148)) (node (lf 6644392003) (lf 8486457135990288580660) (lf 6644392003) (lf 6644392003)) (node (lf 127008828350631) (lf 138002265882646) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473761) (lf 8560262121186212380714) (lf 3473761) (lf 3473761))) (node (node (lf 3422904355) (lf 8855392004271011168284) (lf 3422904355) (lf 3422904355)) (node (lf 1495254455082893380) (lf 963875879145439290) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1974385) (lf 1130514568956166192) (lf 1974385) (lf 1974385)) (lf 864776899690758172)))) (node (node (node (node (lf 1204357) (lf 1138778) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 117659287601196) (lf 11611185285) (lf 11611185285)) (node (lf 1695943) (lf 1035951066443415610) (lf 1695943) (lf 1695943)) (node (lf 811091) (lf 1130522267014070342) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 1117009265149542484) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 14362165334) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068102) (lf 963886875604074580) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283283) (lf 8486313005409049673752) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455804051482) (lf 1008900880974168108) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122609909481630) (lf 1130514566271811592) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391803) (lf 1044939574134423574) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 6641602571436743295004) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 1008906378532044854) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030211084387) (lf 138000118136864) (lf 61030211084387) (lf 61030211084387)) (node (lf 3506547) (lf 7969885260326791331908) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 864785690750451719) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 12080463924) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429406412) (lf 954868680159297600) (lf 131956429406412) (lf 131956429406412)) (node (lf 958549) (lf 8559919828922833928200) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 136348770959450) (lf 647215) (lf 647215)) (node (lf 819754100241744018) (lf 16643981418) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287332377) (lf 1080981565830021206) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 909804095509102604) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957885309060) (lf 7822284261949826400280) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738356211759) (lf 7896026217641687826484) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859747) (lf 1130511268005314572) (lf 1859747) (lf 1859747)) (node (lf 3162443) (lf 8191327230915257237530) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 810733701947621404) (lf 4228128799) (lf 4228128799)) (node (lf 7047159879) (lf 8486421108292781178934) (lf 7047159879) (lf 7047159879)) (node (lf 7584194637) (lf 1130511269615927332) (lf 7584194637) (lf 7584194637)) (lf 3539325))) (node (node (node (lf 73735) (lf 100064886734902) (lf 73735) (lf 73735)) (node (lf 90673421238059478307602444) (lf 14362001466) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486623764) (lf 9150593972437638709312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 7305703361494888349704) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 8486204919017992585240) (lf 2214731785) (lf 2214731785)) (node (lf 3691307031) (lf 8264961094718503436332) (lf 3691307031) (lf 3691307031)) (node (lf 136903762026649) (lf 131948912394330) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293467) (lf 6125012668180596998164) (lf 3293467) (lf 3293467))) (node (node (lf 5972893719) (lf 954846691000483864) (lf 5972893719) (lf 5972893719)) (node (lf 4362477601) (lf 8486367063997741006900) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616135) (lf 1130525562193559572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 8191210143922015158310) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293661) (lf 1080949679992553500) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 1008906378532306998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960551) (lf 1130507971483648042) (lf 7449960551) (lf 7449960551)) (lf 918817896196046872))) (node (node (node (lf 221195) (lf 9329000506) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 13690945612) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 8560262102494514708488) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (node (lf 4362526745) (lf 8486367059599694495788) (lf 4362526745) (lf 4362526745)) (node (lf 14832804045) (lf 138000521404464) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 1071938082556870676) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 1116976278525526040) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 8265105214304626065460) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 138004682096662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 7305793455477668479024) (lf 3424615) (lf 3424615))) (node (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 13758980237) (lf 105560230330426) (lf 13758980237) (lf 13758980237)) (node (lf 13577312605488510992432) (lf 1130531061630828592) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 85771235967004))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 9150593952646429409308) (lf 12013887651) (lf 12013887651)) (node (lf 15906480269) (lf 1117004865827602490) (lf 15906480269) (lf 15906480269)) (node (lf 132507192074417) (lf 1130514569895690302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 136353133035596) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 8486511192379956658252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986733119) (lf 6051198665889813790732) (lf 7986733119) (lf 7986733119))) (node (node (lf 1220629) (lf 774702704831594520) (lf 1220629) (lf 1220629)) (node (lf 8120606745) (lf 918828888023990316) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034775) (lf 1130484879457419272) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 8560262109091584475156) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 10469457948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 98963160776756) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1130500273828397082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 8781695110963702595632) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 868359) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 131952938975276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 131948912394298) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 7526974222789667537028) (lf 1035945571099918422) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131954281685136) (lf 868442) (lf 131954281685136) (lf 131954281685136)) (node (lf 5973401685) (lf 1080980466318393428) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235077) (lf 7896026202248525037592) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124061) (lf 9150593961442522431532) (lf 4094124061) (lf 4094124061)) (node (lf 193520556818464) (lf 1130484879725854732) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309887) (lf 1044953867785797654) (lf 3309887) (lf 3309887))) (node (node (lf 10478020867438799912972) (lf 8264916049926136627228) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127007486173379) (lf 7527136373262611120182) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076801067) (lf 138002265882656) (lf 61030076801067) (lf 61030076801067)) (node (lf 3449251) (lf 8191327255104513048646) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 112162400469046) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 963875879414054976) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 74768938352648) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 131950724382826) (lf 1695889) (lf 1695889)) (node (lf 99517816152213) (lf 7527082324569524437036) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 9150593984532266614870) (lf 6510288921) (lf 6510288921)) (node (lf 3293455) (lf 8560081960708442816524) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279848181766) (lf 7822338305145354944536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935550622) (lf 9150404814656219037748) (lf 105565935550622) (lf 105565935550622)) (node (lf 15235326117) (lf 1130534357749841932) (lf 15235326117) (lf 15235326117)) (node (lf 3391821) (lf 999895880608120864) (lf 3391821) (lf 3391821))) (node (node (lf 4228112407) (lf 7822239228152575868956) (lf 4228112407) (lf 4228112407)) (node (lf 7046995977) (lf 954863182601158710) (lf 7046995977) (lf 7046995977)) (node (lf 16175177901) (lf 1130496976098770982) (lf 16175177901) (lf 16175177901)) (lf 3473791))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 16643981370) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 1116998268758081600) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147497) (lf 8781505937789120135176) (lf 8121147497) (lf 8121147497))) (node (node (lf 1187981) (lf 98966247473176) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 864785690750566444) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117012018962530456) (lf 1117015860944126048) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211553) (lf 7453178241490100633620) (lf 3211553) (lf 3211553))) (node (node (lf 2214797321) (lf 8486466127796380549144) (lf 2214797321) (lf 2214797321)) (node (lf 12953567408) (lf 8486421107193269551156) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798918) (lf 137999849668630) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 8560262118987189125158) (lf 3440987) (lf 3440987))) (node (node (lf 87046201075363972919820304) (lf 8265006121918684200988) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 9150593966940080570422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058063) (lf 1130525563669954602) (lf 132507192058063) (lf 132507192058063)) (lf 83572212711448)))) (node (node (node (node (lf 548875) (lf 1138746) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 1116978477548781596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302214727) (lf 1117009263874179130) (lf 5302214727) (lf 5302214727)) (node (lf 16175145137) (lf 1130531062570352702) (lf 16175145137) (lf 16175145137))) (node (node (lf 42334217805837) (lf 112159515033676) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 1035940071595622476) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640521278) (lf 7010429357724455305228) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 29139004465157) (lf 8855211858086892765208) (lf 29139004465157) (lf 29139004465157)) (node (lf 1405189058732671000) (lf 9150503889449974857772) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 123710025162959) (lf 1130493675550572552) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 891803990382395414) (lf 3178801) (lf 3178801))) (node (node (lf 87421711769747) (lf 117658213859356) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289283) (lf 9150593965840568942644) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032807) (lf 1130514567479771162) (lf 8121032807) (lf 8121032807)) (node (lf 3375473) (lf 8781532989073698357310) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597579) (lf 16107266160) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 105565196386356) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101190349) (lf 7896125303430559924288) (lf 15101190349) (lf 15101190349)) (node (lf 2056403) (lf 1130534362850115672) (lf 2056403) (lf 2056403))) (node (node (lf 139271) (lf 1117010364661170262) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 15033253984) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 7969687071156861091852) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 819738702179123224) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 1080958476085968940) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 137998104789004) (lf 15101321433) (lf 15101321433)) (node (lf 3162439) (lf 855768595756744730) (lf 3162439) (lf 3162439))) (node (node (lf 120956816408724) (lf 6715425576528734748700) (lf 120956816408724) (lf 120956816408724)) (node (lf 1035941177349128326) (lf 8265006136212335362102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535475754) (lf 127551201411104) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3219847) (lf 8560289168072744091736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 963869285364187188) (lf 13221568645) (lf 13221568645)) (node (lf 11476942986) (lf 123157516910646) (lf 11476942986) (lf 11476942986)) (node (lf 14430150867) (lf 9150548936441364922432) (lf 14430150867) (lf 14430150867)) (node (lf 974903) (lf 999873890375352328) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 6346382606463792283672) (lf 1695879) (lf 1695879)) (node (lf 12148048020) (lf 8486313016404165951532) (lf 12148048020) (lf 12148048020)) (node (lf 136903762043093) (lf 9150666042126304673878) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277079) (lf 8560199054298754662412) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 8486421091800106762264) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819284126) (lf 1080962874132086836) (lf 12819284126) (lf 12819284126)) (node (lf 15906414757) (lf 1130493676355878932) (lf 15906414757) (lf 15906414757)) (node (lf 3391829) (lf 1044953867785797664) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 819740901202378780) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130511269750145062) (lf 1957999) (lf 1957999)) (lf 10201653272))) (node (node (node (lf 9739988966106397196292) (lf 105562444922938) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 792728653582860428) (lf 12885639232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 954875278302806092) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712122600) (lf 8560172030501967134728) (lf 16712122600) (lf 16712122600))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 135252682399922) (lf 1035922479140782124) (lf 135252682399922) (lf 135252682399922)) (node (lf 50033349713947) (lf 9150666050922397696102) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 747678904554356756) (lf 3195173) (lf 3195173))) (node (node (lf 119307280490633) (lf 83569997987864) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 7896161325630509187124) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 138001460477974) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375457) (lf 7969849217236121141290) (lf 3375457) (lf 3375457))) (node (node (lf 2617548835) (lf 8486421093999130017820) (lf 2617548835) (lf 2617548835)) (node (lf 113263322349706) (lf 9150666024534118629430) (lf 113263322349706) (lf 113263322349706)) (node (lf 16108085454) (lf 1130507971886301232) (lf 16108085454) (lf 16108085454)) (lf 810733703893778460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228217940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 105564659515436) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 7114276922) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1130525565414785092) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 1008922874092453972) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124835161333678096) (lf 14362034262) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571270) (lf 963886874530332756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235091) (lf 7822230218754297856024) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 9150539918246993887276) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 1130507969201946632) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178809) (lf 891817184522125334) (lf 3178809) (lf 3178809))) (node (node (lf 86871821664394) (lf 10469851164) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 864791188308705334) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803303) (lf 1130534358689366042) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506545) (lf 8191327250706466537534) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7158066364012550996100) (lf 810742500255236140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 12080332852) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101173905) (lf 8855355995265201438784) (lf 15101173905) (lf 15101173905)) (node (lf 1728691) (lf 5460866824533992112136) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 7114276871) (lf 385035) (lf 385035)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 9150666041026793046100) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 855760899175350284) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957885309074) (lf 1008889885857628184) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738356244535) (lf 7084369478396991160372) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 792710508083281932) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 972862187813208090) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 810733700873879580) (lf 1302559) (lf 1302559)) (node (lf 5973270597) (lf 7896125297933001785398) (lf 5973270597) (lf 5973270597)) (node (lf 7584194667) (lf 1130496975964553252) (lf 7584194667) (lf 7584194667)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1116991672695062580) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1116998268757950528) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7010510420318724866056) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 7822122132363240767512) (lf 1140957193) (lf 1140957193)) (node (lf 3691405335) (lf 819749694074175532) (lf 3691405335) (lf 3691405335)) (node (lf 136903762043033) (lf 1117015860944044122) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195163) (lf 855765297221779476) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 954846689926742040) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592289) (lf 7896071253637961613364) (lf 4362592289) (lf 4362592289)) (node (lf 129757540286628) (lf 1130507970007253012) (lf 129757540286628) (lf 129757540286628)) (node (lf 3539285) (lf 8191327236412815376420) (lf 3539285) (lf 3539285))) (node (node (lf 35736342732825) (lf 954848888547131420) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979623499) (lf 8486466144289054965814) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 1130525563401519142) (lf 62129856929839) (lf 62129856929839)) (lf 819738704125280280))) (node (node (node (lf 83572548509830) (lf 123154631229498) (lf 83572548509830) (lf 83572548509830)) (node (lf 1062946280693858444) (lf 131954281152576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972894631594852500) (lf 8265105227498765598796) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 892989) (lf 8560181037701221892104) (lf 892989) (lf 892989))) (node (node (lf 3422773267) (lf 123155503644696) (lf 3422773267) (lf 3422773267)) (node (lf 4362526773) (lf 7527136367765052981292) (lf 4362526773) (lf 4362526773)) (node (lf 15101305045) (lf 16845283360) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 891794094777696276) (lf 3227943) (lf 3227943))) (node (node (lf 118757524668552) (lf 1035911484293300248) (lf 118757524668552) (lf 118757524668552)) (node (lf 13356277955) (lf 8855392017465150701620) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 138003205521430) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 7969849220534656024624) (lf 3490145) (lf 3490145))) (node (node (lf 6644129827) (lf 9150539909450900865052) (lf 6644129827) (lf 6644129827)) (node (lf 12249124496039062568972) (lf 105559156588602) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946225) (lf 1130522265537675312) (lf 62129856946225) (lf 62129856946225)) (lf 918820095219302428)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 11543461932) (lf 12148056197) (lf 12148056197)) (node (lf 1827023) (lf 123152416636986) (lf 1827023) (lf 1827023)) (node (lf 811059) (lf 1130525565549002822) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 117656804606038) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 131955757547606) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568621101254) (lf 8855401042256591503444) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293443) (lf 693631310576697356) (lf 3293443) (lf 3293443))) (node (node (lf 86321931657349) (lf 8855247886883911794712) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584825526706189451290) (lf 1035922479141044268) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 1071961172301299734) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477275) (lf 6715389547731715719196) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 1035927976698921014) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 138000520839200) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 8560181070686570725444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 864785695783780396) (lf 2483101701) (lf 2483101701)) (node (lf 58827026571307) (lf 131953475846196) (lf 58827026571307) (lf 58827026571307)) (node (lf 123159128408208) (lf 8265096213702441074752) (lf 123159128408208) (lf 123159128408208)) (node (lf 958517) (lf 666607513118081032) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 1035951068658057312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 1117010363385856086) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 972854491231813644) (lf 3162383) (lf 3162383))) (node (node (lf 47832447000599) (lf 7896071238244798824472) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592311) (lf 819754094268170292) (lf 4362592311) (lf 4362592311)) (node (lf 15504007363) (lf 1130512367516958732) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 8560262112390119358490) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 8855247889082935050268) (lf 6375612447) (lf 6375612447)) (node (lf 5973270537) (lf 918834386655871030) (lf 5973270537) (lf 5973270537)) (node (lf 7584194605) (lf 1130512369127571492) (lf 7584194605) (lf 7584194605)) (lf 3359103))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 737338) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308434414017740820) (lf 1035933474525855808) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 702645111867277336) (lf 3288473609) (lf 3288473609)) (node (lf 7986405399) (lf 8486322023603420708908) (lf 7986405399) (lf 7986405399)) (node (lf 136904298930329) (lf 136347495776346) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391773) (lf 6272586620770541846548) (lf 3391773) (lf 3391773))) (node (node (lf 18143619751945) (lf 8855392002071987912728) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806208975238779502624) (lf 864790091615698996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 61029942616103) (lf 1130534358286712852) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473751) (lf 8560145025396877279270) (lf 3473751) (lf 3473751))) (node (node (lf 53330676293657) (lf 1116978477548388380) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 1035927976699183158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 1130511270018580522) (lf 61030076833871) (lf 61030076833871)) (lf 963853892201398296))) (node (node (node (lf 352267) (lf 136348502523962) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 123158993305676) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1008918473160212556) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 8781623031379431981064) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (node (lf 8120705079) (lf 864785693569187884) (lf 8120705079) (lf 8120705079)) (node (lf 14832803997) (lf 138002266234954) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 7453250299084138692628) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 9150666008041444212760) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 8486466143189543338036) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 137999044313114) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 7969876242132420296752) (lf 3457383) (lf 3457383))) (node (node (lf 15235063971) (lf 1035913683048022044) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 1080969471201902650) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171696) (lf 1130534360165761072) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 286725) (lf 12214919222) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1035913683316555804) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 116554273030202) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194289) (lf 1130522266477199422) (lf 16175194289) (lf 16175194289))) (node (node (lf 1663115) (lf 105562445267008) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1008918473831350348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449862207) (lf 6124985642184786214924) (lf 7449862207) (lf 7449862207))) (node (node (lf 29139004497941) (lf 8264916047727113371672) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705049) (lf 8265060173910305767468) (lf 8120705049) (lf 8120705049)) (node (lf 6510338139) (lf 137997836271624) (lf 6510338139) (lf 6510338139)) (node (lf 3326251) (lf 104457765650454) (lf 3326251) (lf 3326251))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 1080962874132348980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1130507970409906202) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 7305793463174249873470) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597575) (lf 1106026) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 136350985551916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972615) (lf 136347495776314) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1130531063375659082) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 1035945568885194763) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 16107044954) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1117009263874228308) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7231817308207136849932) (lf 3383707) (lf 3383707))) (node (node (lf 117110136316053) (lf 819738701105381400) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575925) (lf 1035922479409578028) (lf 4362575925) (lf 4362575925)) (node (lf 193520556769312) (lf 137998104707084) (lf 193520556769312) (lf 193520556769312)) (node (lf 3350935) (lf 738675003700281370) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 774704904928591900) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044291) (lf 7822284278442500816950) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 138003205521440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 8560262136579375169606) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 98965106671668) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 116560447045686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 747672307484508168) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 136348770959466) (lf 1302667) (lf 1302667)) (node (lf 12148162724) (lf 7822230229749414133804) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769369) (lf 8855473100950141190230) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162391) (lf 7969849200743446724620) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 7896125281440327368728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12886466742) (lf 864790088797077556) (lf 12886466742) (lf 12886466742)) (node (lf 15906709701) (lf 137998641578004) (lf 15906709701) (lf 15906709701)) (node (lf 3457357) (lf 972881979022753824) (lf 3457357) (lf 3457357))) (node (node (lf 6375596055) (lf 819740900128636956) (lf 6375596055) (lf 6375596055)) (node (lf 7047159817) (lf 8265096208204882935862) (lf 7047159817) (lf 7047159817)) (node (lf 1941709) (lf 1130500274633703462) (lf 1941709) (lf 1941709)) (lf 3506559))) (node (node (node (lf 1630343) (lf 1116992772206690358) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 112163071557696) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 9150666030031676768320) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 7305793433487435923464) (lf 8121032793) (lf 8121032793))) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322663) (lf 954857684640153644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570648) (lf 9150666047623862812768) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244321) (lf 7969687075554907602964) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233353) (lf 9150548914451132366872) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581232) (lf 918833287144243252) (lf 1581232) (lf 1581232)) (node (lf 108203214782563847118798886) (lf 138000118136854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 8560289140584953397286) (lf 3473755) (lf 3473755))) (node (node (lf 87046201075363972919787536) (lf 864776897476165660) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 927853687049044106) (lf 1035927976967716918) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235982) (lf 1130531061228175402) (lf 131957436235982) (lf 131957436235982)) (lf 1116976279532273688)))) (node (node (node (node (lf 286739) (lf 12886007872) (lf 286739) (lf 286739)) (node (lf 1315075282931302404) (lf 98967589650476) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989323) (lf 117654858416186) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919587504) (lf 1130534361105285182) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 80999653353768227677749252) (lf 1080976070084001868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 14227947604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804250415303) (lf 8855473095452583051340) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014103650366) (lf 7231790286609372577804) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46732801187861) (lf 9150359763266782461976) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399003) (lf 7896161321232462676012) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025162911) (lf 1130494775062216712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244337) (lf 972868784883023894) (lf 3244337) (lf 3244337))) (node (node (lf 711654513434574986) (lf 10469720092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13758931139) (lf 8855473082258443518004) (lf 13758931139) (lf 13758931139)) (node (lf 8121098345) (lf 1130522264061280282) (lf 8121098345) (lf 8121098345)) (node (lf 3408241) (lf 7969885257028256448574) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (node (lf 100066766635142) (lf 112162266251316) (lf 100066766635142) (lf 100066766635142)) (node (lf 16174932173) (lf 918839883140268096) (lf 16174932173) (lf 16174932173)) (node (lf 2056371) (lf 1130531064717836382) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 123154631229530) (lf 253969) (lf 253969)) (node (lf 3959840787) (lf 131956428636256) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348761) (lf 9150593983432754987092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 738667307118886924) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 8855256894083166552088) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 1116987273641803820) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 1130493675819008012) (lf 15101305049) (lf 15101305049)) (node (lf 3211591) (lf 882790193923620890) (lf 3211591) (lf 3211591))) (node (node (lf 120956816408716) (lf 810733698726395932) (lf 120956816408716) (lf 120956816408716)) (node (lf 1035945575395639430) (lf 8486367065097252634678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13355929156955920744490) (lf 138004279394336) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375485) (lf 8781695132953935151192) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 98965106933812) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1008911876090445888) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 693629111553441800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 6715317487938654404632) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 810742498040643628) (lf 1499191) (lf 1499191)) (node (lf 119311441764505) (lf 1035951066443415642) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293463) (lf 8191327223218675843084) (lf 3293463) (lf 3293463))) (node (node (lf 1677910037) (lf 918817893981454360) (lf 1677910037) (lf 1677910037)) (node (lf 1581121) (lf 1116991671687921716) (lf 1581121) (lf 1581121)) (node (lf 129757943185604) (lf 1130494775867523092) (lf 129757943185604) (lf 129757943185604)) (node (lf 3424597) (lf 8560054952304818077732) (lf 3424597) (lf 3424597))) (node (node (lf 14966841503) (lf 8855256896282189807644) (lf 14966841503) (lf 14966841503)) (node (lf 50033081294923) (lf 9150539923744552026166) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 1130512369261789222) (lf 62129856929895) (lf 62129856929895)) (lf 10201686040))) (node (node (node (lf 684626317392527492) (lf 112159514787898) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062946280693907620) (lf 123158187999296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 8855392030659290234956) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712122584) (lf 8781532959386884407304) (lf 16712122584) (lf 16712122584))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 135252212596902) (lf 94565114003500) (lf 135252212596902) (lf 135252212596902)) (node (lf 1558297154224275530) (lf 1117024657037197418) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309861) (lf 765693303332274196) (lf 3309861) (lf 3309861))) (node (node (lf 10268868744) (lf 1080947480969560088) (lf 10268868744) (lf 10268868744)) (node (lf 5033746499) (lf 954862083089530932) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 138001863180310) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408225) (lf 8560145027595900534826) (lf 3408225) (lf 3408225))) (node (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 918839882200645690) (lf 1679437) (lf 1679437)) (node (lf 131957436235982) (lf 1130511270421233712) (lf 131957436235982) (lf 131957436235982)) (lf 810733704162213916)))) (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 131948912263226) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1130534361507938372) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 116557561544788) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 123159664394326) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917878962176198) (lf 8265105231896812109908) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626131) (lf 7896017195049270280216) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 963864884297777196) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 1130511267736879112) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277113) (lf 972881979022753814) (lf 3277113) (lf 3277113))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 954863182198292534) (lf 13758931077) (lf 13758931077)) (node (lf 16712081641) (lf 137999715434528) (lf 16712081641) (lf 16712081641)) (node (lf 3359091) (lf 8560262132181328658494) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 819749699509993516) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 123157382692916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174915729) (lf 9150503900445091135552) (lf 16174915729) (lf 16174915729)) (node (lf 1126035161941164210) (lf 5682227753418909384712) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 385055) (lf 9329000538) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 136354877866086) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 1035945568885227606) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 882782497342226444) (lf 3244301) (lf 3244301))) (node (node (lf 7822230218758660702340) (lf 1035911484024504344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356244527) (lf 7527091336166825705524) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892579) (lf 1130500272888872972) (lf 1892579) (lf 1892579)) (node (lf 3408201) (lf 7010528444612839030810) (lf 3408201) (lf 3408201))) (node (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 7047012421) (lf 918834385582129206) (lf 7047012421) (lf 7047012421)) (node (lf 7315742797) (lf 1130500274499485732) (lf 7315742797) (lf 7315742797)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 1116991672963498036) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 12885426234) (lf 26941055082509) (lf 26941055082509)) (node (lf 963886882651390098) (lf 8486511185782886891584) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130775) (lf 6494019600652427411464) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 7895909108658213191704) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 7084369473998944649260) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 126450951569498) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 999880487445118996) (lf 3244315) (lf 3244315))) (node (node (lf 1677910025) (lf 8265096191712208519192) (lf 1677910025) (lf 1677910025)) (node (lf 35738356162593) (lf 864790090541957172) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757942939812) (lf 1130512368053829652) (lf 129757942939812) (lf 129757942939812)) (node (lf 3359063) (lf 7305766428382346068006) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777241) (lf 85767947239452) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 8855401025763917086774) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 1130534359494672422) (lf 7584211047) (lf 7584211047)) (lf 83572212318232))) (node (node (node (lf 1138699) (lf 7114014727) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 990909030104334484) (lf 8486466156383682871372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 208914994790460) (lf 8781541966586139164680) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 5570256915) (lf 126454038577176) (lf 5570256915) (lf 5570256915)) (node (lf 3691421721) (lf 7822284272944942678060) (lf 3691421721) (lf 3691421721)) (node (lf 15101305037) (lf 137999716098084) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 909808493555613716) (lf 3260711) (lf 3260711))) (node (node (lf 14496768136) (lf 8855473066865280729112) (lf 14496768136) (lf 14496768136)) (node (lf 13624713411) (lf 9150539922645040398388) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 138003608223766) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 8191210149419573297200) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 963856088204754972) (lf 11208532131) (lf 11208532131)) (node (lf 1495254455082844172) (lf 1008911876090232890) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 62129856913457) (lf 1130525564072607792) (lf 62129856913457) (lf 62129856913457)) (lf 85771235835932)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 123156845821996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1958095) (lf 1117015860944044090) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 1130531063107223622) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 117657073041494) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 136353804124246) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 6051225687487578062860) (lf 3318163) (lf 3318163))) (node (node (lf 99516339658901) (lf 9150395792063801491480) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575931) (lf 94565114265644) (lf 4362575931) (lf 4362575931)) (node (lf 53332690018337) (lf 1130525561388253192) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 972886377069330454) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 774704901707366428) (lf 15944730714125) (lf 15944730714125)) (node (lf 6912925767) (lf 100062672142390) (lf 6912925767) (lf 6912925767)) (node (lf 61030211084331) (lf 138001460477984) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375481) (lf 8781541999571487998020) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 94567328858156) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (node (lf 131955221430416) (lf 8486457142587358347328) (lf 131955221430416) (lf 131955221430416)) (node (lf 2023543) (lf 5682263782215928414216) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 123154631311456) (lf 1187979) (lf 1187979)) (node (lf 3557187605) (lf 6715425585324827770924) (lf 3557187605) (lf 3557187605)) (node (lf 5973385241) (lf 8486511197877514797142) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 8560027917512914272268) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 864774697379168280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 8264961099116549947444) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 1130514566540247052) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 855775192826560544) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 9150395794262824747036) (lf 2080595991) (lf 2080595991)) (node (lf 7047012361) (lf 8855355989767643299894) (lf 7047012361) (lf 7047012361)) (node (lf 7315497005) (lf 1130514568150859812) (lf 7315497005) (lf 7315497005)) (lf 3383707))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 15033172026) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486509076) (lf 8855473088855513284672) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577650871) (lf 7305766411889671651336) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 8855139800492854706200) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 819749697295401004) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454570708) (lf 1117024657037197402) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490077) (lf 7010456383720266088468) (lf 3490077) (lf 3490077))) (node (node (lf 2214797333) (lf 9150539907251877609496) (lf 2214797333) (lf 2214797333)) (node (lf 12953567408) (lf 8855301945472603127860) (lf 12953567408) (lf 12953567408)) (node (lf 57731273252903) (lf 137999044263958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 8781505954281794551846) (lf 3490135) (lf 3490135))) (node (node (lf 87045020344130017658339344) (lf 7527136358968959959068) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385855918090) (lf 100062672404534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960527) (lf 1130512369530224682) (lf 7449960527) (lf 7449960527)) (lf 83572212580376))) (node (node (node (lf 614411) (lf 136348770959418) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1035940071327088716) (lf 48934106488855) (lf 48934106488855)) (node (lf 16779149532) (lf 666609712141336588) (lf 16779149532) (lf 16779149532))) (node (node (lf 12013756563) (lf 7527046284777389129752) (lf 12013756563) (lf 12013756563)) (node (lf 8120623129) (lf 8855301941074556616748) (lf 8120623129) (lf 8120623129)) (node (lf 14832738461) (lf 138003608412254) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 94568469331996) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 8855401024664405458996) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 1130493676758532122) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359083) (lf 7969885249331675054128) (lf 3359083) (lf 3359083))) (node (node (lf 11476983971) (lf 85769021243420) (lf 11476983971) (lf 11476983971)) (node (lf 14832738501) (lf 1116998268757737530) (lf 14832738501) (lf 14832738501)) (node (lf 1657386792662138928) (lf 1130511271360757822) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p40577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5437186d503c2141c0c34001847642bc6d88d45049e0d341a482cf069e42cc00081970336428c6ca400181ae421403c81df0dc61b9434886950d8e1ad40478001000a04fc6bd50b38292057c0b2900f9aba348c02a900e8d4319e411d90b104e637a46a28db101ae421403c905b003a009401781f72136375c6ca805f04fe066c35090a5029201bc0b28d228d43351411d8db1005e426c6ca819b216237a433c827303ee375c13f805f0066035c8428079019e073c1f68e311af638a483a80f309d61a82858cd45047642bc6d880d7210a01e4127825d049a370c00e802f0066010484d8d950336023c35986910da642c41a480cf039e0fb47188d7b1c5203cc2758186a163426c6e1823b049e18bc1a782c71a8a01046d880d7210a01e433d8d95035e066c04789810d6a0b0434a8d5d0dca04c40a481dea15f19e4856c27104ea42a604290a8a15709d4854c1f90499416e11d80c306920a5c1b347418f561cb2350c187017a1b5411ec7ad0d7d08ee350908f1bd201f46d8908520b6030c06381cf039638c46bd8d9520ea054c83c80f30476035c06d8d451a46011c05383ef07f6100c7148e1709d60db40c383db0db21e2c3a0423b81e6017403e909d017a08ec11e8185182a1b4c28386910dc6078284ec0f300ba4272852c34901a20d3c20581df017a41ec371505b869a0b3c6d89085214235ec02e815306920d3c1b3905b027e1b1c34886e3214a077c06980d701b6351469190a7808e01ca852c1972146365483c819b01c63512851c083032141e683c819b01023512850c62f0c4601941779054a13f03cc05e909d8d7a1afc36086910d2a1a6437186d50d9607840c385050281426e0e59056a1331b3484bc78b0ded425609f806d21271b1c848c7ab0d51423e0428248a11b0fec1f4505b81da03cc82d4ffd810e3ff2845c6cf03e2088c844c69f0df11e063e087b30f01421e37c80bd0d3e1b12842c1b91af5420e0f88222a1030a3c83fc0bd20fb1c3483dc7ab0d7941e60cb8199033635746a29077809e028a83ac413081e41a6710900d1c514156065834c8d4341a43509054a0bf417c039507381860d3282ac62f144e284450e880114260be417f8a0f11c60b24089811f12fe064c82a507180ca41be0fb822ea0d341a42cb85870d420ccc5088a23144a19342da9018a0cf018c83350698c4619b2350c6a10c4641a4336506d88da04da834c6a10666161c2cb8593144a28848348a22a0d701940fb82309c671f143c8c5fb0d471a8c3c846a19c661a8451350698b6a192480cd0190d15419e03990658186039c831c3670691417e33c862b009601342aa46a18b0e1a84250833320a541760708070a0a719043458fc79f8e19a2719c6790c5615442a78059209e0164719862f0c56188c1df8e2100ce3f9c1ba857d03ee20046bd821f006a055c164811311c51a8633c862b1c5a1a842a8854f1c6601641e3904f9fca348a350d053209e1a845974b2b803e1dee019821e8d43161c8298e2d20ba2cc42c88b2b0c9214d482f87c30d421dec2b283bd076a348c70b9061809a3f9282fc3330d1541768298b210b0e0ccc31686230b6a17e43c686a70f7a1a3c281850b09322c6282dd0571b2941660708072a0af020c0ca5053a0a6414282ac1811b29414e71686671c6635ec316862320a6126c710847f1435414e03286790c5615c47f3823103ee1552828c62f0c460bba827c6230cdd41362f880cf0691412e27d8470a093133433742038402080c31b46a58d4a1ea2823c1d70a454116321858d0cd1068e0c081a2a08719043465041823e40ba81fc64f073e1212817c2b10591149633b8525205e1ec281ec6590cdd40ee8188522a003400401a47298d4e1ca281cc657206f135433750358c9a1a32819c52120631d34817c7b30edd40b609081aca057113426784fd024211ca814c4ab073e3ea23ccc7990c411d3e3d2874e8b2b1654813c6550cd91d863df8760a04b1214811c74b0eaf1efc3ab5021853a034280fc4ff012e06ba80ec653095e04f4243501b8d1240662fc90178f7a1efc3c644438a421e8c3d28770887710ec0628442a02b153c33e8470a02718ec252844708b1404600d80310735403e03180e700dd4036043842106fa0fb2805c6f10f561c32804c067075a196c1d550078e6640163c586cca00703240668034a00307ec0fe86369fff019c21083aa9ffb108c1f64ffb885603427fcc0fd08ad3c06312863109313b5e7818ed708fe3c027fbc6550ce13fd6018837906f604e416286369fe7172c33f4ff180c63fbe0738072893b018c0394497893a189c24b4fed8a5619fa7f5c41d0882030c28b4fe99a3613ac68f43e5810e0ddc1f24fe78836145603383750759144628a80cf0a213f960318fe381d201ca7f0c06308360eb27efc06301d201c21f2c3f908320f927eec41b07553f6e22984550c6a0b1c7ecc21d042a00d27ebc4ff0cfd3f561ea85b71fa713bc33b87611fa31efc3d7425984b21c2e33b870b0f261eda7e7c5cb1f9b13dc33f4fcb87aa13ca7e4c5771f753f1e3cf8fc58f7e1ef27e1c44f08a200d27dfcfbf1f8316e455c4fbf944a175610c8a3c8ba7174c2ea80bc9f7b0ab419a831f06313eee0ff82369f73141422584ee9f6f3ecc17e8fb5949a12b45244fb394d612b45374fb185fa294a334c6390cd1) (ReplayFast.packedGroup 6 0x1efc38c513381ba03648468d02a263426c6c0512f819e0d32896c2db17cd44ae043900d07d20fec69e4c5f81be03746854c5d98ba175c62f5129837206fc6be512784a234ba892c03b00d9448e6e885631c3144863d686b4a0ff41fc1484fd18c4219dc7e88796a23f446c346511d8c72410c88dc6771fa21ef2353c6a70f7a1a323dac7b50ced4466072911780a2028a88ac2cf0699444e03e805f03e243ec12186f38de61eb437f50cfa19e1bd2888c05f21f5443e0db819b017a024435e87ab0d65443604080470145442e2e88c20a21319ec02380490361423620c908ca20f104420a8e18a20b1a64881c6c1017944063ce8730a1ff017c0308dcea1fb07ac12650fb83e20892846c081211943e60a48070847718bc31182ef047543de1b78483074143d682b802f049943c62088415218f37cc8068df08d2b403470e40ad815a42bc84780010d2a431c69950dd8d9604fa86bc0ed01e6426c6c150c79bb2036403c827d06ce366c1a481b5039e072c6b38de5218e360a34ac001015a42bc032867b00fa0a0c86e8367068e0d2416780c3036a073c0e581af21e2094c87a841701b2094c34a8d611abe0d6c86b50f59b56364486c90d78336268234ac05d050601f405e86c10d321b2c86b813f0d2a03cc6c850d78292053c0a98d4b21c6435a34ac05d027e051400780f309061a54879cd8b201a3632878cd2d1a4e350469480df00ba054c20b90ef81e64332876cab9047e298a875c04b1fc943a602e80dd02ae02f435e86c10d221a6435486cb21cf01b4002813ea1cb012c24e4293852602f286ec001015a437469b50e3809201ba870c08721bf106406850dd850601f41b38d9d0692035c0da81cf039635a46fb8d85218f054c20b819b201d02b605680012172418c0da81cf03960d9c1a382cf218d436e86880bca1af01746be8d0b01e603740ab90cda19a02f2865c79d0d95317e63185db18bd431e1b38081210a07dc02880650462432c86385710b2218b4311849f21aa435c86c90db09060d6c6b050db86b6368a86cc35b1b55435e54d85d11539431e1b386790c56188c307857b201a43541ad8d9b1b5e36942fb90c6a1ab29cc2e88a74a1a7019403950d18d96433e3ce86c0a19b1b0c802813ea19742c46ce8d851bb235a46fb828300ba03cc0a98417027e1b2c34c86c1017a036c864c0731a250a4e36282930d3f1a7c38850c78b4e2ae2862d0c51b22071c6af50c5837e070c6bb50c389d62a92860c5a7154942ce2d38d72a16301ec03e8d82815b02b4831509f8bb62b32184c309027e1c5483dc7ab0d8d02b633c8081210a09bc00080c3036a073c0e590b300fa0a0c0568db71ac635fc6cb8dc101be105c6a68153201d353604081970332028c0278d4c815b0004040908521660a0c03e81cf036a030c33c826f0c5602b46ce8d691bee105c41d8d13008e42c4053500f80ba427a41dc05d007a036c0a886fd80da02f483d86a8815b00040409085216607bc0e581cf036a033c33c826f04a202b41b38347059e1bf2056c081015a037c34a908d1b491bf6141807d0dfa35f46b08dab01e6017420b8695017a3694360900d0d32368c3658483028d1bf6141807d201e1c3434886bd0dfa090c1ad883b217f177c05e500f8506403a859c1cb039e06d46ec8d831ace37946cd827d00f603cc02e841701be02f436086990d960d9c85983468db31e2c36c4695850601f420885a7163e090c37f86950d7e02f406f8d7d09d636aa85cc0c320c542c620185549b7736ec68683b91b79413e51185db144108ee1b38346800319e411d8001010242c482d904f04de42160ff824ca09f416c03290b10002020411d862f0c460ccc145825f1bd20b1c8278347069a0a6406781cf039608bc7188d7b1b2a00cc1f68e2909d6292c5528a35154e0b742d082f90d162aa43de866d0d4e161c3c685faa09f08ec12780012162370c12f8de903de0b3c6bd805d1b6242140a990b9027e1b1c34886eb217e083c01e904ea17f00dc027820d05823572022c1ef00fa100c1fd8e171c5201141b68014a17b15641d050b981da03cc84d8d94a0b7416c8428db0a0b742c46e18dd703da017c000808120b608ec85c8dfd04be37a403e827f217a42fc1a682cf04461bd43ce90a10d82034420580bca17f08ec000825f1bd209fc03e805f039e38c46bd9075017a1b0434c86f505b6420a85ec0011b62036c69190bb808e3f9285cd0b11b86375c0f68001010208ec1278679051609bc126802f2136365403d90b9216a037c6d850b980020204126802520b6102c83a80d1039e38c285ac27900be02f484086c1069e1a641a386f5059e088a858c0010476093c13182651bd237f403e8277216206d40e78e311af636c483a805d01be02f436086990dea42d46eb9081210642de1a782cf068d42d685881b5000208ec1318de900fa09946fe8277039e38c483a8d7b00ba36c406f80bd0d821a6436581cb1b2a03cc06581f7045e42ce1678153027d42c6000823b04ca418a848d0910de142760df813ea01f0d6c14746c98f561bc2350c06300dd000611d86790d420214063800104e51a866a2823b215e36c406b80790cf242c46f482730d42000406581cf039638c46bd8d9503361b240a481510296403a364c0f300ba41d4842909d017a09fc6eb822f059e04fc36386c90d22)) (q (ReplayFast.packedGroup 6 0x47de05a81cb0c5e188c11082f3149547b605a81cb039a06d4063805b2302367c70480db02a201b435486ad0f561e7436386e7027e0514076850923d947d619c8b98a3e736948068da2a3e31ba436681b5018e016c0a8813f028a03b428291ed8326065c0f051e78d861e2c391486b8c1a0a8a0aec1b5018e016c0a8813f03be03b48f340b5816a072c02d8d611ada036c142815d06ca47941ab91a1067e21aa8d0cd61039635b41ab81cd1aee45540da80bd0d7a1eac38682950be646820aec1cd1aee45540e58d6d050a358406d817b055e06d406780c700b647ac05e86bd0f561acc0ae8d27007247b48d78d4701f2064c0cb8091011e0fbc12783e9230a35cc6b385a723df46646bd51ed82ba349c01c81cd1aee45540e58d6d050a358406d81b500b647ac37e415d839a35dc8aa81cb1ada0a146b080db036a016c8f580bd0d7a1eac354917f1a8e00ec0ae806ca3d701f403c8d6723d347746935155881e104c6b9900d1ae102d60e580c700b60b848c08d9f01b6054403686a90d561eac3d686bd0d8e1ad48aa80b504f209fc6f68ddb230a4774126824f1a7200bc04791e7832e064a8aac1cb1b3e054406d81cd1c1206d402d91551aaa03bc0a084831c064034702807f081e02f28aac1cb1b3e036c0e68e09036a033c063805b22fe03e469c819300f2065c05e840f0826455470251e59bda0b846b451e384fe07c403e86c30dee02f411585590bba17c483a8e30a3c346345fd47058ed61c12854c6050bd136de6db90a91bb1477e8ef8d94a39b07e48e651df862a37a239ac7270e694776040825f0491476e205913d1bae18142f651d980a2098c0fc821ea3af036c6cc51d581de35928e9c1b5214644a28e8cdd9062a37b28e7c08521094736042825d049546be0a691aea28b45140ef4d7582ce35d28e5c05503ee087a8e4c3150309471e06d80d51b3a365c88b8d2ca38b030c14f51c381e604fa8e0c315048146fe225850509e146f603e82409b4f369c05e51b98bca18ac31191b88323020c33d829f0186038c0c891bba0ae03e40d951b9883615ea8dbc679049a09ca8dac62f0c4605bc8b282eca3671b1435d80bd081e104c8aa8da48e371ecc38d51b180b6036c0dc81df027e432c373517ba0ae03e48bd8d47235f05746b051ad8b2619b28d5c1cb069146a603180491fdd469e382876b0d7546962b883b0a22f02040718265222d468e38280150ed61a728d0c0cf039a17b46bb86871af5467e33b87a10f661ec28cec01b008e06cc0c94da78f161b0a0b3cda71ac2059c6834da782b205546854d759aea369c0a88d1ca3370ccc1b150e38186032c87151998c0e17b2352c6a50ea5465e3e087638f661d8a413d0cb0e011e8e3d287a28f931b1405e42af94c20abc1998339232d0abe53088290cf618bc3e482af1afa45940e5909b032235846a5801b0366209c8cc82c90f8228ec3d9832105561c6c18d4827904e23e482e814d1a150abe3e4919d11f20abc530862f23321f043d9871b2336041416490371475467615787c902be466e6af91651a8d20963af87770f8d0abe157815311f11d363d9874c855f1f24157834f06922a9433d81cb039e466c6c842af83722984317815311f246643e087b30e360abc1928321132a28ec184c11f05910abe530882522fa0c6c15782ab06114666552867b23322aec82185032337141c2858aad1536134c29851998c4619bc26a84dd1536462455647c99b3e1f248cbc36314e540de19082ab06351f26530862f0c460c7c3e4917d05da29423e4cd6d154a18bc311871f0e561f240a982ed11f2294481a82fd0a162aec81b8a9aa32b0fb47025193849a376a8c6c34f0e5246328c8caef06722bf28c7cbfb0e530cfc19c8bb08e331ca438c518d867a2e7a8c5c2950be6179a8c4c64b0a121a328c3ce050822383a8c2c0830491460e0e5834ca2ff020c8bf5181810600e401d8d391aaa45fe07c81a7032545f6156833f063545ee0a8814d1a9545e620180a68f5f1ebc33b5177883e436630185ec8f7b1efc3de9042a09f0a2c315862321b200040568a23209e17442be8591144945d66c185a71b1945ce7f48d08a1b343641a4917185160d9a86cc28b0c4618b406781cf0be20d9c11d8577093e285486c8a1d0a16286a8b7c41f01a145b613b82791b8945ae6f383bf1bbd45a60248fdea277104c207913aa2cf0384886516581f2426a83bc0c3018e41da6a4d1651a9234940cc8d289a9306840cd8d48a2cb352c6be819f1a59458e06f8d2ca2c336940dc8d72a25344a46af81b71ac1457e6cd81b91acd451e121823d817a08f437f5127a28e449c699515d80963f7a8adc52d0935456620a84110816018c8958d3f22af011c82c46999bc240346ef469180be09f405e86c10d321bd435e86910e1a43ec84182cf068e0d3c2eb8294a16b0214124824d049e07ac85a515587d244ac1f79153807202428a8c1f10ac608aa8a7c05f210608a42b18ddea29b1e7437a514b9ace35446889149829a04fa8a3c25704a636d28a2c6e722871e7435651419a36403468c512580be449203bc07700f601f46c08dc5039643d2898d13100ba04fc0a082cf08f60d1c1a781e70a3a14442848dd4a27f169c6e8513d8822105489dcdd1201a373a89cc05d017a43440a3513181da03cc898513788f6120c28d8dd4a26b) (q (ReplayFast.packedGroup 6 0x476e06d80c3018e016c0368037007234c488b80a31b8e098c8b65181807246028ebc0cf0c5e18ac311913d2276375c6ea85f1039e0bcc6e591f506ae46341eb8dc71ba2476c8068580846f054406d80b5036a475411b90dd9b0a43746bf91cd1b0646ce13f9094a1bb054406d80b5036a033c02d81ed212a439c143876b1b2a1be48d94237836a475411b815101b6016c8e186c70f561aa486e8d37007201b28eac15101b609e484a50dd80b605440da91c30d9a1e2c37b86c70f561aa406d80cf21ba42540368287000e00f48bf91b3844e15642f851818336023a8bfcde9239a370a86ec05b02a206d48e186cd0f161c0c37b86c300f6036c06780c303e209fc05e822b0ab20a7c2f8824f048609048f185dd062a073c7074db7836a033c6db81f104fe02f411590f10ab217c46fe415d82ba19ec05a81af046f016c0a881b5046e470c36387ab0d521b343c586f7066f054406d81b5019e016c84a806d04f209fc1438007007a36dc11391dd0ab217c46f4423782a2036c05a81b5212a09e413f8d8523ba360a0aec67b016a06bc0cb815101b606d402d8d8100f603cc8e186cd0d961e2c3ce86c30dae06140c3815d211a37420aec07b036a18bc31184eb1baa073c1798dcb231a0cdc1eb80bc816b06d406780c70c5e188c0e581cd016a47b411b815d05e6475c6e58dd51b32481c9058dc5230a0934127802f0066064c1f681971ba201fc86e835723ea371c8f891dd0f1634c435c808ea1bb054490391d703be46c437491d50f16353c35c917f011e34c20aec0cf018e473c90990dd2406057286ec07d00f201fc69986b5a11a37820aed1cf046e47b40e581b500b61ad46ed8d9b01b605448c080bd0d8205743ce800521b946068e780cf051209ec6f48d4ba33237620aed1ed239e366c0a880db0396376c9098237036a030c063805b0d7a1b043d5879d0d661b8c365813f02ba03b41a78357032637640cb829f1a96093c04746b5a3da055c8d9823723da072c0da805b0d6a00148c0813f0502436a35ad1b3242608dc8f681cb036a033c06580c700b61ad40c9802f006203b41f6813f0d9a1e2c3618733017a0a0414182311c0a383c2ac857721ee380a8d9c06901b6317c06a92051b391ad603492152366072c90a9219032e484c11b91ed036a016c05e86bd0d82352c3d5879d0d6a1b8c3658253028a485c6ce5219850209dc6f65215832e484c0e581b5019e016c90a92051a9602f414082832332383a6a5c23723da06d402d86bd0d821eac3ce86e30d9604fc0a280ef1a96485e28481e09a9734b48bf8d4aa40b05ec15780cf01b634b484692051b4948560cb81cb0d6a093c1b181908d6b0354909823723da072c0da80cf0196016c04786b70d6a1e743d686cb0d7e051405e847b09060a041418e031c1e15dc1d85213a39e08dc8f681cd039606d402d8e091b56379406d807d0502484c05e86bd0d821eac3ce86e30d960d540ae5213839a033c063920f1c4a4034908c3ed1c3a0ddc1dc8e14846f47b40e681cb046e0b64704520f819e10342088e1d1c6248362bb85f08677169c7124237a3da02d40e581b5019e031c02d823723ae372c6cc81512276481c9058dc5230a0934127802f0066064c1f681971ba201fc19d87ad0d6a023c69891dd1b8e0d5c13d908086771afc37280bd0676077a905c0b5240e44ec8f68d9902a2072c6e591d7036a016c03e82810df9481e01c803b1a6245fc6a74237819e031c11b9203881e105c20990750be215dc1108e191c3e0fa41fc872d878a384211bd1ed0396016c11b872d0f561aa4901803d240e367c06d815100d948261448de8a40f0b648f652058b4e47e2901d1ed0396480c16c8db8a4070b3c065906ea3ef473c33c85f30c1e15dc6ef8df11b46380c14080dd217b0d5c14a4237859e47b40e5805b23ee0b6411b4dbb819e031c0348dbf201a0fb41bb8dba846f033c06580c71c0a40341f68e0300660da424190bd046d47de8e791ed02f60abc0e591f70b4e47fe16c8ddaa3ef0b3c8f681cb00b647dc8ff855921ee48042bb82d91c05480616c8e0ea3ff033c06582370be207dc6e151f780fe473c8f681cb036a033c8ff85f100fe473c02d855921ee15dc7018da323ee377a8ffce0f1b6237a48fbc281107547b605a817b055e35948e78d6723d635cc2d391af1af547ae06780c7201a0fb46b88d6f86ee0ee46b751af819e17c42bb82211ae20efc6bc51a1869e0a92110c0cf0ada17c205ac1cd039606d402d80b5235e35846b68d7701b60a148aa822123d602f4360879d0dea21760639083044643f46b34221839646bc6b682851ac2036c05a862f0c460884179805b06ca35a41ab885d234146be03491f7235e46ce06d8c5f1b3946be05a81cd036a033c063805b23da0a1484a91af02a2352c6d5917f01f234b40c98079032e47f437c876b236547f60639083044643f46cd509580b6439c3b586f90446003c0039094a3ef02d40e681b5018e016c8f6828523fa47dc6d5815121ce1dac37c9083044643f46f250e780b61ac436790e6a3fb47b414280b5036a016c06d80d51a5a45fc8ee8d4b1b3605340779083213204fa8fbd1ed050a02d40da80cf00b647dc3c586c30dee088c114800b0ab202f42f891fb882e41d28fbd1ed016a47dc8f891faa19f433c11451fb819e1a1c8fcd1991b61) (ReplayFast.packedGroup 6 0x33c2f885770442421e70683bf1c0541d61ab831515c91cb603580cf210e105c207841320ea17c411085771c32387c1f2872ca10f17cc05a806b239e42c40da805b21e602b4843518183ee164411850f3816a01ac8e790b1036a016c8799087a10e455690c827b1bb543ce316806b019e17c42bb86230a06127c8e78367068e0b3c87982771ace377c241835b14d543ce05a806b239e42c40da90e9235d43768e78de704ee421e05e86bd0f561c341ad8294a0fb42c46c18cf383e20dc262ec40f082643ca42ec0dd0c0e3672390c0bd06ae41f414a46f19bf615ac6f846bb881e104c702900d1c051a5634a82870512372a34acdd7050a383a340c3b91c2d177634a8e248ba70ddc1dc8d8886e718342be43178d0e376a048c07b1b9a34c401f819b01210c462b190fa84770ee46d040778b4e3052035c07700d602d40da80c700b6357c6b28d7700f6174c8aa823b1ace093401983111af60a1c18b837101ba03548f48d68862f033c06585590ac60eb46b8431180d602d46af80771aee033c6b291550ba601ec0da805b0be217b42ac831706e209e41884371a10e089211dc06b00ee35dc8aa8d650ba602d46af807b036a033c02d827f047635ec2f885ed0ab2089437c876b0d8a02f418bc0dd0623181c6b4423b80d6359413f80771aee45542e980b51abe01ec67981b500b647ac6b984eb0b4e30543408311062e358406d80bd0d7e1eb437f873d04860f7c1f085bf06e20dcc7e8407780d6073c6b68d6106aa01ac6b285d3016a357c03d81cf1ada0a146b080db0c5e188c17981b5019e016c03b82250ab217742f88d691af6158c6b8900d1ae6104405e86bd0d7e1eac3d686b30dfe08ec6b383150b4e091a2eec5d3016a357c03d8d6101b635b40da805b05160d948c791c71af6177462e45d3818e07ac0f8824d1acd01de02d806b039e35b405a8d5f1aca358406d807700f60a14317862305e606d406786f90de21dac3d586c50e1a1aec8f28365052a463c2f985d30bda35ea35dc06b1ac2036c05a8d5f00f635940e78d6d050a06d402d86f90ed61b1405e86f50f3a1c0435d80cf0476359c0f88315048e177c8f7423b816a357c03d8d6101b6031c12491dd049e4604693407780f60a140da80cf018e217437c86f10dea1dac3d5879d0d8a1c3439080bd06820c546b3824d049200cc12783ed051e35cc6b4841123dd01ae03b823b00d6437419980b503a147e60ab9094a3e7104420a91f2a1bb43748fc520b862a29028f3d1e7017947f612782488d3b033c2f885ed0ab217cc34e8228a3f302d46be406b80d601dc6cf51f58b4e376a62ec28700b6037405e86bd0d821eac3ce870d0dea0a5411285f30b9e156462e51c784f2033c2f885ed0ab217cc112869da0160a52035c077212e36ac11d80b5019e35f434e806b04f209fc1438d9d1b3636c484782990bd901ae05a8d7d05b601aa84bc1cf1b3d1a7611d8077019e0d1c167806b04f20a1c8fc8d9c80d7016c07990971b4a13ac207807b036a033c065806923fa1be43b586c50d3a1b3c36d80bd2386051c0c38c5f00d611ec24181971b46471c0f683ab06d2005284bc1b5019e031c80683ed1b4600cc241824d028e366c366827f212e420a8f8c157238544c619c8a40a1bb0b8414281b500b601a48988d7521ba470a89dc24f048144c607981b500b614b4288847b028e4376366878b0dee47f219bc60d054908ee03b8d98846f0cf48fa415d97560cfc5fa4077816a06d406780c700b619ec06d815102ba08dc0e783371b02375489d823b1b6e375c03b8dc5049a47740198d31035e0fb40cd8dd109d6263a03bc077050602f435e86c10f561e7437186cb226136de0679198847708ec11b433785b6054406d80b5036a475486e81b523aa054406d805b00f603cc8e191b10d8e1b340cd87ab0f161aa436186f723660cdc6db51b380b6478a19bc15101b606d419b8d2f239a46cc699423782ba054405a823723e2361c07991b1032e454a8f8c1b5046e47c40a880db050a42528f8c237016a07440ae815101b606d402d8d811b9603cc8e191f123621b2c698819703321e746a7872120ee482c6e2828124270c541a0423785b608da905c24f00b647741318dc71b6609ec01e828f00da480e8a1870ea3e302d46c0807b02ba054406d81b5018e016c0cd81df23ae1ba418a878b1b8a1ae4124824f0072023a8ebc0f300f647b40c2415d869e0574167834723ae0b848f89152a327031c0f581f12325454e05a81d122a637fc1dc83c31c06381c246852d0a21454e05a8d8701e601ec0e8815101b606d406780c300b6480c0a086c70f561acc371920b03c2147421e83ef0806454c69c520b8186031c0cc819b1aaa34e4027920588060292901c0cf019611ec288852d1c0e11fc9018e02a3e302d4167834705c2361c07981d102a2036c0da80cf0196016c0cb91f103c21b9c3ce86cb028211ec288852d1c0e11fc1e18e031bfe480e1ba83aaa3e319ec05a81af059e0d1c17081d1019e030c28e85112406381c2468e03077247c2901c51d019e030c1e191f1887a100c6ff51ed8dae1b543ce87ad0d961b940a091db83c211ec28e8510a3af0d3c0ae82cf068e08de16c8dca82bb0d3c0a880db016a06d402d815d046e360403d91c30d8e1b343d5878b0d521b0c8eb80bd23b636cc8f1c03d00d9)))) (q (q (ReplayFast.packedGroup 6 0x383a912c06b239e02d406780c703a200041418de509d637841f683771bb90b8e69d81b50d7a1b043d5879d0dc61b2c17181cf23b7425c6b6815123b64652171c6c10f3a1b2c35e87ab0dc634ec05a81b500b607441718d6f2447054485bc1df216e470a6b7c0cf018e35dc2758d731ade0fb2910cd3b019e031c1f683b906ee37fa0bec18102fa1ab40e78db70d5a00041ce806b239e188c316849f1b82487e1418d671bca120c2f08cb89b83088403581971a7645e405a91cf216206d402d80bd0d7a1b043d5879d0d521b2c171819b23c646542418d41222e20ec6e051e380b6349c0b2911723c6358a171c1b500b608ec6b0848305c51ab60cb8d3b22f236dc11080b500d6473c85881b500b6376c7078d9f050606640cd80bd1aaa34e435f911720ee1eb46dc824f0d261bfc3564dbb816a01ac8e790b1048209140f78dc30b4e36ea90ecdb7016a033c06391ef0ba60fb290dc3ef07d1485e6cd81991aa1477e0a68140a343359c6938d6320ee44ee0f7913aa32b016c0a881409a7702d403591cf216245e40da805b1b6e460405e86c10f3a1b2c35e87ab0dc634ec8f791a11bd2366c8ca91df232248263438de4a3bf01ac8e781970332354402791df1bb946866db8d3b23de02d403591cf216245e40da805b230202f435f87ad0dfe0c548d08241049e48228d0cdb71a7647bc18a80b500d6473c8589179036a016c8c080bd0d861e2c391839d0442030c06581eb239e46043158623046208bc2bd82cf0c1a46841a052099b6e34ec8f78315016a01ac8e790b122f206d402d9181017a1b0c3c58723073a088406180cb0c56188c1519209242b18342bd5209846a0a7c167834f068148160fa81f30b7e3f428f7c06b239e02d48f5c2af22ea36528f4cd3f1a8a13ac1f0c5a707c1477e06180c72409475e189830f1fa1464605a806b239e360c0da805b2321465603591cf1b3602d46c181b500b634cc0cd86871bca46466b381512386475c19a81dea3030a049044d3b80d6473c06780c707d20fe484683ef1a7637761dc8ddc9a7745e405a806b239e42c402d82810772362469d8039221e36828bccdb7073a01ac8e780b5036a016c20a84131a9a36546f480011c6242347078d45062a36c46bd819b220f05448eb4dfb87da37826c9c3bf1b2536de6db822085c7055c0a0423ba12e36aa110c06b019e08ec1718ded044202b2171c06b0476033c17190f11bfa0886110920d1bf60efc6f850d586623f426d7c281062a0044009818b07b2091a171c0b500d6473c858823b1bb20a040da805b05c602f22ecc3bf1bf50b8e360879d0d9602d411d8d85036a016c6ce8d6902a203cc16c813e847708ec03580cf0be215dc11085d91b5e0efc6d1423b8bb201ac0568d9f05c601ac8e780ad0bb202d46d88d7d1b360d9418a8bfb0b4e08ea171c06b0bb202b41a98d9e8477033c0638da5201a0fb46d1837704750b7e17182df1fa11cb68068e248d5b01ac8e78ddb016a42c406780c700b600f40f7801504860da42d391948bb30d6c356806b019e17b405683650e5a43548e79155016a42c40da805b0cf2441c2ec8d951bd2477c83a8bf517f609c484083d7211a38a22ecc0b500d6473c85881b500b61762883c0b500d6473c85881b500b6383c2ecc5d92101435606785ed051a441c86a8e0ea20f0a3452b828d019e17b405a806b239e43548ef472d80d6033c35685ed015a0d948e780b50e5a0d6c6298bfd18c608fc6c18ddb0306060419f8d671c3f05448d8472d80d6473c06786ad0bda02b48aa8365016a06d402d835b21620a4c5fe8c630bbe477c70746ad816a01ac8e790b1036a032c02d86790be61cb470f80ad0c1e0d948aa86ad049e09bc13881f7211a08c41178571059e353405e82930d820d5c3ce8d871ada1b2c86ec151238535368838e21081a38a2356c1650be602d403591cf216206d402d867b0d5a43746a68089035e45e4129918122a635b28c0c35720ea464414985df1b2945e605a806b239e06d402d8d831bb6359c0cd835701e6475c19f91b08d5b016c01e806d0d5a1e743878291217a09446ed4d4d80d6473c05a81b50186016c86e91791ac636e46bf8d2f1a9a36d418a91d6a2f301ac065862f0c4645ae0fb90f385da08ba86ec0cb2302370270fc72d016a01ac8e790b1036a033c02d85f1044215dc879824f22d609dc12981651c3e073c7178d4122f242343548e250f56483c713c6bd0179387e879916b04a6093c0358221019e17c42bb85f3016a473c85881b500b647a48bc8e1f21ba350c206908d1c4d47a6879916b04a609dc0358221019e17c42f980b5239e42c40da805b0d521ab43d5879d0d7a1c3c05e91f7217a103469c91afa11a38128bcc0c3018e016c1e2806d077e384401b91791a7945ae03580cf0be215dc11091cf22d543ce33c806b019e17c42bb872d0be602d48e790b1036a016c8d78271211a43cc6f28ddf1bc2073c206915520fd43ce33c806b239e46bc138908d019e17c42bb872d0be602d485881b500b609dc8f581cf21e647a41ab8d8b1b1a103414951eb80d6033c2f88577016a473c85881b500b63874712840d20fd47a613b867900d608848e791af04e2423406785f10aee17cc05a90b1036a016c1b290f306ae0c541498bf517f60f5c71383bf1c3146be827836521e60d5c50a50f380d6) (q (ReplayFast.packedGroup 6 0x1ac0be81cf216602d48e790b1036a016c67e8dc1017908866db873b039e01140be80b500d6473c85881b5019e016c69d82211aae40348bc918701e60c5460a818b0bbe1b5c6d8879d02a21b2c90091c29aaf368c6ad8d4c8443065c69d8db7019e01ac0be873b039e42cc0228221016a473c85881b50186016c05e86bf0f5a1b5437f873d20f2355c8068db501e6062c18a91531b3d36d66b68d731adf36bc1f04d579c060c546ab4d3b9b6e033c035817d0e76073c85991cf19fa36ea39dc04502fa02d403591cf216206d4067805b1b6e35bc85980010506366c6b390d702a21cec0c386d70daa1e743d686cb0dca42da39dc06b239e35bc6db80cf02fa42cc00082831b36359c0a882210d3234ec02280b52162030c063805b032e485c0cd8d33222e013c6da80a5007a0fbc03686a90f561cec2f083de9adf36dc035822102fa34ec02280b5239e42c40da805b017a1afc3d686d50e7a46840008d6f030e00440798d711ace40348f14d6f816a01ac8e790b1036a016c05e86bf0f5a1cf40228221239235bc80691db002203cc8f1c3e11ae5476e6b7900d0442472405a806b239e42c40da805b017a1b043ce86cb0d7e1eb439e804523c635846d2815707c2050423d91daa3c740340cb80b500d6473c85881b500b602f4360879d0d961afc3d6873d0d7a1eac35480450442066c8f1919508f6476c1f08d3f222e20ec6df51db819e032c1b483aa9adf065c0be8221016a01ac8e790b1036a368c6b8819b1add47260cb80b500d6473c85881b51b36359c0cd8d33222e20ec6da51a18d7e1eb439e86ff0daa42c40da91c90312061c00891a1062a380c707900d07c238128e4c1b50186031c0cb91a120f247247018d9f201a06640cd8e051aaa34e42d3804f07be0fbc05251c9862a355c60a900d06771a1c19d50799b62383c83c8315049e062c0078240a343376c8c8cde520ef1a1c6f44c17862a169c27584ed1b5e091412383dd19fe1a0c19892048d2f35dc2758d72808b05f403581b5019e305c0e78045216641dc89d819d201a48348c3831522f2441c34b51799af610446b9510780b6441a0cec1cf02fa02d403591cf216206d402d8da31ae20674079815123d944ee8e78ddf241a33f2859d0b305020a0c701920d1c1d42ce8e78ddb1bbe48348c05077808a305c0e7817d016a01ac8e790b1036a033c02d80bd0d7e1eb436a86ff033a40349068dc120ee061400780f3048e42cc6bd5077982e01146e086c10f3a1b2c35e87ab0dc6073c0da8183062a476a6e0c6c10f3a1b2c35e87ab0dc6073c03591cf1bb646446cd419d9ae2377c70180f3239101160ce8db7008a1a5e8f98db0808b01ac8e7817d19fa02ec0bf8181032e088405a90b1036a033c06180cb00b606640cd8045082244ac6b98d591a7e386488b90771b7e093c01e81ef04821c043ce86970d9600548ca836908f60eaa022c19b017605fc0c0906920f235141eb83cf049e099460182451b8601143808d798f3a1a5a67ec699082237a20cecc17039e01ac8e78d79033a0b7e8c09226833b305c0e78d790302065c0be8221016a01ac8e790b1036a030c063805b017a1af435f86c10f561eb43ce86e30daa1bfc39e86cb1b76355c806819d1b62425c6d28daf0b4e0f7412283ef011a093c0548d2c833b05fc0c08197039e05f411080b500d6473c85881b500b606740cc819b1b8205448ca91c308f6112c16785110a3a079c89d91790b3e16942d38e0519fa0b7a8bcd18d22a544ee1678d011c1e41a48c685a90b420b7a6e0cd471a4e445c8d04d57832e368c0cc819b1aae34f488b9077227636f26ddc0b500d6473c85881b500b602f4360879d0d96366c6b3815123fe470a6bcc19702fa088405a806b239e42c40da80cf241a368c6b88ddf1c06066c1408d6f9a7a445c41d8dbc982f05f411080b500d6473c85881b500b60b8c69d81d11b6e000414180bd0d7a1b043d5879d0dc61b2c60b8d6f1aee488c6d54d6f982e01ac8e7817d05c602d40e88db700020a0c1108d3b216206d42758d79201a36946b78d729af305f405a806b239e42c40da8da31ae235be0a8900e982f02d403591cf216208840be8d3b036a016c17181d11b6e000414180bd0d7e1eb437f8197030235bc60b8e1c9adf06040cb80b500d6473c858822102fa34ec0da805b05c607446db8001050602f435f87ad0dfe13ac6b7900d1b4a06640cd8d591a7e445c83b824f1b7535be27580cf1b4638646adc19b225534ee067919923f63874907872c982f36ac8068199033638946ad8d410b4e41dc12782448d5b380c704900d09d63812171c69909d637920bed21d1a7636dc03591cf02fa0b8c60a86ad039e376c70792210b4e3812356c17d05c630546db839d044202d4315862303a200042ed85d11826485460b42e382fa34ec0da805b0d5a0b8c0e79097220e35b2171d1791b6e02d403591cf216206d402d82e3244a02f2171c6ad05c603cc6b746ad9b6e05fc35681cf244a37020bec17d1a7645e46db80b500d6473c85881b500b648ac6bc80bd24520e74311862d093e074490f80009af3088405a806b239e42c40da80cf01861af435f87ab0f5a1b8c36a818701e635840b281e10a3a0efc220860d1af148ae0be8d3b22f236dc05a806b239e42c40da805b03060b8c05e92252453073c913cddb0506) (ReplayFast.packedGroup 6 0xb8489c47119c620a0c20a807b008a016c05e86c10f3a1b2c1a682cf1b5643746bb41838ac60dc2048c09103060f4e8068e1d07720f9470a41838122060c06d8daa85c7158c6104183830602447188e25082201ec0bd804500b60b8c70483d31bca0a0c1a682cf1b56059486290ef0d2d0f4e03d804500b602148428dd5049a0d3414381eb059e088c37c876b0d8a435c05e42e383060244718841100f6016c0e08289017a1afc3d686d50dfe1cf417191cf1bca169c18a8c17048e003c0c242e383060244718841100f6070402d8289017a1afc3d686ff1baa0b8c6f285a7062a07c412342e3812237540c18e31082201ec0e0805b051202f417183d28d6b168c7e843d3810a011402d824d1a7607ac20d83710ac63872171c0850d7e1eb434986bd0f561acc048807b00b64774124824d1a82093c0f580390443454c04783d302ff05fc00a40918306011438882e301221ad46ee80d50442437c0564ddd85c6060c38880910d6a383c141808723f6070c03d805b017a1af43d586b3220a02b46f68ddd044136ee1298dba8d6b070c03d8dfb01aa1a1c35a4dfb981e1a1c8fd828100b602f435e87ab0d6637f404386b51bbb094c20c8dbba436454a048c711008a0244348d0df1bb9024617181831b76383c1418711201a021c8fd81c300f6016c05e86bd0d821eac3ce86b3220a1a4484683e508320fa41f78dfb0ac602446cc46919c1e380c6e786911be144166078710a1bf021c1fd4dbb83061c4417181c300f60c543438dbb01aa1ad26ddcdd703e20a04806808723f6016c05e86bf0f5a1bfc1208c0f1bfa1a0412983771a8a0ff41f54c0f810e01141fdc41901d636ec1f642e38e2240340c191fb038601ec02286230c5a0fec7079105239e0b8c6ed834d0692437c167834f1ace127c6cd80f30906387c89c81810bc2303a882d1050e22021c8e451db8ba2175c8858181140d383e0008e0ea20b0fec388900d030647ec0e1807b00b637a46e28ddb050e437c88286f5050e01141a682cf229d377684690788d031a0471043fb8e22437c1fd91cf05c60f946ee50df810e011406980d502fa093401290de87f7060c19986950e2247ec0e1807b00b602f435e87ab0d661a1c1fd51c9849a00cc8d7c41907d9454e01c809287f7021c03d8de904920934127803303f20fac6e183ef07f600f40498d448e23060c2758e290e22378414191fb038601ec02d9153017a468e06d8da4a2a7060c27581c3008a016c360879d0d9646848a98e04a3431a1c7144711830613ac71491fb038601ec8d187112341468e06e80d51be6477469f51a180b60214842824d1ba2009401981eb050e0dc42ac83ad2245454e1a682cf23e21a5a883c2d71ba11c46064818309d638a48fd81c300f6011402d9085049a37440f58287017a1b043ce86f504460b3c1a6869705c238120c1c7110306021c8068425242138be043842507da009c6cbcd970bd9060e20f87111c4a060c03d80450bda181c3018df71a7638bc6f290d704ee03742f8855900b60efc70e920d1baa07c487d83710dea0f5c3ce8701048d435e0db8daaa0170a548059082a0f3037406a8d369bf7016c37a83b921f63732388c4eb038601ec022805b20f2107c2f685f10be6181c2ac8d3b1bf638146f08df30692037413b834f052a1c3c388879d0ed61bd436290fb017a3744209920d1c3142de8509020a0f313ac0c18045083e17b430386031a76435c6fd880b808a107c2f686071a7641e485b880b01a142de6f98679216d435e275869921870efc6f34d3b810a09340128d3aa16f020469f827104a620e283ccdf31bc20ccc33c80e51b4a0d946dbcd3f04e2368612990749b2f021c6db83e89a7719e40428249049a03440fc8d96830706040c18d3b1aee01146d08e09069a0d24167834f1c3e36aa6d0c3151b4237940128021049934ee20f80450bda34ec6fdc08707d20fb421b8dbb804e034269dcd3b09d6060c0c080450d2e36ec7024dc184a2413a6ddc34d06920b3c1a78e1f1b4934ee27583151a7600940108027019a09346fd4da1808a19e418a8de5010a092412681f9083e36826dbc43701a134ee27580450cf20c5469d82e3010a092412681f91ab6386420d8da18bda03443038d9781ca09d26adc085049a00cc21283ec9aaf17c46a5c55906e134ee18a8413073a13ac03d805b083e02d46f08d9b02fa021c1f480db00720fbc887827b1a9502d620f862b0c460214842806b8bda17c43018580808b033c05a804501ba03540358d851a5242348cc91ee90bb17b490686071be11cee71884831af51ad68468d448443382469c84eb235d05f66f28d3309d61ad2035c04501aa036c03591cf1b3634b48468da502fa36c42d382210666430c11d4221808a036c06a8d2d211a369403591cf1b3605f46d885a71b3e088418a836d182a36841e984031805088602280db01aa34b48468da500d6473c6cd817d1b62169c05880b52162032c31786231b3e0c546b080f3044245ac6cb422180b600f40f791a3048d05f602280db019e21742f6404580d602d4067817d008a362c806920d23dd06766bd8e0f01e60c540c54045808a05f405a806b239e42c40da80cf00b61cec0e790b31b6e08840ce900d1a76355c36a87ad0d7e02f48bc9187062a305488385df1b61355e0c3818901e60c546b64d3b819e))) (q (ReplayFast.packedGroup 6 0x46648b69233808a418a8b6c09102fe07d4022851b0a2e4664913851d08f601ec0348dcb1c0637b49148d9f201a34ec8b68167036e38146b68ddb245e0f5c07981f1232a1b1c36687ab0f161b8c38181e10302091a918c695245f489c048804503ea146c23d817f00f6016c701848d1ada381c07981bf02b248b605e90d1028148ae1df8e0c80d718ac311806aa45314b47035227873a024402281f5244548960bd9128a447145c28d906d8c4618b48ad4369808a145c836836906de0914910c08707d9487e85080d0a0db1054022851b08f6145c02d83a1077a158c8364c238be6175c611521d956a176c55c521b8b0a158c55985d1156947de61185d71849308e8858c2285c709f41438dc682ff0244022862f0c460ccc0bf80d301b6037406a8d9d19e20c54696808105c61074711912b1b4a368c6cc806723ee0bcc6b08db1242b0b84907c5a7173d0b8e0bf80db01aa34b404080dd1b3a33c418a80d3008a07d4711908d05c5388e03280d085c70e743158623079e16146d28db11b32169c1714cf19b36477469643cf8c56188c90a41f38daa1bfc39e81f282ff0244022817f062a0f3c1e68087201a108c1f4851719e2388c86f920f2436177c8344e2381220f3c709c08708460fb41bb804510f2145a678c091008a0f3c2118517010e0fb41bb83e907de40340bf8281038201ec02d80bd0d7a1eac35988791c2200fc86f8df12256094c0494879877a0ee42968e12879f05fc18a81c1012201ec022805b19e2102c28d851708f614746ab83cf1c32019c2468d731c4603cc0ac81410d8e1b2c3d5879d0dc61b5c0c28da503ce066c1ab8d3f1be602046df43cf812205fc67880450816145c18a83cf07ae300c43c887b086a034290dc3331be2368c1b2921186ae2fea907c4330bd947de31586230bda17c46df92109aaf01142058517081a0912678c17f05020704048807b008a016c05e86bf0d821eb43ce86d50dfe1cf43658cf11aae07cc70c84271ae6146c079847b091a05040ac8e229aaf33c40bf828100f6070402d80bd0d821e7436586bd0f561c341998091008a33dc28d847b242e47dc6e98d57182e35ca8fbc5ed0be2483c2b691f6a42f011467b851b08f6016c7108d7b091a03cc0a081591c59483e145885c9aaf02440228cf70a2e146c23d817f050201ec0e0805b017a1b043ce86f50d961afc3d686ff062a0ccc6e981f1048e0f5460b8d7b1aae352c2f3843306ca2fbc19e90829a97016c6a54c17838201ec60b4d5799ee0ccc022862f0c46355c71080671b7e0bcc6bd82e110b5355e02d8d5699ef109c2158e2099e305fc140807b0382016c05e86bf0f5a1cf437f86d50122011490781f303ea145c122c3bd0a5a388a0fac41d012107ce18a8281038201ec2768daf0b4e0f74123887b048a0fbc2df800f03de07d40f9824f0d0606140cb8331011a3f446788cf700a202aa679d12319e5483e0bf8315241e202c71452158bda17c4908c6050b01483e0bf828100f6070402d80bd0d821e7439886bf0f5a1bfc36a80911b5e47b2900c52d077a38b28f6c04500b6107428d851708f60e841de85590be214b4716417f812205fc211808707da00cc1268dbd88460f346de869882ff0704048804521ae47b40bf84151a9a104467e8067010a42148bc913d05c236948ea8dbf1be505fe8f682890382024403d804500b602f4360879d0d9605fc8e78dfb1bbe109c6b3851b01e611ec246814102b2378a6fdd1cf083a36f60228517077a37ea0bfd1ed0512070404891ef02fe480404881c100f636f26e9c04500b6373c2138d650a3603cc23d848d028205646e94dbd8512016c6de80bca40b016c8f28df51ad205640a24dbd810a0114124824d049e07ac0fc8dbd084e34ea6dec6bd0f561bac6de803d041d4806144807b0382016c05e86c10f3a1bd41ce92011ba2448c11482e11ae5480603d805b017a0dbc9008dcca0db14b46e94dcd810a1afc3d686930d7a1eac37586a900f6016c124824d049e007401781eb03f236cc01e801500da08340788149057a0ef41dc8d4f1ba641b46e65201810a016c2b1824d044307ac1b8417f810a01ec02d80bd012201148e691dd04920934127802503d605fc6df82211c3136fe2138d2f81d60342110c6bf0f5a1a4c35e87ab0d6601ec02d8dbd1a7a00f4110417f80f6016c05e86bf0f5a1a4c35e87ab0d6634bc01e81831ba234c41b7817e8307016c0c14d2f8d7e1eb434986bd0f561acc03d805b1b7e34bc1b7803902ff05fc04751ef851201ec0e0805b017a1b043ce8731008a37846e292011bbe109c8f78d66a403011402d836f0ac60e8423d91ff883a146a8f6c09121ae0ccc31786231bd238a404290851bae47b41eb82f31af6463407982e11b622e7c0c08e1ea3db37a404290851bae0ccc34a81c100f601148f68e21084e35ec8f7c51b01e60b8423d9138a3db01141de8e2d23c710742968516a2ff1b043ce86f51bd202148428dd706661a5402d917f03da088c1708d7aa1af10ac86b91cf218748342f88ddf0ada430a86bc0450856146c0e08c2121de435c882848d1a7637146f18d67239305648a9c2e1212944166ee80b51bbd37761ce840d1bb943be13d82851b8d435e0228c211c2b10ac28d847b038201ec69d8dc5182e359a6fdc52d1bc5377605a8de0984310ac8cc4c1781e6) (q (ReplayFast.packedGroup 6 0x1af43d5870d083e016c84190fb059e15642af85e70be6180c14a82371c1902d61ce841f016a0efc86c8de699b707ac1278d009163106c69d90c11bb116860568dc71bfa18ac311839d0ac61614551416782ce01dc919416780ee024403d805b1bda07042d08dfd051202f435f86c10f5a1e7436a86ff0e7a1b2c0b38df1218e22c48e78d6f1bb122c620d8ded0382371c66d88b08bb334ec6ec416780ee37b40e0807b00b616846fe8289017a1b043ce87310d7e1eb439e80450bb2473c0b383bd07a6478c6fa45d99bfa22c420e83688b4301dc20f85a110ba17b430185d88b4301dc20f8ded038233ec048807b008a016c8778dc7017a1afc36087ad0f3a1b5437f86cb1bc637c48638d3b19b637648e885a11bed378e03b8ded0382024403d839d016a47440c580f31ad135c618a82e1173134be19c82949a0301ec02d80bd0d821e7437a9081067a088a66dc0450a3611ec2469204916337b46fe86871bed16a66fb84831ad10b8e66d85db19b1059e6f686871bf903d634a82e320b501de04880450516059c03291cf01ea102c2d4913b10ba01dc70780eb01a2177c45b4077a3f602440228077062a36bc4398dbe8b53102c1ce90df2332353207ad22502ce473c032828b012205ec022867b01ea16a41a4834d069e0b3c458885d0002340407590df01a2020445b81af0b4e1fdc6d2819b1a7d34060228d9b1ace03ac0a880f301a246c4040819b1a6522c603d805b01ee1a1414180bd0d821e74365841b1ae116a607a8167239e0194145809100f6011402d8cb910ba42cc05e86c10f3a1b2c4588de30b523402458ce0f01d6437c4584d01862e37a265cc41d083e1a143888c218d0e01da388c41b1c051a1620f841b1c4103de20d8dde81eb059c8e78091008a0e7407a834d059e32e461080010d0a03dc9118710997303d40b38045069a0b3c8e78091083e000434280f7083a1c422f0c5e1017903de1ce86230c5a140c24f80f68d0b059c02291cf012201ec02d8d6721be0a0c6b980bd1c22178691c86be81ef01ec07984831972178489c40f582ce473c048807b008a016c07a919905be02f435f86c10f5a1e7439e873101ee1a141e9851721be37ec122836f1c2247b2342c07b00b6059c8e780f523320b7c05e80650122011470e85a9862a21cc69740f582ce473c03d805b01ea107c16f80bd0d7e1eb439e841f02ce473c20e83d281eb059c8e7809100f6011402d841f05be02f435f87ad0e7a03d407bcddb1c1e437c7088e0481eb01ec02d80bd0d7e1eb437f86d50122387418a8c150772062c0c486870d0a385c00780f701ea34041f2824123420cc42dc85a91fa13876343917e9c37168c2ce8fd09bc7473c0328091008a01dc28d921721be378c18a8c1510e6169c6df8e189bc711ec02d8ddf091a359c6f180f302b2050203bce1d1bca38c4806831500ee38921e9c09100f638c46f283d31c2238926b8cd7121ba368a708c36f07c11c463888de499a333442848cb89ba707040e18e0882cf011431786232462059a610c045069217b440d90b69167066c4c74561a19e02f219dc27f2105059e0b380eb0122011419d91991c1e15847018067201a22c670280d110f302148fa88b68ac3383c6e5862b0c460e742b18585116222cc068433b82ce372c048862b0c46106c20f8e030b0a383c2b18cd70ba23364306922a82cf0244022862f0c46070419d840b0ac2146c28b8c210a3a21e46d7900d091a0bcc8bc823702ce44f417085df17bd059e03492171c5a1b1c0b38db10f5648da6d7c40b008a145c6a683e50a5a38441e18e1a90f3102c0228517073a3534396c3e510f115862b091fb1c621054208872d20c5158620591988677070403d805b067610746108695017a1b043ce87310d9615841b48dd3067610740e0807b00b601140488c210d2a02f435e87ab0dc6145c28e851b08f601a43178623182e14b41798d611aea08dc0f34561808a145c900921687b70a64124433ba1aa466487e81c100f6016c86a91990d2a02f40488561073a40341ed8daf062a0cec60a4daf80ce01143438de501d648ba1edc1c100f6016c05e86bf0f5a1cf437f86d5012245fc83480eb062a07c46d783db10e6062412083ef011a065c12780a91a89158634a8091008a18ac311858520c615842b188b119ae304c18a86870ba237949138cd88ac31afc3d686ff0daa0704048807b1c6234048bf831503e230540c4818b0482304c34280f701ea0cc42dc85611fa1435620f869521aa106c83150d58c56188c1ce858521aa43f66ea86871bad43560e0807b00b602f4360879d0dea032404890d50ac6304c18a833f0d0e379487e822aa1ab070403d805b017a1afc3d686ff0daa02447188d0122fe10648d083150b4307c460a8189031609042d085a90d0a03dc07a90d4a4731eb439e522f810a03421f4c08707d1489e042824922db0a6c06850639c3a1a1c71041f59b8a4774698417f9a7247746ed4091808a02440bf81f501a6036c06a8d9f1a5a020420e921e83eb011491c9063247245b48e7922703ea05fc7018ded201a48348aa9187245d48e68b68091008a07d428b817b00d219ec29680eb1aea05dc71180810fae06bc0c087caa46f1b8c0f3516da2da48d6022862f0c4648c6177834ca2db45b42e6922702fe380c918900d230d45b60fa817f1c1e) (ReplayFast.packedGroup 6 0x93407b85a721be106c70c46bb8836362a0c1c04521be004404883110d2a032415780450306065401780ed01f2093405a80db232236c42d38da48307102c0648011055e36546c08d8d22ea01fc8ee824d1a5207ac06a8182816b102c00882af00b602d403e80bd0d821e7436586990b4e37446b985d91ab11a6602d8d7b1aba17646eb40b58816032402d8069016a37146b3807f05c202f4868914a8d0307146bd8d730bbb169c6b345d985c245222d0cde90ac637121f0c48323bd0f7e1428dc487a7020c8518195004603e406880e303650c4620f9198833b00440228d871bb6020c87a40b5802201146c690f51bc102460e281c91aed004602280910022034c06e80b5033a41e4040908d23460c4400085a1116237c2188c41f243d067605a801101aa036c05980af01a6024403d804500b6437c1a68da51a5a0b3c04091dd214203446cd841b083e368c0008e110e7e1e7436591f11ac102d61888091002203540ce80b51a72383c84690c11c0902d604880b50623004406e80db1b3a004406a80db19e10676022841f2332004406e85d91bda0c5404880d320f2020443880d0816b0c5452e407780b6402a008c0772466004403b8091016a06740788311062a30542ef83651b620f461ab8bf4862300440ce91fb230e383c704900d082a36ba0cec0b50022102c022819d00ca483471783111c0610347024311881617b40228e2f01220c544058c1510e60f4406884371801067605a8011017202ec205804500b601a40ce83110d76372c7048e030a36367c246847b1ada35d407991950d8e1b343d5878b0d521bdc03690fb007e15643404311812201dc0c5419d833a02d4008840b008a103420983111c123814396851686230044209840d00ee024418a83111c26355a188c2390cf2389484682711a82094c574419d8022102c03b8045033a2174717840d1be5067603b8ded0122062e317862306ca0bcc0aec23702b902d60088077012218bc31180b523f603c40c48415082233f404290850bba36bc1b291f3201a0bcc702835702b9062631786231c1e37a4042908506ca36c40b3c35705d60572078d0f11bf902d60088077008a004c6ed80b50d320f3420790d71bc902d62098ddd1b7a3792009c40b1a75004603b923302ce01dc048807b00b633ec05a91cf22aa02f435f87ad0daa1bfc39e819d06220f4c0788e0f1c06403470288790b4e0f841ef801100260fbc0c38243032e093c1298d3901ca02a2078ccb922aa33ec03d831510e6062c0c4800f01e203cc0cb8241049e094c128912b1b6a304a1e9c311033a33ec03d805b02ce01dc05a91cf22aa02f435f87ad0e7a1af43d586b301220f4c7078e111c0a021c84684191b7634e21e9c311033a33ec03d805b02ce01dc05a91cf22aa02f4360879d0e621afc3d6873d0dfe1b540488045062a3054439818b0312004400780f1032e0904127825304a21c4460986870bb60f4c1d0847b0a35304e6ae8d451b860154680471181220c54439807b018a107420c83d323d21a1c0518d5d00aa370a188c19d19f601ec02d816700ee02d48e79155017a1af43d5870d01220c446f4431780ca4692188cddb22aa0d841a98c510ba20a520ceccfb00f6016c0b38077016a473c8aa80bd0d7e1eb437f86d5033a0c4420f85f1241a15b4843431180ca024403d8045062a21cc0c5800f0482094c20f85f101a215b40728d43241a0efc69e419da39e107c86140b599f6059c048807b00b602d434a80bd0d7a1afc36087ab0f5a1e7438686d50dfe1cf437a8311062e06747018dcb1c1e403470290fb07c215641b686819fce37fa0cec091047232e434a8cfb00f60c5460a818b001e0904129912b033a44fc6eb419d99f601ec048805b21f6304c0ce4317862201dc02283170e22379a18bc31100ee011418b8dcf1b8a106c69d431799f602d434a83170d01304e2ed85d71a5e3052340c311016a02446f48699079a47bc6104317810a336c0b3431199f601ec02d80b50d2a02f4360879d0dea1afc3d686ff0daa059c1ce83170d020c546e583111c1d1a06311862b0b0a024403d8c1510e6062c0c48c13001e03c40cb85db04823574340824f04a6015c6a28d0181ca028a18bc623016a18ac1ce85850d2a33ec0b3809100f6016c18b8dcb1bb6383c042856319ae0dc40f585d106d3092c127907e862f02d467d807b00b61a5405e86c10f3a1cc418b8dd71b8a34041b486871ba9340620c8dcd06de374218bc09100ee02d4311862b073a161467d807b00b61a5405e86c10f3a1bd402283171a760e746f4914f0ac60cfc6094317816a33ec03d805b0d2a02f435f87ad0e7a059c064841d062e336e1268cdb04910c5e6f4831707a502d667d807700f602d420f8de3243234047018dcb03e2352c2f38fe70c0637fc1e28e0c9a0301ec02d80bd0d7e1eb437f86d5083e059c048831510e6062c0c4800f032e0904127825304a234046fdc05b017a1b043ce86f50d7a1eac38690831a960cf48c54de3883e01dc0228de31bcf34ec6ed4de399f6059c048807b00b618bc311827b017a1af43d5870d1ade17cc14a82eb046d35be20f85ec99f707040db8d9e816b02d403b921902ce024403d805b017a1afc3d686d50dfe33ec6e5831510e6062c0c4800f032e0904127825304a2340669891191b6533ee360879d0dea))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac1a682cf06920d3c3428283062200020c1c0110306360c13b83111b0903c60358093008a0d2411b8367010601140ca80ed005e428c0cb806b069a0b3c1a4834f239e019402d83d322f61a14062840b00fa429405e80f11ac108de0358093008a0d3416791cf002236340c190b11abe0c446c290e9081610349068d8a838b0bbc8c1414d81b600446be40f7810601140ca80ed005e428c0cb806b00b60d241a6824d069e0b3c8bd868500fa02f435e86c10f561e7437186cb03be04fc6b040b5a46601aa049d23500d70044022806b1b0e020c0ca80310d7600440358d6d1b0e020c022819501f235540a680ed004600bc07b885d055e01fc0498dcb239e376c36a85a71c1e071405a805b01e202f20e2c40b081a4834701409380d635b404980b58372367a049c0f700d637b40088d6d1b0e020c022819501f235540a6885d224a1aa43d586c70d7a09e403f80ed00b602f40a0840b081e11ec28d8e0880d701ac80680870022011404980b51b15062603284251b2d024e0438045012602d60ca8031235d024e00884190ba64882048d00d00220114212922100620ddc82b8d890772362a035c011055e01ac04991cf0d0201ac04991cf0306020c022819501f203b401780f710ba004415791810122016c05a90691ae635646f0814d00fa42fc03280f180b61b043ce86cb0e7e04fa05ac06b0126473c0c18083008a065407c80ed005e03dc42e8011055e06748c0805b00d201fc2d480b5017a102c6a6840f08220f5c6ae8e31029a146c24683651b6205c41ab893e816b004415791cf0b52019402d80690d821e7436580b50b4e1cfc8a540b58d7a1eac354805b1aba00ec11b409390f203dc0358695038a020c022819501f22174458806b0d2a03dc04881c5010621740228195005e03b407c80b50c5e188c1798011055e091411c809301e210441eb81888127461403f8083008a065407c80ed10ba016c05e86bd0d821eac3ce86a90d961a641b48093240e35946a78237829a01b2049c07f00b602f4360879d0dea1af43d5870d0d66093c00882af052242042e7823706e208a41ea800703da0b840498d6304c6349a1b4c05b1ad2354c2ec8dc6848b020c022819501f203b401880230e5a1cc20e2c0111b2a060c6c28d8d1b0201fc208880b01ba021400882af00b602f4360879d0dea357c17085610446173c0f58368812301ac07b8011055e02448e7885d0d02060c0229181073a35340e283e1048a107428b43e1810601140ca80ed23020044157805b00fe16a405e86c10f3a1b2c20e851b08f645ec0a041c58306020c022819501f203b41ce8d4d00220abc02d81c500fe02f4360879d0d9616a41f085a70e76477c6ae43e180b635441f08de48b5317746bd41c580b637846b98d591c4a01f40a68483245906766f98dd90b4e37f2048c87901ee01ac34a8091010601140ca80f901da00bc311885d073a18b405a819d0a36456c28b419d80d61a5407b8091010621740228195005e03b407c80b5073a353402d86ff017a1b043ce86cb10e201ac07b869501221bfc0418045032a03b442e839d1a9a06740e29185049e16a237fc62d0c460e7424f862b0b0a01fc7148d731c4a448c24188a68b530e74311862b0b0a016c388908120fe158c88583350ac107166f991e51ad216a403f9138833b0244041885d008a065401780ed01f202d41ce8d4d00b606748c886ff00fa33ca05ac24d016902461ce8d4d002236546c68d811016158c03f80111b0a037402d82d70ac101ae0088045083e01ac0488065241a362c04190a3032a034407c81c4812303dc20f806b0122020c02290a3032a008c07c8c0098270b840a34c01808a03440e2c67b180102468778011008a36146c68d8b1b020374048851b091a357c6c781c52391024600880451a76360c0f8807f1b0a03740488d9118ba37ea035c41f008a19ec03580832146065401180f901a2300607281b2916337446b98d5905c2053484a4879838a06ec6b0485d81b603746ce419d86de103403f90ef010601140ca80f901da016c05e86bd0d7e1b043d587ad0f3a1aa434986cb0dea067442e88719aca353c89b91de90bb020c022819501f203b402d81f1002a00ec6a382e1210506760418045032a03e46a88d67033a3712035c41f002201ac2f8856d1b25202e0dd8d7c80d70e74035473f859e08ba36ad21922aa37620cec14d224903de00882af008a0c4407b8d871c1e020c0ca8031033a169c35dd1af1c0906760ce80f781ee004402286d50d76021c80683ed1b1600c40ca46bb8daa0c4407b804507a61aea398c05b1af637a46eb8e21038a0b840f886990d9a1e2c37b822b0ab20eb2396c083008a065407c80ed00220abc02d807f0822169c6e28d511ace0534170813f0d9a1e2c36180bd01b6366a37fc091010601140ca80f901da016c6f48e310d3201f48fd86cd0f161b0c37f80bc8d7700440228d8b1b2a060c03380851b7e1aea36ac0f7008a1b5428d8517073a41b236ac31101ee01141e986d48e23020c022819501da02446bd873b1bae0b8489c86ff81b636c236ac0111b2a1aee3438d9087a719ec1e94183802247aa07bc0f7019a0c448e78183019201140ca802f0c5e188c87946859ace387c6cd418380220abc0228d9521be45d207bc011083a0324157804503061a1435d8195005e) (q (ReplayFast.packedGroup 6 0x7940f38199033605246a78d31009e01c20c5c01506ca107c877805f02fa145c28d851d08f608f407283d1062a062c1e9804709390f4e0088d0b18be0d5c5fd8bf507ae305c683418b802a017c0be90ef06ca107c28d85170a3a08f41e883150a5a36746fa818b06aa107c5fd83d517de100c2198def0bce0f041da86f087a3107c28b851d06ca43bc6ec8d9b06ae037c0c583d117f60f5c70a43d1838201ec317862303020794374878b0d8602f41eb82f30e5108f623d805f038201ec33d867904e206bc1e8831503e20f4c1ec83df1a5a094c06c8aef04820f5c11e43df862a0f641ab80df20ea2fec12983d7182e349a1edc0111a16368468143d3862a367469b819b06aa27421e8c1c100f637646998d9b033603641ab81e513ce278c37483d71b4d05fe36180bc82fb017c00a836521de070403d83d102fa0c541e9818b09d636ac1ab80df17f60f5c05e86c30f161c8c0bf43d3812237da0bec08902fa062a1e8c67b0cf209c40d783d1062a0f4c1ec84eb1b5636846a043d997ea2ba41ab82531a590f4e6ce8d371bee066c27589d687a337646998d9b1bca066c1ab84eb13c50f3e0088d111a26342c8b9831507a108ee0488dd482ff0b5c909409189d6062a022c4d300e1005602280c7002a0c448f5824d003a00447f28d08802b011406380110122345400a823b1bb5005604883111c1e01146e58e050022345400a839d0186032c31786230b4e0bcc6b6817f212e429c33d8d39035e066c1b9c2db139905fe6b686ad05b62f7a048c045018e004431786230622024468d8dd105e635cc170817f1bc208ee1e9824c82ff38a43158623062a2e7c2e885db17420dcc5ce409186221a5402280c70cf618bc31182f3012247348ee824d035e0f4c03d80111a1e341c6918d0b1a1a340c02f82e1082201040cd80d7139a443c1ea89c6812318bc31182f3062202440bf80471fe105fe317862305e619ec0d7817f062a08ec2d3918d06c62fea11dcdd71b6235146bd82e103eb066c4e0417f9bd233e46e28d331ace366c170819b138e270404989cc80d7030c0658011214e344200ac07b008a06d406790ff079e353434a806b1c0a372c7078e0323260dbc2b18d6d01e607d42d38ddb02fe47346dc8041002a1a4c3d686bf0e5e02f487b80d7047507d66b6862f0c460bcc6e580cf079e383c70185630c561614896406b8c46011406783cf0c561614063862f00d63744714912307b101ae02280cf079e188c315858521fe01ec06180cb018e19ec31782f307b60f7c11c91cd23ba092412681af049e07ac1f083ed1b9e35946cc81f51b660dbc079819b0082035c00a806b011d0fb600882e120be341a1f0c01107c2417c68743e1a0be004468c8d031a16158c0cd89ca87bf417c04843db8022417c69143d985e635cc1708b9d17ce0c5419c85d11bc22ebc1ed8be8848b0c5490740918022344418a8090808b0114042824d004a007400882451fde34521e9c0e701690da6075841b01a109160228085049a0094188824501ce022a187c313061e1a0c7e84245830608de0758189883a03420c1c0111a4605363438d1e816b0094045c01d00e501ae6bc86b6808b011467d880b1b0d011685880110c5e188c179831123d602d403580451a2a38146e58e0f1ada039c2d382db011503de0088d15073a019c35680730092011c8848d4913fd022e0088d1500ce2e7c5ef8181139a442403940458c5e188c1798045062a022c6e88d731c52017c0f880f305c22e7c34385db1c4a08ac213851b0df211ec3b586cf028d022e317862305e601141ce83150122039c04582d701ed022e18a885910b62e645cf83d709d616a42d383d901e6375c7188cf703e2146c23d8c17028e1b34365878b0f3a1a6c38186d7002a09040c280370116093c0cb80a31a8901ae05a83110c5e188c179862b0b0a01ac7028dcb1c06383c6b685630b4e44b2035c623062218ac2c280b523d618bc179831500d637446b98e2922460b845ce406b816a0c448f583150c5e188c179806b0122107407380630c4618b428b851b0936134c0388049008e44241b18d4913820cf44e840f785b23592048c0111a1e341c90a8d2280d70244031806a816b0c448f5862f0c460bcc02280111a22376c6f08dc51ace37a403180e705c2104405a9209084e146c23d8c171b36035c8538d32816b37a467c862b0c46377c2c285a1173a2f745f3809386260c3c27686831c350246317862305e600446878d071a2a45cc6b8406b81ce417a022c045050209fc6e5404587be376a008c04500d602441a4834d069e0b3c00880b5225203dc21183d2802301ac022834906ce05340358093008a0d341678349069e473c1e9801101ee10ac000414da2520242008c09100220abc8af85a722c103de0418045032a03b48518197012203dc70f81c71b5503de6b081bd1aed03c62f98d6e812301ac02280f101ee02440a681890159053602290df01e103de0228690812303c40438045181e02440ca803107da102c21280f501ed02460788c0f201a01ac008805b0c56188c6c08d8b1b0a09e404880010b0a10542b1907d104242d2078c06b00220abc0228093239e0d241a6834f059e03c48d1814d0106428c0ca885d032e03b418886850b4e0002078c06b012601141a491cf01e20d9c0c18083008a065407690a3032e) (ReplayFast.packedGroup 6 0x27641ea89d281ef37646cd91051bbe037c03087208123473c0088d111a26342c1e7823b062a07ac1ab842b002a2fec5fa85ed1a320f543018bef1a42100c1db8d168117004c03280110c56188c0488311011603dc68a408b862202440098065002218ac311808b1a3603de0ae80f70c1a15ec11880bd803a3f92045c013239e42c40488311017a01940ae80e70116059e30680f682bb1074073867b0cf201cc00c801f008e01346df8fdd0812143c21e408b80ca18ac311857b011608c207bc0e706c60a9205ec1c1239e0b7c008862b0cf2348c6888d0b0822169c18a8c1510ee07cc3d686bf0e5e1e2405e80d301ae340c68380f71a3205742f9860d0bc615647f3854e82bb00448e78d11062a169c6128c230ae218ac33c82a304ca154207bc41100220dbc07b85f30c1a178c2ad8d2081ef21dc0088c250bae0e8423f8feb0a5a3472048c013239e42c403280111ba6024468a8e051bb6367c70480e7081e13ac1888e0f05be169c45a80f71c06384439e87ad0d7e02f406b90a71a7102460488e2506224682048c013239e0c441b1815d1b56379418a83550121057683b83150d0e02441aa8db081e3103c2088e30802b10a490640138026360402f8d8d00fe00546c390ef1b0a0abc1b28d7d03760d5c06f80f123d636540428411017a1af43d5870d210242f412785cf0442092a078cd871b020abc317862301e20f5c0b340f180fe03c406f81bb00be0d5c149824f02ba423c6c1415d80223424031825322ae34a20aac55920f901c60268fde8027004c6e580151bda09e402f8e0500f6367c0db80df00e2461c05e86bd0f561b8c386815506b60a542f98feb0a3a48a40b481e682ab367c0db807b1bda037c6e5805f04f2461c05e86bd0f561c3470783651c0a004468a8e0909d603a48728db903da0d6c1b882950b9e3142038cded1b3e037c0db83651b9609e402f835b02aa3824215807103e2464c6f3407180223454074842b01be09e402f91c7008a17cc038415580f6103c275908111062fd4628824f047e09246ed407181be06dc0088d150a2e146c28e922908f635b4079815502821b1c3d586e30e1a078414881970336093c8868d38808b10ac2f640138026005487781c100f618bc3118365008a031c0388dd11be638a46d2805f06ae037c1798d73231e0b845ca83150bbe17446f091fd052501c602280c3018e00541b280130c5e188c1798183049209340388d9919ea36746d88d6105c20d4c0ce4071849e18bc31182f302ba43bc0e0807b00e20d5c06f918f07ae08f40fa8d6500ba1744149423d9bae07d602f9080833b05742768247231d060e317862305e60d948778183033a36646cd8db11ac20b84122419d82ba13b40e0807b06ae037c8c783d70b52017405e86c30f161c8c0ce85a70b46167467c8dc505c2305c5ca864b23ad06760e08dd71bd20b849094183833a47448f0409197ea2fec275806b8b4e38c2022c015002643bc0e0807b002201ac68d8dd11be638a46d2805f06ae037c02291a11c4a05f404480910a2e060c374878b0d86456405e409188160902022cdf31b4a0d5c0088d1b00c60d946f0818b062a020402380e103120112035c01506ca004c03581f5012205f411e83531b6233d46cc862f0c460bcc6b0815d231e0b8427682478b4616741878b94847b43bc0e0807b00220d5c06f823d1bae343c89e841d0a2e060c374878b0d8602f402e8d64847b037c1ab81c100f608f4208824180be0214124824f210108f602f80df06ae07040088d23083a145c28d847b03061b9c3ce86cb1af603cc60941838a3a0384023806321f2079a048c0150026024485d818281230d9433d81af047a02446d5423d86ae08f40488cff1a82024e0cd89e313a2024c4f3423d9c623514275819b13c507d60088d1300c6455c0bec0850cf242ac124406b802a0d94009806b03d642ec00a801306ca01ac33d867904e206bc0fa824702fa00541b290ef083a145c28d851d047907d633c82711bd233e46cd8d3306ae066c4f189a113a2279c27685b906460c4c34186b483d700446918d111a16169c18a921082fb00540be406b8c5e188c0ce91d117f60bcc8c64013802a01ac042824d03d6009400e8013018601c403980111a1e342c62f805f06ae471a038c025003a004486440138cf20214124824d03f209d4012824f002643bc0e0807b03ea01c40088d0f1a16317c02f8357210107d60088d1300e303848b7406b802a01c403580111a36030c06583651b4a429c0c5406b80e2030c06580150c5e188c1b282f303ea01ac18a90a70022343c6898d0b1a0e0d5c1708b9483eb00541b2862f0c4601c406785f105e605742ac90ef038201ec33d867904e206bc1e8831503ea0904123cd991b4234c2120c05f21f607c402f86f90dea1dac3ce86c50e02091c12083d704a6458c05e41f58c5e188c1798dc71b3a47940fa8d3687a343bc6ec8dc51b36359c02f835701be0b8434e423b8cf209c40088d1107b6344a0bec17d047501c600a862f0c4601c46f98de1062a0bac1b0910706a62e520f2c58b203501165fa80111a36018c33d8e250a16141c5f98bf7008a14c20c5cde11be619e46db4071883e005487781c100f600441b2818b1a1e37146e38d9900c603a418a835701be21a45fd8bf507ae13ac05e8dd50d7a145c3d5851d0dc6))) (q (ReplayFast.packedGroup 6 0x11c2397c6250cd91cb621483ac8e570ac4163472989fe071219bc0eb066d1c9e16d813e8e4b006424e472380921272390c60b0cfd035606a803900d91c7e27d867e8e2f073c11b47138b863f5a388c1cf1ff51c36099813b01f60b1a384c5c30cfd1c0e02c839a8dcb448437246ef8dde0c62380c37507551bfe16d83df213208a237cc2db07bd1bd627d84728de3106c21e46098c1219fa377d1350f5d1bb6167913886770b6c19d909907bd0d161a783448dd3039420180a68dc70584036437b86f60de431b426b84d619fa370c06d21260f7a36fd11b0d111b7621586d78d06148236ac44907161162178c04b0d410ba6174862905e1070e0e1900e86e3017c1b8456180be1582369c0d7221d1b3602b8ff48d970124350407784f201da363c1b910751b1603e91c08d8709ec85e46c180c2454235fc40f21ed05760dc815c80e7019c039436980ce0da235ec1b923291aee0dc91d48d6f09fc88946b3802245ca121c0111fd101b602d806c830b01ec0c2422380be088a047c07d048501e603c808e87bb01fc1ee43a180c20e82113c05f044d08ae02f822a844b017c112422980be08a20a3c05d028d050602e8140828701740a1414580ba051209fc05d027d0b0e31e82c288bf18ec22f445d8c76117222dc63b08b5116631d84588d5b1e943cc469d8f4a1d6a1f6c7b307d91a6e3d987448d331ecc38446978f661b7234ac7ab1c4d1a4e395871e8d231cac38946858e561b82341c7770ee91a063bb87688cef1ddc3af46218eee1d4a2f3c7770e91178e3bb86de8bbf1e4c3c245dd8f261df22ecc7930e8d174e3c9873887c31efc1f045a98f7e1dfa2d1c7bf0ef116863b586ee8b3b1e2c38b451f8f5a1bb2276c7bb0ced10ae3dc867687db1ec433b43eb8f6e19da1f3c79b0c410f863cb8620833b036c02d819c85030c540e0828106810cee02f833a87bf03cc02e909c87b713f4816431788360c5a1ecc65720910f5e0338fdc8157020405540a78102029a1e9c0651f9108be032822e87a3021c1f343cf810e0faa119c065046508c60328230846b019411a424b810a092a1d6c067075901d60318074814b020405240a38102028a054c0810151063e041818e8327020c0c943af80ce0eba1d8c06707610eae03383aa802b0f3400a424d810a09321d9c01122810dce1be8ffe862701947dd430f8022348a179c0111a3d0b8e0088d1c85bf004468d429180223462124c0111a2d091e0088d12848b004468842418022343a11ec0111a1908ee0088d0a8443004468341f5802234120f9c0111a0507ae0088d0883cf004468a41e1802234820e2c5c70cfd06768a2806c832b06540cd81991d25065675d819f1ded064613d80df06ae0a3a0c3c1c100be0b848e14155808e018c82e414d80ce0eca07bc76b0e4901be06e91f880d70b6c84a4015802618bc31181c5002901060c382ae802b004c828907320aa0d3400a908f018e093400e807f036a073c8e691dd049e01cc00880411a0d0056828801500d601bc0098bdf01ee004468382db1a1d01be00a82af002641441a68091039e06d434b84eb1b5637546f2815304fe0b6c84591c280d70054157801320a20d340e7867b0c4618b40d7806b00de27fc6a4819121c605b424c853119a101be009834d039e1a5c2758dd503220dca035c01122e601ba00ac01320a2005403580f7808e4154839807280d7004c828834d0122073c0da80cf00d636046be8d911b0647ac694827f18ba17c406b815480d7414433d8013035e01ac0a680f71b3506466d5819b1a81062e2848b1680d7004c1a681cf09d60c440354187830e47dc0c091db1415061e17185d719ad060e3938742829b169c188905a81ef22cc699406f8022342c157867b035e340c0cd89fe808300446848d0b22e6343468180f30082066c06b808f030e1acc3d586d2802b00440374013802a03dc009814d00c6060c06180728307004c0a68063010619ec851819501f241640d940f78c5e188c1768361002234546898d0706a603da0aec0ef029604fa00ac015239e0194009817b0c5e188c33c836305da0644157906f045e09cc0ae801d01c601ca0aec015239e004468d806f9a220c442d38d2280d701ac6f240158026005470280111a2a053407380631b3e372c6b6862f0c460bcc041867b0c5a01bc0ae91dd049a00bc82b8193039a06cc704836302da381c337853109320b6c7db851f17c905760bd82af1bb6169c1888e0e802b004c00a8ff1029b0124041867b2339024e0258ff08123017402f8d64802b05ec15780830022346c1888d230b4e3444126802f20ae07340a6401380260054048809281ef0b6452140939b0e35f46c2835706ca0194317862322d636148e78d830cf235fc13782511429024600a8013239e0c448f5408b8ada42a200ac013239e019400886790116024468a8e051bda376c00a8e0f0b4e03a403980490096011c884826f224e35244d340158022345400a8e03083e17b43018e0d076e41846ff409181160d9400991cf00ca00440488d1b1b4a455c0c540918026022c1b2809101ee024c18a815d01d2434a049c0e906ca473c0328dd91bd2366c1ab90a71b3633e433d81af012634ca07bc01301160d9404881c1239e1b548588065002a107c2f685f301ee0c547f1815d8cf619e40248047221201346a4840913ae) (q (ReplayFast.packedGroup 6 0x18c17980cd018210f438f80cd018211042e1843c8ca319440a484e10cae1f5433646518ca21f562cb80cd01821102328c7d509aa136c2508e03204e194442f88648ca3409c70180cb019a135428c84a100ca38143f0834b1b3e2214328839f1141221619e88848fc3032c06684d50a323814250866d0caa1f841b148a18196033428c806511422294290876d1f8a1a242b1855b1ecd1f8619988bd073e1f8445048bd8fc222f2702c06700ca3c8416d8f608fc318fc3ecc6d70d191f5625087e11c061f543ec8363066638123ecc7d50fc212843ec833d1c0b40d436bc6d70f8d380e32c866c9bd337a480e4dff84ba0a7a6fec299043d37ee2e482191bef279c1634df5900e1f3417b88029be7019415882ee90c71f344078301100521862e4855690bf218c4308ded10bd37c603380651bdf14dc2c04ded888e40fc2908de98eae1db26f3c01d045d379613c837080d7055c0354d15850e0892382c01f004e00b40198fc308e91b6e80183ac8db315c483546c5818a17c235cc37707a10616101822e80f30c541298079030a00140078d1480f31b6c36c87050d721b1400380789a2b09dc68a4de3860228fa6efc39900aa15526eec1af0f16376e07c90568ecf177c3b34dd980ca08c401580d09baf16fc1f94dd58cbe18da30ac5b50a0e185430d86170b561e043444dd38bd2000230ac5070b6a18546e24dd18c8219a26e7c3311b9d282e2a8854f00b2282a6e7c5bf011a37361f585d907ed372e32f84949b8f0ad408d82ca9b8b141c2774dc38b9602841384dbf80a602aa6dec3611b770a2c2fd4db9810202146dbc5c9043209ca6dac4db0cdd36ce31a82c69b630b6c7af4daf821235e26d5c6511b4f14d47e84da58c76368e156833f1acd36861a683609b3f3c6416d8f5a915f142428588ae9b3b00ac1174d9b85460d9a6cccd0f0a45365e26889d69b27304c4574d7d8b7e35f26c8c633058d363e2db88429ae3020404282991ae1362627a84cb10d1361e775819b1d09361611f8d6d810a35b46c2819b033e3bba6c2cd6d0102021474481991d6535fe0638087069a004a6bec5b9111916b611f85ac9af7112422d4d79888e12a422d4d778d221d5239cc081005200640418739035535d62cb86709ae70fac35185f89ae317141384d6f8f220faa6b6c081010a020c7518f2b03423b726b4d11b0d15359e19186ee9acb0fac35185fc9ac716d42dd888c9a8f20d42dc88529a8b35146a34d61818e357e1a683629abb202417c88049a8b3514778819f1d69351e6a38f2c9ab30b346abc09306cd355628384f09aa73ce47a3819b1d8d354633e81ae9a9f020404184f9035d1a96352845a9a9b032405f84408f731ee43da4d4b93c611626a3cedf03423a926a2c19903363a326a1c19f1d7935060ff82309a7b424c09f4d3b80a6029a28ac44d08e2126424d84270a2934e62dc85db07da1f0469646ef8b7208fc3774205840a081c31b4d3186f211341cd4d2f81e6342a0e4c2850392440a106c1ed041905660ac81449a5b19243454d2988520ec2693c0311a0e3f0c0994d238f7a1e7a690c5fb1a3f1a8c3d34d1d8e9e1e0a68dce9502b239fa68cd19709e134561298d149a2f015409b4d1580f2469c8de4d1387aa3aaa688c57704650f762d383dc9a1f1a0c2154d0d81de03cc7404d0b80ba48b2684c0590069341e29e8d058cba18da681c2970b9602641384d018aaa171c2e480aa97df031405a8230884310845f74cff8372436c0a246158d021f1c3b385df0ba216ac30a868899fb09a467dc0e3014d269e27f89a699f3460c0d64cf79f8a1a2267ac49d02ed33ce26e8672973f13d45cf4cf189f22f9a4eac9d506562fc266dc2d91e1d335e22384a308b5308e2238c229973111c25185092076116a62ec509231231462918c258d061f1a611c4a32312116c610c74f0f85305e27c8530982b18a41644c1389ea19fa607c4f508e104ee32c87b0826b04ec00d8134980317443454bfb84320b1a5fac38908b12fce318854e97df0df41d64be78b9219fa5cfc53117330d9c38b8362962f0fac351860095df03940534ae980a60ff4505c377073527fe2cb867293cf18cc2aa49e38c4210aa4ebc6570cdd274e2838522939b111c3a68458938f086416549a7814206ca49fc219059922d61c984769167197c24f48b185622162453c44d08e921e62a8862b0cfd21de1f585df0b5d21c631885510a9e01641bc839a90d31134239485d85620b2a42dc3930aa9216632f82ec8e3b1d3c38e483b8e9a202e28487c98ede14823dfc65f099e12623ddc53b00691d9622487650f731d3c22d475f8a761d7a2d4c5a90f5d1ede2e0867e8f670a641b347b18b2e19b23d6c29906c91eae8cf86688f4b0aac18e479d883a10e4068479b889213ca3ccc07f08221a523cbc01b043d1e4e27f901f01a21b9604081ae83bf077c372807886af014c052434180ba120c35f9007028d03de13d83570f9203dc1a0478b89f206ca3c4c7891efe0f0c7bd478987720ef47be4785808e02923bfc41f0bd51df62e584088ef303142f647778e120a8a3bac0ff031d1dae0738769809a12723afc53900691d6e07380748ea7052403a47498b9209ca3a3c4fd0cfd1d1627f80a68e870e041bf86368e7f0b840c3909904451cf61bd839a8e77106c1d64739826e13f40d74731889a) (ReplayFast.packedGroup 6 0x19c2704c5971c1143ee32b8d749a9718ec6a550f9a0420d9a87bc051015543d6223845a8bbf0fac2ef90f2870b00cc00f8384a1e714d42ed85aaa1e316e42db8ac48d0b0cc41958ac2834b13b4046868503493c66046842b07eb179c1fa4385870a0ddc78c50ef87361552869c051014942464ec8b7721a6310a4ecd09113b143a61818a68a1c70bd45f250df86062ac286ec5db16b5436e1818a729df718942a74ee99dd23bec0cd8e9aa1b314dc2c88550a1af022413a49e393c6117a86ac5091b31434e17a8bcea1a303ac1b250cf88321102850c0c52141432632d8584a18f0be452950c385f22942860c50b09dd42fe325850b223d42f620c9220a173033c1a550b7819e4882660c4c3096233025fec32117f942d6017824ca0b3416463250b38ec61f22858c32706422ffa855c031003e04da854c303060a24ea848c30305f22e9a4a0c305060625025d5c2f917553fee2298034967b193419e868a93b32d4c17e8b38937742445ac461185fa2cf22d8c9d9137516be29a86490b6113ce7fd86110c2616bc3b384f29ff71ebc43b87611ff5429e311867e840f081c0fc8550a14b46dc33f50a1849a00cc910509d8b1e19a22c4c5d70b12414a84bc303187d424617e8b3ea1170cbc19389e8a10f26fc1958b60a10b10942f6508383b60692840c72f0a9d41f62c99026a0f319242eb8688a0ef03ac152507594ea0bd4529506f8ba2176c670506d8a0e142464a50698ba2176c5c7506388aa18da727ccb11c9e327a82fc50b197d417622a88b2a0b70bd45284d9f8a16367a82cc30315754146304854ea09312e422f47a586421e92356c30511f116c635685b08acb0e7c2b245b18a6a176c2d8503b821e335a816c6210f523742814c5d120a5403e1cb878384361552356c6ad0f05402e31c863b16ed34b62eb8d2c99ff017467f50078abe3e827ffc1db1a1d2766190832f13b13ad61f687a11ba12d1e4de8325169926be4d78b47064a26c273ac30511cd396e2ed8c1a9c9f176c8144b4b86420cbc19389d0935f0cac18f89ae93772d2c19289ba9bbb13e46ee407984f601e239fc6491ce9072602f81c88a2b133c28a4341838e0d0206ec2850e7d01be13c806e80ef037403b41a3864a068a6f1ce4f1cb518562e886149b2b0c1c6f1420d807a0832435c0eb10d51b0e06f86c28d830a0c36046bf80c21afa6c5c1cd1ef91f566c487d49b03039c151415d80ba0572039c0e700e5356e07190b8904301ec03f8d8d201a362c03e8d83239e36046ad8d950c56188c4104e37832600c485180cf2442072c00946ed804a093401180cb20ae42c4031822103d603cc0338291004e033491082df081a38dc032824104f23ad4179851b08f606fc0098c5f0dda0d32080c1cd02013dee2b48f7a917b133445e4d8f8b7e363a7fdc61b09e520862b1858510413fd619983649fe30a2c1b24fefa2e21802371c5e70f29160e16d8fdc845305442c140ef85b6055c077803b0dc604fc05b80af0452424403646e380761b3c80290890d5e08a405886e29fd318d41774fe381ca02a20c8c25103213f760f682229e6b073c28b4ead80aa04e24eac9d5063e0c944f04e43865e0cc45694d439d5a350c79a4e3d82c2392c0a78e4282c713d4239415b82c2056c0b18e3c9f93197c32e83ae9f8f197429b857a8f0b03843c24fbb8c6e0dec7d3c53f00693e863208fc70d113e761ba83d68e5b15ac3964f9b83fe092a080c10120ad3dfe0b280db00d93df621185169c7313e471c4f7b8c4a18ac3188f67840608c27b0c4a9095e12d46574f5f803e0eaa68ac5631a291d1606080170e8a028a7adc4ff03653cc627d84769e5b112422c4d0f9a1e149a289c52d0a253c86297867e9e33087c2aa4f0f8342077e06b81de9def401c1d04eef88ae18da756c1a103323ab23eac0670faa125a76fc1c70906050276ec4fd10d13916013801709ea3912769c54f1d7b18c423b4eb980ce019432d85809caf09e472b4eb58a060334065806700c6009c011862d0c4608849109057093e120c359889c9caf09fc72b4ea98046005c09c84d902613a9617086ba9ceb175c2b24e738bae0cf46964e6d8c6a18a424f469581ba09e434a8d0b0d5200140364e6787760f047334e5b9cb63e6c1e38f9c9cb70f0c1e28fa69c9f0ee41df83bd1f41393613f91108a2b197c28a4e4589ee0e6a720ce75076a39b271fc3b51cb538e62e2867e9c6f018c71b82469b8337041224e37819a01940318027244238c600a82de8e671ccc8809005220600240a04e2f8a6e1542714c6310c4a126a713c5990a6e1552369c07b0da5160e14291528aff160c312857e9c4b3a0c70ec1b91cfd386e70d8f31033e3ae270dc1a103323aa245ac44d09f622d270cc6410d1134be0df8d2e9c2f385c7208e35033638fa70bce171c72067c7274e178342066471b4e15a062117a709c10502dd38462e0854e9c1f111c81f485f80c6217a706c2910cfd382632b866c9c0f111c22c4e058cb237ca45ec657114b019c226849a9143019c0318e791c9a11fc73946518ca219bc32888a100ce125c32a8659102e201c40f839f1c09228606680cb13ae1462442c15b1c8919463ea865090bf058442f815f10cb054c71e485f82c2018c3f0ce45029e39020b0c16502c2055c769422b845642640a347d5819a032c28b46518ca2)))) (q (q (ReplayFast.packedGroup 6 0x3d26284850715293d167a2835306b63d227a2cf7706aa3d126caca771b2a23f2944cd9511c94a1e53b8a5505f623f2942c30725070bf44735281867a0ce45d1527f981a306460291fd183d49f662a850718b549ee3b38a29145a0bec47240fb81f603f431b52538c82494a93cc5930caa160293bc3030b1e29d293aca93094a2a7a939c4ff0ef949c682b81aaa33b467451b51c1986e31548fe8c42a1bf0c148e04b59a1be29ba5abcb5916ae2d449008b52a4df032c1a482e8a4c7143c24f51dd8b762c5a8e3d1c3238e28fa8e1d1c323b9250e2dd901a8983250c62144b5896a129c25a84c1127912d661c84b51275498693184bf24c1250e62684a9128549b625e84c91201256e25e84c912b5254e25e84c912a549ae25884c912052c3e25e84b1161d326e25e84b1193549a62588c38a4cf12f42588c94a4cb196c2be5263993e12cc4af5261894a259a92fc2f711f9497627c867e99931924664505981860d2a5c9d0591725496e314866ea4b30dd41d752578cba15f2690c5d11a4237422b2c5cf0ac9495606290f88d13192c2438688a4a7192c3268bd8a2e345c42fd5251818a146a927c4dd0cdd4936224844b193d10d621a842d01a1492e27e8472a31f484c8c752498cb618dc7d3c53d1f4d491e8a4803496f712c45bd5245871a11da243c825090d13c630f84f0a4870edc242524194da0bf4525523f94d20bf4523523d8cbe0bba871c15f0a452eae8718b8c8c232eac181861097572eac5ab523b873a15ea8a9c4cd0ce13466325844b0a16346434650c187aa430289fd153227d027604e8f5aa4732f4417b8960a46f05ec0d64c5198a21a3291ac18b065a4672919c3890811464628385091975062e283818a988b141c28489608f37141c6224767a3220c0417a88e68b571e6c3b385aaa4630f541f9522d8e860532915c4990936109c28b5229835a06bc0278136a44f0bd453751efa3de153a912c653090d488e6118b18a23316e488c521f819e10f290cc4531fb1485e8fc85209bd337a429052159a3e18020a5c14b0a45359614683291ac9484e21183e8a423114c31b4cb59962164465a520f894a12fc4b1520d895613144a9520982520874165483b896e20ec8095207820a0b223e4c4b70f91481633686730cae1382900c50723fb0e2c25b90331e5947e634187949fdf0fb43c78fee8f1b0a342fd45a38b461e328fbc0a701c60d9a8fac38b202547ce29b8552a3e3170486c50f18b82155a3e4c449071643c479683d50e9a2e143e451ef80b2087a8f6c44907aa12dc878c38b08b20fcc636c5d90ea12d9e1c5912296272c4c2df85b715bd2c4e5de85b915b12c0e58185bf0b6e2c4a581cc6d0b722c0a567d0f116ce2b3a7e5c4491f9547a62e885f8a3cb0074019839a9aab0e2c6174d058c2e352a640c5371a092c1664085b70b722c12643c4491aa92c8e59185b70b722c1a591cc870b7e2c8a8f1c58d151947861c78554a297452c5b0832915a5477e25f91bca3bb28a417e8a2c892b403424a51db896e2f928ebc2f9149947562618c3ca3a333542248caea39347245c684b716ed472626184bd16e1471e52a82f514ed470e18182f91485056e0ad8e3ca3830c0c47551bd92e612dc4af51b799ca3314671839f0bb63ea2727c4df195e393c65951b1888e352a8d2c06302ed468e8d284b70986468a8d7c58f11f53d868d284b70986257c7b08c9ea34b46bc25e91a4a35f325c2588caea34f0eac2bf51a5894a33128d1c4ab193d468627e8121233f136c23986271b692e162838b849723163c2c58b90922f13142558916a33b14242838b78a33342cc51d5197945a0ca450751958b1e28f25b3c5bf16cd464e26484b112c506c604180810361464647582f71485463e806849ea17b42f42045153864e454a8c6c30512591ae61c986b8a2c70be48b15161818e145a859c3d50c293ee626d8672961714148598fb896132c242db85b90b6a2c2a649c4c30a412cc68b085b90b6a2cc2597cb2f0b6e16e45864b2f965e16fc649518b8b263fda8c3c5930ce146162dc85b515c1460628484ad0dae38627fac28b1fe945fe88d8e18a2f704840d94c81963e16fc6404c458a1231128bcc41f088145d67e29124975b438c17c8303175945ce116916b8b0215f421483aaa2c70c1449450c188964302648c4c31921458667785bd165d32462c78eb4965b14248234b09961232442df8b2ca2bf0ddc1e74cf78f5e19242eb850919ed2c262dd85bd1611456e1968eb4a2b3013c05151578a0e447a8aac30512152bee1968afaa2a70cb457c515185ee24228a7c32d1355452e193832d1601452632e853f0c6d438e8718c5aa28b013c07180a2a283142c2838cc496b7246c1838b5aa27b18c4313913c959b2d6c1948acca27f2b2c1948b58a27b08b42c247ab8c721eaa5cfc4d9173d44ee2e085370b22153a89bc65b0c6d44b632e8fba870b17041c2512b867a34e2221c4431ba11e068798781224944a6224899b888e32f2342c68513360ca44d85127864e0cbc19689a08a6714cc2a751138832444a892c5db0c921a22891c4491a9544861c58d4aa2330ca4215511388660fa2888c4bd1ba1443e20c83e8a21b120c74b510b8cfa137429851098a121a22883c5350bb615923ddc5570aa20e5c3dd51058d06142429050ff8cba0bba87ec4d50cae) (q (ReplayFast.packedGroup 6 0x365496492c1a1be28b28ecd1c724da1b04131818d227642ec04085c100a2087c8ec926f0a7607dc2a78587247a3dc288cc4e905c53dc65ac84df0a2244643cd8b5d1ee22c049608b92a233137c8e38b5925923654549899b22320ccc1745119a5922a4c5c99119020a05e288cc63b08b6488c3109118a58b109c1d652c1847e2ffa955c4831a5d3e0631c82fd142229045278a511bab0ca496046f385623752360c03304c6007c2e0818d0a72155410f854f227642ec12586c1234648342298aef0de60d1c82082b10cbe2d6c8de895b0c6e0c1c122823f11d11bce90686f325023e04943528185fa45d625e8a468de7468c85d9041056240bc32f91bd034e18dc183824503ce07ac18a88e88d8300cc00f821f21762bbc36086f3068d1ef6183905311ee176c47c46c18066007c2c38aef043e1ef43608bb1258a2c025d8cdd10f3e3f140e18fa120864aac5d84f959f2a01dc16b8f629f030c243178fd68d8313fc85d86c080ef39e47b88f8100ee3d8a3dec58721761ef4826928103ce3f5a826cdd105fa1e7c527929b22ea29423ded0bb0de7410427482e31fad1b0682084e905c61822131c18d227642ec2e0824f01421ef496984f924ba18ac2aa83cf04c6099482682df00260914123830f068e02b413b873b0b4e0b3c120829103e21b04379808ea5a706346fd80a1031a44ec5ac929f256a0c0c8e492c89ce30edc73852bf8b0e4afa926c4550205266e926899aa59749344cd8ca68f7b02840c6913b0b8214e42aa821904ca4b2c3de84f924ba188c8e3910f209a004c05682ee8f7b170429c818d0aaa08642a7913b251a161c05087bca597170429c818d0aaa153c2c38219006200cc050913b0c6a18bc15d925d25a64b2a5aecdd11f421e7c5ae8fc521b6449453852c986064b2451d85db14714b4e21083e90846476c6e591a30f7b2d643de929ea59718bc92e8635012a02843788386a57f2d6494f92b5257e1ef294fcb59238243a45368a67038647f23ded2b525923744181929f0f3e2e1419c87bca56b2a4c5c98ca1955213045424b85970a141c2ed8b8295d34ad43074425952612dc55841c3994229ba0c6c053217602042e0842521b2164496584f90dd20254109826b03861bb48dc8391006a034408c818c83872ba402980810b82065c05080950432098c132826b0736404430786ed05be004c122909b048e0dd403f8711245207ac62f827705220884179823b029210340e152d1822e3f62966c62905624abc0c283750b014b2e96586e8a57b3f6495792bca59710942e090d90142025410992cb25994b3e32e926f0c6d4b362c8843d083615fc7e3822ea5434a0495052cb8bca10f2962d2c518854b26948929f0672414a963c375255d44c6955913114854b165d98bff1b4a31928c9c4c323252d5e5ab8a6aa1d343a45184c3b98860ce46064c07980e0ce461d52c381860d22960c3391a714afe18191c8a57b045c16452b7a56e289a95dc65f20c54ae6507830314294ade2c68a209b2336442a852b38aa218cc29c853b0596045c01a52af85660ad401a52a787224a9a937c2b7256549b6032926ea09b413433f4425884a1ba602986e8a3572c9425b8b1496b749b48de4863964a141c5904425884a1ae657484190d711096212854504ca152c1098219012a028402990bb010217048d58b5b255e0e44431812102dd218e273886325314abe5ac83890736137c8d183750a224ad421e80cf06924adc957883b23c6393a95bcfaf1f2e1a1c7d652b5883e10f25adc5c116b611344384b5ba38e197c02990bb01024ac495a83912056365443190df006a2d6c15c858d03c218da95ac65f07360dd424f52b3857200d2958c41d08794ab695692af953e163454c52ad8a16142455052ab867a0cfc52b51aba4ba183c826d04d0025396e0d381788d2b017c34a44258142457c2124b57860628ca212c0530142109485d80810b82396c5ab839123564974376830f254e365486f928916b94a9e09690dca3572d5c72d84fd217617048d592a7025a36545ac84c325530b8c33f51ab89fa170423691aaa54f13f42e091aaa54b081c12652a197fe0cfc5d94b579cb6014c05090bb0b820e6c0198b57254208c4951ce310cfd4a8602980a1073600cc95051df8a1232f2622d06d18892d5e05084f903520b346ca90df25122d5a8ded1df237a131465752a1849a09ba72dc5c11cb613f409091aba35619fa0c6c18d035946ae00991ab0359396e2e08e5b04de014c05090bb073600cc1188e310cfe42ec62cc1a902dd315e62c85db18ad4a7e1818a2a9cb7396c09091eda17605ba86ecdc705960acc01a4e5b80a602841cd803304992ec65d885db175d2d7686e8b5c983b396c60e4b5996b228da260c5b723d910962e0842504de18142a8862b0a721302212c5c10be20934067842500660d2400984c18e8e0e6a25ac4b509814a7632f8455057218da81fc44b0a1640fa94dca4b0a0e293294cc4fd1f8600d408c8472a52f4724181920ca52b4a4494951c1a382316a949c58d14e14a46181928f8b1a28e2946d20d23920c0c8e48a93096e2d62945cc0d0716301293ec11f0599476e45984de979f476c5e7520da3aa310c25b8c5aa3ab12f48ea51c1a4fa47027a1c35306aa3d0a650c50714d9311664b850b1941258e62289690a16258a7bbc4b72419) (ReplayFast.packedGroup 6 0x49b43e786f28387035c27c84ff09fa070c8e08ca116cd070e3bd8b1b042a092c10e8b0509fe13e427e867b01ae06342e085f30f7a161c4388ae90c1e2c7405f80c10186031407492c3227614dc5c292cd257a2c3428b84df06f6341c2ba928503863e523dec77b16360854125821d160a13fc27c84fd0cf6035c0c685c1032e1ef489d8591170a404457484df0a22030c06992c31f063b447a68f731f5a415c7cb81bd00f23cf23dec77b09f21f24183904d20821ef419c88e88f932c6c2e084f909fe2c1458e85430ef6035c27e867b17623744820902f24da1e843d481050e9a1a0c5c48fa10f92414a5c4c2b118ae14840e1850711061bca5c2c5c12276164429b865b1d720e6c4388637005a4b325adc11f02e52c6e3bd8b0509f213f406b85c121b22d6c906927d0e562c6a5adc4f909fe2c742c3927d0e564a1c8268bb08f932d6c3e48bf696b7141c6038d55209124d6061921e8ef72c1406b84f909fe13f42e089350ef644ec95f8b1d95d21b14307493589fa2c1406b84f909fe06342e090d9257e170486c84ff09f213f449a86c515d12c6e94091bc962301642a74b0d8612047c15a92708f932c8c3e44b0581ae2c123bdc0590ef60e6a583d2c3053d2c16075829e95d7006c08e927092b71b1414f41fb818a0a7a06bc18d01ae13e40fd40d7831a035c27e81fa84b3423c82782530489035e0c680d703f507e60fc824a83f706bc0d9916506c506a631981fb23dd035e3d984ff0352035c57591bd16b612f45828367064618e4105828b12b62c0c11f8258960b130c6044aeb81ae12840d4868d86ce16be049817681af13fc33d81a9031a17042d7821515d613a41b18367053a2c1408282c5022e2c1c06b860d10e232041188b0d0b8221c4640836306860ccc1b3821d073600b401390f90c0e1a3206bc21504960ccc10e80d6961b153c378c62505dd035e7ef84e90b8218344388c810462181c21e86f12562400c6e585390a9e0e2406b91e308be1d2c7e292ad2085035e7d78f731e9a3b4473d8fad1e4a3d9414181bd01ae01aa583c36306ce13fc14e921f06992c160d5902f23052bae184811f056a2baa2d7c4ff035217043cb8b051a2e047410f80330a760e6c89d854f0b0e0d8c19985ae960b06a43cb818d15d706ac82b899b83960d8a3cbc02f0f2d1a3620d841d092e3324727899b236e116c610868c835306342e081a90cfe18ac2aa89338dda06bc0d98083201603e48b280570026218e1bb80348e8b46f42618744835317040d483670c1a36423e4c6391ba23ad43d0874d06462c4458386d516351bbe1e7853906ee15520d4c4ff0b8206340d490d906c60ccc3778587126624d2377cf710b5e47243778b890e8b12f454546ef89861bbc25b8ca68b5f3dc43a28b230f92339460f8b250b5e2e323e4d0531d6a30745758b0c8e8b3dc45828b2f10c61bbc3a287c8960b3744829879f1f8a410c2838b85160a456c58e4b89a356339460f85afa3a2322c6718cd5047e0aac2d74aeb865a0c8457547c996ee2dac3e48b889267170486c84ff0aa2155c29c9011073624cc2f84b21803a00cc877493589fe17042a885570c1e14e480880eb087a0e6c499c0cf00ae49c23a2cc1919ba0c8465e41a9853209d20c6cb210352063427c8d3b00a208646fb41a98b8213f4096867f0c5a18bc23b920905960e4c10c8aee831b2c840c690bb0352085410c80510b821d1433f862f0476092c184824509d20b8c8de8b5b12b608fc0b48935097224ca3a2c08109fe1d1405380c324a906a659081a91a77170433f862f058d06a60d482cc8b5f0f542d74b218b822c8427e867f0c5634ec42d910f031a170427e867f002618ac2aa805310b6356a69dc18d0b822c8427e867f217601443d98367043e07dc8468e30964306342e08b21216e13fc3d9836701c634ec30685568ddf2cbc431850724fe0c8c88f86190c921bbc67550b78b822c840c6867f0c5615543d986e8964306340288b2109fe1ecc8fb4b2180a2063459087b31bed2c860c685c10cfe0144590910f0026356e6ad87b3014d2c860c685c10cfe014485d80a1043e00bc01981f720162c840bb9228964318bc26f923d06c60d9c1a690b71c612c361918aca90c72c345908b1510c647f2650ca9319422aea6e0d08f1b81023e2d3808ea01700cc01790572136033c131d221002506360c6826309fa402c096847723b318d4164500b84c613f40c6913b0102170480591c724da486423b86310aaa01448ec521989fa048492e862d08e2128496951d988ee189c31a8fc303ee0bba805cb5904c6063489d91d90242402a8eccd9509864b4a805c26309fa06340d684fd2176069c23b8479089a05bc2734cbd85561bba346c68d2312450465e4b67964a0ca45b341c383860c1c4b146f3a0161bca5b3cc8b195e33542df8b66a0174aec90c46c1897a43a2131c6c1031a170413185550c564972131c6c104c601446fb4b5d818649423c0ca270b721e0455b4b1fa5922d7258ecb1f0bb62c727b8c63d201533263258cc89bef10cc57746c1831a42ec04085c10d823dc4250920d251a37dc8ec9281250e047c0ba4f718d82098c0c680810b823dc46fb8051257a1bb43a2867ea3b340bc93692d09ee3471c131818d227642ec2e091d90aaa155c319853b0b0e092c96a82311ee14b56118923ca5a7))) (q (ReplayFast.packedGroup 6 0x172458f4f258cb2493a710ce21000240340094d278066349a75cc05d219903de0dd80f68e6701743994e7b8dee1abc0368007044934be03d8d2e9cf310cc1e84e71852e0342735c057202204ca727c4d10ce137de10c82749be3015c1cd416389b2058a3a7c4d90a6114ce0ed8522857f1ed43a7845b1a960afc1c485331fa132ae25e84c31955348e6918dd09baf23bc1828a309bab141c81a4dc1819e17b2372c0830dc9369e0408087081136566f18e6b1ce239ea69dc49b258a126268bcfad1f4a0efc73c4d07a4de4aea070c0e1014d2eb629c83910a9d03667a18f7506b63d1a03cc0d900f126ee5d689ba99ab155c2a8853907351f8e26184c90fc53326319862505d931863208cc8979f112422e4b218a0614c2103c1cf0691063632e858081af45d45e74027831a170401380d704320b1c15981c281af081c27e80d7031a45ec2d44b1f8a76084c2a84207804e06342e0820721b2084c58f824d04e2318489d4b1f840e035c2e0913b031a335458dc9330cfd081e1038433031a009c2e08b1b163e4a941384b1f81ae081c58d818d004e13fc2e092a504e6084c0498b1f18c249ca58dc18d004e170430690ac840f009c0c685c1215a035c2d48027031a170468382071636084c049906b25462c7e94691c708422c7c59084df2551341e06b8cd589f22d6494f8da7060643a451a8a3b098228ba630c4ff12661c8262bc1b3035e03e468b4c0780ae04da590c8b30c6a4b5258fcd8b035d2c768a091df19a92c6e92e878b035e150c088909b0c3f033c1f48012840f1704139861f1636081c0e14b1b8b8209cc042854116424292582c53b16411e0606080cd08791b0622983868c3f170413985550a7609322e9c65f24210966088810283870934139402781ae17040e1802704b244ec86c85910a6e0e441cc85d3025a06c416492bd0c5237c22e9d1c70b52087c32e902b22e5096601380d704b204b48178c07101e20c41c2c2fd100d096601381c3031a170412c839308120e142e945a98b5236522e9c5c1072642f212cc18d01ae070c013825922f636521e5c5090db9096612c8b59079616a696090df25110f2e09084d90a6206ac080847284b30f2c960902b04b10f2e26186391a75096626192931ba21ea4341879b0a41009e0e180d7031a0f2c89d85a904b2174c013838f160a2c6c94340278b82436489d80590a6e1644808839b10e200b4013861f05920c2458e9169250e46f4171912c8ba7063406b83cb0b5244ec0e185d30d820e3c5828b1b25091b062e98307031a035c1e585a904b2170486c913b00b214dc2c8839b10e200b4013861f05920c2458e810511d223d44778d070672308c478461f8c5e4b322e9c18d01ae0f2c2d4913b0386174c1c78b050f01174e06b818d079616a412c920d0b82436489d80590b2240441cd8871005a009c3c09041056244b427485ad9fbe0b8a2d4c5c121b244ec02c8591238e06a410f84258cba08b417743cb8386035c0c683cb04b21b042d484250b5a2c6c2749287163e40ba2d6c6c1165e063406b83cb04b216a421281c30b5a13a4943883105621cac8178b05020a45a4016853905c61bcc58a8a93065218ec3da874f08be116c945861f088e0ce46b38cca8b5b0f2c0e185c10ba510962129041237916a636080d718862c0431d8c6517fe16e42d683230b512bae10e92bc8d83063406b83cb04b21b04575920c8d831b04575c3070c720f2c7c0904111ee23e44718dd511d11b060c680d707961b0412cc5c124ba18bc90483091fbe07cc12c911300251b0606b83cb038606343608aeb208240bc2748b1fa2d20b8c5828539071e315a582d26d0e560854158920916cd2bae06b8781960a2852360c3cb038606340d981af022e24d482b45d3861218bc33f43cb8386035c0c68f710796128494686c1229636545498531086610e4630850f02ee2bac24e43cb8f0210cc2e080d703860f2c8a58a931726289c5428aa907aa2c7a1e5d0e925924a4c5338dd10f4e174c33f838b00220f2a630ca27150a16fc215862123ea2a7a58fcf710b7e10ac2f3838b1bad1e0606b81c3031a17045ac8b1f18c22aa45c98a932296141c51387810b720f34919912298c3035c58f8da68b5b31845808bff0bb614d42d64da7a56a2d6258fc0d71ee243a49648a6d25922d6432084490a0e2c7c95b8a2d14ae0c8c86d82ab14e216e46d34d5b843e35560fb923c9a774a441819197141e28bc2df8eb496cf06cc0d7811716cd341e32d85c121b244ec02c8591073621c4671c3a7093532f61588d0684b32c1c12c8246994f12f49344ca1898628da62bc5c120a1308602a821e983b091c12c81f2983328c41c58a2e98130e2c5a84c078b82070c09681b118122ec46034c0988ee18c45d884770aaa11447ec4c0787324af49534bb18722113c23b4b898b7e16e46194b858cb6418a5b3c08300692c862e08b20962b2bcc58a8b2516020ce49114b5b8b7e343a58ec30909d1218e04388629637047c0d94b0d86720c6a582ca7314d2295c6d28a428f93091c0098dc104791ef620e8518853f02fc14f477b87a214e45054575a4ca469a2a1d1bb035d10969408424849708fc18c41c389fe13e427e867b01ae1704582877b163608740e184a123462e1458e854304962d6c8de424b89fa13e490691a30cf60c1c94082b12082) (q (ReplayFast.packedGroup 6 0x8fc1ea83230fae1fe43d788770ec2186c6e247d7810a021c6dc87eb0ff61fc411f8de10fa3170460942af810e020c1578a1710861f4441c83d50302363479981d718262102157c08701021f6c41f808d055e1f5c43d83d51d7634fc0eb8c1310e90abe0408083030208fc1578e9d0fca075c60988be907f21bc11f888c8fb7021404187df10de1f6c0c08d831e56075c609888a8fbf021c0408085010602347608ea307aa060443d47cb810202143ef87f7111220fc04688731d6634cc0eb8d92832b3b9476c8029003204cc3f78db9032a1fdc41f88731ad906567728019005204cc0438085032a1f2c3f887f50ff61fac1ea823f1dfa057c7a041958102020c6b681951d56212c44b888d10f6210c084808d03023a02425cee307aa285a3f7c8510fde212c42983d503293b9e19883251b7220e2772c86708661f8c33185c308660204014801901063f5c09984e90fd2350e6a18ee69d571f7c3ed83d50fc906560438081010606547728f3303423aaa772c0870102020c0ca8ee49faf13ec1c98da69db33b644334f2786420cb441c4eeb8cc616a276cc3050f9d363e10f91f09afb35f46c78a169d5f219c2c7882c9b3f172c7eb4d9d811a0fda433c8671065361e6c38ed8916f3abc793819f1dd5219e43388b70b0e19b432b80c70192146c1a58021017e36744088809101a206c40c83351b3d22de2c38e031ac121ce439823f116d3b8e11f887307aa21ba758c19f1d61386e70d8ee28e4b02fc39247bb8b8e1eea90fc5c70a9d486608a84cf02e93af627d83931d7a216a908c5b707d91e0e2e483990f05480e13991f781c602928f7c53b0426216a8efc33107d9474612f9166a393100c1ab51c1808e05e28dec1cf0a6146ee4fa810b137d46de0878990a35716140c282e50c6d08061178201058d469e2468372a2e30e0c910515b809e02aa896c5c9043238ba893c5c904e9444e2e48550a1df13ec1c984709a0f341c01a45658b1615923e4c67904de1f2281bd0372365437e22690d98cbe126a866c5071c31038626c8478808f011c07050b780a22bba852c26306ee004a3dfc44d0f7d422e6c484f50996422602b8470a10f381c812c4472049418e2e385569e5f13f423b4ea18bae192480d4bf9834206647504baf97f20cfc5d743b188360ec2776c63b07d93ade26b86709d4f3a9c0cf81991d6d3a9e75381a11e5d3b8e7718e909db73b6c7434ee79d2a3b9c0cd8ef89dc73bd40cd8ee29db73b6c0cd8eec9c973a3c1da8e909b3b3674068416982a605940b48e4aa0a300bc098504fa0c205da826c3bd077e3c12824c1ff0ada08c281bd203051d40b671b81eaa00f19fc200872101d610fa7fec0c3019e10fa7d7c2ad063521960af816110c90aee019803105753e96073836685770aec1bd4f7b85b6413a7b1c0e900e93c8e29b85930aa13c460ff822e9daf0ac402a82c89c3f3dec83585549b7b17141374d559aaa2e941818b369aab0bf417c8b509173049c16648ab8a0a148a450c85524de48f244cc22d043d21f6957803502260b22433c5871c05215629e83a70b01213e22384a7205a116a426c2b11aaa4b52423c12d205d207631a862909311ff6199878f1b791fb67fa8c00857f111c15f47e786860d7a3eeca390fa70be452747378ba219041b1833318021f143519170892b3ff424a46ff898e2ae428cc5bb1501131e2da85b71505121e0748063039e0622240c74d0e6d063e2e1871e81df205c0c780ef1fa2200c40e82f9100e1424250806700ca0ba47d783332312348c3e185870f461604822881e831f205c40e850901de063c0a4865109cd063e07780cd0196146440e8065031e120408284870ca22154263886705d20ccc8c48c2310fa1f0444c871b024240dc3fe81811171131e32584a11e221f62243c50910391206843818e833b414440e418f890e2072077c0cd019614647e8881d00c6063c0ba80ef033a1204243c7e7209a1942240c4af1c79067633788aa81df018c0ba80ef0fba131c71e40ef80c605d40338065095a38f482688a11f4a3d8c7918ed7200e03ba0c7c023002e063c8d28136831f2274328818f109a22ac031830502ee1f720c7c89d0ca203340658519103a018c450818f209212bc0ab8f22831f2284325881d0196019c0328023002e12b47d28f631e46401c2408487033a065c098818f02923cec1ef86cf21121bfc11380b1000e1b820cec7d30c96207425680651ec63c8c0338fa50902121c45087ed02a206e41818e1f000a06723f6c81d095a3d2a3e9c8a10ca2207442a84ad1e46211c3f681210fa5211e42780cb0046065c0c78f3b0302211a824c1770fcd3f468458fd11006412417c881d100e18fc83183330fb1422e40e84c32091421e031816ea0c701941745043830246fa7e8cfd111391f4e0ab87d2a00f158c80344879e22410c16d8486a0a31424328504f85b23d5a44ec89d1039413628487dc9e3b019c0328f1d1e16158c78a50499fa220c440e8651113b1424283889c9e23019416c82d71e213f4632b8fd11061403e087845e9fa3200c32f82f9100d37ce32f8df29f5f0194378c6330de11a9635286689f4319746f94f958a6e019c03292789f03172475e85549eeb15dc1184f65a116421a037c2db00dd393e32b8e4e9e9b02849394685a24e1a127a1c5cb201d216e2e3885a963f) (ReplayFast.packedGroup 6 0xef401e8e991d221b6474240f39036030c00e849d1d0638d473f8151000617ac74a40039c6a036c0a880031d36206c0fb81ff1d0a3a2401e806d0d521ac483d869f02823a3407981910e0105060da81cb112e34340a040039c6a054406d81b50d0e02d43708003000a00f475c8e8504fa0a0c425ce8b239a3a22370c151016a036c0da86e100da002469e46e18d8e016c0da80db016a1b8437e8e810512072c746447d9c6a11ec74a8d1b08fa11fc74b8e91039a212c4248e811d063a6474d80db0db202d4370803d1d09037606180dd122705cc03a40dd88f6030c4898e9109063a5c0e78e8d01ba2eba489c0cf01863d7c24e44878186224a0b3c415059e43ac742848702ce3a3240dc2310ada3dd440d8e909097073c73f80f31d05206e74c89511d32030c3b488948bd738d40da81f71d0a00f42f58e8d0396073c7418e7f1a1a3a5c06d847d00da424c0a045eb9d0607fc74483331c6a07dc742803d01b601b4358869f03223a2c2f58e9901e639fa380ce990bd63a2a363c1651d051a1e20a841708223a4474b91a71d2502d616780c3045e3c440fb8e891d0a01f41418687103602d471a468785b23a322f5c0cf0c0a12462b685ea801b1ccc67f807d001a3a241d085591a8105362a58e8e81e73a3416c80f31d3638d406d81b5029a3a1401e86e100da3a0435481cd20f63a5c425847b09062124748414d81e63a6c71a814d03a30efc74840f39c6a036c0798e81039a3a343438e96829b07dc7ba40f39d1a1c040a68e91082a03ca0a6c17b03a201ec38080cf1c6a3494489803303ee1244742814d0af21b1c101841122e23a4a489ce8d0e0238d407984111d26244c742803d05b21b825b5c5f70529244e1be80cf0196008471a8d2520e20f1474780591fce218c937857325760eaa079c0f300f606d416c8eb88e03033c2c38e3501620a0c144827d1d123a3474581ff0396073c7418e7f1d02343474b8151239a3a1401e806d0dc21aa4167907b04661af476f847b1d2215cc38085529037073c741881b1d2d225e0158025122615dc5b588971d21244e23d8033186e3a44241847f1d2e3a540e78912986f10a40a64951877e38d243dc0e704621bde24e804b009a47ca113c0dd1d1a3a0c0a981b9186e3a1c11386f7200a051409f847b090621ec686422783da34547ee82271d3609e420f89511d1530de7418153090f03a474181b90e4a418424e84871d1e007474b836b0462120c2ac8ef70289228e8e78e8891030b640f6828504461bdc8a690052206002409f40dd85b23a0c0a981b902ce3a1c0f682850446037437b8e81200a051423d848310f73a5c0e6887a82cf22040748e8306aa0ccc10583891126332461b81671d160d7c2aa85c9142a3e6c4514c378712082c2a94bafa1ca3a12115cfdd1d09002e004800b04552e7603e81f11bc92dae5a880e91c692d462bb8b50868b09dc1288345206d2d9e83d8b67059e39fc0ab814496cf0f4c1898b519d2215b41df8e98820304040e7834d1a4a0b9417387430c6e15cc962458380d63a1a112c47b050e089487585831d09089637b900505b60512007c00f044926e62b88bef075925462ac855f0bde181474c493980c6039c0684913883e144a45fc37b1a1100de0328d25236601b4742803703ee00fc01a837b1d1d22be13b827904fa3a2474390491d35228e1288e88913f031424e48978e224432444c41311123a5a44ac3b71d1d224e6f3849c911b054c741488b80d639fa1f2c3e51d1d22262068e93010e121a443c0df1d0522160de8e8280df01bc73f488386b63a0a440d0611d1d21ee20e851290ef158c1b58415074121d683088738b92389a437c09503652146163902f00aa04ca249c85109260c141808c3689272d441838b6a891f2ebc19e83391739122e247848b0c6d12462488493040505ae0b58e5302ae3c220b5c16b110921b662189e9021e2d82433d26f10b1219632f849890a70c9c196832115c921464a88913060624e2425c151028921262148f750aee00cc0a64843803e0eb2420c057027120fe0b885a8907329c41818a389047350483582729037105c363480186563ffa3f5c8db13e2042c4dc41d583aa1faa3fac33f0fb107560ea81dd03ae261a0eaca6f03aa26423f5c8f511d6076c46547e18896121230dc63d1b9d05860b088650fc113ae26e84d50a21008640680211022008430d886710360c8c0638087010a020c41485b9047e0d2419c8f6b1e6e13ac88e461b90ce00844008839102100867578d7110023abc6b88d610042208c820861b024e1fac082881b10ce18e441488150b7211243fa48239d5e35c441f80190056087c8f88822907f163443348399b72201618188048ff7076c0d147f9889a44da0d8c12d03611fd633387b88fe73c9c424832310691fc62f68fc6855f0abc41e41b189fa06c23f5cee70fe20c8c3f547ef8fde129c25c88a28fdf224c25688948fd322bc44f47e5819217c23efc447094e116a3edc10f1dd11f5e040808303561fa44008d85105100860108eae8f97171c7eb41958892042422d40218102065400c802b004200b43e58b6709fe13e406480bf08791f2e39c81948c3740bc6b042af8fe6221c441888110da08fc3ef41959dca3b640148019032a04c43f74195832a170477288670c7236e46be87cb055e1fc43fa87fb0fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c003818880df01bc71a41bf800615b46ec4189910e000c13c8b9d11163a2471a808500c6034205dce990c06107c69280eb017605fc2b58e351d2203fc1dc90071d1d03fe21f84f7088102ee20f8e990c0617ba059c0eb22dd01ee71a80b3017202ec07f807b001600ac00c802d010e00847498e99081a3a442b586da81ff01942c1407b9c6a102c001807b1d0e0624296879d01fe17ba0c4c40b0006145a07fc5770ada4134748407b816602e405d806a8017000c0148023006203fc748807b1d02002c2058413081a3a5c74983d1086a362a07bc2cf0465002e0058e9701ee03fc7488e7f004600a4001841d1d0603440dc80e91c6a05440c4847b08fe0c520c4c0ff1d2239fc0ff80ed1a1601fc1dc83e51d2503de01180290006034c0c4400b805e002c74380f7059e08ba07bc00b1d0e39fc0e380ff1d22120c0ff80ed01ee44e40a1c07d114503de017825d0ab208c2005c14301fe3a4407b8e9b0ac639fc0e3848303fe03b412e800b227103de07b8e83045639fc0e380ff1d22120c0ff80ed02a6342a07bc02f00fa08a203dc0f71d1a01ec7458003044a3a1c07f8e911cfe06fc4448e351d06445435d41bf81ee3a34001911500f63a2c443829481ef01ec74582251d0e39fc17080f680f701ec74d82251d0e39fc0df81ff0052000c1158371127201ac71a437180f6107c74d40f7910e0894743802f06e203dc11443719cfe008c0148003081603440748e351d4a3a0a18ac5131d2901ee07f8e91044a3a1c2b18e7f00f60b6c12e407b9cfe089474382db01fe3a4420a8e7f037e07fc03d82251d0e158c2b0425d81fe3a4473f80ed004600a400180d301a2107420c8e9706823a4a112c22502f603fc7488023005200bc001825d045e0b3c15c810308aa0a54205841301a22d7474b42959cfe06fc03d81ff01da223475c425d8ab203fc7488e7f01da008c014802f0006034c068841d083208bc74b8e93059e0d0207bce7f00f6017418a80f71d05050e16d8e7e81ff03fc73f814301fe0b3c017822e844f3a6c74c81478d0e09720a1c2db1d0d03fe20d801b01fe3f9471a40ff852a3a2c01883ab08aa11ec1d68e7f01da050c2468e97038e051c8028157110e156473f81ff1a4a39ec74382270aee03fc74d8e81082e34ba0a1c2951d16221c01883ad0ab20eac22a900903fe3a5424c8d1b0286401473d8e870ae20f1c74c41439cfe03b423d848d1a36050a14ac02900060da2142ce8302a2425212ec3c71d2908ae01180290006034c8b74229849a3a22113c5730af218da112c02f046107fe0ff82251d360a0c4514225883e07fc014802f0006093474482771d1624e471a8b51046107fe743827f216a3a220e8c1b91d05061e15b913d229105fe07580750006018c392916f1d361dac74790eb1d0a05fc74381ed030e07361b48e90830f05240a68e971a2a1bec39a8e7f090621da0bfc00300c603ac392916f1d3601d40a4814d1d2e105c24e801f21d63a143068d810ade224c4dc8875059e3a4433782271cfd023e141808e829b05347488e83083a03a40bf8e951c3a14b422081871d06183474580df0c063a6c13e841521d63a142f980e900c2018c001922f1d1201f4128907e830f1074079c0e900c6000c079417fa0c2392c0a6c14d000605fc074801f02e61a820bfc427091a144a0a6d2c5029a3a1c2b880e90ded053621383ab00c6000c07480db1d361cb4079ce990042034206dce831cfe06e41124009829a3a12003c5590bdd000e00180071c6a030c83090e521e2001c71a80c3093a007c00d90e50006032c06387bb1ff9000e74180031d0e349406d8e8b04f2037c00440db819e030c30682a308823f3c7fe40099d0600240a98e7e8013000c74381871d2e0724079807b00123a040e58e7f1d1a036c170817e830f39fc0e68e81039e3a340018e8705c2061c0bfd09902fd072620981ff1d2105fe0018e87000e38d4875822a81e7000c743805f036a05fc8028e7f000e38d48758e8500063a1c02f81b501b634340e588811d19036e0018e87036a1c9a003c0031d0e074474681cb0d8e39fc7408007200a1be2003c0071d32074474681cf1d2e1b1c0e58e8301b603cc74881ff1d0201ec0018e8700be06d435791b31d0a07240bf41ff882e103c74d81ff1d2507260018e8704fe09e40e440f383a23a340e58e8100f63a0c06d81cf1d2e39fc68686c7000e3a640018e87036a104c2418edf0d2a4aac8028e8b04fe1abc74491b301e63a120e8c1d11cfd07fe1be872c83a3000c7438285036a3a0c06d806a83933a2474580f384ba21aa003c00701b63a0a06ec6070881001e0e886c7201a3a4c03f80031d0e037474b80f3036a07241e291b300da3a3c74280071fce15641b88de504fe212a0e4c07f00063a1c354914320f6072474681cb1cfe1be47404167840a0932079c0cf018602cc06e8e970826103c7488e9306fa0f1474783f9126a39e421f40dd80063a1c0da81cf1cfe3a341148e82817b033c0618440816b09f45b540039cfe03cc74d80bd016a000a05ec0c3017a1d4c0b340bd9d32121c1678e8301e63a6c73f81b5017a21ec74580df04fa17dc0a980dd06b6051414a869f0d9d059e24380f31d3639fc0ac81671d21056605e81418ae208c2001ce7f036a38d43638e8301b6000c74a847d02b24014357806d078e) (q (ReplayFast.packedGroup 6 0x189c7f441d18c4a18cc31581d08453112421591230d0208a427746c79a0a06f2361c6a30b411afe28487d88d7b195c8a946bb8b2e1cbc70846b187123842354c7af226a3eba34fc181190d1a56118906b0a761542347c509067e447a343c5d7203117ae7f18d2a8b4316ec2fc45838a6e01142bd4209845a08222b9c63b0f7115be26b84728acf04840bc4561820a48da29ec53710b5144e1a9879089e31a2c80b85fc81ff18ec07f4491897a1b52246c4d121f5121e81184888907198c013447f89ea1d3a23ec3932275109e1c4913a8847164c70144178b6a3482209cb9321b628ea206c40d19da176c677440d8ba2175c67540dd883e03721f8c65b09350f9643e8123205d0f7629a85db0acd0f5e198808d0e16096a1e9c5bf23bd0f46258895286fb3ddc90789570966325a1b8c07d228d0db63cb8eac86d714dc89b436980ae11b4808813686bb165c18b434585560c84161431b9ece0bba18bc5c10aa10c5616386290f610c4e92d82c685c3135c33942798bae09e214ac04702dd0a3e15886f2850b0cfc579404b9656012c9378d5a84fb2134395427b847e1e9213cce330d1d09763e0871b0ec613c418d425784ae268418f899e84af0ca419189d0827f108c09f425580ce4b1a128c63b13c500162088004846f1d0c1d54233803a00bc099422b8fd608ac084810f123508ae4ac810716e508a61f886dc844f06bc02781ac844b03f47fd4217856232f492341ff8ebe086401f41d18e860eba035c2190cfa01ac4f382ca839b4abc1318636839326ec5d541c7866a3ef438c835c837f188c7f941bd89721eaa0dcc75f0aa506462e18fcc83134abc165417f872a3cc20b5ced70e5505a62298ce282a314f41d3857a809701540258174829b0ac491e4147856214dc37991f0828b18e46b741438b9609d209fc377244104062dd912081ff04243dc40f78062007c09840f381e6042408589bc81e727cc0838b74800f001c7628ebf04a23b0a069ccb70a12333a05dd19119a502e6313863505d902de2e285cb087d02d603280ba814705a40b5407b889a43ba039c4cf10d101ae1c8839908de437202dc3310b7e3c6201fc5c90aa900de11f82ad067e0c8c18c400f8222269a006c23f1ee5002e10b812f0595002607280a2800f001c7b482551ea1001e12b82531e9d00161b683dc8007003471a800300e63a2c13e80051d363a441df8006800b000c13d8e8d04ee3a2413e8e9b04f23a1c05b8e7f0012034c06280bf001a38d40058d250aee0f4c17282e7245a055c23d803716ce1aa2001c05b001a00fc7498e8300f63a4473f8e3500063a1c00286a920f61b241b9842108f6156400786bc807f39fc0068411081e01aa002ce8300063a1c73f800d1c6a0544004805b00f63a44069806d007e00147478fe71f3a156423d8e7b200a1af2001c00d1c6a02e402d807b1d22000c74281f70db2344411340039cfe003471a815100e63a2c05c800901a6000c8d986b10d3e02d47448191068a3a3205ac6b10d3e01cc74580b900b601ec748800901a60c4c1e985711d363a642fb80b50d860d3c82c8e8c8173016c05c8e7f0012034c0068e35059e03cc1428e8681e70b3c03d8e91017239fc00480d3001a38d40798e851d0605448d980f721ce1aa4686869f20f6051423d83171d3203fc4248e9a81ff00240758e8b1d0601ec74885f7082e1b0c74b81011d1903ce03d8e910db23a640fb800d1c6a08c42bb81471d3501ee73f800d082a104c035ce9b00f63a5a02dce7f001a38d40ab8e7f03a201ac74381431cfe0024069800d1c6a016c37e8005007a3ae474282cf20e101ae73f800901a6003471a8e83037201aa01fc00d1c6a00fc07940f7827e424c8d940bb83ee22fa039c0eb001101be25684b918710026712800900e63a1c006806e80e7019400190e11d2602ec0398e9081770194001841b01a200b40108e990ae21cea039c065000602ec74b841d245e03447448021000e01ca05dc009001a38d41df80071d36221413e840d00fe221c0068e3500b6440c88080f704fa221c0068e3500b61e64354855920d63a1436391b280e73a6c2d3882880133a2c0398e990c1a002420d8d25017500260398e991a4a002430680bb854610fc07f8ff280133a4403980bb019a032474c800d1c6a000c11b84191d2e3a4c0a6803f007a00220a6c0f30d521d0407bc6bf1cfd03ce0068e351efe3a0a06dc5a10d6102ee03980bb1d0e156400180071d36158c748841b06d200b41d640bb8ab201cc74c906b1a8218343a482a280e700840068e3500060efc0e6400d801a3a640398e9120c22252039c41b01e6003607489131cfe3a0c0a9814d1d2e003474580731d22120c2c3800702fe18342cc8e9b0eb6135454c85d7153900360068587000e3a6c73f8e8301d2054c24e801f07ae26e405d400d915e221c2c380071d3639fc7418153029a3a5c20b81b91d223f94241801d009a1ccc747887706d63a1c1d0855901ee0032039c41b02fe210c03940bb81b63a1a003c0bb1d32001c3018778800f3a2c301841f000606240de80d1010a3a2400384911d0d06f674a806300ce38d41de8e90800f3a54301841f000e220c0de4007800e39320dec279110e4534387828f04a23a148758e3507860ef47478e9106ea1cb20c4c603083e1104745852d1d2e3a0c0e481bd037e) (ReplayFast.packedGroup 6 0x13f426c81b30dd222da45fc26f04e6038c15248bd81a203943c5489f81c602a200bc017113d228600b89e2913b005c4f345d3802e174a039c01700e51a0600b86808f1b005c3c6404b802e012a1f2c01707c921f600b8b9880d7005c03541b9802e06e20a3c017028d062600b818883ff005c0ff4225802e0892433c0171f4d218e00b924890bf005c45041cd802e073210bc017042d02ce00b80b29063005c4334817802e4b3a3afc0170ebd204e00b8e70900f005c43e4803802e4aca3f5c01710c51f5600b8aea851f005c14747cd802e4a623ddc017255d10d600b84348f27005c9374781802e43e238ec0170f751c5e00b8fba8dfb005c37e4711802e48ba328c017173d159600b916c8a5f005c3c94385802e1c42125c0170e2d07a600b902083c7005c7ec419d802e3f6a068c01701a100d600b8034832b005c7e14137823e06b2077c2b1046d032e0c081950e3a3eba060c5cb014209ca033c3230495018e1c6904a804b08b492b4023a13a163c68f85a0802f032c1c28063002e38146af4017802e018c32c8025117e37d200bc02500c622fc01180170cde135c09b885f0f9901962a3867e804b018c3288503004a0194163806703d1019603186510a06321c077402580c606740128d97102d00960ce81e300c6009490288bd102d0096012821900c60e1406085971b3500960f18df500c6381432c802500c63814328806501dd06760ce8063187214bc1c280c10432366a297c47b03c6018c07780250cb237d2012c0630cde14bc01241e380c622fc3289039113906760ce8062819b14d42b24063819a20c43e68c9703c603343e68063100637cc27380a283c703343e6883100c6200c17f88070e5637cc05181e309ea13923bbc4470ae5033641880cd23491bb610c85c91b2103361c283630942033482a902f1be63e840828127102503363ea87770a5e1fac37680cd018219fc39080b705451dde1c287eb0dda033406088a50f020a6427f87768fab018c011801702de3aa409c87d501dd200e4018830996f171c7e64c9785fe201a401c7cd060a200a032c50300c91fae1b383848fab133c3f587d484cf1d8482141e3870a1bb406081e30cfd07a61c280cb01de1cac6af41e386ce099c3db82a280cf019c7364025802e009410f86ed17cd02be0f480af03c5321e81c80651be930e637685970f6e19b472286251c2122fe26e91a48a03140433f482b825a22da0a1c0a10285207e2dc8daa89e316ec27847eb824e1faa032c06700ca13bc459480f825a47647974385901e49b41c24813903e41143d0874d102e1f7c4094385870a20c4936880701960d2c45f880f019a165c7ca882b0bde0cf4032881f0bae36c478e48bf81960d2c0338065100e30e445f8c87077e3dec78a4c8780ca018c72a82db1c9130e6033806500c630e416c82d71c8e0efc7864c3980ca0b6416b8f12917f019445f8f5c986f16d42e785f8983b129c70349a993520cbc5684baf824e0b345d5cb9306cd2e76093893e9727024c0b74b6b8c6618a43178635030a16025b3c60d06cd0a5614a81b296bb171c1c984fb1da52d461978b50916f13f423c489f81f6119c34048378a7607dc2a841a18342361a41acb1d233a0c0c3cd4733858246720d0c8b70342066474f4579815a098a101cce7097a32b20acc0ad0025001e1ba8fe100e22d74399804d02b243ac031889f06ea2d9c2bc8577075611342678ff716d6049c08a8b93040600d40428081004209b40038835108a0be441b4b93815a42925b5cb6710d219f47174b678736171c7174b5d809a12741ba8fc9009a018c05f926f20ca0bb25a8d00f021e1ee25a3c1811a312c36063834883bf010c0cd81de93e70fbc00249e78cbe126c714862d0c6a174a4f1cfc308ed174e2e98d0693b7292453582fd153d274632e82b105d926ee195832514ad26e64c1899905fa261a1c1c383197926862d38412933f2af4513828d14ed255e07e8eac92a7119c7fc49519d5a21042aa49398cb236d248dc40706ad244e1928321137d1dd60e587749107220c78048bf85b63c6a457c0f311be043c48e41aba13606aa452c0eb0881228e252901309020f2244bc76d0a412256877863110b5224e15c8102911b17343a044bf911a131425f8b70911b246425b89149117133403d487790ee1e82444c5b704a101ce2268073099e1c6c3c6837508e121962878864910f16d42db8b68910b00c400f813891074b147144079833e01e2440d011108121ee2268c0e90ef1d346bd487590ea46ec084810716ed21d64af88e1021e247a42ac1a11b99212e31d863d16a5212631d863d1461210e53a88fb060228f2414ca6710370c0c51747eb9fa222921a2c45f1aee0d123dccd7705851ec6314862f0c6a059a3d2cb4706420cbc4ed479d89862cfa242c44b0a1612123c8c33f20691e3608a812500691d4e2de878c87bb19241ee474f894a44123a0c64b221101e60e080788adf13d42b740dd81d603720dfc4f7037d054632d81508e67039c44946cb82da1b2a396c4fb24891c9e8578c1c8e4b0a646de471b899e437a38cc65b10a91c3e226908a8e17188c31585e90b0210a42f6470181ca472237ec02d1a4d1bee15c82ee8df317140e146f78b7a3592379c6391d691b8618f8b0c8dab197c93143d187a24982367c2f924bd1a0602a900089df))) (q (ReplayFast.packedGroup 6 0xddc5958dbf1f8e085c87585e500261c9c58383430f01387629b85871be710cc0c74915922a0c1c5a94de59d9e3cec0cd8f4a9a770d0c1744c47822205c2037c06f188e129c61e49a18cbe34ea381c1db0a4d063e2e08e110e06154205ac18f016a38a44d08aeb031e02d494a4ddfa1a609c24d0c0b5031e38a433180b50b82161c4d08e25209e38424d0c0270b82161c26f89a11c4a0ae4158855112a21406875816e831f02d470e85171bca063c2e08587175a2fcc010815b1c4a377c70887931c89063e2c38663004e063c70e8de50b822fcc331874505c614026f2ce1d016a198c27484e70cbe17042c387b31bca37cc15881a89c3b198c01380b5031e387471e4e478cce0b8a71ec7b30b82161c71e8baf1c4a38442a881730352391623790a71bc938963198e249c7b161c2e087b31c7a0ac46f286230a0138f671a855719aa220402681749c6b0db40b94e1d8b0e170405a87b31c3a198c71a84de9c7300842c385570aa20e643af4e35975e17046f981a91bca188c3128e339c2211a6234867e9be7155c2a884610c5618cc6f94e1d84fa26846ffc6331bfd37d601085871c39063e6fa80b5031e38a628b830725252fce8ae80710aad145e2c688f6886f0e4c5f990ee831f02d46fa85172326063c2e08587086e05ac1588fdf1bca0b8c312867f07fe384221bc7b30b8200842c38e29071e0e5c3c98de50c4a154410f883705d20d0c21b4e29a0c6153c0d48e258c4a379270ec0350ebe0e3c7084e0583c614e41474dff835215420c7cdf50cc617042c384e90726153c315818e9beb145c33185c11a66137c6b74df38c4a0c6a6f3c83b15310f9610a83e49bcb1a541774de18a9e37563128dc58c6618ac318831a9b7b14242994db180aa05e2699c0210b0e2eb41c98b5d0a9e14ec3c64d2f899e01ea441c5391105145e0108517071e0e5c3c980b50b82161c4d0d2d512af20dc91e4437886e10bc06845178b0e17042a7863320c607f496a80b58cc6009c2e080210b0e197489d91f10a6e016405a89571342139c8c98517175a45ac11690eb05c6346a28bc0b50cc61704013913b23e2255c4d0919309ce145c02c80210b0e21c48088fdf05c6085c2d449a180b214dc32e80210b0e26845d6916b0f2608b468d8035032a1e34688ce370205268602c865d0736137c8d190eb05c61b340ba4957816a198c28b913b23e20164013802107260e3c26f91a30f2643ac17185111902255c68a81d51e95255e89d91f100b20e3c010865d0b0e14dc05a916b045a00d433183932346137c3d6d0eb0aef0b8c07d8174816b198c28b913b23e2016429b865d0b8200842c3857b016a1eb42bb8bad089a205c85292c308791eb62c3865d227647c402c85c100421eb45d6844d099e1efc3c9922b039e21623d6c663016a161c28b913b23e2016401385c1073621c41d390eb07e2476c10388b105e322040b740b58b0e197429b857b0a2e44ec8f8805900420e4c1c78793016a13a43a287ad214a0b8c96182f08f5b14dc32e80211b6102d628b8027004244ec8f8853700b20e3c3c9885907260fe48308403086e1eb4640828f016a255c0b847ad85be1c9c71886071bfe08b41878d111342091205ac5370cba00842c3929d091602d46f74517a27647c402c85370cba15642e082cf0042161c28b8d2f0f5a2eb48b5822d21d6346c01a851122be46e416f80ed05e60eac148834104411eb6697913b23e2016432e85c10042161c1cd88712022137c8d183751bde43ac1718c81042e0b943d681a89a5f44ec8f8839309be468c87582e307fe1eda28bd13b23e2016429b865d0b8200842c3857b1a66145c2bb8bad089a205c852834303d234bc07480e50e4d15de1cd887109d21c642bb81508a2f44ec8f880590cba1704010858710be08b48758517175a486401a4517a3e2197489d80590b0e14dc2bd85c1073621c41d388b3126a145a699c5870cba14dc2bd913b23e201641c78d329b634a7405a82ee9a6700843c98859068634ca6ccc38b0b7e352a2efc5b707aa177a6c9c32715993636197810f0ae5362e7098c229b0f0cc46cc4d8586062df26c1c3550a45342e28481db18a12b9682187631015095e12b8d0b064a0cc45724d818c8235a26bbca39060a23da6b7c17302ee01247f24d6d8c0e0d9a6b2d0d1087934ae695832d0642284a6add1b7151534fe1a183629a7b05bc3b484769a6700843c0457b8bca0ea42bd4d2f804203424b1c963060a4672695ca2b0646283a693c0c3018a145a239c6370cf611ca692ce310e4d34860ed898c9a37065440b49cd939a1f0268acff91c7a258a37ec01f0df9344601083e499db04bc6764d0d89f634342398471071a1e32686c4fb089e06543c6839508f1063632e916b031a113c1ba8c0e9a170cac12b4d098036026c0d545778aee0fc2683d08908e533fe340847699df03e40c943d78b7e0f5a676c11b006903fe22380fe99d709946ee4ce38672142462847b9888e043c3dc845a99a71e4c31b4cc988a6218a2d0c5d10b410976192833f1baa141c0c0825c997b13d465e487b899621ea65ec4cb0a61325e27c83630f660d340e58433035e089c5774c878f1638e40c890b69873028427f81ae90fb353c43e8c16973f1e2c85d817097331134431485d824e2172575c127205d279e152826c93c7141429248b78242) (q (ReplayFast.packedGroup 6 0x30742cf858f152132367d88a74983b167c2c78025144a294c55c8da514c529666e0834c93530e248f947199e5a2e1a214c9a908520cc44de4667804a163c332ca5305f246522cfc0250b0e29642cf912d2385167e52c859f004a48fa2cfc66723e2393452c913b0712198c01380250b0e19944dc8c8d0b3e1c644ed8d6d183a17343a58fc51bdd1c662c391f1042a08bc29b87191be53236198832b1429167e0128a590cc647c4332913b07120d1c0fc8c8d09be276c2238c1d1a961d2c7e291311bde3db48c4859f155937be898868a991b00948f88e4d227601641c48c8d1bde39145288e558b722842729c303159d393652c8da1804a470a6b6d071191f3e742bf4a598f6600946478639148e2a3c50c8da314b1323e3d98c8e8f730cbc3dc4ce985f22b3a647c4bd1c9a47c489d80590cc61704012858720c2323c10a822f15d633a43118fcd07360dd46b6857e99d3137c171867f07fe0e6c1ba857f0c0e24d46d04c8f804a44ec1c48ce9191d39363d9858723e244ec02c8389004a323c6f78433073641c438c4defa3e244ec02c83890cc6009c0128ce9191a37bc5568a61132a09745524def9bde391c72285b912fe287c12e8a1c9c8f0c94191897e9c8b481c1284def9426261452e85b90662448a674c2f91476283c6d28a2a991f29445088a410b720c8c8918a4a990f0c2408f927d0c5e321a646c0210b0e2dac1d387ba97130e443e648378a6e00842c38bad0a9e45ac1168836808f011c0d94b27871e487a578c0fb0265221e4438a3a95db014402a81b295d714dc6f7837522d524564c38a57030229b21d5c3ab122924365c48a170b6e2bf20e6c1cd19d216dc647483f88aa268241bc391106d1fc61c9921e88a306542384429857a0cb44d443e58a72113c80a43ab8b6a16f4593437f92f216e448641cd8b6a16ec646418d865a0c8457640ef865a0c8457840b586ea2272012c0b510ca02d40e680ef004a0634010837f0cf20eac1588c81089e11440f187f0875702d407781cd004a0634726437f8a6e197401085871c5e2eb42a78bf322d608b441b8e45225a39320c6caeb09b20dfc2e4853709ea161c3f8818d0a9a472c23c437f89ea00842c38bad107e0eac2148217832a33fa012c4f5004211342658d890e1e219460785370722205c01291691c8d0096010858700e61efc022802481df02d443283e5016a0dfc33c8587225a14dc010872b051e085c077437f8cba0f942c38e2f0562008429b854f06fe44b405a866317e63914640828f06f63fe4272815b235d39160fc82450b1e43b4512437f87ca0ac405a80210b0e1cac10a821d1c8a19e4640880706fe392e7e382170bd939162c785870a6e153c1c483e50e56410489682bd016a28944cb8aa715220cc42248e451f7e352a3d6c363049614c21f2c0b510ca02d48ca8e4b07ca172405a919524ee1de668a836687cb1de42c385370a9e0f9458f87ad21d602d40e6816f232a220493b84f90cfe0d9c13289328f5b199c0108059071e197401a8537039a02d42c387ad09a60e3c21683aa87cb14dc2a780590cba2cac0d483e48ef31de405a8e4da32a392e18291ae9c8b163c25e8a908ef3161c29b9113016a46543bc927706ce0a8c073816e8ef338bc2e391f31be20dd47e38779042e10fa71cc4d302ed073605a81cd10c937de2e48df69c5314e429d8cec9c3b375490f4d1781860a8a68ac0eb05452ca67e08a24922b33a42dc8b2890cb163c2c68ab48fe314dc32e80210b0e15448f9867907320e448b98d1a81df19741d58b2b01de1fc241bc5370732346a1d5c3ab0fe110a629b865d106e00942148dee8407130c10143e5843e20dc91e916a839b14dc05a86630b0e07342e4854f20c2161c29b9113043617242a78b1f042e197401080bd08762294220840307260e3c3c980351fd60f94274874505c6174c40b82371a2a345a1f2c65d07ca0d24131885901f6137c0b843e59a0605f407d816e839b02d433181cc842f106c20f8fc6839b14dc32e80210b0e10ec2e3921f1c5e0e4c1c79061039a078c1f284e90e8a0b8c07d902e839b10ec2e38e2f0a6e487c02c821f004a1de48bc418fa152245205ac0b5031e073421985c109ea20fc33180270872029410b8587175a21940108b1f032a38a467fc78d02c5085e21884390b8213d441f80210b0e2c7c0ca8bad0f26320406890af042e181c1d58fc690cb0a64857867e907f006c1cc877b8ef638e20e6c0b50866198c0138fe30b82161c0c78bad09ea00840e68e3d0712153c878877b0c6214ec3cb8ced08ed1dee2c38bad0042153c318862b0c4a33fa0e6c431087217042c38bad0042197489d91f10a6e016483080d1042e0eac8b58fc7045a181c0ca821f1a361c9c0e64217889a132c432418f816a085c33180270b0e10cc0c785c108621dec2f8860e8ef702d42188439042e198c01385870866063c3d985c1163e08c470e821921ca1dec7188f211c8a220441f4e458b0e378270ec0b5042e198c01385870866063c2e08dbf9c4a15420c7c5c10b0e2c7c89d8537031e09346df870104e136fe2c3913b06ea181c7e342178b0e387429c8e11071236fc05a8663004e085c71ec6390b1a28844c98dcf14fd38763318027016a085c6df8587031e17047124dbf886602d210bc0210b0e44ec8f880591c3a00c41c7837906ea) (ReplayFast.packedGroup 6 0x20f47d98bfd8c7219a43d08ddf13ab1d346dc82191bf60b1c1668389056a0acc0828123006a117c1c789d5242230aa41ed1c300de191c2bd8017024e01ac41e825717f920f603585b9115e20f43f6406b80d636e410c8b27138e2ec41cc87ba80df15ec03784f9238639c608f91ed036539b639681e30e39008e2e880229c9b171c713906296ab04845a9c4d902e501be323857b002e198c726806f14de19a43d0874d16aa2d4c53481bd0b72471c166821914292d563238e4d0af6198c5aa91c7127f047c49f4b558cea005c52b4b53820a047c17c8b5319ae2d520bfc17f059139363318df3238d391e25889469c8b12c446b47ed8fda0b2271ec7bb058d38a671385569beb13a424d4a5794de29a450a8a57064606f26f9c80f03620e443ea415582aa45a40d94ddf8c72261c6b68a149b8f0e443dd4a178b6e285a2e2c12b02321d7a14dc5c50536313e3d8826e95ff29a43ef8a6a95eb0cac19389ac92bb16e42da8afe915f16e42db8af481e722bc079895c97ef16dc61a431d989e0c745fb48039b7217242a88633100536962db8bbe9b4316e42db8ad89b270cac19489a2900748244014d9186560c7c4e04d8786560ca44ce4d6d8b72477a699c85b0f9638a475e4b279b8e07fc01f8633001505fe31a817e910714dc441456789b2159a242c64b09091c76396871c92a7171c699437986f2254a01ec03d1efd24ce33d89328e5b14e459346c7889e1cb225cc4b90d8d217e32f885e90a30ac44284873a27621ca648c6391921071e18f81c69acb0ac496a406b9b7201aa0ffcdb903fd033632780cc8fab1f543334d4b80ae1c325f8c12d1db91fe629b87f895cf2b9c57b832317e12b9e194831f15cd344e4e1833115ad2e565ca83251385278657b833113c133fe7c88e6307723e2a67dc6330c5218d41c390850b0933a620f843e997b18dc1bd84671be12ff67db87aa8407198c101413fa01a04fc24f4163824e47640b147ed8c6a1cb40bfc2b319da05fc3dd45fb8ba21e3c3e087ed0bf52fe62278cec974328f41908a6295f7391c4c2833114252b366c98afb15992d362e6923a81df03bc5a6832315a12d7e5d08bfd16bd2e8618f832716992d2e0938d889667073c1a64ae595da2b561328cfa886f171c21b45198b6a1462293c1d70a4d2b0e2e89180935f2d2c4d74287850e07c42d383708e4b17146ef8724958302340c08d12957f3b6c5fc8eb11e512a062c68a4081a7034c283905e8a2f145c4d8c32f065a25fa4a5c98306622842483c9890b6e265228bc51713012196830872690a7214c1918321157d214e56a832d16651f4e1b181cf093d199e16382cd02521eea332c1cf092d170e2e18329063e2b522e1cb9506462b5a2c7c853232d163617e8a568a2f0cc41928ac0878316e454040178782005c43243c18b1e145c24183c08a2f161c37643c1878216342c78017004a293c17e82ff14e22ebc28b43c18b86163400b91e3144229fc1e08665071616fc8918aa28ccb288419889928b8719942e1858f002e00842c382ff0a2e364410e82151bea00c440346658b1a005c33243c1878238f2332c025149d167e6ef826e8b1f005c9478017004a16343e9431d855a08fc0c0831c8853172c38f43bb87760ca41938ad087772bfc1968b5e84f714dc3f84017802e163c012858704f644b4332427b84f6005c2c78025191909ee13d80170b1e009452982ff235d0a561c882b319d909ee2cf8baf002e161c2cf85370fe2163c012827b09fa048414a427b961218e421487af226a09ec31c87af226a0be451d8ad1006e2d3213dcbeb15c22d0c4e78ba104f606045f041a98776397a00bc017004a161c89681a92385179607290d283531ecc00bc59f004a00842c385c1227647c45d683990352005c6d08215032a33fc2bdc57b250a0bfc521457ba50623aa00bc59f0352009400b84f50b0e17045d691f12276008410a867f045e33b43118d8915d5005e8f8859f2276161c01280171ada15ec2f246078e4e0d922f2c0250aff199c17c82ff11c915ee010847f0872181c1c2835e802f170489d8587175a47c401085370cb6362465e857b002e143c1a690a48353198c0d4859f22760e242c385c1175a14dc3f891f1004e009431c8257120e0854320894b0afe17942e680250c720bf46f7890d2235179629b822f0ae915fe2f2822f083615fa4a5ca111306373c52249078352198c013913b0712161c2cf85370fe2009431c890705f20bf46aa8ac31b9e26c2483c025035228a41818a42835344ec1c485870b3e14dc3f88663004e18e40d48ae50992130c483894b1b9e2642572cd4b0b3e44ec1cc85870b822eb48f8802115ca085460ec7bb19da0b22572d1f10b0e167c29b87f1227600946748ae50b3e00942c38c1c9a9706a43318027004a18e45268a511422260c94d88e703ae16e46c34c1d8a6e1fc449a865b0af60d346b246679cea28a20d4d13b0712167c2c385370fe2198c01380250c722ebc0d484c31322199c17c8a368ccf2b6c6e78bb88353199c8f8859f175e161c29b87f119d244ec01281a915cb35b42e68d2b0c720be48ce917e8ccf167c5d7859f0cc6009c01281a9149a260c5258a4115ca29220d4d1f12276170429b85870cb611342678667035211ca333c5870b822eb4010801720c20b8a2cfc59f183a161c8968666983b)))) (q (q (ReplayFast.packedGroup 6 0x182c339843307a239ac89d88ae8f030d8c1a184310f0119862d782e700aa0d9c16281330062183407e802909c248144038c41075e19846154c418b5e0b141b382e700aa04cc01480fd0c1a201c838913b01ba323a403c5af05ce13841be82e306c60d0c64087811baa38442178e6a85cf201c54085af05ce30d61638633062d0b9e0b782e702ed30ae33991a305c61c846ca83ff0e790b9e2d7836718562a041b182e70c1710cc3058f21221e38c2173c29d058a0154838906b05ce0d0c89d84330e7a37c48dc802d1c4530ae61584de98632aac6f38a8c98572a04701836302260d346b08e6d12692a06540836697b718dc29c8680950318342d7478989421e2471f8a80978f2f1c16d82d71e2d2f1e66d8f588e471c8c1664b9b9aae2e6a5dccc9b1996129465949798432177a485c9790b7a242a5cfc59304612e763199112915f0ebc6ca48079aae0b3409188ae8e870b3409182c705661cac40345af8b5e1bb43bc45af8b5e1d0c5cdc2cd172b0124457cfa509391d0e6ab85af8b5e1d0c5ca88af02ed201e726838f1ac2201a457c2c70c5e1cac26f836706c632dc075886ba25e10fa3a1c86b06cd08de3a19003046d21ae10c886a8b5f22bc2d78e03172f1ebc2ef45af915e380c2d7836315eb02f41a648af95ea22bc5cac7af0ef122be163872b0c5e0d9c45785de95eb164c57a4b4b87be088257ac219007727242ef4039807600e40014a819cb239bc2d38e6894af015c02c82cc93cb378c7204973883a14c21c6c5d1203105fe236838d02fd259e4b984c50956259a4b9c973096633124edd16922ba0b324eac0c51b3502ee8c880ba93931cac1588659137741ac17749b9950a0f54554491b8b162ada48ac64b220d22be6fd85c90432062414b8be71236228e8f281c28b5f0d9c26e85af0625228645283668177330c28580ba911316148d590711b65202690b86008f7701148d547af9bf608646a582cc8bbf0d9c1b18d170699170e1c588a28b1b15a411844c1873e228a256c4ad1d7912e68838c30895b1f2c1c984fb0b8e2ec485e8051114247bc00444278c861914624406b8c8a12b43d5405b80b6294402d806b0af6005c8e1858d084e062418e91850971109e2c6805b00d6005c2798427063a12e637984c100b645d2213c05b00d613cc2c691c3098218e410c8dfb059a0b1c1c48427020a0a9c3d79135097212f4128406b8cc601ac01384c100b6005c2e18433063a368452385cb897a1bca2e1c57b2386198c01384c10432062458282cd058e048c14d80a50df116368e1806b0af613e473844c180d6016c2bd80170cc62d5426091c305fa2e745a58da10c821eac25889da89e716d46d244b9974e27145cb8bc503021b820e4c7cb1d7a216c08a81250ebd01ae035805b0af6198c8e182fd01ae15ec03591c30312016c27980171caa1bca035c05b0cc601ac06b858d00d6016c00b86390392368421587ab0c42185c25c8bc71772170c22c44b980b601ac2c681c91b4212e452285c380b60e2c52341c9802e016c035858d039208646fd82cd071204142e18bc711122ee22e1cdfb0712016c25c85b7148912e602d80170972291a0e4c6630392355484885b7071612e22c6c05b0af6470c279c427127e170a035c05b0af6005c035858d173a37cc6d085cb098627245dc8adb17b62e6c1ea8181047e13ca2e5c05b0af6005c035858d173a368409387ab0b96133c453839107320b2440487ba8b97191433189da8b1b198c0e48d550b6e130c379406b80b615ec33184c10242170c03591c689830c745ce8af5166a0cbc4e144279b222e5218ecd871a250bf63e581270fd9016e17e8a7305fa016a0ffc085010209ca02dc63900b628546d1858c80b715ec02d91c3031336e410c81890246044c0ff838f1c79062610c85cb0596062431991e0831308646dc82cb031218cc7a1406f843239ea02dc2fd14ce005c02d84c1161201bc31c83eb0d461684646406f80de0c748e1857b0982095c269811f23821e2a02dc2fd0af60c7426091c3190e22bc331863914da26e450a8a6707aa177c02d842714e122be18e857b23861304643825689830bf4037831d0af613044dd88af122a16dc53349158c7213b43498a81122a45f24ddc4d313a9130645784c10c8e005c33190911aaa12f473f48af915e198c4dd89b8915f01bc2bd831d09a622bc4eac11f173d22be2608647002e198c01389d5115e19a24eac675002e1e843a689d50923310461a849118a527563d386a323d122be25e909089830c74037887b0b920e441e78c13068e004a18ec2fd13aa22bc52b84c104ae130c4f28af90c7213b4349831c94af0bf4260857b00de40ac8ea49d585fa27542608663241a2e742bd49d58982198c26181c889830bf43238017098222bc4ea82570f5527662c787aa93ab1304457806f0c8e15ec00b902b14ad13062bd91c3173a130432380170c7219a44ea87a0898315ec49f84c08c2330ac7968c2e898315ec03789d90cc607246aa84c10c21276681589d89cff16dc3d5406f85fa01ba73dc5c7058e39e631982b5056615541c78397006939d625e84b116d932762588c9c9bbf16e42da8ad097fb42ec3b5827482c71f2c8f78d0c80df058c2bd91c3194e01bc323801717f9058e0b191c2907b2eb410b4163907a058c2bd483d80de191c2bd80172386) (q (ReplayFast.packedGroup 6 0x1f4c1a640c186ce030406e800d019638e432f82b102d640bc3958af105de14dc83540cb89ea21ec0a384010cfd03061b380dd001a38e406e81e3018208740068d6106c6064406581b1069a0b2410e800d01ba35840fc8133006241c4067850f075a182c24b40cb8532003406e8d6103f206741b183331b2e18a431982c5069a058428787d3103a09542508e110b0e032c57d88fd11da07f62df86f28183003406e81e31ac207e41b182cd058e030489786350c52143c40e84d30e1a007c8f889c683c725e40f141f9899613d43d641e386ce03742ef8fcf058e00341b181470f5e37ec6dc84d304aa19940604147899613d446e40dd801a0374311862f0592051c0f1903907b219b41198b9f05dd078e0a380dd0c5e0b1c0f1821903d318bc16382e70c0e18bc16381f9048a0b9c0f9902d0476066c0f4854b03c2009450689ab047e27720f4c62b0cf218342a741e381ba18bc1638219100d051e06e862f058e0d9c88b800d028e35fc311862d002a463c806842f0916181a0a3c0dd0c5e25e4163401580260b7c39390710029037600680dd2072195c1ec866d028e40bc0b582b104662bc42c682ee828f03744f280dd001a40e41ec8b9681bb03743958219001a0374395884d028e078c38483ff2275078e06e82b102d61cac00681b1030b19841b340dd86ce037415a814703c61834396873a81bb0ad46b081e30fda00341d481e913aa0ad46b081e3001a196c3f681fd001a0e9c1d4865b058e18d431981850c1a03742ba42b58836078e1b38d6103c6003415a82c90c6a18a44ed848b8fa607a215ac7ed03c6051c6b082b50226183473642b5801a13a41b18665069907f6162819d17b618dc08984e91105078e6b081e30b32051c15a81fd05910ad63f68d6103c60ad42cc81471cda086408984e90e8a1604051848a8b03203c45242b59ac2078c2cc8147058e07f615a8e6c83c7003432d87ed03c61d0c16482c700aa41c4431802f03fa219c2c0860506cd1d0e006865b16d618cc1b383630c0a22220f1c00d0fda051c3a181e30592015410a886283c7051c3f68743056a078c5b5854b20e233ea3a1c00d0cb60b1c31a87431be9218e32d82c5044a218c0898df48fdb051c6b087ed028e295c6b084fb0e12166408d8e6c89170d7c199848a94af00346998a5711691fe615887f8950316ec4044147828e10ea52bc2c50ff12796704800c93b744bc1b149c783d20eb43e94147801a0d9c14e89c70e5640bc0b582b10cbe276c39e89e5028e09f24f2c02b227635924edc65f0562113408d8bdb019210f2433c65b10ce16124eac2cd05920d8c0e78b9309d2207212aca5704a9271e49a8d5e92cf2fc43a282e291bb14c4075872111a3107421f48a1938e08645ce482b88da39aa407c0c505451eee4dc8aba8eeb36546f18e6713c901e67c18f3d1ee63e5c78280791da1122e47d88fd0b1223da21bc48b0b0106c610a85370529000e70d8e1707723a9c00181b103363b8214acb85199200d20d8cef307723bd20bfc29511f904b632d87bb093d032e4718a1d143225fc5088afb0196284a094c5990aa100ee01d88fd098623d201dc4c9098a2ac2006c00d1ab200ea006c03b001a047c8b440c18e560d3201dc00d025213fc1b1803b205e33e201dc00d025a20ac21b812902fe13846a78775022e030410c8e6d0b2600ea060c36306ce353c3958667006609340609183203e0a8a0bfc1b102fe203a094c00d0eea228409482190ef104a646e81290e56234246ec36709f20b34572878a91a30d8c1b382c70c5e497467e91831aa122860068437105637cc270412d9056003445084f906c610dc272812d108e33e2450c4df175e139a415c775001a20ac337887d0c461e02415c775001a20ac450887d071e35343ea48a1801a1dd443e843a9057003443e800d1056468c17187750f031ca421d441b883622823bac00d086e1dd42e085971be619b4902862324b91dd6013800c886f047c0b743778b2e009a14ac8f9205223ea006c00d175e276c14a42b394ae021c1bb8c1c852b003414a8775058e13d431787b7056610dc3bac8d11ac200343ba82950f02003427a88dd181e18b43db48dd8f020a5446890710c1523463c0800d052a13d4817811b11a21edc2a5839103c200840f148d1801a0ac43c0829509ea1edc89d86231375182e3058366919b14dc64086790a9d1e06159877885cf445c1b34295801a0b9c39582c7059a358414a82e7058e00343c086330c6a22bc00682c70c662ebc1ae84e6915f11c433e85548f030b9c15984378e56177a173c8af001a2ebc21b84e70b5e0b8c17380590f6e08541c8846f11990b9e3c088af001a2ebc21b84e722760b9a3c0cb67115d10de45789ff115e003421b866d0c521894164846d1c2110de2cb88ae87cb166421b843a85cf0b9c09782c5042a23441f2878091a3375480a8627137523368178780915f0acc403c9d511411e066b08c1c8eeb016410a83911839198605f82a28567003410c85c9058e0acc0e18c4f058e0b34097863310b647da2d7d19312cd0b9e8ec8474841b13ec20440db81b60832006c5af001a2a0461a400d85ce457433082e70b5e1ecc0b0836706c60b2488b87b10eea18a4540866d09ca0f446a188e111ba23444668017001919862d782e700aa0d9c099802900621834330878120e2) (ReplayFast.packedGroup 6 0x3ac46849ab8d2a181428b91f1161226aa3cec79d09a646a40bb469586ce198c34a85c905320a5c714859906ae270234ac605002e26c220ec4f508fe1454075841d087e170430689a30d2a34ea4e0d2a504e526c632086690f42145c4d887aa84130adc10449b18c720f024d1d1ff08fd268622684cf0cbe48aa48cc44d123221a24cec6ef002524766c4844d0996246607b89a09113007401791e50371214e26988828f3b134c0b946478c7236022b0c0270b311196232867e869b12841a644c989421d1424bc88102e90d360bb874483fb132472241bd8992391a077c4bd1bad035e30291c301ae06f424b860501de1e740fe40d78c0a470c0de866301de035c0fec6050cc6125c01381bd118229445228017136103be0de8663092e03bc01384f30b92181400b84f906ce0d8c43e925d0516460c1a684a10dde23040d681cf133a24740b686b2837b125c30280170cc6191c17c8a3b004e221c4608a2b067e0e32077c4970c0a005c2b080ef037a1e7442981fc837b005c302856101de214c5898641149a06f452340ef892e158430280170cc60bfc17c89a3004e246417c86470c7219a43d08889159e03bc1f649a38c0a158417c8acf0c8e005c4d14889959e1eac33487a70d4622224d1ca37146234ac0de479d8f3a3ed481584c322c52466452902b0986246248ec9c7082e46322b0c0170c0a125c4e0805b0ac221f4250805b1612268c4f2891d138d268e5a18ae1123b0cb4379456180b621f4250836705162c2432382ff05f215845aa891d242a19a22b0c2f90c8e016c43e84a109f22c2433487a10e9a1d8c4e38560933b1cdc5ef458d933a1632279c4f313462faa4f2c73715bd278633a8a3b07ee0c84601441b84060fdc20d48899476168444449d58f062e224e3c737147515865c38b6916ea158451d49c18906125a4dbc4fd007e17147c0441b8836320a4bcc5c90a761d7c04d81c28e331c645ba4889958a0c8c5a445619f9615846bd45cb92f22b442df8b68892f125c44485cb148d26c632086691a3e16822e5c8890c0a005c4c18a51148a28a419785b70b9522264448605002e0be44d888c11476146439b49b1892e181417c8a31130228bc44489b106621ecc50749b185f212f43028a3b0b6e26ae00b86f2934b12c454349a38b6a16ec5de499d8b7a16ec56c497b865e0c844e0490b865e0cb44ce48ad897a22b224bc88912f61ecc485897b0c0a259c4be849714a628a452289830b760cbc64844978cc6172471483890c0a005c32382f90cd228bc51e87a10f4e16ec34d86a307ee125c300497da3ae28da4bdc90b0c0a25ec4b3cca105f2259a4bdc01712f60be44d881fd948a07f4508497b8c0a283c3028017159e260419886f292f316ec2de8ac4920f286c53c83d313190f0648383c1142e288a1e0c3d30781259e2618a4c921718142bf88dd89b235ba45fc4f501ce01d43b4849d09b222fa460ca5305f228f245fc12508f122b6456832f065a268a456cac7066226ca453c4c3114e269419689b6914f0cc41978aca914b130c5bd48898c0a470a433cca7060639d2431cd41117d2136126819c903b16648b481e11979203e25e8b02901b16e454746058e5618123fdc5530aaa17042cc47ef897a3cb23f6c4af16591f5e47787df11e11f4e4fd8c1104ba2f621bfc37f0b6a242a1f4c5c707d11f3e1c590868f5f1f5c4064743810a020405f89e68e1b00a401684568d0f133c453466793322a140468a268ccb15ec94346618226048c01a460b94361f7c50c4605801a016a2f7c05115a90c964c8832514bd163657085bf177d0b1e5098a611ada2612108c58d11e1002e00582c7042230722c6c4a711dd160654a898d153629e45608a5a8aeb03ac21e455d82c21f3a228c45113d20c945ff455b89ae40f21f4c3e90aa9125e14590d68917142c36f445186560c7c4ee442f844a126220dcf2d18dd10061c88cec87d30dec77743c5804a0c4a0f1c63908561eac2f186210c2e190c0f143bf840e21621d6c4bd19390c4e3d586430c8a109c183896483c7116c4f88ca3187e302c3fd8ca882d705ac580816b03c509564bd85d112f9094e12a825285cf33fc1738e5d077e3e1a173c3c5076e397a0afc4a10e6216ba0a7c14f02be054c76a414f9de2053c783412f825e1142162c3991b8d0ad6867840884db3c1c16d8f3e84ab0c8c1948bfe84a72bcc18f8b00847f3e647c983bf1cc907e62ae855b1ead07a606285ee83c70cac4d541b189ba0c4a0ced20304dd06166c989e082d70cc419489e882cf3dbc7bc82531d91055e0ab816502a639220abcf0702ae39420a3d1290ae504ce3f7889b1182128c45640dd96322c9457186530d7d032e324868681830f8c1c3401582ce09b2006cb9b002a0304395816b001a353c27c836706c60d0c2a1843515a9003600680c1002a211c82080dd019604ec060872b001a0054820884701ba032c701902f06ce197c15882190b26203c83582eb1c620d0c8b2852f07d10376060801501ba04ec01340dd81821cac10c8015018240bc08b800d0e56061470240cb89d2259a060c015001a030410c8dfb1b720674163866706ea18a406540c1802a00342ef8e09004d0056060862f058e086400a80c10c5e0b1c06e800d1b2e07a41738d150c0d0056060862f058e188c316800d05ce005480680cb86c6))) (q (ReplayFast.packedGroup 6 0x35ec3ef8a948ddf23ec1828a3c877f0efc82e46bf89fa048443746b98f620bba356c0cf0be1191e05084ff134e191c0d7468f89fe3d6c0d7811121350d7e68b835e8c8f03e46034611a156301c85e40b39b8202ca04ec11d013918168618a3a882f37443cf8fc50c8230047fa84168b973e442b18f5c8b8b14244fb404f809e070a2d0ca67060e23b22c0c10f0a7f21dc6e844a9930e0c1c4654493868620c2248c08d07aa3b32241c79d06cd1196018883e88b3164c43942098a7e0822227c21910050fde10c8b2680c7113c03143bb872638721d6c83516b10d662dd86dc853b192c34742998a6e389207fc4a901fd081614c8724840720a454241ef8c961afa0dec32f06422612094c2a90556290206bca9b109e2a3a035c0e915d1008e302808b00d647c401188290cc616a43a18537222600fc06b80170c8204a43c183910f26104c2c0818f16ae12c46e887a70d4616845af87aa831f1c6c2b8923c8253022c03580230c0a198c2e485a90a6e00fc1c4801721d212f46e887a117fa1d34709845e816b436445984d31a4d008e04586050cc616a4045806b0c0a198c209882923e22c2400b8023094235ba011c6410f56008c1dd406b8cc604a405a8493037a02d4094902b0116181400b88b70b1e01aa05ac18f011618141d6818f016a022c302866310ce080c102418f816a04a4331818f004e1724714418f8906181404580b508b2035c00b86630b3212e43fd88890c664b5414e89d8816b022c302818f075a063c04580d70c0a219c05a8204831f198c0458129031e009c30285810b920e2400b86f31ba21e840f7869b0e9a0a2c1ac82750c2202241fb41ef8f421e9c3a686a30c0212420c7c605011611641c480d7002e120c0c7858f040a1eac3218465212e2dca0c7c18f10ce02d41d6418f8b1e11641c4818f03de02d68f284d302ee05cc0268df1005a02d2241c483025107be14e87aa831f063c0f784648a2b197c22a922a892713f401385c90b3221e2248c71906061242094c08b0c0a198c09485a883df198c24985cb0b762502035c66308262d5c5ac81ef00d50a6e7d98303114904a606b8129028a022c3028017135e0a6a25cc80510210a6e25c829d0f560a7433186690f4e104c2ee85b710360a6a25cc4b116ad1166729890c884f191432188a8883b358c447404f809e213214dc5b70972109a0a2c4cf0289097e27a8515123907be2db88288253181404590e902522d5c22386630826219c00b86391ba21e843a6825f135e484440d412983de181404580d7002e198c4d7829b0b021bcc1028129075b12f40c7429b960a1be422c841d05360eb22c0c887060616045fb8c628b0316ec2da8c3288cb18e41f687a11a0a19a222ccb0525a9109e62585b7185904a62e488530251107632f8dc4875b0d5c01f41ef83de022c3028685002e198c0c78493097a19043d58acf0b6e16fc8aa429d8c8a190c6c2842684bf116422d8c09021e0e2c4ef42058cc64a5a0fecdc50aa905c6440906102e107be0458605002e198c0f781fd04be080c94b820484bf219c102c64116121a143d5420390a61fea0fec0d703de17046ea855483df418430282f0837b022c3028eea823318c42e28f2e81df1ab451d408b8116128406b866306ce03bc01381bd0232172414b8e290ed20d341cc839103de020412f87cd005e081208cc08b09420d9c0778663004e06f406b80171612423c0fe84fd0dfe1f8c8c9815f0cbe21a41cc839102321e4c3e6875f041220720fec2030e6e32aa0dec8d1182d03be1b380ef052e198c14c85c91c520d5c06b81ef06ce03bc14c86630b92279471440ef811603bc0de86630075051622687bf0e364b144418391115d03be04581bd0d72181445383670516005c07786ef028a130c55740ef81ae022c07781bd23e207f435c8605114e466c32341fd9a7e26820dec0ef06ce345445f860501ae0a7427a889f011612842e091f1123207f493581bd011a07cc33f429d883a47c44d840ef811618140778605011622b440783670516128400b8663075a32ac8d18883028a080c2e0829d08c90eb6045860506ce1e745878c9b115a203c44f80170b0247c439b83ac8b03022c1b3879d19360a2c00b8581075a05162e881448b03022c06b83670f3a2c141188d3b0c720d8c93390a3221e0ccc85f85808dff04848e0817e8ddf130c5564647a23a191c06985db19811ae62618b22899316d439b44658aaa1da4264408b88ca198c013808b08751a560a9823a883716646df420592f200d488982090b3107be2e48e29052e1da413982050b324a920d9c4fd025606ca0bfc4fd22f5022e1b3866308ca009c04589b11a9e13f43028017117e1a542e4867f136e1bbc171801306d20ccc0b0817e8117198c232802706ce0a2c06b82cf0c0a005c34a85c9052e38a43b4838923ca404404581c301121bfc3798dd10f421a6c3a6841b082e2782045c5c9049e13e492e8879047a24cc12686b9048a004c16f8e3103de426c045922903d60c3c1108149011e209c1ef469586ce198c23280271a2911961b380d70d2a14dc4d58297007e0d5c3b489e7040b17241398537007e19740e191cf0dde38c4232820493cf26ac2e486950a6e00fc1b389e5852e228e1ab88a2938f479412649c18a6e1c6c22684cf00e60e9c457867b0732205a4d8c47f11a3) (q (ReplayFast.packedGroup 6 0x441c55642c789622a5a160ca37060a23d20ddca75060628f2092c03b004a130c6e887a1058218e414680270a2e0fb41e08125007600942618dd10f420b041468027095a0c3431c8dd10f42145c1f6879f1f8a182c0dd8a3b0b72427c8668ac8837737443d086390b020b1c2dc8aa503762652305cdd10f4218e43058a3b158e35b44d9460b901a1602256c28d004e145c01d863907da076434b42c1807600942618dd10f4218e469589ab07d9035e3a6860b0d3e16e406b4125851a049426f8677004e016401d84c3004a18e432086690f42145c1f6879f1f8a0b0410584ad0d3f1d3431c860b058e16e41558a8f15361ee44ca42c18a221904334879f1f8a1e843a682c1095b28ec8ce85b9213e3862160c60b1e9216e47aa80d78582035a092c03b004a130c33b86410cd21e8414680270c72145c3d583c1007619dc14680270c82130c01285170f56170427d8393095a1a5c0e481251656204485e9221018a456234bc80f0b7203ba33bc5890076009426186410cd21ea434180bb192514ce33b853b0fe100ee01d828d1561016632e913b0b2247c457580591131057683d815c881311944a88172861b170489d91f1072e26942a58957043d0a2643a8135109906ee08787650d3d068e25585bf079500ee146803b147d0516267804b028900ee2c4828d157a289c5548027133200ec2d48a770376076c283832d0c7a14cc5ad876f150a1d340d18a93021e35ea0d1c3931a5e44ec54f8409156d00ee01389991552141c167834f007605241868715034606ee25b84ab05122a4a0d1caa903462a4c22481bb1b19068e55481a305132a7c0ecc1b323e205120d1c32d105e18f40d181bb8b722aea0d1c44b0c96141c86a911f0dbe3f4c0dd81d905121e6201dc03b11fa411c0eb81070ede1a5c0d18a648cef1cb43c68b5c881340fc33b840890b737e458b45898b120a345ac8ab1146e287c18285bd065a23d43218a970def28dc50f832d004a1bcc25084bd0096220c545885b0115190e01284b10de5163e3228643197d16262c4858f0dee4ae42de8c908def0a342c48a27147e18f453b86f70dbb174420945898be626ac2c48d2b192117fe4b184428b130a3451f8a270b7a0cb431e8589152612dc2ff4589944e0cb42de863d0b122a7c2f986dd1232268236ec63d007617fe36e85071551162625583ca80a3162c02843279ba21e9c35185890bae0ccc7f885fe851b0c9c146813b155d0a36193828d13be04ec2119039153a2a44403cab507d712dc2848dec864f201c1f5842313be44fc50f85bd064e2aaa1f5c28d20720faa425c50713c90fae4ef88070846212c1f585bd13c1212e25b84ab150d0fae1f5884a93c327c450d43eb8b1e21241f58d0f0dba1a8c1ad80d30b161802425c84b13c127c651089e98a122792193c58b064e18ec40d432796e230f431e832693cf074492c854e93cb1484612907893c327942c58acd13c127964f28acd246a3a824f2c81b13c3034c36e41e58bae0792204c7c70d3a1dc420449df92720a364038659051a0f648d6884911c604ec421858f12ba162c443495d8b7a206c443428d900e04ec2c7887710f2210c47186590cda161c1468509114d0a362de88090dba0a3431e8a2c8233150408c48ad92ba2bf42de8c62897f12fc25b88ac900f04ec40349dd89fe150a4e6c13503ea374c07989b18ba201024d5cb290b7a16d451149a5871e0e5c3c949858cb20e64230839119a5099e62d8c4d13d2310c5ff8cd70e96099c62a497f9966332c632835519c925e65588a7715260d5454f41d583aa2ac453b88a50b5e2a7c6718a6492bf17a42068f84928323f455889990fda2a7a48ed15b02f1246668b87e6922f390c8a74913821e2a4a471c8e3141e0c0450a490d94ce23b41808a2e91a323cc5368301146922de46589810602261a457c8ad14611a9e353874a86ab308c1aa8cb8864f0c9c2894887910e29c2456ca69060223ba454c32104a1229e4538a32813302640684825904a40fa453c8f1060229aa452c6490c962a6244fc51105e5223e69f80a10a852226284864b2336447a443c8f7060228e243cc91710f20c0425588f090f31314475487791ea28dc1808a6e846708cc439c23105dd0ad615a843a90df19243258c9890d31964433c02f10bf08c437d4851863e0c845b0484f92be32bc0eb89f4909b2c7478146c781ee1b1a41fc62f0e8d0e563158e31201a4214864412b899621f448e406380c61f341ca812b08f120d625291b0904f244c5a7832f13b920765bb832118190c8e40e8ad306462d3a40ec32d06422bca2fcd1f90bf1168e4e6874080a3168c61b400980a20022289c6490bae0fac2898d689037175c6b948019886200465744098a12360c8c4437386e63e742044801900227d22d1c5a301992046004820c900b0d9c1b183431009203e507830511c5160650c8a1d0b0225fa0ccc199237d182e3058a19021e25fa402c0eb01a210c41514803860e1f5a3fdc2b70fc708b491e47bf897a26923d8ca1b143e36f44bf4567a0d228ea023c4f50242011c2b346ff8dfe0d223cec0ef097a105a3a1c65d0f260bb239bc70f09ea217c11680728e4b18bc6cf41b3899e43ac0bb409b813606ca38cc2b1161a0bb22b4c65d0562214407e90ff05da15b42b88569235602b4152d2c305491bfe0618cf48df3) (ReplayFast.packedGroup 6 0x17248d184df01720a241608213056e10b45fe82e307d10b0602081250172108c26f803b0b9214dc8d1828912a23d0c01a838f0e5a11648758178851314dc32e85c90aee43ac5fe8e4c8173108c26f91a301720b0439685870a2217fc14440b98846137c8d1853700763d0c7ef82e3102e02e4288830306660a240128d22825b2a1455e85bb0a29049621d812d0a7200ec2e4838f0aaa355c0968125008222140b7431b8a0e1712096c0410076172409685990732014c1cd8efb0635014e2cc8b1f0b92086c0298e288733166458f85c9064e0a642a782310df6188c1ff867e86fb41ac1744327963e00d410d871c825b0104096843a80a7014c0e1431b87360c6a096c6590076027c09688670271027e2e4801d0436027c0e1412d8cb200ec3c9812d063710b4163c85f006904b62888e030b92152c5fe812d047b07d41798733047904b670185410a96196443483e8824b0104270837d207a04941608a9f058e1d343b78940824b009437783271aed010601d804107b20c6c06081250e3626841d38492824b0f6418d80c10a6e113432f812d102e1e4c1cc849508e6004c0928130825b0c6c29b844d01ee0e9c5d8867b025a0d8a1ccc31b07b2030429b844d0b92205c3c9867b073211b40988e290a9e016442c856d015a0a5c13282b4873322d421d431b87b206f2182c65f0f260c6a0dec5c90b322c7c5d680c102c700d411880588183172410d83991c5101061828041007617241eb80c102c61a34714416382c614dc3c185c922be06f40ca846704262ff40bc41bd8a6e1e0c1c887930cba172423988170f1a084c116836717fa38c2060c03b07ae14dc3c1865d0a2201042e480c1005e084c15b91ef085a008c5fe84610e2e2c7417940c180820c141eb803b0a22172420d858908da11ac0b681150f1a1dec0608367051606f4179867e837b2c748ce80bb0c7206f428c8b16818314dc06084c281331f9c04c90ac81830e940604589883614dc3c185c90a0a0e445d68bab08b114163c98d1b1a2200d2261c36306ce0d0c409442d8b9214ec1098554883718c43c1819487cb058c21d43d780820c142cc853308750c16020803b0b92144418183050cba139c2d78e2b106e3eb41eb853d08750f5e29b87830a96084c68d80f70e090c16020830507c90b061608ab0860b0104273430392c62c72020c659084636d418183670eb617a4182830f20de0102182c03b0b921c7c21d430388460d9c2f486591b6a1d6c288830305e60c3c4d880ba860700ec2e4903d1c060d9c181828b0942161c38f8a9d1e921464404430386c60ccc25081ee857f17a428882f3061e02ec28280d30b9e3342128c507206635ea088c11113a5085e7b88b17042e343c1ad886c842f09444004111a06235ea02cc65f0df5012e42890b1169d011e1c989b6807700ec023866300b20444269804b10a6008c106889508ca171c20d8555004e182a088c0470cc60444013821684b70e7c3e742178b12011c10b8685257220a42df864316ad085e26181118b12011c0128110837329b41818a3482232d5c25892b9037616f432289d881c313d426c8217032a0e442384059808e1624775404780b2162401d80471b2e452c2d48a27004e134c025902b133e2af40bb8aa902e63dc454985bd0092112408281110856188422e83890372161c58b404780b2162401d825b1e4a009c8a58a27153e2af42de80e1008e080c7b88a93085618848fa40e18076096c792858900b203845498f71144e009c55e85bd133e2a7c8a582bf0a6e12945549123162e0e242c3921e81c313e4090839301c10afe2e38a27157a16f454f864b133e452c2cc85331ee22a4c2528b17057e2e4212dc589007616a447186590cde19b42ad813b0942161c2c988af1086221c12d88a70a16234212dc5d720f21f0c3e2869d0d46383c3a98a6a828b26e420940598b121a1401d858f1e4a289c4cc814500b2134c02591f10542267c55e825b041b47c42e38e4d1c5e0e5c4d2923d045a15c444e4059828a01640a285890076163c7928999144e1a14150899f157a083412dc203011a16f47f18d3507ae2c5c6e7820b0b0e26a2106c5890076163c7928a27157a16f44cf8a9f028a14dc34285c7060a393490f820b1656161c21686010f1e1a64776825b15260224910820c860b0e241c988351525051601d85890b1e17f432f84d3028a371418285c10811182e4208172860b00ec2c4858f0bfa197c6e2814509a6012c7928999144e0a844cf841b04060c14046817702e634dc02480fb0271106e2e3841a8bfb162401d858f1e4a2a7c4cc8a270bfa10cc10185bf11ba2a4c1c591f518da36722fecc611332289c34282a1133e2af42de860b04063f8c0468d3507da1e3c20685fc8c17289c55e85bd133e0a8454f86850b8e16642998f711526129415f8b9110b5163e34285a911c61964336855b0276161c2c9884912ba210a2c4c805007516062868ddd01c6034228aca3f1332363454944e3a1ca1da45f786f10aa9130e219803a895b0ae492643c1899621ec2268fe71b950c36265807a80e713d403940ef882e03ba182d16712390b1e2718f61026a21d466b884f1df10a362ed85b90dbd04961a1851480770a3401d812516b20b041638a1f155a16e437b42c78b1200ec0928aaf004a01642c78aab058e19a43d385dd152e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c32c813f023210b411886fb016642ec0b681aa816700ec00380b301421c9c394413f8076001c04d84db0276046400a85c90a960a940a189c704dd046600385610076001c08c813b0cb204fc1758725087504fe2e48e1e823304ec32c8015007617242a5886305d62694059c13b0875026e00a85a90cb246b400a88770b5204ec4218659114e221c04d8671094227a204dc015110e16a409d88430cb200ec2e48007060a04643c1809b0a960e44431879305dd026e21686590b9220fc4394063885a068200ac007002a00ec013809b00c6137c8d1813f0876009c2e480a1013a02cc24e80e7215902ce2e484ff01420dcc17190ad013a13fc05085370cba172414b80b3030e088c15a413f802a018c003803b004e10ec8d184df013e3f7c171872880c7026c29b8007002a00ec01384fd0182018c090817f07b62ec485d8e5b236a205c68d84610859018e00380150076009c273843b09fa47bc031409b800e005401d80270b32026c09f843b001f1cb40078326827f468c26f80270b3217245f982e30f01026e0138599163e014c2e484fd175a106c3e6803509ce045435f8d3c802b00ec2e48007084604ec701903d0b0e128469f801523420d9c1b184c300820a2c14b833309c6026c09f863b0366322405d8ce11986192412d41b3836616ec0658cbf1716306c6678321217d06ce6428c7518fa2094696413f995231146348cad0b7609e204dc09b1b1604fc05d8cbb23fa31e209fc13f01a6141c2eb864909e231ca09fca8113ca31da04dd06d10de1f6200ad03d09c21d1c04d8fdf0bd2005418780bb0bae034a058c3211fdd010605089dc802b227c3a3400780760104058813b0b52085c00a91f12276084c0d990eb05e2005410b8041016204ec2d4803b23e2084c89d813f000d005602080b1027616a410b865f1b8a00ec2e481d9002a10b42aa92d505723ab42804015808202c409d82170b52076401d85c9002a00bc109884117fa05ba00ac65f25aa0e9431a862f110205bc85d87690ed64b0c1be8014842f0104058813b03da2d64107823d0536085c32e913b0b2214dc1c485090c96168c5a69086847b0104058813b0b5200ec10b91f1227614dc109821b0722106c3c68504842f0104058813b16b207b428481bb041e14843b68fc5224a104a0f6cb57153d02c605882b700762c7c02081ed042e1f8c2cc42178cbe0adc58f82130b92164c43182ee83db02c415b8425016200ec58f85990cb219bc01d80b1163e1664216853b003a01040f691e51272261443b8fdf057e229a0f6c03b01622c7c21682b7042614ec017801d23de04e42cc865909c217245fe84eb047a0fa2058c0b1060600ec0f68217000e10ea0d9c1b31381001e32e91870a6e17241068d0d1e8605cc44e888512a20dbc02c800702ed085e02081ed0606135414a820316b201b42678f71094202c429b803b0b92085c714854f04360e8c22982c6874700d43c980590db20efa10bc5bb1ee2172410b8e2f10e2086c1cd82c7874e22cc4d7850306b1085e1c485870a96008c7b28216852b02c429b803b008207b418184d500da2d642e4813f1c520dbc22983a7070e0f340dc8615082504fe29b803b1e86135432e838f134a02e401a8743052a089407c816d027e06e410386b2853743a454941b983722aa2111c38f006a03ec0b941ed88760104058865d0446461c10781ed0a6e0c0c01d85c9053638bc39690eb0aee0c9a14dcb5900da3dc42c384130b6a17446b98f6515862d5a111c1ed0162108c26f41ed860600ec0f683e4841f2d6414d84ab153d07b601d85c9016214dc181841b0f06083c2a785870942010449c8b5900da07b410185bb04463d941d68442844701b46488a9f079618f451f420f8a6e0e44236850483db24e40208b5912a60eb420985210b6a17442fc41bb90722ada058c303007617241d180b10cbe4b546e282b912a206ec2cc854f074a10ea0ddc4d502e502c601d8303074602c426f85c902ee41848758e2880db06ec55e40399c2e00e403641a18b92070a058c2c7087501b670b8abf034207b410786eb0a3e1b243558223016201b2163c3030cb20e9401d83a30b9237147a18555058e221428043a5871e0e5c16343a38b92106c49c859901822eb401a878d112638dc14c817308d2153a181c3030082108c2d44303808221dc18183a1897e210c44389e50a0e2342182c877097e27a445343038082221c42188770b520f64453887913d1010601d87b300810b0620686ef0bae35da020c0410875058e47b88fb0a32032a05cc793006a174c71b84ac816b18c431585390609010605c80410076058c21182c10ff605240b1830302c614dc7a184230b9238a41b78453074e221405a8399893a05ba1b7c5c90a6e153c7a18793106248f414a856d0cf602b413290bc860714dc7a185590cbe11ec167838f134a00d44188295049a11541a1813f20ce0b7c681902d044203441ef840b07521b44148873506de0e82160c03b0a6e3d0c3a284e91fbe0b8c16082b708490b0629b929d052a00d431a83a707e1058e1609039013e166458f872d02c50b0632f85c9013e3f7c09282b7085a0b0441182ee85830ff42038ff3139a004a092c09f046234ec02c80350ebe0e3c09286c1074603441268d02824b0f8c06890a11a0502e621d81250a6e197421180410076) (q (ReplayFast.packedGroup 6 0x2017c5c90b32030458f883c802b00ec2e4800700020d8c1a1834f029214741678015032e377492e90bb047646d405781eb0dce432c5a5401580761724003800106ce194400a8537005e00e4717854f01260bc201cc03b000e00042e48015005e0d9c14b87b30ca20d3c792824f0072389c10d809304ca14dc0a4816f110a254407e8817205a08ec12481f323a6077a01cc5c90a96228a017c363068610d200ac367052e1ecc3288f250b32014c0a18b1f093a0bc40df83a48003001c01d80150002365c2d485c9005e38bc02c80070002365c01d85c9002a00bc717821b0b521ecc5f98b1f0a6e00e409a80b908a60e9c0a88041008a372a020c1351b2e172404c809b03ea009443a402f807600040038d970b52172400a8591005e0d9c92e8d3f0eb60e5431685810ae222ca017c015000e00046cb85910b0e16a401d85c90a6e00bc09a8041009e10b4713821b22ba02e422983a70136372c28684c2813704d46cb85a90b92128404c81f501e603bc43a40998cfe14a4459404f9ee2161c2d483890a96008c55e8a8510ea209c2dd842b07da1884549845d0c2e11242fd8cdc808304d42d485c909ee027c33f8fdf03ea03cc43a879d1bad00be2e4830d10f63624387854b026200bc0274001802a001c01d80011c0616a42e48e2f008201661b38d3f19d5010600380011c06005432e803b0b9214dc2a78aeb1c5e086c2d48bf300720f44272805905c61cf4172836280731724717821b0a6e153c58f84f518262eb413d841b0c5e38dc01a810306ce20ac3d64001802a1974003803b0b2616a42e48591007221f41b3836324ba34fc6ee84e5117e010411d862f04ca0bbc1108153004615b412a8000807300542c9803b000e17242c8803907a2139409a80590132389c10d85911c4e45742d4836306ce0d0c8fb90a3016502662a58023259604b202cc5c909ee027c2d6867e807317242c885870cba156416784f518260304316862f1c6e3f7c0f5803900b20674122854b181e11dc25080f7026243fc1e780ed0ae215b416f801304420a44000815906660d042d391f70476348c506819b03e5016631791cf05dd00e631785c90cba14f41c986c721fe42f42b68265015a0bb200ac0070076172400a8d970b5204ac01c8b1f17e61ecc11880531a76016405a803520ae153c2298375013213e491440998256197c1b189cd0cfe127c294849a8073365c01c401580761724003801517e6279c70185a90f66026404d84e50eea21f409a8bf31c060f4427290110e02064c059c15b1a86232a04dcc13058217a418740999c0616a43d985c909ee0eec33f83d109ca0b042f48e2c802b00ec00a85a900731ecc2cc40158076001c32c855b0276005467885e90c5618bc01c88a7110e210c1cf85d71c4100e62e483671a7e3774020826505de15548f28230802b005445380070ab622bc443839f0c9e22dc424813b108604d432c866f0942161c01d85c90bae13041c4838b085a243427b89af03fa082c01c8333046235a417785b5054e1ee451d403985da18bc15c826b03260dcc70d4015800e156c32c866f027600ec2e48015085a08c41b1803922ba273479040398b92155431982ee802b156c09a813b0b0e093c167854b00e200548f290110462064c1b1833302c20d9c14b83570072237c46988db0b76032a00ac55b09ee3fcc4e68362800f026c00380270232005401d80b30b92026414c80072226086c8758b1f0cbe05bc0c38225074e160c4594119807602cc2e4801501320a642a78b1f000e026c32f83a50232080c81581630535046600a803b01662c7c2e482990a9e197c1d287b3087502ce04d803b0b9204642c881251c4e026c01d8007002a026429b842d043602cc815829b02fe05b2059c65f030e0e9c69f80b2830f1e4c01a85d308aa096487591b482ff10b429b865f06de02f41d380b2824b046400a80070132026c01d85c90a962ff4092416d8406058e5ac9201037104962a583890b221564815865f02de0d34082811d024a34c41cd8023074e127c28181631916307c6738caf171a16ec45441639ee214843b7874d08be32d440e835918e104962e480a109fe2c6a08cc0070136158204cc03b0132026c2d487b3000e046421d85c90a6e153c13d86468233026401d8b1f013616a43d9801500a606f42748465006a1cb421d40998076026c2d485c9000e009c08c843b014213fc7a682b508320a5c04c41198136001c01d80270b32152c038843b0b9213fc29e84e90e8a4aa204dc0150cbe19b400a90390b2600541ec813b01360e8443b409b8136164c00a803b085a04ec092843a8167114c3608f7d093d026e003801507b200ec04d8877115e191c486920111a1026e003803b0136164c81e836900e2161c09d8363066605840b1409b89fe223a00ac0b30a6e00ec2e4816d0a9e0e2458f8015023207b45ac809b000e05fc4ea883b053505fe71785370a9e43ac26f846d02dd05b60598591087600ec08c816d002a2d6410781ed000e3d341e68b0b037105b608c80b30b22026c01d8007087617242a58bfd0a6e028429e838f072e24cc26f8817188e115a08cc423016700ec00380b3163e050c08c816d004e10ea0b6c5c909fe429c1d241438b92378208cce030167001c2b086590cde04ec08c8015054a02ca09fc1f104fe0dc2059c03b000e) (ReplayFast.packedGroup 6 0x1f41a482ea80fb000415880070cbe00bc395862d0c560b24007803921d619ec10a807300ee00348d6803b0542091c4cf802503c215a408b87d5074e1b5482b81eb0a961b04899829100c2423c122827700fa0b3c2b68349061e079c20a83530382479c14040778802132c09740738002001c007802f0c5a197c15882c90e5600e48d690eb00e61d1488c40738002001c007802f0c5a197c15882c90e5600e410a800d235a00ec875867b0cf2211c08d840102be1dec12b913b04760a84123899f06b622b43794039801a22c40a6822d040e19841d388b2805f003c00380010a6e0a3c395400f800e09f40004007800200bc003800f007644ec2c880392372429458386e910c900e601780010562003c89d8c8106f20b22007c007000200ec150802f0cba003c8d6872b00e643ac123899f004a00e40f04073856243fa01cc2a10ada02b44e8400f805e197400082b100e6003c03b8123022608dc01c8e4a80ef0ac421240398b0e001c000802f0cba003c0398113024e0ac48d681232082041401d85370cc208dc1bd838300ee0bac2c283330b9a00e43df9052807305ac93a8b31007101de39585490b0e049c0919041020a00ec150856d1f3643ac12b80770dfe026432087bf01b222b43d5409984ae0a844cf8b3101321e245dc409981b2051c6214077824e3c8426f4073805e0004007800700760a848b4842300ee01cc0f08247004a267a039c02f0cba14dc00082b1001e43fc11680770e5601540399169190203ec11b83790ee901de0398001005e0ac400790ff045a108c8b4800700760a842b680770c5a19ec171815907a20acc238407780020ac4017800f21fe161c039822d0846001c640844517f20f448b481050076028c1bf80770c821bcc3528ae680ef094c01c4073800e000401782b1001e43fc116842322d200ec15084a109ca211c676840108c61bf446682470b0e267c3208072809f0cdc6e1402f809e000401790410e560ac44dd8659108e001c03b84b5060e084203bc72b20820ac481789bb004a18fc08288470cd21e843a687d7060e2bfa027c001005e1cac15889bb0cb2009c000872b056226ec32c80070076026201cc147152500be000803b009e003c082800d005e00e431c80250c821efc03b86690f421d343ef890680ef061458186f2807300bc000800d0076013c01c806d82d601b2017c001001a00ec017804f21ee003c10e821500720ac40938ced032a1004439862300ee168404d8c0f09421f442cc8bad0b66095c1e2409b801a049c01285af09ce37443d486830a2212a412b8cef062637942df818b0f622be203bc215056221cc311800d007601dc3e880998b320a844cf8abd1236257a03bc00d024e0752039c6690f4618e457d89ab0f69013e0078001005e085401c8077009e01cc0898e6d0b3210cc000802f042a003c01d803900ee013c0068641004a04148d186690f421ea43a6868304ae078c37c8a8f0b721ec457b4073804a003408283d109ca45746e887a10e9a200c051893b0fbe24f2027c0010072003c017821500ee0034082803b009e044c7368599259610cc0b58b152346099c4bf80730b7215ca027c00d02d6041415882330c4625e40c8804e80ef171c15884fb214e21ca036d27500d901ce6588caf193e27d461d86491a1501b65428a93153e289c2238d9880b3095c4d586f280a7095c027cb31152629dc55e8ab70c76162c28940458a2201dc3cd8a6e80770864395403993920002017c72b0001003e8178000800f0034000c0070002003c00ac4d31add003e00380011e4a005401d8039004e01b40f6864b005e011414d84a5001e080c8fa85bb07161d4431085d90f520fcc84e8144801f13e405081af013a003c79285c9004e013c71390eb236a3c846b7404f9266013a017c015000e0004792803b0072009c03681bb0b3200bc2c5814305360e24260403980a600e401d8007000200542e4805901361644000800700a6134c01d80151e4a00e402c85c9013601cc14d8587040606e403680991eca12f429f809f820a05ca04dc4d30a6e1cdc0b8854e813316ec00380011e4a00542c380731ee21b746b9407380e60adc0c7405989a614dc32e8f25061a3d0c106821302e6221421782071061014e00380011e4a005401c803b03da014c8f88213043610cc0708203053647d43a584130ec243040dc4053800e0004792801503da00e403680450536111c252805300b2080c4d7810080b3001c0008f25002a14dc01d85c90a9e0e24325865d134a06e4176850b1e5a0ccc3534053800e0004792801503da00e403680450536111c2528537007617244d7810104063d0c029828912a23f940bc4053802a001c0008f2500da00e40f680450536129422389af0202080c01d85c900a6389c87581b90a163f3c29682f280a7001c0008f25002a07b4022829b094a0e2420981b90b6a448a027c537071e1d0c40b92c31ff20e62022c007000214dc32e803b0f060384109822d0d72082201cc03b000e00042e4803909a6214c12f84088073001c0008f25002a00ec2e481ed00720a6c25280450b0e00940a18999147e0e240878dbf04160d145324045808a001c0008f25002a07b401c829b03760e7c21985c30405011600a800700023c9401c829b037607b401d806d0b32050c1c480418b16130201cc00711ba))) (q (ReplayFast.packedGroup 6 0x41c4774043894a383a018ccb7000b18ac2e480052226153c20180310ed605f4138403187f2001e0098d25000241c2002c005000e084c1264007800a473c317862b0c4618b42e480f717fa100c13a83f91c6100163158f43009e1724002827308063402002c67b0b92152c6d38005000e09c41fd877c800f013c1279117211a43ac009902d048a091c11d82df22ee06dc06f830f015a169c2088007048100162e4867b0a96013c71b882107de033c0da8043006242f41319221222e073c875917704920914123823b04420bcc16f830f0af203d400280df00ba47ec2f040438b9219ec2a58da70426013c12780b30086445c0da862b0c5a4234875838700260b7c122824704760e740a081cf22ee03c406f8e2101220a1c12040438a9619ec02783ef0b9209c43be8311079a43ac18781f307660924816824500c2105402182830da608ea027c5c90142011c61c8d9f0c5624cc805854f049a013a023c047022e30e4088854b21d63d3420c80a109fe172433f86071336204a023c06f022e13fc05085c9008e269c61c80f9023202743af855512663fca037c11700dd04664d38c3901f2028427f85c90c2104460888117817e03246a78d71088104463968327134e03e461c405784323354450805710c103060eb80c08207193419f9156820316fc0d240fd811e03b417d800d14d503de2aa86790c6d03ce0cf83f481df142436b874081db28cc17b88f0811f0004524407f953e0be4519401d803a414202fcaed043d00ce48b8e43137d004600f8031005a00cc0088fe501da17cc117824100be03bc00982df1c620d1c839824d213601fc123834f001a091472b87c903e22cac127808f070a0bcc8628c5f081e0a4a047c24f048a19e4187860f011e152c2cb87070492009c0c189f3040903be120862b0c46007c0188033079a40343f583b304920edc84681e10c1a180c393830f0b0a079c2b18365091d03b6019822f003e3f9412080ed01e603bc71840f3803e3f9412080ed061e00cc12380ef00260b7c1998347049a003412287c90b4e2cac55c824f0bee17d406586b681df0c3c120862b0c460f34806921b076503b6018803314b209346e081e7048a415c16b920b03d503862de8d8c81af13e462b40c18976044205cc5b721e502d652a925f147d02ce10d8213006902c610c80af8002471a051cb3f16722cec022891081370a14571409994660bd45244087867e07ba03eca770672299203cc5c121d641842aa407780021992039c14922d2053a02cc00100b5014e22384a5020101162518509088e1d0434487c10f8e1d34341814b1af100ee2b58d2880731a54110402991de23c42528028805f290c09e8a6a805323ac47888e911e623ec47688ef063e112c08040258726418a007c32f0635001e02f813e8003000404380c7001e004c1a4800d0002031c007808700260d2433d80810106009400381af00f9009600080c7001e021c0098349019202fc040802900320214041851b000e00946a789a306ce04e41888d4923d6127412187f6804b000400780bf0032127406480c70a36021c04182f30d661fa2007c001001e00940178b0d116100be000800f056200ec017870d190100be01d800f000202fc012802f208200e47928db904ae2c3415880210192031c6ec82eb0c7e01142198d7d10661efc3d540458042014c3df8058807700940078001005e00e47928db9053e2c34820802101020214041885d024e0bf426c84f5055e11e42a58079007612c440c403b80420204042887f108a0ce40b34039801e0ac401c800119021c340078001017e00bc06482fd087900e600080c9018e003c0128b0d005e0ac405f82cf1bb20bac32c8db9053e032406380bf1bb22c3400c8085093a00e409984df088203642f98044807336e409387ae804b0034007c00f005e000401c8f25004900e6007800100e604ec012c4b91065003e0178025084601dc24180391ee2000401d80830042032406380bf0032127403e852f069a003c1b3828b013237443d386a3105a00843004099804221fc42b80b1119101f60008019017e12742418039005204e40b740398072000203bc001004a00ec0398d4f00fa026421180210136206403b86f3094e205204dc0c90bda00a400c81390102020c42b88c711921ffc44d85d10fb501f601d80c9017e1f2c21f403b803200ac6b88d8e804b00bc00080c9018e02fc6ec803b09060ba42778f35004900ee0008019005600ec6b8813b043e026c219807c8137000400c802b1ae2087c04d813b004e04cc3f980211066109c33486f30f42035c6a3409b827600043e5807d804620ca01dc001005e008406380731e4a353c4d1803b00ee01f404cc5b31f9a003a03ec42700421efc33487a11ee20fb203bc7a5099216c2039cd4d000100ee0148019027203242f880810106215c44d840d0fb61ffa01cc0c7134100be000802f000e00e432e87188073000406480c7017e376458682e8805f00340034025805a00a400c802b0db622ca007cd63083a16dc462400780021ce405f80190d4200a4098855c8003000415880070cbe003c017862d0cf60b243958039235a08540398077004a44ec01384331cd500960008007005e19ec316865f05620b2400780390e5608540398077001a46b401d90eb0542091c4cf802503c215a43ea83a70daa) (q (ReplayFast.packedGroup 6 0x14c421984f50b82335401685390a6e151439d8774805b006421985c11ec600b4024855121e218ac3198625009a11fc39e402d805a012621c90e4805b3f9403c80490c660b2c2cb860d01b100ae0008b32803314ac2198019242647fc0e780130f6d006621992130a1a170421c80190c06183408040198b8200643158fec803310e421980190056123401380a9242617042a890e5000e3fb2015c439091a14342878565004e10cc2e080f8803310cc063848d010a00646dc80ae803310cc90980c7091a02140138019017e127408885c1053e00ac3f2830f023100ae040802d003200ac2c891f1227601a407a821f07361fe402d4085804e02fc0428205003200ac006821f011620ca063c0c9018e146a088c111018e032408b851a8233183c2958608822f044406480bf0b9a10cc90985c1022e0406307852b0201045e040811700d2046208bc48d003200ac2198117004601640068dfc822f230c2ed88c68223044408b81198a561c8208bc4332426092c00941118b9a170430784330a56484c21c8431020318242e0860f0b2e18ac0ac8013004e01e40e78d251fc603e6388859e81ef00145f340f5804221143ff88c71122124445d40f18e763f9c1c0855481d714e42aa40df801a000489840db81b60f1c1de8f9081b706a473140d986ce02ba06ac6490519034655b839f153d033e2cb80ae811b19b4057407580022952038c14900c301dc0068082805f00bc0008029149901060008a46805f00bc00680610082020c33686730c4a01c2039c66d0c4a188c01492050ce617047194071805210ec708836900e20582030c02900e6020a017c00100c200bc39684ff24f61b943ea402f819e0184000802f0c7618f403a8ba71be62cd203ac041019e00bc31e863b00c201dc014800103ba023459c86bd01b2142403a408d80020232067c001148900be02080d103ba00bc00080ce805f01846f9802e81a3018403b804101a20354180802f01b3000435e8df3167500be017807681ab01dc014800117521af490240d180c2010425785090a461dbc3a6800123ea03445d38df3019d034625785090a461dbc3a691f50c963144000830106a243542db8a3b011b37cc52340618002018493d40759b5224d43de4061808203440ee807700ea1af403080010dda260c522894b1422292404685eb0345034603b80750d7a01840208001174a270c5d481d70fda12bc284864b0ede1dc434d869d016a2cd43768ad70b7e0f4c6ce8613248636b205ac0010ecd01d60308041000201d45d28ba7138618ec08481d7016a1bb4067c767166902d64e1831d02022b5a03ac0610082000406a86ed148e260c522894b142218ec08485bf011a10ac2f1908280c301dc017806100ed0106020807480c31cbc3f840418002010433984a1005224a435e89250a121484077876d1f8a24b400085d1224a24bc2ca892a808301d4017d205005300040178061005224c4727867305c219b432a89250942248c312863f12560e7c02090870a16249a020c3890716487c4904029805e00a403080b511c219b431280cf243e0e2432a88db1c9e235c17088d5008210cc46f40cf805e00a405a806111c219b432a88db1c9e235c1cf863f05c2235433984a111a60e2c843850b11b102d601780b501a2393c170866d0caa03644a68947128a18ec22380cf11fe0cc44a78d3905a2207a067c0cf01a1036606884f70cda188c0e240b5816a0346017807580ee003403a40b5816a033e33686230ce6172479040b580c200bc05a890f1c9e19cc170866d0caa240c25089010c7e24241cf838b210e142c48240b5816a0184017863b11fa0b8447740b58b7e0cc4030802f0856188447e8e4f05c223c48fa88ee80c3198c03b800d0cc601d4017c02f1c9e0184041c0010afe02d2030c02f1c9e003403b402f81060184000802f0afe2952017c00d005d020e030802f05ee0bfc0068a3e80c300a4000806113060b8403090270ce612840008083149103160008a10818704240838b3880c300a4170802f001a19b431f86730942409c17b8981147203b40308a30805f00a400080770ce60b843368655094218fc06182fb130e29ac5388a69005e36bc1cf8447090d030e0008a491306020e5278a471b5e0e7c3a58757090a292a030c4471b5e04f41cf8486805300a406280770cda13e485380610106033c0618ddb1179033e27c8029018a01dc33690a700c2020c31180d10f6e171c7fe4061835e089c072806080eb00042bf8075123d03161b183671a9e00a400080eb01a2325c2ef81cb187210fa03ac6cf126100a6014800113b500a603a84310192033c21a800100ee393c17090b9000244c40ab802880eb031403a40d5800249ea05bc0011181024651d804f1bbd01ce33686730c4a195c3f884e080d344ec8f89061000d00f6898834700d239840488f4702ca00f408f8bc711cd01a6898834701222f1c03988e7023e00f61a3809122623d6401e8e6101b22f1c78b898319de3ce46a9833b23a23db201ec347012202dc034803d02ee15ea01ed131068e0af40488f591e8e00f476380d50d5e16745e3830a807b445c8a28f53049e036c01e40d9868e024405bc0d9178e290a037c06f243902b624e8075009205ca048c09120e208048e34091a31608d2037c5d70ba22aca030c405016e2bba02ec98b1462) (ReplayFast.packedGroup 6 0x28e08280c30145045e0858105207a03dc0b9892e814719bc31482c9231619cc4eb903d135a2d0443e85971686175c0b980a2818719bc3148105059240f4061811702e6239208bd03d0cde18a408282c90186043c0b98922822329cc4ca81db155904060008a4c81ef12ac4f440f38be6159c07740cb895e37a2064c199115501ee1bb844e800f001c03d88e5064223a203dc007001a23ac18f88e8800f018406488ed00f623c4065859311ee0ec41cf85c7000e13dc7b18e0c819741f447880070b8e000c02c88f713ce0e7c2c585d70bd23eaa064c0070006016403d88f10192014c47740c9800e000c02c85bb0c96135c06481e511ee19542c98eb68193001c27a8b2080f7001c00180590192132c03d88ed0b7603cc47e8e4f0b0e164c47b85d70c92032c474901b067e140c1e088e681e7198c03040c980c223bc31d80070006016406480071c9e164c47b85870006206c02c40c98b6a23e2003c00711ea0184064859311ee03dc2c384a111f230dc3ca868301e61482064c0c9240a0182003c0c900c2001c02c40f7819223bc03088f501ee01642e090fb0b2e23c4338844709461894405854f0e9a2fd207bc0f711e201848c588f7019223bc47a84a313d103de4eb80608193018406488f1099a222c87d843a819323d4030850901ee195447b80c911f103de03088f501ee01640458d7481ef03dc47a801911f103e600688e481ef018447a84ab11e2222c47684a121f601642dd918b11ee19240f280f38a0e23ca064c8f5224a1f1c34184ab0a41031e397835c811701640008085094244c40f740858b2e128400685950a12192c0428a39073e01cc26d866d146218943589086810b0214039c59700e5021631e864b0a1216542cb84a109b619b43d98625101638443a6838920262a3450c832d051a2a3a02cc11900da01645579039153a0214548907d100d021608c806d20722a740428a2500f228f405b8997065e0164557863d09b636d431390ef03462a0a042c0b7132e01e402c8aaf0116075c47d80c7153a40e404240c7816e265c07b8363154e0ccc68c818114c5022e07b8079147a02dc4cb832f00b22abc31e80010192294c55e82f711f640e454e808b1b6a188c21481011111022e81c8a9d00b22abc045810519722a4205bc079147a000452980f300f228f4045810500b22abc0908a91016e2af4063836320720ccc6118a9c81170004529808b022e03e455e84fd0221046607c8abc822f01e404289970116000452983d900f228f4154832f011618f454e82f711f6136c6da918b0c4e2ad455386f5089604046d58ab88223022c03c8a3d05ee467c47d408b80f2022c0424101898e2ae207cc079016d03de03c80c7147903ce17b88fa81172a440458a9d088e016403c8a3d0c7a2abc325874f0f8e1d0455c8ba114c610ac155859b07cd022e81c806d91f600040368a5280f30004529800d14ea03cc5318059155e01e44cb800d14ea00045298335055a022c0828127152218ec07c8a83031203da07cc4b70e060e2c70a408b81162af416682c90c5236d4548863b0002294c156800d14ea0cd415e85d501ef28946b38ab880f3016421d807911f60c24317872881eb47b47ad4079801a01e2045c08b001a29d2079c2fb11f503c62e38e788183042406040db871620ea06cc58b186d032600090c6818f000483a40bf8f9614ca05cc001250d017e71b867b2016017c1328543039603dc30f40ab8b6a0e3202cc0ab11f6016403cca7505f601e2055c0a9157a016453a808b80023ec202cc05911f6022c054c4dd1add029627a8d071fca05da045c00d010b02dc55e408189ba21f202cc05900f30004529405985ee0162036c2fb05ee29d402cc00d14790126000897c805b00045269227146d00a6001843e8033174407740078b2e4812001c04900b20004001800d1476430c024400380da10cc024802300f21794014860d0872001c1ce8019005a17040408003042609342cf40038046152c3cb836d0326000a040c069009101e61bb802880db00640148597004e262c0148597004e10cc02485910b0e01b431087a9222101b6036838b131101b603c806d0fde27aa03cc7ef13f901b64c783d500f1012600c80290b22165c2198ab7004e01b450689ef13ea2804024838b00f302e43c385e700ad01b601485970866164400c8ab700da2aec549838b0b6e176c29a87bb155202e42d5807901e61e1a03cc3d5179e347405c406d8052165c2198a8480af16dc918400780ae00a42c884210b2e00b421985c1087203c439d801f004e02940038f2102ee018202bc02d00ae0a4403c4057805a05dc014859700c100660148597003213d429884d900c101265068a0107aa27ba014c0290002012426c843309ba134c2e080810c4a15442a7804d0736022c02d8027015e015c03640818866170402484d9010215442a7804d07360214045c00d0f662caa042c5c10102153c219804909b201341cd8a0b0aa2137401680af00ae009c05580070d9a05ba040c62b009201e62e08f208093012400c801f0a6213d4016843300f243c46f8817880f301240168db0809b2c442a840498866170400c853109ea13e401680490a9e19cc24b804d00d3003402c404d8b8210cc00c853109ea00b427c80490a9e125c006839b06ea00040bc83472542036c01e40498032)))) (q (q (ReplayFast.packedGroup 6 0xbdc4a44083922628fa03fc0010fb901c603f808e80db3ff46ee40518c4618ac0f0870b002e15f4206830e808b16d41f640438b9208647914039801e2392017d039000d003e00782f700e20524041806d005e28cc83e8a3900a228ea017c02f0292020c0368039001e0bdc03886570cda161c83e8a39008a28bc2dd8042808b02440214039801e0bdc4c0802f00e2052451d808300da01143b986a301b200e2041c071015200fc017851d0292165c04292050d7a03f2017c00f05ee01c40178039a0fa28e2017c00f05ee01c451b8d97146602a401f84d71462111c2508653027a05241cf84890eb21d743a685dd1b5e47d44c08a2f09f2055401c8a3b0e120334036400f801e020c000907d149d003e0a480ad0106003c05a8d97017600bc2c380011492291c6d787510bba245452840b589ae00fc05a400f815a052405a80ad0106000400780c107b2293452480f70115030605d8001149a291c0608a4a8177020c0a4802f0002260c2cb80ad029202a4324800114820c842ac863d005e161c03685d7017603142de80ca81770d8c1998dd30d16367c3e286c31489020e0a48082815b000451440a98002052493d40a587b2018204fc3d920560182032ca771332076c558405d8c9e194c5274045898a149a021c64d0bae406c2838a34807f19cc2cb800d001e40f451489d7007e003c519403f80b20194007803f11ca03dc51b8045013e140c83c87c30d3a010c518403f80ca462c4eb814901da04f41cf84b307623c7a007c6730b2e0164007805d0149003e81e89d70cde003c032803f00ba462c92c80a90ce6188c2a38c1310fa0af409a8a49073e3bfc259800681530174032903d015203dc52640a993ae019481e892517a613144f2850717a101760bb805d007d028e0f48ce8807f0194051863d207a02b407b803f017601942eb86730b0e19bc31f903d0152032a05dc32d121621f456d40a98be616cc2de858d214e13dc56d403fa07a19bc00780a300ca0e7c2eb85f30c7a19cc2c3863f0c4a189c01f820b017602a406180cb0b6a13cc8778bca819735a41f687fc8187019407b903d064225ec43e8a5e8177175c3a8874b0eaa17743518fc50d221cfc696861d06660b0c1b086751b7502b605189d7207a2922054c4a521e9028e0518b9502e6029617b8006814717cc032918b13ae02942eb80a2814b462c3bf40a38762028c7d48fa3077239f2051c0a31f3e0ef473740a3876a0f0c73b4065a316019455589d723162a64339918b0b2e12ac03780ee813f19bc31380a480cb19bc313809f181e19cc31184f500c9027e04f918b0ce6165c55a409fa316028c2dd85bd14fe027c8c5866f207a06fc56e80a922a1028e43e809f001e462c4eb8a8d1532028c1978992814712943bb409f801a462c51c40458cde1894885817700ba43ac2aa400f8cde18a48c581050592003c04f80bb01462dcc4ff80ad10fa05cc51b88e50ace0112056c00f0cde18a408282c9231602ec0b9822a814702b431e80bb013e003c051866f0c5204141648623231608ac43e80c30e26367c1d5818d05ee25c414e8936818702ec007918b018631ac085894c818702ec007866f0c520414164918b045621f404f80a305ee256406d8970817719cc2cb800f2316041433786270ade1bd431482c9017628dc5c18b6523322e3a05dc1050cde189c007918b0ade275c06986f52496027c05180bb0186041c4b5897712e2253485989748187280c4fe88db0896032a05dc66f0c4e041437a856f2496003c8c580bb140627b44fe8a092166281a05dc32f0c7a19bc31381050dea003c8c581cd001e462c082866f0c4e15bc4eb80d308ea18fc88f833306c21dac0bc409f801e19bc31481050592189c8c589d7069e2df431e809f1932492c2b786f508ea27e465f8c7701a60e24086832f020e27fc66385bb0186149204fc66f0c52041416489d72316003c5be810b015a2592007c9ff13ae04143378627013e003c543856f0dea10ea02ec76b06cd003e04f866f0c520414164800f032e02ec0b9805c8177003c08280ba8187373c6e681d31e1d02ee33786270dea15bc31482c90c7e19cc2cb80590bae03dc51b8a7d154218f419785bb0915003e05d809f0cde18a408282c90ce6161c31f862713ae262c2b786f5132226044c4800f13fe016205dc09f014619bc31481050592189c92580ad14620bdc477409f813e02ec43e866f0c5204141648981021205cc003409f93ae027c05d866f0c5204141648a32813f027c05dc10b000e02b60bb836701ce02b204fc447014619bc3148105059228dc2518509013e239480e869d0ee2438a051d03d022e028c05d810f0216027c46740bb822e02ec81e80c31389045e08d80bb13fe275c81e887d022e2f0c5e680f71515045e43e810513fe05cc08d80a313ae40f40858925022e24a208dc0bb014604148c5903d1792042c0b9892a8177028c31e89ff020a19bc313918b13ae40f4925856f0dea11d41c480bb17aa272c5dd8be917c62f7419785bb10aa278a05dc66f0c4e041481e86f50ade492c05189ff0c7e19cc4eb8a4d0c7a046c5eb89cf177e02ec5f0832f08963f545f5411b8b0e003c07b8bb4801f175c31e85bb1036003c80d40a393fe19bc3148105059219cc2c3863f0c4e462c4eb903d16822d0c2eb80a30ade1bd459b919d1285) (q (ReplayFast.packedGroup 6 0x1e2c6a78005035a000c072812320ae006c21a80a6816b041405a8b5300c1038e1b3867f01c609a46cd412d80fe01a402f861b018d03be25580ee81830304046412b8b160162094c5b523d101960048064824b196c0b4412383960d7a090c009004d033e00480ce803f0aac1548090802b005400f4085802a021208dc0150fa5020e00a808280eb005403a40d1802a034204dc0150135045e00a8ab680fb005403e4113802a199a025c0150095043600a832280670054019410b802a114206ec01501b9042600a899e820f005495040ff802a450207ec015112103e600a88c881ef005418540f5802a3332078c01517b103b600a8c1081d7005466240e7802a2e02070c01518b5036e00a8c6681b300545e040d3802a31ea066c0151915031e00a89988177005450240b9802a2d1205bc015176502c600a8ab0815b005459240a9802a339a050c01517c9025600a8c04812700546144091802a2e8a045c0151819022600a8bec81030054532407f802a2a12038c015163101b600a8a9e80d30054513405f802a28fa029c01514ed013600a8a5480930054549402b957600560008014802700ac0058049014201340298013211a1aca029c02b21760122026c00123060d8a024c67b0cf2070c80581ae805719ec317808d06120d9c132805f035d004e909802b002500163d9804f00da001404a800110d500d67e986b50dbd005e2678730802b005c034860500d2357433180af002a00d420b8058806b01a430280150cc6190400b86690f3e3f143d385dd0f4218e40678003004e012401a807f0bb60f7482982d7142235b44c140358b8200a429b91f10b2244ec5958797009a37fc830803503c207dc0298071111a323a029cb2b0f2e00d40fb85371732196c21b8e34802b198c03484b112ce01c400a80288087001c89881568017014c536808b010202440068043001600a454480b7207241f454a8aa3073e162c2e14081801a003c021803f001646842668081008600fc25080888103010c005808101190246006800b0002022c53d802906c603d434785df034e30e2046c00d0051022e00480428113010c004896912c225bc00c896c80a7014c00580bb05f637cc0038a8924fa18ec10c808880a7014c51a4089943a29746d18aa480a70bd405d40439552010c056800d1469010e00092411551002e05d800b05ea29b4000805300862aa2029c0ad0017002c51a404380a600fc04484dd008600244b7405380a600fc04484dd09ae134491c808c80a700fc04484dd09ae134404680a90112022c0298447007e128426e84d709a202340488031008623640708904811b002c04589b511ca2dbc5bc80ff00a616f45b1803115910226550808920720234049800920fa32ec1f58cd881270224550903920fa2a5407b8aa2811b40e40608c95001241f465280f7194502260038043801e002e04982190b9236e40058093011a010c044805b19bd0226021800900f1010e04982191b7239ec0498001001a02240588043151102c62dd8a7a8113161c2c5912d1545010e31d808b07da1f0404980b10086022463f8bb71ce630ba044c63b071647746e6828b011237da058c08d1551024e0068001012602340458aa9143a01e45258a6d0b7a193419e82fb000e030c544863b1ad217445524093811a0024554408d801a0004920408b811629b4195898e811700344c7832f1469007e000800d14ee007c2cc408598521744613407385b24892002c03119e20d942f7800480cb008c37680ce80b7008c376401f803e0d3c057401f8006295400f837715522664558825d14c9007e376834f0012000402d8a77003e18ec00480270002016c0b58ab7157629548958a26803f000402d8235001202e454980090002016c55b8649004e05ac2e08bad017e1cec5978347254203b46b48e0b1b92157c7004009811a165c00185c1001200fc09d84a100e643f47dc866d001a007c3118625009a0d742a7820b07120e6c38980d900ca04a45a880848053003c00340098002002404685970b8200a487e859512b627fc26d83b1012608d48e2834b000644c4173823f071203e2014c5970b8242042cb80c7001202340fd85970006151490287f10ae900262cb867300123d8c00180290d7613842368161000d00a62cb8003099a4812004c08b011a165c2e0860f1c0643f42ca87e5083e19b431483150ce60c24006800922620d1c35686c50052044c8518d450161022e1b385970115007e00f8b2b175a1cb466a408d80461cbc01185c90aa208643d9808b800617cc000802d011a19cc045865700ca29ac17a80ea8163039c4c64065800617cc06d8a368047165c3d980b10b92008c0ff80cd00c9033e3d980ae80cb1ecc06740238046034c2cb87b3000602bc03a8a7700f637dc6db8065051608e40e38a6481a7034c2cb87b3015e01ec38040d38b2e1ecc6fd80ae80170fdc06982c5001503360788bfa8127024c06640f9986203b60fc85ca81d7000c2f98a4901162932073c0030be6022c4c840db811628ca06cc003151617cc0458a8681a70e4407540cd8ed6155a035c5c10aa2000c049806a810b2644042898c805339b4014843c819741c410040c5a07203e2002c5c9000a2672061cdb5024e3052060c4db007d02ee0008a4a816b135c01f40ad80020be452540a992aa0bdc5e24091976e) (ReplayFast.packedGroup 6 0xfc2508007004600940188a370016009c4258a98804f000c01f84a1000e03ca012c003004e008c007803f0942001c004803116fe26f45c78a370c9e142400580250eb21a743a687630ee2032466b40278006008c007803f0942001c0068b6d16e600240188b7513d228da011c007001a28c40018009000618ec007803f0942001c02c8a391466283c28b85bd088e33dc2b98083146d007e0038038801f000c003800f0189007633f912f166600ac00592210d6500360608002800f00040018007005e00341a38022800f009c0034019a0fa000a003c0cb0006008c00380c301be007c01a8f0b1ad600cc01d801d02de041400c864d05a600da01dc0230076001a01ac0330006008c00380c301be007c15e803505b60b7416a8dc9006e00ee250801d02ed00de001801f0046001c061800d01be00740b78105023e00dc54b8a5f15160c94223845b0e963f1489a83e11bde0c642d28110806f00dc6118d2114d500de53481db131500d65248a4d01ee291c38a815d184500ce00f80df0066000c01180070186037c00f826d149229342518a46806700d40198a4c806b037c136403398ba2922011c0df004500ae0e58d5e804f00341a3401f81be000c0068001003e365c01384dd249e33cc3148655003a0d1c004854b005600ec164806f007a39941e18f8c805700ac0198e5f07863e3a019c3b507723982015cf891cba0ef47c3402780020d1c0038023803a055a00fc01f001a007400083470085007e0d88002803b03a48728722803300340008a43149229341aa8a46802f164c00140158012000a002cff70007001400180ae800b00546f98004802b000c040807d0016001400a806d168e031a001c005000613d400a806109b201141b14003803a001400a80030002002c019801701ce03ac07a80f1023618f41908103004616f40278070802f00cc0028015001603fc00092530006007400f863d0642005c00c80a901420cfc3c88b470f8202ec02b83ec803312ac0138089003200aa00fca37017212ac3fa40178002007408680330016000c31e80170152028405685bd067e42fa00bc01f0c7a112c002801501fe494c2558035002e00aa01ac005002a026c06e4033800a00540018a5f01da02140774023800a0054011807b006616ec07a8027011100ce002801501a60364013c4ab010d000e001800508fa1ecc00e8027006600da001c0030f66172400280150b32279c01a4037800a005402f806900da01fc058863d034500961cf87e0800700740128003022e001400a81210066002c01580ff00be01a431e80d4804b001400a85990092009401b81d124b2154a024c005002a007459583af0b3200d601a8037822e04ac2cc8005002a023406880a31f5500d600280bf00c100760028baf00c1001601a8129000a007419780c6803b000431e801d07da1f0401a803706c60134199864d180200aa002c049006a001431e801d016202041908001009a040c0054049806a00dc2f98778808b46f40914037808a3dc401a80590f66007402f8069065a020427686930002013401b802a808b003401ac05b0232014c02580c7009200ac31d85d10096042c02287c1167a00d400e84ed0d260ce46b486190dc20604005404b8002041c02d8065057a012c31e801d00ce036c05b864d1ad21744015406780ca0bd402640658102014c026805f068e041c02d801d00ca24fc03b4065863e022c08482a11bd61aa40bd813700ed016e029806500d20ca4024863b00ea0cf400e84ed0d2602041568067005501560399188803b007402a805b057a033a02dc05500be016c00e405580aa0162028ce070902014202bc5f3009e008c002807880ab16d40154051873e162c1e4403580020242011c0a90b760332010c0010575007603485b90055005e2dc8034802b00546c488b508760054052801700460f6401388b5003a152c1c488b90259007600a86870149005e00a83d9002e1a1c030401787b2005c2678060802f005445a83d900c2005c2a2806b02e9005e4418316802b0f64030801d002a0f646978115002e0e241c8809300a202cc01080fd01f200ac02b800a80a3007402a8fe5003a005400b854b0a9a049c22683d9205634bc1c880931bfe472c87b84cf00a20dac08b812b022638ec76883bd0e763b2a049c3d901261ecc697809481270f640494095802a005c1c4809f024e04b200ec01d0392029200ec3d9003a01dc049c127015d00761ec8061099e05dc1ec8061002a027c3c283d9002e0e24006876b224e04b200ac3d908d6220c00a846f0cfa153c2aa84f50cf611342cc865b07e2049424c80fb0d020ea48b0401588de44ec33e855509fa153c011846b002a085400e868d015d005600a8c20811713fc03c808a80f702542dd809280f301fc2df85bb015e01e403d80688117022c27e84f9001604cc09880a71ee20a6c05a8b58814f022c27f8202811713fc03f800b09f213f409881330116029c19c8134814f29a4070863b0206029c05b408b826604c400584fd09fe0254045863b025e029c0834135825e18ec024412fa23e185c097413389f2002c28380b08263020418f8052825f3f540154129801a017a091c53112e6146a05ad28d0451029e8208060811b175c02c405780ae1b8c0944083816a029c006808d01ca020c06340e589ba00fa053c10509f2))) (q (ReplayFast.packedGroup 4 0x763398002803700245214019801229aa009c00914e5004626d8002801f000404c400d803a142444b400b8082002453482f5000e28c2004c0070052000c008800f007e1284006903901ca002454b898d150e043c128800a8013000c0068019007e12840098009151a27a401040098006004c00c8011001e00fc250801b207600244c989e900b1006e001874b088e004c00d803f09420072010c00900b100763ab8fc50a120152009c0030036194c00680e5003200fc2508aab00262a2c1cf844708b61d2c7e287570912002416c8d2d00b1006e00180e50202000c00d80190022003c01f84a1001a00045238a4f13060174284839f204a40ea00dc0032072023a009c0830022003c0068d5a802300541b38011002617bc21d8003000e003407280d68027001c0148023002a0074009801b18b2038a00dc003002200741b38013000e003401f801b004a0984013839b19aa19ac010402780c60072012c7490039008e0018367003a0a5c1b1803f0d96342424e401d800200542ef401b80360d8c08e81aa80230d9c02380150039003e001800700220034518800f146600fc250800920fa01640288a3880230044003800d1831007e0038028803b345c151809713b900460008023003e02741b184ff0e5219e400890670039008e00c8003001e) (q (ReplayFast.packedGroup 2 0xa2002c015000a002c00184a1000e00a40048021001e111c05e80250a12003457a87bd1e8a006a002c0030046007a001c001002a009c0038003000a229402c801d0b0e02ac51d905b0025001600b8004801f003c00c4009801200b2013c0092261009600490768007275c001402389ba000a010c4d50005) (ReplayFast.packedGroup 0 0x2000c00380050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40577 : (runProg 6 (evenMask 217) (s40577,get4 s40577 0) p40577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h87 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4124 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5034 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1962 104),(R (R Z5534 u93 93) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6573,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4428,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R (R Z5728 u109 109) u117 117),Z2204,Z2204⟩,⟨(R u63 Z3228 63),Z6885,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4774,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1406 28),Z5245,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2396 u109 109),Z5950,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3521,Z7155,Z3521,Z3521⟩⟩,⟨⟨Z609,(R (R Z4905 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1701 65),Z5388,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z6244,Z2663,Z2663⟩,⟨Z3803,Z7727,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4171 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z5068 u20 20) u84 84),Z917,Z917⟩,⟨(R u71 Z2016 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6652,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z293,Z4594,Z293,Z293⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2242,(R Z5761 u109 109),Z2242,Z2242⟩,⟨Z3333,Z6919,Z3333,Z3333⟩⟩,⟨⟨Z479,Z4802,Z479,Z479⟩,⟨(R u62 Z1507 62),(R Z5290 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6024,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3609,(R Z7275 u75 75),Z3609,Z3609⟩⟩,⟨⟨Z663,Z4924,Z663,Z663⟩,⟨Z1791,(R Z5428 u93 93),Z1791,Z1791⟩,⟨Z2729,(R Z6320 u80 80),Z2729,Z2729⟩,⟨Z3859,Z7813,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4228,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1044,Z1044⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5614,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6733 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4668,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1302 28),(R Z5194 u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2258,(R Z5798 u117 117),Z2258,Z2258⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨Z515,Z4835,Z515,Z515⟩,⟨Z1574,Z5322,Z1574,Z1574⟩,⟨(R u114 Z2589 114),Z6092,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3666,(R Z7428 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R Z4952 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1832 36),Z5462,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6392,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4334,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1106,Z1106⟩,⟨Z2164,Z5645,Z2164,Z2164⟩,⟨(R Z3069 u127 127),Z6852,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4749,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5219,Z1358,Z1358⟩,⟨(R Z2290 u100 100),Z5844,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3458,Z7060,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z560 28),(R Z4868 u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5350,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2629,(R (R Z6176 u75 75) u80 80),Z2629,Z2629⟩,⟨Z3733,Z7615,Z3733,Z3733⟩⟩,⟨⟨Z780,Z4981,Z780,Z780⟩,⟨Z1897,(R Z5485 u109 109),Z1897,Z1897⟩,⟨(R u63 Z2840 63),Z6472,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4132 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5048,Z859,Z859⟩,⟨Z1975,(R Z5544 u93 93),Z1975,Z1975⟩,⟨(R u104 Z2916 104),Z6592,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z247,(R Z4524 u109 109),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z5735,Z2213,Z2213⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z453,Z4779,Z453,Z453⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5264 u117 117),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u63 Z2407 63),Z5968,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3528,(R (R Z7198 u75 75) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z623,(R (R Z4910 u20 20) u84 84),Z623,Z623⟩,⟨Z1712,(R Z5395 u109 109),Z1712,Z1712⟩,⟨Z2671,Z6264,Z2671,Z2671⟩,⟨Z3820,Z7772,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R (R Z5073 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5584 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z297,Z4604,Z297,Z297⟩,⟨(R u57 Z1239 57),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,Z5769,Z2246,Z2246⟩,⟨Z3351,Z6925,Z3351,Z3351⟩⟩,⟨⟨Z483,Z4806,Z483,Z483⟩,⟨(R u62 Z1515 62),Z5304,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2481,Z6040,Z2481,Z2481⟩,⟨Z3614,(R Z7294 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z696,Z4934,Z696,Z696⟩,⟨Z1808,Z5434,Z1808,Z1808⟩,⟨Z2738,(R Z6337 u80 80),Z2738,Z2738⟩,⟨Z3863,Z7829,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5093 u20 20) u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z5620,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6755 u75 75),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4724,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5200 u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2262 36),Z5809,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3424,Z7007,Z3424,Z3424⟩⟩,⟨⟨Z546,(R Z4851 u109 109),Z546,Z546⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5329 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2599 114),Z6108,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3677,(R Z7458 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z725 7),Z4959,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5468,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6413,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4369 u93 93),Z141,Z141⟩,⟨Z1118,(R (R Z5117 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2173,Z5710,Z2173,Z2173⟩,⟨(R Z3092 u64 64),Z6857,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5227 u93 93) u109 109),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2294 u100 100),(R Z5863 u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3472,Z7067,Z3472,Z3472⟩⟩,⟨⟨(R u28 Z565 28),(R Z4876 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨Z2643,(R Z6192 u75 75),Z2643,Z2643⟩,⟨Z3739,Z7641,Z3739,Z3739⟩⟩,⟨⟨Z784,Z4989,Z784,Z784⟩,⟨(R (R Z1921 u109 109) u117 117),Z5500,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6492,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4140 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R (R Z5058 u20 20) u84 84),Z895,Z895⟩,⟨(R u7 Z1993 7),(R Z5557 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z6604,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z269,Z4548,Z269,Z269⟩,⟨(R Z1205 u20 20),(R (R Z5154 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2226,(R Z5747 u117 117),Z2226,Z2226⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z467,Z4784,Z467,Z467⟩,⟨Z1455,Z5270,Z1455,Z1455⟩,⟨(R (R Z2448 u109 109) u127 127),Z5984,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3550,(R Z7224 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4914 u20 20) u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u114 Z1746 114),Z5410,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2693 114),Z6284,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3829,Z7780,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5078 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z2064 104),Z5603,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2961 121),Z6708,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4630 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),(R (R Z5176 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),Z5781,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3357,(R Z6933 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z487,Z4811,Z487,Z487⟩,⟨(R u62 Z1520 62),Z5310,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6052,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3645,(R Z7300 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R Z703 u94 94),Z4939,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1816 u100 100),(R Z5439 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2745 u61 61),(R Z6348 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4284 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R (R Z5628 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z6784 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4737 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 Z1342 28),Z5205,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2274,(R (R Z5819 u109 109) u117 117),Z2274,Z2274⟩,⟨Z3430,Z7032,Z3430,Z3430⟩⟩,⟨⟨Z551,Z4857,Z551,Z551⟩,⟨(R u28 Z1607 28),Z5341,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6124,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3712,Z7520,Z3712,Z3712⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4966 u93 93),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1874,(R Z5473 u109 109),Z1874,Z1874⟩,⟨(R u63 Z2827 63),Z6428,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3984⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4390 u93 93) u109 109),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1126 u94 94),(R (R Z5122 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u122 122),Z5715,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6865,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4759 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5232 u93 93),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5878,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z7073 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),Z4884,(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u1 Z1677 1),Z5375,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,(R Z6208 u75 75),Z2649,Z2649⟩,⟨Z3760,Z7682,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z823 1),Z5016,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1930,(R Z5511 u93 93),Z1930,Z1930⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6508,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4156 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z908 114),(R (R Z5063 u20 20) u84 84),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5564 u93 93) u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,Z4582,Z289,Z289⟩,⟨Z1223,(R (R Z5160 u20 20) u84 84),Z1223,Z1223⟩,⟨(R Z2238 u75 75),Z5756,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3322,Z6899,Z3322,Z3322⟩⟩,⟨⟨Z473,Z4792,Z473,Z473⟩,⟨(R Z1469 u61 61),Z5283,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2452 u127 127),Z6004,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3589,(R Z7262 u75 75),Z3589,Z3589⟩⟩,⟨⟨Z653,(R (R Z4919 u20 20) u84 84),Z653,Z653⟩,⟨(R u114 Z1758 114),(R (R Z5423 u93 93) u109 109),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6300 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3837,Z7796,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4200 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5083 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 Z2076 104),Z5608,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6716 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4642 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R (R Z5792 u109 109) u117 117),Z2254,Z2254⟩,⟨Z3376,(R Z6939 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z491,Z4827,Z491,Z491⟩,⟨(R u63 Z1557 63),Z5317,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6068,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3656,Z7366,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),Z4947,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1822 36),Z5457,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 Z2781 62),Z6368,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4313 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1098,Z1098⟩,⟨(R Z2157 u46 46),(R Z5634 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3048 121),Z6821,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4743 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),Z5211,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,(R Z5829 u109 109),Z2281,Z2281⟩,⟨Z3446,Z7054,Z3446,Z3446⟩⟩,⟨⟨Z555,Z4863,Z555,Z555⟩,⟨(R u28 Z1617 28),Z5345,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2613,Z6148,Z2613,Z2613⟩,⟨Z3718,Z7601,Z3718,Z3718⟩⟩,⟨⟨Z773,(R (R Z4975 u93 93) u117 117),Z773,Z773⟩,⟨Z1888,Z5479,Z1888,Z1888⟩,⟨(R u63 Z2833 63),Z6452,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4406 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5139 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u122 122),Z5722,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3197 126),Z6878,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1398 28),Z5240,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2390 126),Z5906,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7078 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4898 u117 117),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5382 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z6228 u75 75),Z2659,Z2659⟩,⟨Z3784,Z7703,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),Z5024,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1951 104),(R Z5516 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6525,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4126 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5037,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1963 104),(R (R Z5538 u93 93) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2910 104),Z6576,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4440 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5145 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z5729 u109 109),Z2207,Z2207⟩,⟨(R u63 Z3229 63),(R Z6886 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z436 u75 75),Z4775,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1407 28),Z5258,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3522,Z7167,Z3522,Z3522⟩⟩,⟨⟨Z618,(R (R Z4906 u20 20) u84 84),Z618,Z618⟩,⟨(R u65 Z1703 65),(R Z5392 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2664,Z6248,Z2664,Z2664⟩,⟨Z3805,Z7728,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4172 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5578 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6660,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z294,Z4596,Z294,Z294⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2243,(R Z5763 u109 109),Z2243,Z2243⟩,⟨Z3335,Z6920,Z3335,Z3335⟩⟩,⟨⟨Z480,Z4803,Z480,Z480⟩,⟨(R u62 Z1509 62),(R Z5294 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6028,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,(R Z7287 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R Z675 u46 46),Z4927,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1802,(R Z5429 u93 93),Z1802,Z1802⟩,⟨Z2731,(R Z6324 u80 80),Z2731,Z2731⟩,⟨Z3860,Z7814,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4240 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5089 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5615,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u57 Z3020 57),Z6744,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4704,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1313,Z5195,Z1313,Z1313⟩,⟨(R u36 Z2259 36),Z5799,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3386,Z6980,Z3386,Z3386⟩⟩,⟨⟨Z517,Z4836,Z517,Z517⟩,⟨Z1585,Z5324,Z1585,Z1585⟩,⟨(R u114 Z2590 114),Z6096,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3670,(R Z7440 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),Z4953,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1833 36),Z5464,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2812 126),Z6400,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4342,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1108,Z1108⟩,⟨Z2166,(R Z5647 u117 117),Z2166,Z2166⟩,⟨Z3071,Z6854,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4751 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,Z5220,Z1360,Z1360⟩,⟨Z2291,Z5845,Z2291,Z2291⟩,⟨Z3469,Z7061,Z3469,Z3469⟩⟩,⟨⟨(R u28 Z562 28),Z4869,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5365 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2632,(R Z6180 u75 75),Z2632,Z2632⟩,⟨Z3735,Z7627,Z3735,Z3735⟩⟩,⟨⟨Z781,(R Z4983 u109 109),Z781,Z781⟩,⟨Z1898,Z5489,Z1898,Z1898⟩,⟨Z2848,Z6480,Z2848,Z2848⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5051 u117 117),Z864,Z864⟩,⟨Z1977,(R Z5546 u93 93),Z1977,Z1977⟩,⟨(R u104 Z2920 104),Z6593,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z259,Z4528,Z259,Z259⟩,⟨Z1182,(R (R Z5150 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2217,Z5736,Z2217,Z2217⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z456,(R Z4780 u117 117),Z456,Z456⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5265,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u63 Z2413 63),(R Z5972 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,(R Z7218 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z625,(R (R Z4911 u20 20) u84 84),Z625,Z625⟩,⟨(R u36 Z1723 36),Z5398,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2672 36),Z6268,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3823,Z7774,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4178 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R (R (R Z5074 u20 20) u84 84) u93 93),Z943,Z943⟩,⟨(R u71 Z2023 71),Z5598,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6692,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z298,Z4614,Z298,Z298⟩,⟨(R u57 Z1242 57),(R (R Z5173 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),(R Z5770 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨Z484,Z4808,Z484,Z484⟩,⟨(R u62 Z1516 62),Z5305,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u104 Z2482 104),(R Z6041 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3620,(R Z7295 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4935,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1813 u100 100),(R Z5435 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2740 u61 61),(R Z6340 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3866,Z7832,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5621 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6760 u75 75),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4733 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5201,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2269,(R Z5812 u117 117),Z2269,Z2269⟩,⟨Z3425,Z7020,Z3425,Z3425⟩⟩,⟨⟨Z547,Z4852,Z547,Z547⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5336 u93 93) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u114 Z2602 114),(R Z6112 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3707,(R Z7483 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),Z4961,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5469 u117 117),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u126 Z2818 126),Z6416,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3976⟩⟩,⟨⟨⟨Z152,(R Z4371 u93 93),Z152,Z152⟩,⟨Z1121,(R (R Z5118 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2175,Z5712,Z2175,Z2175⟩,⟨Z3105,Z6859,Z3105,Z3105⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4755 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1389 u92 92),(R Z5228 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R Z5864 u117 117),Z2310,Z2310⟩,⟨Z3488,(R Z7068 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u28 Z566 28),(R Z4878 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1663 1),Z5371,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z6197 u75 75),Z2645,Z2645⟩,⟨Z3756,Z7654,Z3756,Z3756⟩⟩,⟨⟨Z811,(R Z5004 u109 109),Z811,Z811⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5503 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6497,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4150 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z897 114),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1995 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z6616,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z270,Z4556,Z270,Z270⟩,⟨Z1206,(R (R Z5155 u20 20) u84 84),Z1206,Z1206⟩,⟨Z2232,(R Z5748 u117 117),Z2232,Z2232⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z469,Z4788,Z469,Z469⟩,⟨Z1459,(R Z5273 u117 117),Z1459,Z1459⟩,⟨(R Z2449 u109 109),Z5988,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3570,(R Z7225 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4916 u20 20) u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u114 Z1755 114),(R Z5413 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2694 114),Z6288,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3830,Z7781,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4184 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z5079 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2070 104),(R Z5604 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2962 121),Z6712,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4632 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2251 36),(R Z5784 u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3372,(R Z6934 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z488,(R Z4816 u93 93),Z488,Z488⟩,⟨Z1553,(R Z5313 u93 93),Z1553,Z1553⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3647,(R Z7301 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4942,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1817,Z5441,Z1817,Z1817⟩,⟨Z2772,Z6352,Z2772,Z2772⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4300 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5099 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5629 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),(R Z6789 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,Z4740,Z334,Z334⟩,⟨(R u28 Z1343 28),Z5206,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2275,(R Z5820 u109 109),Z2275,Z2275⟩,⟨Z3441,(R (R Z7038 u75 75) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u28 Z552 28),Z4859,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1611 28),Z5342,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6128,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3713,Z7535,Z3713,Z3713⟩⟩,⟨⟨Z762,(R Z4968 u93 93),Z762,Z762⟩,⟨Z1876,Z5474,Z1876,Z1876⟩,⟨Z2828,Z6436,Z2828,Z2828⟩,Z3986⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4392 u93 93) u109 109),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u122 122),(R Z5717 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6866,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4760 u20 20) u84 84) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u75 75),(R Z5233 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5886 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,(R Z7074 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),Z4887,(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R u1 Z1678 1),Z5377,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2655,(R Z6212 u75 75),Z2655,Z2655⟩,⟨Z3761,Z7683,Z3761,Z3761⟩⟩,⟨⟨(R u1 Z828 1),Z5018,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5512 u93 93),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2878,Z6512,Z2878,Z2878⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z909 114),(R (R Z5064 u20 20) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5567 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2945 57),Z6640,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,Z4584,Z290,Z290⟩,⟨Z1224,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1224,Z1224⟩,⟨(R Z2239 u75 75),(R Z5757 u117 117),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨Z476,Z4794,Z476,Z476⟩,⟨(R Z1470 u61 61),(R Z5285 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6008,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3591,(R Z7263 u75 75),Z3591,Z3591⟩⟩,⟨⟨Z654,Z4921,Z654,Z654⟩,⟨(R Z1760 u100 100),(R Z5424 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2720,(R Z6304 u80 80),Z2720,Z2720⟩,⟨Z3840,Z7799,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4201,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R (R (R Z5084 u20 20) u84 84) u117 117),Z1025,Z1025⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5609 u109 109),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6729,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4644 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1282 u93 93),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2255,(R Z5793 u109 109),Z2255,Z2255⟩,⟨Z3378,(R Z6940 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z492,Z4828,Z492,Z492⟩,⟨Z1558,Z5318,Z1558,Z1558⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6072,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3661,Z7392,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R Z4948 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1826 36),Z5459,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u62 Z2786 62),Z6372,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1102,Z1102⟩,⟨(R Z2159 u46 46),Z5636,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3058 121),Z6832,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4746,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1349 28),Z5215,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2284,(R (R Z5832 u109 109) u117 117),Z2284,Z2284⟩,⟨Z3447,Z7055,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z556 28),(R Z4864 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1623 28),Z5347,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2619,Z6160,Z2619,Z2619⟩,⟨Z3719,Z7602,Z3719,Z3719⟩⟩,⟨⟨Z774,(R Z4976 u93 93),Z774,Z774⟩,⟨Z1893,(R Z5481 u109 109),Z1893,Z1893⟩,⟨(R u63 Z2836 63),Z6460,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u126 Z3198 126),Z6879,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4765 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1400 28),Z5242,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u126 Z2391 126),Z5910,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,(R Z7081 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z4899 u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5383,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,(R Z6232 u75 75),Z2660,Z2660⟩,⟨Z3787,Z7705,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1954 104),(R (R Z5517 u93 93) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2900 u64 64),Z6528,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4128 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1966 104),(R Z5540 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2911,Z6580,Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z5733,Z2210,Z2210⟩,⟨(R u63 Z3230 63),Z6887,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z440,(R Z4776 u109 109),Z440,Z440⟩,⟨(R u28 Z1410 28),(R Z5260 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2402,Z5960,Z2402,Z2402⟩,⟨Z3524,Z7168,Z3524,Z3524⟩⟩,⟨⟨Z620,(R (R (R Z4907 u20 20) u84 84) u93 93),Z620,Z620⟩,⟨(R u65 Z1704 65),(R (R Z5393 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6252,Z2665,Z2665⟩,⟨Z3806,Z7732,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4173 u20 20) u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z5070 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5581 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z295,Z4602,Z295,Z295⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u36 Z2244 36),(R Z5765 u109 109),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3337,Z6923,Z3337,Z3337⟩⟩,⟨⟨Z481,Z4804,Z481,Z481⟩,⟨(R u62 Z1510 62),Z5296,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6032,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3611,(R Z7288 u75 75),Z3611,Z3611⟩⟩,⟨⟨(R Z678 u46 46),Z4930,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1803,Z5432,Z1803,Z1803⟩,⟨Z2732,(R Z6328 u80 80),Z2732,Z2732⟩,⟨Z3861,Z7827,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R (R Z5091 u20 20) u84 84),Z1047,Z1047⟩,⟨Z2083,(R Z5617 u109 109),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R (R Z6749 u75 75) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4712 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1322,Z5197,Z1322,Z1322⟩,⟨(R u36 Z2260 36),Z5800,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3388,Z6990,Z3388,Z3388⟩⟩,⟨⟨Z518,Z4849,Z518,Z518⟩,⟨(R (R Z1600 u87 87) u93 93),Z5325,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u114 Z2596 114),Z6100,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3672,(R Z7441 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z722 7),Z4956,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1834 36),(R Z5465 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2813 126),Z6404,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1114,Z1114⟩,⟨Z2167,(R Z5648 u117 117),Z2167,Z2167⟩,⟨(R u28 Z3080 28),Z6855,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4752 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1378,(R Z5222 u93 93),Z1378,Z1378⟩,⟨(R Z2292 u100 100),(R Z5848 u117 117),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3470,Z7062,Z3470,Z3470⟩⟩,⟨⟨(R u28 Z563 28),Z4871,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5368,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2634,(R Z6184 u75 75),Z2634,Z2634⟩,⟨Z3737,Z7628,Z3737,Z3737⟩⟩,⟨⟨Z782,Z4984,Z782,Z782⟩,⟨(R Z1919 u109 109),Z5492,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2857,Z6484,Z2857,Z2857⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R Z5052 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5549 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2923 104),Z6596,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z267,(R Z4540 u117 117),Z267,Z267⟩,⟨Z1197,(R (R Z5152 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2220,(R Z5743 u117 117),Z2220,Z2220⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z457,Z4781,Z457,Z457⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5266,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2432,Z5976,Z2432,Z2432⟩,⟨Z3545,(R Z7220 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z626,(R (R Z4912 u20 20) u84 84),Z626,Z626⟩,⟨Z1743,Z5401,Z1743,Z1743⟩,⟨(R u36 Z2674 36),Z6272,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3826,Z7775,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4180 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R (R Z5075 u20 20) u84 84),Z958,Z958⟩,⟨(R u104 Z2058 104),Z5599,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2959 121),Z6700,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4616,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5771,Z2248,Z2248⟩,⟨Z3353,Z6928,Z3353,Z3353⟩⟩,⟨⟨Z485,(R Z4809 u117 117),Z485,Z485⟩,⟨(R u62 Z1518 62),(R Z5307 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u104 Z2485 104),(R Z6044 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3642,(R Z7298 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4937,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1814 u100 100),Z5436,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2741 u61 61),(R Z6341 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3868,Z7849,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4278,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5095 u20 20) u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z5623,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6761 u75 75),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4734,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5203,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2271,Z5814,Z2271,Z2271⟩,⟨Z3427,Z7025,Z3427,Z3427⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5337 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2605 114),Z6116,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3708,(R Z7484 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),(R Z4962 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z5470,Z1871,Z1871⟩,⟨Z2825,Z6420,Z2825,Z2825⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4372 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1123 u94 94),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,(R Z5713 u117 117),Z2177,Z2177⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6861,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4757 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5230 u93 93),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2313,Z5866,Z2313,Z2313⟩,⟨Z3489,(R Z7069 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z587,(R (R Z4879 u109 109) u117 117),Z587,Z587⟩,⟨(R u1 Z1666 1),Z5373,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z6200 u75 75),Z2646,Z2646⟩,⟨Z3758,Z7656,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z814 1),Z5007,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5506,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6500,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4152 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z899 114),(R (R Z5060 u20 20) u84 84),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1996 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6620,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,Z4564,Z287,Z287⟩,⟨(R Z1207 u20 20),(R (R (R Z5157 u20 20) u84 84) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2236,(R Z5753 u109 109),Z2236,Z2236⟩,⟨Z3320,Z6897,Z3320,Z3320⟩⟩,⟨⟨Z470,Z4789,Z470,Z470⟩,⟨Z1461,Z5275,Z1461,Z1461⟩,⟨(R (R Z2450 u109 109) u127 127),Z5996,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3581,(R Z7258 u75 75),Z3581,Z3581⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1756,(R Z5418 u93 93),Z1756,Z1756⟩,⟨Z2697,Z6292,Z2697,Z2697⟩,⟨Z3831,Z7791,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4192,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5080 u20 20) u84 84) u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 Z2071 104),Z5605,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2963 121),Z6713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4633 u109 109) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1271 121),(R (R Z5184 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z5786,Z2252,Z2252⟩,⟨Z3373,(R Z6937 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z489,(R Z4819 u93 93),Z489,Z489⟩,⟨Z1554,Z5314,Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6057,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z7303 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z4944 u109 109),Z705,Z705⟩,⟨(R u36 Z1820 36),Z5455,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u62 Z2774 62),Z6356,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5100 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5630 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6809,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4741,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1344 28),(R Z5208 u93 93),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2278,(R Z5821 u109 109),Z2278,Z2278⟩,⟨Z3443,(R Z7044 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z553,(R Z4860 u109 109),Z553,Z553⟩,⟨(R u28 Z1612 28),Z5343,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6136,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3715,Z7561,Z3715,Z3715⟩⟩,⟨⟨Z770,(R Z4969 u93 93),Z770,Z770⟩,⟨Z1879,Z5476,Z1879,Z1879⟩,⟨Z2829,Z6440,Z2829,Z2829⟩,Z3990⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4396 u93 93),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1128 u94 94),(R (R Z5124 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2186 u122 122),Z5718,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3192 62),Z6867,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4761 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1395 28),Z5236,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2386 126),(R Z5894 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z7075 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4894 u117 117),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u65 Z1689 65),Z5379,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z6220 u75 75),Z2657,Z2657⟩,⟨Z3762,Z7701,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z830 1),Z5019,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1949 u46 46),(R (R Z5513 u93 93) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2882,Z6520,Z2882,Z2882⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4162 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z910 114),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5568 u93 93) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2946 57),Z6644,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,(R Z4590 u109 109),Z291,Z291⟩,⟨Z1228,(R (R Z5162 u20 20) u84 84),Z1228,Z1228⟩,⟨(R Z2240 u75 75),Z5758,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3325,(R Z6917 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z477,Z4796,Z477,Z477⟩,⟨(R Z1472 u61 61),(R Z5287 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3593,(R Z7264 u75 75),Z3593,Z3593⟩⟩,⟨⟨Z655,Z4922,Z655,Z655⟩,⟨Z1765,(R Z5426 u93 93),Z1765,Z1765⟩,⟨Z2722,(R Z6308 u80 80),Z2722,Z2722⟩,⟨Z3854,Z7801,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R (R Z5085 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5610,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6731 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4654,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,(R (R Z5190 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u36 Z2256 36),(R Z5794 u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3382,(R Z6942 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z503,Z4829,Z503,Z503⟩,⟨(R u63 Z1560 63),(R Z5319 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2547 121),Z6076,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7393,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),Z4949,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1827 36),(R Z5460 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u62 Z2787 62),Z6376,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1103,Z1103⟩,⟨(R Z2161 u46 46),(R Z5643 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4747 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1351 28),Z5217,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2287,(R (R Z5833 u109 109) u117 117),Z2287,Z2287⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩,⟨⟨Z557,Z4865,Z557,Z557⟩,⟨(R Z1630 u64 64),(R Z5348 u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2620,Z6168,Z2620,Z2620⟩,⟨Z3721,Z7603,Z3721,Z3721⟩⟩,⟨⟨Z777,(R Z4977 u93 93),Z777,Z777⟩,⟨Z1894,(R Z5483 u109 109),Z1894,Z1894⟩,⟨Z2837,Z6464,Z2837,Z2837⟩,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5141 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z5725 u109 109),Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z6880,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4766 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1401 28),(R Z5243 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2393 126),Z5930,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,Z7112,Z3517,Z3517⟩⟩,⟨⟨Z605,Z4901,Z605,Z605⟩,⟨(R u65 Z1698 65),Z5385,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6236 u80 80),Z2661,Z2661⟩,⟨Z3789,Z7708,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z847 65),(R Z5031 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z5518 u93 93),Z1957,Z1957⟩,⟨(R (R Z2902 u40 40) u64 64),Z6532,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4130 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5047 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R (R Z5543 u93 93) u109 109),Z1968,Z1968⟩,⟨(R u104 Z2914 104),Z6588,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5148 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z5734 u117 117),Z2212,Z2212⟩,⟨(R u63 Z3231 63),Z6888,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z452,Z4777,Z452,Z452⟩,⟨(R u28 Z1413 28),Z5261,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u63 Z2404 63),(R Z5964 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3525,(R (R Z7193 u75 75) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z621,(R (R Z4908 u20 20) u84 84),Z621,Z621⟩,⟨Z1706,(R Z5394 u109 109),Z1706,Z1706⟩,⟨Z2666,Z6260,Z2666,Z2666⟩,⟨Z3808,Z7769,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R (R Z5071 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2021 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6668,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,Z4603,Z296,Z296⟩,⟨Z1235,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1235,Z1235⟩,⟨Z2245,(R Z5766 u109 109),Z2245,Z2245⟩,⟨Z3341,Z6924,Z3341,Z3341⟩⟩,⟨⟨Z482,(R Z4805 u109 109),Z482,Z482⟩,⟨(R u62 Z1513 62),(R Z5303 u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6036 u75 75),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3613,(R Z7293 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z683,(R Z4933 u117 117),Z683,Z683⟩,⟨Z1805,Z5433,Z1805,Z1805⟩,⟨Z2735,(R Z6336 u80 80),Z2735,Z2735⟩,⟨Z3862,Z7828,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4258 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z5092 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z5618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z6751 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5198,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2261,Z5808,Z2261,Z2261⟩,⟨Z3422,Z7005,Z3422,Z3422⟩⟩,⟨⟨Z519,Z4850,Z519,Z519⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5327 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2598 114),(R Z6104 u75 75),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3675,(R Z7457 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z723 7),(R Z4958 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1838 36),Z5466,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6408,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4362,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R Z5116 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2171,Z5650,Z2171,Z2171⟩,⟨(R u28 Z3091 28),Z6856,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4753 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1385,(R Z5225 u93 93),Z1385,Z1385⟩,⟨(R Z2293 u100 100),Z5850,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩,⟨⟨Z564,Z4874,Z564,Z564⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5369 u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2635,(R Z6188 u75 75),Z2635,Z2635⟩,⟨Z3738,Z7630,Z3738,Z3738⟩⟩,⟨⟨Z783,(R Z4987 u117 117),Z783,Z783⟩,⟨(R Z1920 u117 117),(R Z5499 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6488,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4138 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5057 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1992 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u128 128),Z6600,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z268,Z4544,Z268,Z268⟩,⟨(R Z1203 u20 20),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2223,Z5744,Z2223,Z2223⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6893,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨Z1450,Z5268,Z1450,Z1450⟩,⟨Z2434,Z5980,Z2434,Z2434⟩,⟨Z3547,(R Z7223 u75 75),Z3547,Z3547⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u114 Z1744 114),Z5409,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u36 Z2683 36),Z6280,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3827,Z7778,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4181 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5077 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 Z2059 104),(R Z5600 u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2960 121),Z6704,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4624 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1254 57),(R (R Z5175 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2249,Z5772,Z2249,Z2249⟩,⟨Z3355,(R Z6932 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z486,Z4810,Z486,Z486⟩,⟨(R u62 Z1519 62),(R Z5308 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u104 Z2491 104),Z6048,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3644,(R Z7299 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4938 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1815 u100 100),Z5438,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2744 u61 61),(R Z6344 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3873,Z7851,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4282 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5097 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5625 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),(R Z6764 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4736,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5204 u117 117),Z1341,Z1341⟩,⟨Z2272,(R Z5818 u109 109),Z2272,Z2272⟩,⟨Z3428,Z7031,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z549 28),(R Z4855 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1606,(R Z5338 u93 93),Z1606,Z1606⟩,⟨(R (R u114 Z2607 114) u122 122),Z6120,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3710,Z7510,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z751 71),Z4963,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1873,Z5471,Z1873,Z1873⟩,⟨Z2826,Z6424,Z2826,Z2826⟩,(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4380 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5120 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z5714,Z2180,Z2180⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6862,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4758 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5231 u93 93) u117 117),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3495,(R Z7070 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R Z4880 u109 109),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R Z5374 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,(R Z6204 u75 75),Z2648,Z2648⟩,⟨Z3759,Z7658,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z5510 u93 93),Z1924,Z1924⟩,⟨(R (R Z2876 u87 87) u127 127),Z6504,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R (R Z5062 u20 20) u84 84),Z907,Z907⟩,⟨(R u7 Z1997 7),(R (R Z5563 u93 93) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6628,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R Z4576 u117 117),Z288,Z288⟩,⟨Z1222,(R (R Z5158 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2237 u75 75),Z5754,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨Z472,Z4790,Z472,Z472⟩,⟨Z1464,(R Z5277 u109 109),Z1464,Z1464⟩,⟨(R (R Z2451 u109 109) u127 127),Z6000,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3585,(R Z7261 u75 75),Z3585,Z3585⟩⟩,⟨⟨Z652,(R (R Z4918 u20 20) u84 84),Z652,Z652⟩,⟨(R u114 Z1757 114),(R Z5421 u93 93),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2703 114),(R Z6296 u80 80),(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3833,Z7792,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨(R Z969 u87 87),(R (R Z5081 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2072 104),Z5606,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6715,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4636 u109 109) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R (R Z5185 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2253 36),(R Z5791 u109 109),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3375,(R Z6938 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z490,(R Z4821 u93 93),Z490,Z490⟩,⟨Z1555,Z5316,Z1555,Z1555⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6060,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3653,Z7334,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1821 36),(R Z5456 u109 109),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u62 Z2780 62),Z6360,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1088,Z1088⟩,⟨(R Z2131 u109 109),Z5633,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3047 121),Z6818,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4742,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),Z5209,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,(R (R Z5828 u109 109) u117 117),Z2280,Z2280⟩,⟨Z3445,(R Z7050 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u28 Z554 28),Z4861,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1614,(R Z5344 u109 109),Z1614,Z1614⟩,⟨(R (R u114 Z2612 114) u122 122),Z6144,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3716,Z7598,Z3716,Z3716⟩⟩,⟨⟨Z771,(R (R Z4971 u93 93) u109 109),Z771,Z771⟩,⟨Z1885,Z5478,Z1885,Z1885⟩,⟨(R u63 Z2830 63),Z6448,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4405 u93 93) u117 117),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u122 122),Z5720,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6868,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4763 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1397 28),Z5237,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2388 126),Z5898,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z7076 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),Z4895,(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨(R u65 Z1692 65),Z5380,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6224 u75 75),Z2658,Z2658⟩,⟨Z3763,Z7702,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R Z5021 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5514 u93 93),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2885,Z6524,Z2885,Z2885⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4170 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),(R (R Z5066 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5570 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2947 57),Z6648,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,(R Z4592 u109 109),Z292,Z292⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5163 u20 20) u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2241 u75 75),Z5759,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3326,Z6918,Z3326,Z3326⟩⟩,⟨⟨Z478,Z4797,Z478,Z478⟩,⟨(R u62 Z1504 62),(R (R Z5288 u109 109) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2461,Z6020,Z2461,Z2461⟩,⟨Z3596,(R Z7274 u75 75),Z3596,Z3596⟩⟩,⟨⟨Z657,(R Z4923 u93 93),Z657,Z657⟩,⟨(R u36 Z1773 36),(R (R Z5427 u93 93) u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2723,(R Z6316 u80 80),Z2723,Z2723⟩,⟨Z3858,Z7802,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5086 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5612,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3018,Z6732,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R Z4660 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1291 28),Z5193,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2257 36),Z5797,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3384,Z6957,Z3384,Z3384⟩⟩,⟨⟨Z514,(R Z4830 u109 109),Z514,Z514⟩,⟨(R u63 Z1566 63),Z5320,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),Z6080,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7414 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),Z4950,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1828 36),Z5461,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u62 Z2792 62),Z6380,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1105,Z1105⟩,⟨(R Z2162 u46 46),Z5644,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3060 121),Z6849,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4748,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,(R Z5218 u117 117),Z1353,Z1353⟩,⟨(R Z2289 u100 100),(R Z5835 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3456,Z7059,Z3456,Z3456⟩⟩,⟨⟨(R u28 Z558 28),Z4866,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5349,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2623,(R Z6172 u75 75),Z2623,Z2623⟩,⟨Z3722,Z7604,Z3722,Z3722⟩⟩,⟨⟨Z779,Z4980,Z779,Z779⟩,⟨Z1895,(R (R Z5484 u109 109) u117 117),Z1895,Z1895⟩,⟨(R u63 Z2839 63),Z6468,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5143 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z5727 u109 109),Z2198,Z2198⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z6884 u75 75),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4773,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1404 28),Z5244,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2394 126),Z5942,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨Z606,(R (R Z4904 u20 20) u84 84),Z606,Z606⟩,⟨(R u65 Z1700 65),Z5387,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6240,Z2662,Z2662⟩,⟨Z3801,Z7714,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5032 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1961 104),(R Z5519 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2903 u40 40) u64 64),Z6572,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40577 ok40577)
