import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s10944 : Store4 := (node (node (node (node (node (lf 155653) (lf 5436399685) (lf 3441021) (lf 155653)) (node (lf 12013756563) (lf 1098995421161226388) (lf 126458065109076) (lf 12013756563)) (node (lf 125355869642914) (lf 16644907236) (lf 1130507971080994852) (lf 125355869642914)) (node (lf 2523172) (lf 141303889002688) (lf 999889287296827428) (lf 2523172))) (node (node (lf 13221568645) (lf 114912724082885) (lf 116558702215196) (lf 13221568645)) (node (lf 18790744084) (lf 6510338079) (lf 137999850471462) (lf 18790744084)) (node (lf 10994520702001000833058) (lf 909359) (lf 1130534360165761072) (lf 10994520702001000833058)) (node (lf 1564735) (lf 3293467) (lf 936849888703545382) (lf 1564735))) (node (node (lf 112711552868493) (lf 7449731143) (lf 125355869110316) (lf 112711552868493)) (node (lf 86322065875085) (lf 1876069) (lf 1130496974353940492) (lf 86322065875085)) (node (lf 130303739125901) (lf 1859763) (lf 1130534362313244752) (lf 130303739125901)) (node (lf 1153027620231119024) (lf 3490125) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 5435957261) (lf 114912791199888) (lf 126456722931776) (lf 5435957261)) (node (lf 14966841503) (lf 131407277777095) (lf 1130493676758532122) (lf 14966841503)) (node (lf 11879702695) (lf 136904835801273) (lf 118760410251332) (lf 11879702695)) (node (lf 125907840311491) (lf 3285391) (lf 125907840311491) (lf 125907840311491)))) (node (node (node (lf 1204357) (lf 180326886932548) (lf 3359103) (lf 1204357)) (node (lf 5704491029) (lf 136354476007636) (lf 1867876) (lf 5704491029)) (node (lf 843815) (lf 1630363545496207434) (lf 1130514568285077542) (lf 843815)) (node (lf 2539582) (lf 3514795) (lf 118760544583750) (lf 2539582))) (node (node (lf 13221798021) (lf 130306155323533) (lf 123155772080156) (lf 13221798021)) (node (lf 102815008792731) (lf 14966964382) (lf 138001461084222) (lf 102815008792731)) (node (lf 837765199746654370) (lf 131407076245678) (lf 1130512370872401982) (lf 837765199746654370)) (node (lf 106115691405487) (lf 3424565) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 918828891648401540) (lf 16040730831) (lf 123156845821996) (lf 918828891648401540)) (node (lf 86321998758028) (lf 130307497435301) (lf 1130488178797658132) (lf 86321998758028)) (node (lf 1062946280693907596) (lf 2007269) (lf 693631317556019212) (lf 1062946280693907596)) (node (lf 5033746499) (lf 3178845) (lf 5033746499) (lf 5033746499))) (node (node (lf 9731940489) (lf 5704933443) (lf 116561923440716) (lf 9731940489)) (node (lf 12013838499) (lf 131407143297191) (lf 1130507970409906202) (lf 12013838499)) (node (lf 12819226795) (lf 25502253148) (lf 122060287311966) (lf 12819226795)) (node (lf 125907840311429) (lf 3252619) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 1597587) (lf 13691871426) (lf 3506559) (lf 1597587)) (node (lf 85771907383428) (lf 6510321741) (lf 126458870415456) (lf 85771907383428)) (node (lf 15436464295) (lf 893005) (lf 1130507971483648042) (lf 15436464295)) (node (lf 172627486793770) (lf 3293453) (lf 118758261948448) (lf 172627486793770))) (node (node (lf 1122436) (lf 1062963875027648652) (lf 126454307012636) (lf 1122436)) (node (lf 102265185861787) (lf 140752589668568) (lf 138002669043792) (lf 102265185861787)) (node (lf 102266259726498) (lf 2056439) (lf 1130534361105285182) (lf 102266259726498)) (node (lf 864796144299262110) (lf 3359031) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 1433745) (lf 16040714439) (lf 112162668904506) (lf 1433745)) (node (lf 4228112411) (lf 9003074083391570215076) (lf 137999850586150) (lf 4228112411)) (node (lf 3288719399) (lf 2039929) (lf 118757189025812) (lf 3288719399)) (node (lf 15235326147) (lf 3514795) (lf 15235326147) (lf 15235326147))) (node (node (lf 14026940553) (lf 116562394103954) (lf 136353133035596) (lf 14026940553)) (node (lf 1351717) (lf 9076870067985174806694) (lf 1130525562596212762) (lf 1351717)) (node (lf 16040583343) (lf 140754267570412) (lf 118756651302924) (lf 16040583343)) (node (lf 1026932878448541828) (lf 3449251) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 4630618117) (lf 51132727140427) (lf 102265050841116) (lf 4630618117)) (node (lf 10604437650) (lf 6241755165) (lf 16845553800) (lf 10604437650)) (node (lf 7046832165) (lf 15906480301) (lf 1130525563669954602) (lf 7046832165)) (node (lf 1126004372998078634) (lf 3293455) (lf 972891879727824932) (lf 1126004372998078634))) (node (node (lf 9887652997286160605188) (lf 7449747535) (lf 112161729380396) (lf 9887652997286160605188)) (node (lf 18143888236557) (lf 843875) (lf 138004682309742) (lf 18143888236557)) (node (lf 97318390292645) (lf 2056419) (lf 1130534361642156102) (lf 97318390292645)) (node (lf 35738356162593) (lf 3547567) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1695919) (lf 6510223437) (lf 1523770) (lf 1695919)) (node (lf 12819095707) (lf 13208364209916567371814) (lf 138003608682590) (lf 12819095707)) (node (lf 4228243495) (lf 25233924200) (lf 84671522406426) (lf 4228243495)) (node (lf 1613893) (lf 3457383) (lf 1613893) (lf 1613893))) (node (node (lf 14161191059) (lf 119311307530437) (lf 126458065109076) (lf 14161191059)) (node (lf 6778363941) (lf 991337) (lf 138000520839200) (lf 6778363941)) (node (lf 97318457409680) (lf 25636356158) (lf 972868788909555732) (lf 97318457409680)) (node (lf 843847) (lf 3219847) (lf 843847) (lf 843847))))) (node (node (node (node (lf 286725) (lf 7047012421) (lf 3473789) (lf 286725)) (node (lf 1220629) (lf 1098997070629994644) (lf 125359358771296) (lf 1220629)) (node (lf 125355399856260) (lf 7315480619) (lf 1130534359360454692) (lf 125355399856260)) (node (lf 2523156) (lf 3227907) (lf 101166211055654) (lf 2523156))) (node (node (lf 13221601413) (lf 114912724082829) (lf 8412670146501176623132) (lf 13221601413)) (node (lf 2293780) (lf 15034212558) (lf 138000118906922) (lf 2293780)) (node (lf 102816082665643) (lf 16040902862) (lf 134705745166440) (lf 102816082665643)) (node (lf 532543) (lf 3309867) (lf 122060287705182) (lf 532543))) (node (node (lf 112710479093893) (lf 14027448523) (lf 1409068) (lf 112710479093893)) (node (lf 86321998758028) (lf 13134568226422340206628) (lf 1130500272888872972) (lf 86321998758028)) (node (lf 130304007577741) (lf 1728691) (lf 1130534363252768862) (lf 130304007577741)) (node (lf 140750441922744) (lf 3391829) (lf 140750441922744) (lf 140750441922744))) (node (node (lf 3288604689) (lf 123159329751184) (lf 1572928) (lf 3288604689)) (node (lf 6509830173) (lf 131407277777063) (lf 1130494776270176282) (lf 6509830173)) (node (lf 12819243183) (lf 9445854497302812360920) (lf 118760544469062) (lf 12819243183)) (node (lf 125908377182403) (lf 3482023) (lf 125908377182403) (lf 125908377182403)))) (node (node (node (lf 1335429) (lf 1663051) (lf 3383707) (lf 1335429)) (node (lf 5704425477) (lf 15034163412) (lf 1884262) (lf 5704425477)) (node (lf 11678310562) (lf 1630363545496207402) (lf 1130534359494672422) (lf 11678310562)) (node (lf 1573049) (lf 3383707) (lf 1044943975268286534) (lf 1573049))) (node (node (lf 9664798852) (lf 1062963875027697860) (lf 126454307012636) (lf 9664798852)) (node (lf 102814874558611) (lf 53332689952801) (lf 138001863737412) (lf 102814874558611)) (node (lf 95669055742114) (lf 811091) (lf 1130514569895690302) (lf 95669055742114)) (node (lf 106115691405471) (lf 3473717) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 918828892453707908) (lf 13893198023) (lf 125355869110316) (lf 918828892453707908)) (node (lf 10537304204) (lf 9003074085041039229124) (lf 137998641659924) (lf 10537304204)) (node (lf 1062944631225090188) (lf 2007253) (lf 76974941011980) (lf 1062944631225090188)) (node (lf 13356277955) (lf 3318163) (lf 13356277955) (lf 13356277955))) (node (node (lf 11879456909) (lf 5704933395) (lf 123158993305676) (lf 11879456909)) (node (lf 11476983971) (lf 9076870068535266394310) (lf 1130512368456482842) (lf 11476983971)) (node (lf 16040452267) (lf 2105595) (lf 127557845450856) (lf 16040452267)) (node (lf 125908377182341) (lf 3375481) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1597603) (lf 13826089154) (lf 7822194192156302082076) (lf 1597603)) (node (lf 116558702747794) (lf 6510321693) (lf 136354743648356) (lf 116558702747794)) (node (lf 3288653861) (lf 892973) (lf 1130512369530224682) (lf 3288653861)) (node (lf 172627486793754) (lf 3162383) (lf 972868789983297572) (lf 172627486793754))) (node (node (lf 1179785) (lf 1695823) (lf 102266124582956) (lf 1179785)) (node (lf 102265051635858) (lf 140752589668560) (lf 16846094472) (lf 102265051635858)) (node (lf 1417261) (lf 2023651) (lf 1130514570432561222) (lf 1417261)) (node (lf 105565935485086) (lf 3408183) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 1695889) (lf 16040845519) (lf 123157785346106) (lf 1695889)) (node (lf 6375596059) (lf 9003074085041038983332) (lf 138000119021610) (lf 6375596059)) (node (lf 4228259887) (lf 25233924200) (lf 114359276732496) (lf 4228259887)) (node (lf 13624729795) (lf 3375461) (lf 13624729795) (lf 13624729795))) (node (node (lf 14027202705) (lf 1531274456545771588) (lf 123158993305676) (lf 14027202705)) (node (lf 3020202019) (lf 1908841) (lf 1130531060154433562) (lf 3020202019)) (node (lf 1450033) (lf 7449862207) (lf 972862191839690772) (lf 1450033)) (node (lf 1026937276495052932) (lf 3473785) (lf 1026937276495052932) (lf 1026937276495052932)))) (node (node (node (lf 9463472261) (lf 44535388921869) (lf 105563585773596) (lf 9463472261)) (node (lf 10604437650) (lf 12839366271999003951132) (lf 137999045165082) (lf 10604437650)) (node (lf 1400875) (lf 130307430383788) (lf 1130534359763107882) (lf 1400875)) (node (lf 1126004372998078618) (lf 3408153) (lf 999917875538673700) (lf 1126004372998078618))) (node (node (lf 9887797121270329483268) (lf 5302214727) (lf 9150503889449974857772) (lf 9887797121270329483268)) (node (lf 51129505521691) (lf 15504023779) (lf 1130484879725854732) (lf 51129505521691)) (node (lf 97318390292621) (lf 2056403) (lf 1130517869235929162) (lf 97318390292621)) (node (lf 106115691389105) (lf 3457353) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 113261375897744) (lf 123709085573325) (lf 126456320278586) (lf 113261375897744)) (node (lf 14966579355) (lf 131407277777123) (lf 138004279771240) (lf 14966579355)) (node (lf 7449468967) (lf 141303956300009) (lf 118758262767652) (lf 7449468967)) (node (lf 5704884293) (lf 3359083) (lf 5704884293) (lf 5704884293))) (node (node (lf 10403111059) (lf 1098997070630109380) (lf 1736788) (lf 10403111059)) (node (lf 125905692565667) (lf 136904835916005) (lf 138001460477984) (lf 125905692565667)) (node (lf 105564995960976) (lf 17249018081) (lf 972874286467776532) (lf 105564995960976)) (node (lf 13826056386) (lf 3375485) (lf 13826056386) (lf 13826056386))))) (node (node (node (node (lf 286739) (lf 7047094343) (lf 3506557) (lf 286739)) (node (lf 237589) (lf 6376022087) (lf 1835104) (lf 237589)) (node (lf 125355869642884) (lf 7449698347) (lf 1130496976098770982) (lf 125355869642884)) (node (lf 20669825044) (lf 3318163) (lf 118758397100070) (lf 20669825044))) (node (node (lf 11074183301) (lf 112713566560397) (lf 8486457122796149047324) (lf 11074183301)) (node (lf 1269787) (lf 123160269275294) (lf 138000521560112) (lf 1269787)) (node (lf 102815948431523) (lf 16040902830) (lf 138004682702958) (lf 102815948431523)) (node (lf 516155) (lf 3309873) (lf 516155) (lf 516155))) (node (node (lf 112711552966797) (lf 14027448519) (lf 136350985551916) (lf 112711552966797)) (node (lf 10537353364) (lf 128108474425541) (lf 1130507969470382092) (lf 10537353364)) (node (lf 792728653582860428) (lf 9224480056518695862450) (lf 1130534363923857512) (lf 792728653582860428)) (node (lf 140750441922736) (lf 3490133) (lf 140750441922736) (lf 140750441922736))) (node (node (lf 5436088337) (lf 123159329734800) (lf 116561923440716) (lf 5436088337)) (node (lf 11208532131) (lf 135805324288199) (lf 1130496975293464602) (lf 11208532131)) (node (lf 16040468655) (lf 9445854497302812229816) (lf 1044943974328762438) (lf 16040468655)) (node (lf 125908377247941) (lf 3359091) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 1597573) (lf 1486230763086635074) (lf 3408255) (lf 1597573)) (node (lf 117108525670547) (lf 16644833497) (lf 2031736) (lf 117108525670547)) (node (lf 126455515504802) (lf 1941613) (lf 1130500274902138922) (lf 126455515504802)) (node (lf 2031801) (lf 3178765) (lf 122060287426654) (lf 2031801))) (node (node (lf 9664798852) (lf 1062963875027697804) (lf 1277980) (lf 9664798852)) (node (lf 837756402579759250) (lf 1585320401457348688) (lf 138001997955142) (lf 837756402579759250)) (node (lf 102266259734699) (lf 24831082578) (lf 1130517868430622782) (lf 102266259734699)) (node (lf 105565935583406) (lf 3506485) (lf 105565935583406) (lf 105565935583406))) (node (node (lf 1216014783430770704) (lf 14966972619) (lf 126455380754476) (lf 1216014783430770704)) (node (lf 1302559) (lf 9003074085041039229092) (lf 137999045279770) (lf 1302559)) (node (lf 1062946280693858444) (lf 16712130791) (lf 693635715602530324) (lf 1062946280693858444)) (node (lf 13624713411) (lf 3408225) (lf 13624713411) (lf 13624713411))) (node (node (lf 14026940557) (lf 14295916739) (lf 126457528238156) (lf 14026940557)) (node (lf 15235113123) (lf 9076870068535266394278) (lf 1130514567479771162) (lf 15235113123)) (node (lf 12819226791) (lf 2056429) (lf 972858892767887372) (lf 12819226791)) (node (lf 1026937276964839618) (lf 3408249) (lf 1026937276964839618) (lf 1026937276964839618)))) (node (node (node (lf 106663500726404) (lf 1679437) (lf 8412490002516081475612) (lf 106663500726404)) (node (lf 116558232961156) (lf 6241820749) (lf 137998105640972) (lf 116558232961156)) (node (lf 7046750245) (lf 15906676941) (lf 1130514568553513002) (lf 7046750245)) (node (lf 105015911211163) (lf 3211535) (lf 972885282657959972) (lf 105015911211163))) (node (node (lf 9664798852) (lf 5436465227) (lf 7822338316140471222316) (lf 9664798852)) (node (lf 102265185853586) (lf 140752589619408) (lf 138003608567902) (lf 102265185853586)) (node (lf 26941055131661) (lf 2023635) (lf 1130517868967493702) (lf 26941055131661)) (node (lf 105015844126878) (lf 3424567) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 1433759) (lf 8781650092566125297862) (lf 125356808634426) (lf 1433759)) (node (lf 6375858207) (lf 57731273252903) (lf 138001461198910) (lf 6375858207)) (node (lf 7449485359) (lf 25233924200) (lf 14496743560) (lf 7449485359)) (node (lf 14161633475) (lf 3391845) (lf 14161633475) (lf 14161633475))) (node (node (lf 10134659219) (lf 1531274456545771540) (lf 123159530176596) (lf 10134659219)) (node (lf 368677) (lf 8121032805) (lf 1130534358689366042) (lf 368677)) (node (lf 11215908654132681342992) (lf 25636487262) (lf 118757188173844) (lf 11215908654132681342992)) (node (lf 1026937276964839556) (lf 3539321) (lf 1026937276964839556) (lf 1026937276964839556)))) (node (node (node (lf 10000343173) (lf 100344827939109294114947140) (lf 112160655638556) (lf 10000343173)) (node (lf 1237138) (lf 1826911) (lf 16845439008) (lf 1237138)) (node (lf 3959791659) (lf 1957999) (lf 1130507971886301232) (lf 3959791659)) (node (lf 1126004372998013082) (lf 3490073) (lf 882806693175001126) (lf 1126004372998013082))) (node (node (lf 95118293082253) (lf 6375989323) (lf 116559775957036) (lf 95118293082253)) (node (lf 15944730714125) (lf 15369789635) (lf 1130488178260787212) (lf 15944730714125)) (node (lf 130304007577771) (lf 2056371) (lf 1130525565817438282) (lf 130304007577771)) (node (lf 141300197744825) (lf 3195211) (lf 141300197744825) (lf 141300197744825))) (node (node (lf 2214731789) (lf 123709085556881) (lf 116561118134336) (lf 2214731789)) (node (lf 12819095703) (lf 128108608643271) (lf 138004682424430) (lf 12819095703)) (node (lf 7449600047) (lf 136905775456441) (lf 101166210940966) (lf 7449600047)) (node (lf 6778626117) (lf 3391851) (lf 6778626117) (lf 6778626117))) (node (node (lf 12013723795) (lf 1098997070630109332) (lf 136353669906516) (lf 12013723795)) (node (lf 125905692565637) (lf 15638249700) (lf 138003608223776) (lf 125905692565637)) (node (lf 12550824099) (lf 17249018049) (lf 118759605043220) (lf 12550824099)) (node (lf 15436669122) (lf 3391869) (lf 15436669122) (lf 15436669122))))) (node (node (node (node (lf 1161964990027153412) (lf 7047094341) (lf 3539325) (lf 1161964990027153412)) (node (lf 696341) (lf 136904298930389) (lf 136354475212896) (lf 696341)) (node (lf 1368103) (lf 6644391979) (lf 1130507971215212582) (lf 1368103)) (node (lf 20804255782) (lf 3449251) (lf 118759068188720) (lf 20804255782))) (node (node (lf 13221666949) (lf 114912724033677) (lf 116558702215196) (lf 13221666949)) (node (lf 10404224882845128286226) (lf 15034212510) (lf 16845832328) (lf 10404224882845128286226)) (node (lf 102816082649251) (lf 16040706222) (lf 1130511271360757822) (lf 102816082649251)) (node (lf 4228341807) (lf 3391797) (lf 4228341807) (lf 4228341807))) (node (node (lf 918820095555379332) (lf 14966989007) (lf 8412724198492798189612) (lf 918820095555379332)) (node (lf 10537353356) (lf 128108474179749) (lf 1130534357749841932) (lf 10537353356)) (node (lf 1062946280693907620) (lf 2040053) (lf 666609719791747084) (lf 1062946280693907620)) (node (lf 140750441873584) (lf 3539285) (lf 140750441873584) (lf 140750441873584))) (node (node (lf 5436219409) (lf 696403) (lf 8265096220299510841420) (lf 5436219409)) (node (lf 11476967587) (lf 135805324288167) (lf 1130500273828397082) (lf 11476967587)) (node (lf 11745452199) (lf 2056379) (lf 118761215557712) (lf 11745452199)) (node (lf 117111747289221) (lf 3391859) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 1335443) (lf 13826097355) (lf 3441023) (lf 1335443)) (node (lf 117108525670533) (lf 6510321749) (lf 125359358771296) (lf 117108525670533)) (node (lf 15436406946) (lf 893029) (lf 138001058709546) (lf 15436406946)) (node (lf 34638576050203) (lf 3260685) (lf 118757590827034) (lf 34638576050203))) (node (node (lf 9664798852) (lf 1062962225558880396) (lf 123155772080156) (lf 9664798852)) (node (lf 86871888846994) (lf 141302345441489) (lf 138002266390602) (lf 86871888846994)) (node (lf 102266125508770) (lf 2056437) (lf 1130525565012131902) (lf 102266125508770)) (node (lf 105565935583390) (lf 3522869) (lf 105565935583390) (lf 105565935583390))) (node (node (lf 1302673) (lf 16040714443) (lf 105565599039546) (lf 1302673)) (node (lf 2214846491) (lf 9003056068993060733092) (lf 137999716368420) (lf 2214846491)) (node (lf 3288719403) (lf 16645021926) (lf 81372987523092) (lf 3288719403)) (node (lf 14161584323) (lf 3490145) (lf 14161584323) (lf 14161584323))) (node (node (lf 11879456905) (lf 14295916691) (lf 1671244) (lf 11879456905)) (node (lf 8338730055520019054755) (lf 9076843046387410583718) (lf 1130517866014703642) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 2105581) (lf 972862191302819852) (lf 16040452263)) (node (lf 954875284410613892) (lf 3424633) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 2483134469) (lf 44535388921925) (lf 94568469331996) (lf 2483134469)) (node (lf 116558702747780) (lf 6241820701) (lf 137998642511892) (lf 116558702747780)) (node (lf 7046832167) (lf 15906676909) (lf 1130517867088445482) (lf 7046832167)) (node (lf 102816351084699) (lf 3244303) (lf 972886382169604132) (lf 102816351084699))) (node (node (lf 42334217707533) (lf 5436465223) (lf 8265060173910305767468) (lf 42334217707533)) (node (lf 18143888236565) (lf 827491) (lf 138004279656552) (lf 18143888236565)) (node (lf 24741897609229) (lf 2023603) (lf 1130525565549002822) (lf 24741897609229)) (node (lf 1581121) (lf 3391803) (lf 1581121) (lf 1581121))) (node (node (lf 1695903) (lf 1712209) (lf 126456320278586) (lf 1695903)) (node (lf 10671579287) (lf 61029808136231) (lf 138002266505290) (lf 10671579287)) (node (lf 4228243499) (lf 3080313) (lf 127553416265832) (lf 4228243499)) (node (lf 15235375299) (lf 3457381) (lf 15235375299) (lf 15235375299))) (node (node (lf 10403094675) (lf 1531274456545656852) (lf 125358553464916) (lf 10403094675)) (node (lf 827429) (lf 860261) (lf 138000118136864) (lf 827429)) (node (lf 106114751766673) (lf 25636487230) (lf 972867689397911572) (lf 106114751766673)) (node (lf 1630279) (lf 3187075) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074084997) (lf 100344827939109294114897932) (lf 112160655638556) (lf 11074084997)) (node (lf 1294487) (lf 794719) (lf 137999716253732) (lf 1294487)) (node (lf 3959808043) (lf 909415) (lf 1130525564072607792) (lf 3959808043)) (node (lf 1126002723126591642) (lf 3277083) (lf 891813892429758502) (lf 1126002723126591642))) (node (node (lf 112710479126669) (lf 7449731147) (lf 8412670155297269645356) (lf 112710479126669)) (node (lf 18143888187405) (lf 15369789603) (lf 137998104789004) (lf 18143888187405)) (node (lf 95119232770189) (lf 1859795) (lf 1130534361910591562) (lf 95119232770189)) (node (lf 141300197695665) (lf 3457357) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 3288473613) (lf 123159329751244) (lf 123158187999296) (lf 3288473613)) (node (lf 14966579351) (lf 135805726957799) (lf 137999044313114) (lf 14966579351)) (node (lf 11879702699) (lf 141303956185305) (lf 14497022088) (lf 11879702699)) (node (lf 6778691653) (lf 3457387) (lf 6778691653) (lf 6778691653))) (node (node (lf 14161207443) (lf 9002984002601856041108) (lf 123159530176596) (lf 14161207443)) (node (lf 94569074278532) (lf 16644907238) (lf 138004682096672) (lf 94569074278532)) (node (lf 12550824083) (lf 17248821441) (lf 118758262882340) (lf 12550824083)) (node (lf 15436726471) (lf 3416479) (lf 15436726471) (lf 15436726471))))))
set_option maxRecDepth 524288 in
private def p10944 : Prog := (q (q (ReplayFast.packedGroup 6 0x456016825709b900b612b811503ee0354027805506ce037c11a802d06e6002c00d813105f90dce027802e85fb0d9c17e818f0a6e0dcc20c84c709fd0bf628d83730a310b561b9845684af0f2c06a424586d60acc1b384b5096212741558452822b035408a852b0a0e015c2f185310a520b5c198833905e213ec1828511098a179405c80c70855045606a811509ae015c2f1853f01be0dcc29e411581aa015c2f1833106720bc4027824509ba177c2688499099e0bf408a84da848b035402b85e300aa0d9c06f823505aa1364278851881ab0354285849a81ab035428584a881ab03541b3825702be04b409985e50bbe034422682450a160e34257424580e6091402d450b84ae0d9c0af84d989a604c21c6c4b9047e0e32226c36704ae057c09885df0bca04b409980d501a2134c22684af071a08d426ac073048e016a269c06f09a508d625c83730969035612b823504a2014c1b3815f0262035426984a8846b057c19340d581aa140412b815f06ce04b409985e50bbe046c11a84d50bc6014c1b3815f09a604c226ac38d095d134e005802a871b1284258849f092a056400b821b00c200ee1c6803a81ab134c274851301a9134e28981a6899b0cbc2954257813e135c12b809f09b9095e04f84cd013e134c26a85130a02063c1b582b304ae1362263c0b9098d115e2a1836b08ad0b56182833106720bc403785390a860bf416a4457856615041b3818f06e6114c15584fe865f0c1429842d586ce063c1b984570a160b542a242fd865e0bf2032c52d00ca13ea278c5eb0a3500d601080348477058c0da4233846608ec174852889bb13c426e415782ae17b428644f1860a134a142c2850a49035606a84d90b7613c22fbc1b9089d17d60d185e68be7034406784fa8a6f14dc28c854303a60c1429e425786ce0a7c22941a781a2034c297411f84ae0dac15582b306ce114c08f81a70a2114ee1558484898b13142f2851088b70d9c22d453582c2016a174c16f05d114ce029805902f114560b783268a27094c2f1423780b20aa211ac2370a66144c11a82490a6908de11d82370a2a092429d45e582be1792298c1b10a6117c60b581310026093c1094249849205ac19345ef809e01540bc44cb899613d2226c44d0a7208ec29f45ed82ae054c288415d8bda056c0ae85068bdb142c0ac85308bd70dcc28845e986e60c1429545e786ce069422743cb80ae0ca602a832682af055c0a7851c85d30ba419443a387960e8a2efc0e70bbd17961b3813b0259178e0b28326871b0e3402645e181ce03fa2efc367027204ba2eec18f0241174e02a85d28bb706bc03b80ca8bb3057c09845d786ce059a2eac3ff076d174e027817a87230e8c1e5839082cf03ac0b381308ba3058408545cf86aa17361b483ed07fe0ff22e5c0090036032c05945c9809e05d22e3c075013914060b284e487e3044c28043ef87e20fba1e1c3ff0785170e14f83788b77035c2dd4193834a064a2dfc17109cb092419344cb89ca0c142764399803e0e62264c253064d05ce0b981b4897703640da43e182e20c9a1d2c3a507c212ec05b84bc87c302fc05c84c8874b132c26f80bd097d0e6601581b780a60c9a0b9c057064d02660b980990b6e00ca0aac01f006102660d8809907c216fc2518155036e0e6418284ae87330ce4198820b03a6141417882d7074906de19c8331060a12bc0e982f1073105561b381330b860c142578223036e05522dfc36702d204b42e1813f0a13044c24f4505895e074c256409983620f841b385bf01ba06d402c81690a0a02640088213060a14222dfc3e109a116e600e803080cf017c0338223092916a602b81b48a4b0cb41b485a907c90e961b383a4871b0e4c1fb838c805b00b4064c01b003a0322111c2430445113611f82410a650e5e1cb804c874b047422d4399863e11321c2c01f005d05560aa8239096105d600e802a82ab0554033804d073205d41c283a480cf019c25843e187c2140e0b6810a87c305b428181b10b72149406e84d2873f0f841cf45b982da16e2292c16d06ce06d4009805701ba084c18284d68a070d9c0758130835b0d9c0dd81ac836306c42db85bd097106de0db81ac8363140c2e1816306ce14942df81b08a4b140c29285c386da0d9c0a4814d02d2170a2e2c14d0b87039c09845c186ce02c22dcc367036901a6034802a8a4303640d745038b7e0d9c0da85b902da058c28585210226040428145bf81ba1372292c1bb0a49088e111820e8b7b006c01543dd881a0ffc1ee45bb86ce16ea082c16902590406080800b020916ee03d80b48b7316dc25c832f865e00aa2dbc3670b5f013c02881b4865f0db419c832f003e008416841cb839607f21c5c37708120e2c1dac3fb06d106be1b380b4835b06bc02a81ac87630d2c1b843a787fe0e9a1d4c40b07610e761b485af07510e261c4839c870f0e1c1da8188833b0d9c0cd819d02fa04aa094c169025109960b3812a84bf097c029826481d303a4073819e8b6b066c0cf80e7049705a409541d38496074c10945b38ace08142b145b18122003c081419f86ce067a152c04f00a60a9216ec2dd05ca0d122d7c3f10801093625a824d042516b6037802e854f0dfc1b842a3854e015c15145ab80e200b22d4c40b07f50f561aa82c307da0ffc1ea45a786320dc22d2c40b081109be136826f0029) (q (ReplayFast.packedGroup 6 0xa3c13a404980da0122058c3670166004405880570426036400d416182c20442132c00f0012040a11cc297052a107205bc0b70652163a030c061047200ea075c0eb04c90c9607a80f708290c8e1918059064902fe07f811e816f02fc05b856e87330cfc06a41bf837e0dc21cac32d030504d600c813500750e3e01584ae85870adc18782c284e70c0417f82bb023d053e18c8045046102f605e854f0a8e02e42a640bd829e152c05e8558829f02fc05b854882330c5c1b840d784ce09ca053c3a7030500e6043827480430cfc1a180ee800b00840184003801a004c13781188003063c09a8003014e000400280d680070e841cf83a3071e1774001803881af053c06b439383ae0d12012c1eb004a047a1c8c0c7019601dc05a438d810a021c211423386ce0dc20c2c3c704ae061210fc1b90466087a1c5c319008a05221c3c2b90a490e16042818287070e740c0437787da0e9c0c04373856e0b0a1b4c29103690d960c1836384ae0f1a16dc2db06890cbe1c3840e865b095c1964307860e09ca196c3f506a90ca605e8570832b0c4c18f838a815b03640ca80ac8317062c06440d7826a035a090c0250129035e01c83910241020604080b48097047c18a8317009501ee06b807b013504a60ca812882370c2c0d0811b00d10c9e02280ca850b071c14282b484eb099c13a431d84a6104204bc37d06e1024e04b8009012507d619f8158836705a40d941ed83da00340fa41ef804608940e681ee860f09240fb430583460622181c1e5023d0bf615f801480c70d2403142e9811e0352171c2bf057a005216ac5cd06ad0b4e0b4819509750b4600480fe859f008c02341cf863208ba037c06f006905e602781788287073c0f7404982860122166c06f006505ee039817a81bb037402d42cb801200ba14dc07304c106ae0d5805a850b058c07084d483e30b1c0f8801302050a0e0de837083a303a407f4049845201220e7c1d1039e0d12140c171036509fe1b082fe84fb00942d8427b86ce16d20e4c3ff0391001e1f4800684af0ee41d7425387a20f3a124c3d1078909161e883c0846f0f8c1ef423587c60f62119c3e3077d08661f183ba842f0f8c1eb41b1881606c2106c40b07b50816203836883ef10141b441c987fa0da20dcc40306d106d6200836883630f9419640078706001a0d3c3490599066e1b3819a83330d1c1b14191869609f20acc349059505461a482d2825f0d24167411f86920b4208ec34b050504661a5827e822b0d2c13d40d586960a02064c34706c901a61b381988057082c015406580e20e12031c31506e1017618c8146809b0dfc2d3402b803616dc0b18367036a00ac032800b01ba00bc24c402b803606b40b18367036a015c2878305064e06c200dc01b009a00ac253404d86d6018c0e2818a8057032402e802b00d2013c02640c980ee17240d740bb860a12e2032c3670bb1018e00d801f0b5a017600e83670b95013606585c0805b03dc1ea401f8b76126200dc02d0bae006c265801f02de126c1cc84e702de1384192811905c613ca00fc01b005a175c265811d09d6140400f84ef040a13ca00fc16105c60c9200dc02d0bae007c00d852b0a220cbc0b784e5046613ec067851d00c6175c0ab811d0a5201341ca83f9077a0724288852d0a2a094c297820d06060c1c10c8284803700b400f836b038a019402e80bb031e006c2d540bb80e20dac0e285d70a1a13dc0dc85bd09ee031c12b84c080bb00b400f836b038a01942eb80bb0192063c00d805d0056013c02982a88193143427b81b908c5017602e82d5031e147c0ac84fc80370d9c00e801b01920e9420c40bb805a007c1b581c500ca175c28a80530b7a0452032c5d701a9007e03284af003e00b2032c065005a007c25c85d704350196032802d02c21322032c02d0bae069c05d852b0a220cbc297823d095201bc27d85d70a02047429680650a52047c0e4804d072a0fe41de820d042e00d429340bb805a02ec00f8234817700b42eb8501003e02ea08ec25105d1007e00f806f02c2175c1b681790b7a052a00fc01f0b5902ee251818f048900b605d802d09d2139c1b581c509be06e42f384e8817707dc016852b0176047428e85070a620d9c09781510262039c1f8415180aa08da097c3050a210476254811d02a201c41b68367070a00bc005801b029a04ba0a8c52f0a6217a4288411d8a5e13ec1b5852d056614ea05dc5070176094c19482a8817702ec1248511095201c41b6836708b204742218385028d02ee27d80cf0a3a018c0a8852f047a01341c983f707920c741b583670a5a0acc155845306ee1024206840b07fe0fec1db83e703220c0c1838369065a02ec10c82670535095e05c841a847f0db41b385c50259086e18284a283ef00b41b581c50be905660dc8367089d04561b68149018e04540c7815906ce113c21981b9026a12fa0acc36709f2130c05c8418822b143426084f7017206e420d40d586ce128c252849d031e17da066c01b00d101761b582b30a1a13dc28c851703720aac22f402d86ce035402a80cd005a13a427684e302b20f2c26584f50bbe17940968131047e138425e81330016005c08a803b00ba137a08ac49b043616ac277402d81aa01541b3802d0952045426c8510822b00b412b84cc805b045401684d6822b035402a8367005a045409884d30931) (ReplayFast.packedGroup 6 0x6a0b5c16b026107a62b68573017215d20f3c2f7092507561bf81c4816302c424d41d18562091c14d41bd809e015c13040df81be027a0dcc0710065025600e8094836f027c04e804f0595029e04380a68367020c0c841b184de04520d5c32f06f101b60c1836300d906a619785c2833f02240c1419d852e09da0cdc3170732047a0cac045039d062e1bf82b282a70c640a9415f862e057a076c36701d905de156831d06f1009e01e81768047008c01380c280a301440db417f857a078c0ac400180be00020bec2110035057e15f80fb034d05461518254826f005405582ea825b057c096412f86e2176c063412b81b202d2007c00f05a1049e0e6801481ff084415e81cd023d03e60b4813081db004c00780b50a42015c074c21300350396022822c81b7009c04a40bf835206aa016c02d06ce001c074834b017e0dfc1b8831b000e03fc1b3800706960dfc1b882b101b603b205fc0bf005b039401640ed86de03e415840bf891a04ac003837b024e001c074837b06ce03b4095831b069602fc15880a901f104ae074800701ff0a1c24640bf800e0d9c05f819d01fd049e19b818a8237093c02d40ff818e0dc411482b281d3039423d844304ce0bdc07440f98552096c15a40e9856e03e407440f384ba096c02d4007800e1212074c1b107a60dca003c00701e60a7c15180e90882040407a858081e7001c15180af053e079c074c07b013a003c0bf824a81cb0c4c187844a81830e9c1cd40b382120b62057c0f9088500fe03f809c800f001c01f8485015e0df40da8037046e0754237408b83920f340e8403f807e02bc04580e50181022e242808b046e02bc01b80b2811700fc242808b025e03a40f080ab01e60c5417e80f1070503a6075831501d20562079c0af01cf0a3c23d40b38392103407380f301661182079c1a30b85039e21e847908ba068c0ca40e5800e0d3415d831501d6022c0d381590152078417480e701ca0a04176403f807e02bc060c037046e081412b827b088502fe0cf81b3033500fe003831505f6121405780eb007e0d040be80ff023e078413a403f825e11ec221828f076a083401f848a8073021c01c408b862a05440f480be807f065418f82b9023500de1db812a800f00fc05781b9076e049c0de80c103ee08141da82450492094c12b820d088a11c40ed8259060e09dc10f82ad043a0cac134826b011600dc11e82a1030203cc09b800706160c841cb41bd84f20b52093c0af0372049c24383b705a906e609581b905aa11f20dcc311062610d2095c47505221192093c311062610da074c2bf057a0ba205fc0bf062a05640d381e101d20ba2075c315001a010c0f4822e81cf178407f817d00d102fe1a082bf049500fe05780bf007e07a407380eb049602ac04a40eb82fe0252073c1e9001e025201fc315017e07840f4803f01ce04ac0da8289037a01a41a0817d01fe069a073c0e705d100fe09582a3017e07a40f081b5015e0b141638289037a031406580eb015200fc0f7822703720cdc1a782df05ca095409382e8837302bc174800f04e206e2075c0eb04ea01a2144c0af0512032c066855e824f03bc093805a82570e040da40bf862a02fc0da80af05120c541178043019a04ac174838102fa01a40de855e825704ac09382e8817f004c00682bd017d0bae13a819a85d309d400a80ab049509d60be817f002908be174822e81b7036c0ce41b986920d9c0be82bf068902be05781e5037208de1888313087106e6057848503720a440eac1f704a609640e8c29f055906e60f2846e815f02bc097c313088503061888313087502be11b8485015e11bc2468291040a0ed412b85a5053e0dd424582bb05f60e9409740af815e0c541178043036a0c5424681d503720c0c06081d0846f02bc13a823704f30c442374237861a08da13ac48504ea11bc14882d484eb02bc18a8237845e010c0ea83b883eb0cd413c819883ab0cfc15f82bd074203520a8c15906ee05420dcc11d01aa0d7c0fa419d80aa03840ce41b586920c5411940af888612140e9820b062606d4057820f049e0bac0ea8291037208dc184848a83ab09d423640af86920d9c18a81e5015e0dc40ac835f04da045408e8231018207520dac4850626082c1de81b9040a06d411b825707de0c24246848b07760d5415d818104220bcc07881cd025d0ef6148848d08de0eee1dc80af867e02ba13dc0f50301075619f834303aa09ec1088315023d079e080858083af073410840af83ca035418a8341057e075c125821300ee015c12181e7015d0ee60f283150606056407882f3074509d614f83b883cf079c00a81cd0462030406a424b833e092c0cd412b84ea04aa1dcc30907ba0dd213ac2bf04e90dd618f8374876f0a54147846a875f0034017436586ca09da17ec151034e07a417e4377868209ea1abc37706ad00e61b28038872707541c9430985720c7c18443a581e206021d1c37706a909b61108243022a09b4109428d86be0a321d0c08d00290ba610982430461079e0f382e884e709cc0a8438780aa015c1c3439f8022003404a439d8342061a076c34706f60dc2073c0ed01ce069a1c3c1310026084a175c2fb05760d3417543298b6615aa016c2b705ea00b2081c00d020505de0bb814c812f0d1c04b427581ce047a0a9c1e901fa047a059c267070d00060a9800080db))) (q (q (ReplayFast.packedGroup 6 0x116a00dc3170672054c020801b058e08ac0e9802f0475006e11180650036128c25785bf0175013618b82c700aa013c02b804d002203a410980dd0456019424c404d8002031a00ac349008a0134193821f00ee005411985a7016604ac076805500ae026409880c4802b0c9c10f8077009a0054116838b0ba602d40bf8120802b019c1b58327043e01dc1a48015018e07840ca8393032e0e1c0404015864e087c03b804d033a03ac171812903c20054092808c80cf019c10f832700ee0ccc0a980690252078400a8125033a0134046c5d3016901a60338327043e01dc06381e1032a01a41c380b480d30c9c10f8077018e07bc1ad8067009a02a4077838080cf0ccc0a98337064e087c03b804d045a0e2c07d85d301ca05ec03480b4809b023403382c7029e06541218349064e087c03b80c7024205fc05a804f00020132046c0a5064e087c03b8045062e0232033c1ef017e0c9c03b821e80b30d2408f836d068900ae1808184801b00ac1b08059001a06dc2b14059819e07f40088051813a1552015c02b019e07f4008809d0aad00ae00681b70ac900362c583610b11000600680f3094e003407983670022004c02c802b064605b40b8816b0796014417084a90036128c0d7811b024e126c0b2823b094a088c24a8001093900ae02c800d01e60ce41988011002603441c7802b03a6049c28282f10956080c03340d1801a03cc02c84b906ce004c25280d1003612bc07c821a81a3128419c833103a60bc408b8067896e09fc2594059801a03cc00880130bae1744281810b094612940ab84a90036015402c816f00ce082c0e98127035e083c25c8505047612ac24d82150482088c0688135092903ce1b380cd005e014c03885af0131001e092800681df048c09280eb01e6039206cc1ab053a0ac2063c0fd01f6005204ac0cb018e01dc04a40d786fa071206ac00903e501a60b18068819f07fc0fe8053075d03160bd838a817f057c00a80fd0409000e1138002814b079405240b3862a04ba055c5910b3216542cd82ab019d02361cf80db045d020e009810280bf0dbc06c4047818e032c03b812a806f0b4c0634035848e0ad2013c33f04c20352012c047004a09a401b82f906a20d4c1f583a900be0c5c01380ff006a029404682f9090a020c23740a5825209840cd408d862e009c1a481e303d6097c13a8107011a0b1417f834505ba08740778151017e04da046c1a705c60234055408386a60fb42ea82910105017e1a983ef00be08dc22483690871011e13482f906a20dfc0c681c303420d4c1f583a9031100de0128269008e0c5c1a480ff004e0be41a983eb075200d4153803703b204a415d82f906a60fcc11a80b3091500de17c835307da0f0c01b80d708f500d619c801b0252068401a8187094e14240d684a481070e5416a8083018a02940c9824a808f0be402f8442804b009411c82f9008e093c2e7404785f2011c1aa83ed074e067c1294047804a08e416a402588de0be41a88047062e09cc0ec802506b20fcc10c82590411009601282f906b20fb40e4842e80bf0cb413d4047804a0be411b805f0b9d0096134837f02b60c5c08c833b067203fc01281290036011c12e85b702d20b3c1c7823e82b70be4196827b039901860ad8060839b0e1420b417382c20712073c0e70909051e1c480a2808f011c0a340cf83ba077c233409986da006c0e68172803f127400f836703aa12940b88098803f033c00f849a83a3074415a41f3802207ca06cc0e101b1081e2b08567040e15aa05cc37d017105ce118820e82e305c40b94247848e0ac211dc4b10956080425641d784be075a0e3c0590b5105e60e381c30476058c0bc40ef82be03ec09282e701dd02ce15c831f01650976066806f0299041e137834304ba0494083839d00d109a623182f906a60fac1d4830484cf03342dc80ca84c7043c005803084c3023c04682e281cb053c09380e484bb09bc0928020840b08140f7c2bd03dd01d603a809c847308e42348299084d02ae05580c483df07840f7425b83ca07ba12bc2a90565087e02280c681c7087c12240a181c602820dec5c700f6031206cc0d9037a0acc11480c6805b08cc01641bd837a0aca12ac319012d08b618c8045029500960f5802501a9079e0398534833b011411640b9869a0322000c0b90001061629182f903cd02260ce80890309094e188841e84a30a7c247405f80be107c1498472849f0c44234424b8622114202fc291053210ba01dc05f007509260dc8230805b0b04016400181a20002122c37f056105b6198833906460bbc12881d307c2006a088c16d022105de14f8176834b08cc003407f834a06a203ac07500fe064210fc37f050a087a119c319046504661a48118833b02240ce41e9810e10fa060c08503d1028604280a10182060a11ec25908dd08b618c814c844f00440068090844b021c0428420843f0dfc0e141d78422158a094c317023d039618c80e4815b08940eb403d815a00f4094404d84c20134131410d80b2043210ec2df05b500f601e80ca842315841008566841b0214043841283d3021c21240b7816e07a2102c31505f907be18a815883930c4414c81c880d70bd40f74047829601ac023417f86920c5c11981e5008a053c0ca826d055e08bc146817e83ef03dc07a844683df03dc1d141a7862e069a0e6c0e9039a) (ReplayFast.packedGroup 5 0x4c001800505e60d74259825f068e00e42aa800d00f6013410880190046050a002c00f002600a2001c37d003a004c00180590546005c2ad4003803a000c0028115023a023c0d8837d00aa00840098007003a000c0028115023a023c0d8837d00aa008419d83b100b604f40a080370389005e07b803e800b000c00280168053097c02b401d82aa000c00bc1bd0aa9000e00b8155002e003c001802903e2005c001837d033207d4198819104fa0b2404b40038006005c009800f06fa007413e811c803b006c0204017805e0474017801d002e089c0178013001e0df42ad80f7007e01060fe81d6807f006c1288568806b0a7c214402f800a01d42aa401d803a00ba00bc2a300270df401a8245001e074402081c4801f003c0dc8012801f003c1be82b48027003c1be855501be0ac2007c01700a6017401f837d001e014403080650aee03040fc81090b2e004c2c9406581ea08342bd81130aa2098c2bc40618036018419280a103ed0186112857680a3005c16685ef013e1552007c155001e014200bc31900a6017401f8255002e01840328497093e03dc1c640658632033412e824880c3020c25980cd000a08ba029c05d064e00fc029805d037a018403281010afd019607a80f703d10186080857701ea03dc0fb806d087d01762e385b90aa900fe01f85c700b900fe0c8803f00bb01642aa403981ce028401c847e80b7041409680d680a70df4029806280b300142dc811c80af0ca40e5820680ab04440b94037806e0512029c267096500460088052802707f40ff80130219014e05c80e30922014c071829f0afa168c15281750abd014e02980110172021c240401186fa02e40848011022205840e0405386fa032419a81b2809f0004074402f805e0472026c07d0139012e000817c80370bec00d402784b60794013404181c20aa201dc0cd012900be049809100f20452008c55d006600bc029804f03f6004404d8582805f00bc2d0855d0b3e0804002859c805f01c42ae401b869a066200cc1f90861005e19c8015062e005c0d3825b02b203c40ec847b011210b200bc367002a085418b81330036059c00b80fb02720b1c09f80f902d6073c118815d0416019428284ab0162129424a84b9048200642f9803a802f0d9c00d8167002a0cf419c83310676085418b813300b2078412e80b1093e1284017814d092a0e3c00b82210be2093425884b901a60182017c36702ce128409d81130949006e19c8153002a0c5c00d814b00960174056806f071d006e19c8331002a0c5c163804d003605240e782310a02074c121807300ca12e4256805b03ce02c4251816309420bc425482d7031e)) (q (ReplayFast.packedGroup 4 0x21c00240018026000c143803b06fa00040bc801700290006001828704aa0c640228007000208ba00bc00d0376071c023801f0506017c1148256802b00340ea85ef0a660e4402782a9008606fc024818a8027000c143803b06fa018c00a801f02f206ec299804e8013004c004801080270034008837d001e06f400981a508d6097c11e82670aa5004e2378011001e099c009800300320954253801706c20bdc25b4019802e02bc00c8180802f005c241401985ee0eac10b82c2802f01fc22a401386fa000c00a802706c205e2005c4630026002c00881a3002e1212005c47b010e002a00bc37b050e0362009c1a303510046246806b09120044221848d01ea0d5a008c00f091a005401280f106ad003e00780850859003e0c18147075900360068349068e00aa006c3470319002e0c183a703460ecc0c440098516000a003c0d503da036c1934005814e0e6c051400386fa001400d800304ca02740aa85548007017400380cb06fa001402e8013000601841be800d006600c4004800b059a06dc003805d002605140e2803d016e0a9401a858c801b001c02e80130aaa01ec06f80c3017a00d42b440078006004c00280cd001e0df412f801b03da0a8c2b4825101ee02aa002c005036e00c40aa82cd0016161c087857f02261612002c011001e) (ReplayFast.packedGroup 2 0xb000200142424001800200440018259052205dc0d08005051608541be804b07620c3404540058022000c143847b0002076c043829506c90006008800300120a1c000800508c90006006801100060a1c007837d000200b40da8477000b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10944 : (runProg 5 (evenMask 217) (s10944,get4 s10944 0) p10944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h45 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4637 u45 45) u56 56) u109 109) u120 120)
  have u67 := (R (R (R (R Z4638 u45 45) u56 56) u109 109) u120 120)
  have u5 := (R (R (R (R Z4639 u45 45) u56 56) u109 109) u120 120)
  have u69 := (R (R (R (R Z4640 u45 45) u56 56) u109 109) u120 120)
  have u20 := (R (R (R (R (R Z5169 u45 45) u56 56) u84 84) u109 109) u120 120)
  have u26 := (R (R (R (R (R Z5394 u45 45) u56 56) u90 90) u109 109) u120 120)
  have u27 := (R (R (R (R (R Z5485 u45 45) u56 56) u91 91) u109 109) u120 120)
  have u36 := (R (R (R (R (R Z5684 u45 45) u56 56) u100 100) u109 109) u120 120)
  have u43 := (R (R (R (R (R Z5793 u45 45) u56 56) u107 107) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5832 u45 45) u56 56) u109 109) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5836 u45 45) u56 56) u109 109) u120 120) u127 127)
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s10944 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u36 Z1819 36),Z3876,(R u1 Z5 1)⟩,⟨(R u65 Z430 65),(R Z2187 u110 110),(R (R Z5780 u56 56) u120 120),(R u65 Z430 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z2718 u84 84) u100 100) u120 120),Z6368,(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z3315 u120 120) u127 127),(R Z7212 u11 11),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z65 65),Z1951,(R (R Z5013 u45 45) u109 109),(R u65 Z65 65)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R u63 Z2411 63),(R Z5980 u4 4),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨(R Z1044 u5 5),(R u63 (R u53 Z2840 53) 63),Z6532,(R Z1044 u5 5)⟩,⟨Z1553,Z3447,(R Z7592 u28 28),Z1553⟩⟩,⟨⟨Z289,(R u7 Z1996 7),(R (R Z5286 u45 45) u109 109),Z289⟩,⟨Z683,Z2560,Z6056,Z683⟩,⟨Z1112,(R u121 Z2962 121),Z6688,Z1112⟩,⟨(R Z1654 u94 94),Z3677,(R Z1654 u94 94),(R Z1654 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2079 u100 100) u120 120),(R (R Z5627 u45 45) u109 109),(R u7 Z338 7)⟩,⟨(R u71 Z751 71),Z2645,Z6240,(R u71 Z751 71)⟩,⟨(R u71 Z1161 71),Z3117,(R (R Z6859 u4 4) u44 44),(R u71 Z1161 71)⟩,⟨Z1744,Z3823,Z1744,Z1744⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u36 (R Z1844 u4 4) 36) u44 44),Z3880,(R u65 Z21 65)⟩,⟨(R u26 Z459 26),(R (R Z2289 u100 100) u107 107),(R (R (R (R Z5825 u45 45) u56 56) u109 109) u120 120),(R u26 Z459 26)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R u53 Z2740 53) u61 61),Z6428,(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),Z3337,(R (R Z7274 u11 11) u44 44),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z71 65),Z1966,(R (R Z5029 u45 45) u109 109),(R u65 Z71 65)⟩,⟨Z628,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5996 u4 4),Z628⟩,⟨(R Z1070 u69 69),(R (R Z2877 u117 117) u127 127),Z6576,(R Z1070 u69 69)⟩,⟨Z1581,Z3566,Z1581,Z1581⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z2013 71),(R (R Z5295 u56 56) u120 120),(R Z296 u69 69)⟩,⟨(R (R Z703 u94 94) u110 110),Z2605,Z6108,(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1126 u94 94),(R u126 (R u121 Z2996 121) 126),(R Z6715 u4 4),(R Z1126 u94 94)⟩,⟨(R u1 Z1672 1),Z3742,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z2091 57),(R (R Z5714 u56 56) u120 120),(R u71 Z361 71)⟩,⟨(R u65 Z845 65),Z2658,Z6260,(R u65 Z845 65)⟩,⟨(R u71 Z1169 71),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z6878 u4 4) u44 44),(R u71 Z1169 71)⟩,⟨Z1757,Z3854,Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1922 u69 69) u109 109) u117 117),Z3885,(R u65 Z32 65)⟩,⟨(R (R Z487 u76 76) u90 90),(R u62 Z2362 62),(R (R Z5844 u56 56) u120 120),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u62 (R u53 Z2780 53) 62),Z6460,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3378,(R (R Z7407 u44 44) u80 80),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R Z1976 u110 110),(R (R Z5048 u56 56) u120 120),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨(R (R Z649 u69 69) u109 109),(R (R Z2503 u80 80) u110 110),(R Z6012 u4 4),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u121 Z2954 121),Z6600,(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1603 u127 127),Z3572,(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z2022 71),(R (R Z5539 u56 56) u120 120),(R u71 Z321 71)⟩,⟨(R u7 Z719 7),Z2611,(R Z6184 u11 11),(R u7 Z719 7)⟩,⟨(R u7 Z1135 7),Z3071,(R (R Z6744 u4 4) u44 44),(R u7 Z1135 7)⟩,⟨(R u65 Z1695 65),Z3763,(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2131 u107 107) u109 109),(R (R Z5730 u45 45) u109 109),(R u71 Z367 71)⟩,⟨Z864,Z2665,Z6284,Z864⟩,⟨(R u71 Z1175 71),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z6942 u44 44) u80 80),(R u71 Z1175 71)⟩,⟨(R Z1761 u100 100),Z3861,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1926,(R (R Z4971 u45 45) u109 109),(R u1 Z42 1)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u62 Z2368 62),(R (R Z5964 u4 4) u11 11),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u20 Z983 20),(R u126 Z2818 126),Z6484,(R u20 Z983 20)⟩,⟨(R Z1495 u94 94),Z3388,(R Z7557 u44 44),(R Z1495 u94 94)⟩⟩,⟨⟨(R Z268 u5 5),(R u7 Z1987 7),(R (R Z5265 u56 56) u120 120),(R Z268 u5 5)⟩,⟨Z654,(R u57 (R u53 Z2518 53) 57),(R Z6028 u4 4),Z654⟩,⟨Z1103,(R u121 Z2958 121),Z6652,Z1103⟩,⟨Z1614,Z3620,Z1614,Z1614⟩⟩,⟨⟨(R u71 Z332 71),(R u36 Z2041 36),(R (R (R (R Z5563 u45 45) u56 56) u109 109) u120 120),(R u71 Z332 71)⟩,⟨(R u71 Z745 71),(R Z2635 u59 59),(R Z6224 u11 11),(R u71 Z745 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6764 u4 4) u80 80),(R u7 Z1146 7)⟩,⟨Z1712,Z3789,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z422 65),Z2164,(R (R Z5763 u45 45) u109 109),(R u65 Z422 65)⟩,⟨(R u26 Z882 26),(R u36 (R u20 Z2686 20) 36),(R Z6308 u80 80),(R u26 Z882 26)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7103 u44 44),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z3868,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u36 Z1821 36),Z3877,(R u1 Z6 1)⟩,⟨Z440,(R Z2188 u110 110),(R (R Z5817 u45 45) u109 109),Z440⟩,⟨(R (R Z914 u84 84) u90 90),(R u53 Z2729 53),Z6400,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3321,(R (R Z7217 u11 11) u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z68 65),Z1954,Z5015,(R u65 Z68 65)⟩,⟨(R (R (R u12 (R (R Z570 u4 4) u11 11) 12) u28 28) u44 44),(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5984 u4 4),(R (R (R u12 (R (R Z570 u4 4) u11 11) 12) u28 28) u44 44)⟩,⟨Z1051,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6562 u28 28),Z1051⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3524,(R (R Z7763 u28 28) u44 44),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨Z291,(R u71 Z2007 71),(R (R (R (R Z5289 u45 45) u56 56) u109 109) u120 120),Z291⟩,⟨(R (R Z700 u80 80) u110 110),(R Z2582 u58 58),Z6060,(R (R Z700 u80 80) u110 110)⟩,⟨Z1118,(R u121 Z2963 121),Z6708,Z1118⟩,⟨(R (R Z1655 u80 80) u94 94),Z3708,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2081 u100 100) u120 120),(R (R (R (R Z5629 u45 45) u56 56) u109 109) u120 120),(R u7 Z342 7)⟩,⟨(R u12 Z771 12),Z2646,Z6244,(R u12 Z771 12)⟩,⟨(R u71 Z1163 71),Z3118,(R (R Z6865 u4 4) u44 44),(R u71 Z1163 71)⟩,⟨Z1746,Z3830,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1871,Z3881,(R u65 Z22 65)⟩,⟨(R u26 Z460 26),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R (R Z5829 u45 45) u56 56) u109 109) u120 120),(R u26 Z460 26)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R u53 Z2741 53) u61 61),Z6448,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z3341,(R Z7276 u11 11),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z1971 u110 110),(R (R Z5031 u45 45) u109 109),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z631,Z2463,(R Z6000 u4 4),Z631⟩,⟨(R (R Z1072 u69 69) u117 117),(R u57 Z2945 57),Z6580,(R (R Z1072 u69 69) u117 117)⟩,⟨Z1582,Z3568,Z1582,Z1582⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z2016 71),(R (R Z5300 u56 56) u120 120),(R Z298 u69 69)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z2607,(R Z6112 u80 80),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1127 u94 94),(R u126 (R u121 Z2997 121) 126),(R (R Z6716 u4 4) u80 80),(R Z1127 u94 94)⟩,⟨(R u65 Z1689 65),Z3756,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z2093 57),(R (R Z5725 u45 45) u109 109),(R u71 Z363 71)⟩,⟨(R u65 Z849 65),Z2660,Z6268,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R u126 Z3195 126),(R (R Z6879 u4 4) u44 44),(R u71 Z1171 71)⟩,⟨Z1758,Z3858,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1923 u69 69) u109 109) u117 117),Z4927,(R u65 Z33 65)⟩,⟨(R (R Z489 u76 76) u90 90),(R u62 Z2364 62),(R (R Z5860 u56 56) u120 120),(R (R Z489 u76 76) u90 90)⟩,⟨(R u20 Z971 20),(R u62 (R u53 Z2781 53) 62),Z6468,(R u20 Z971 20)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3382,(R Z7497 u44 44),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),Z1977,(R (R Z5227 u45 45) u109 109),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,⟨(R (R Z650 u69 69) u109 109),(R (R Z2504 u80 80) u110 110),(R (R Z6016 u4 4) u44 44),(R (R Z650 u69 69) u109 109)⟩,⟨Z1076,(R u121 Z2955 121),Z6632,Z1076⟩,⟨(R (R Z1604 u91 91) u127 127),Z3574,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2023 71),(R (R Z5559 u45 45) u109 109),(R u71 Z322 71)⟩,⟨(R u7 Z720 7),Z2612,(R Z6188 u11 11),(R u7 Z720 7)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z6759 u4 4) u11 11),(R u7 Z1137 7)⟩,⟨(R u65 Z1698 65),Z3775,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2157 u44 44) u58 58),(R (R Z5735 u56 56) u120 120),(R u71 Z370 71)⟩,⟨(R u26 Z869 26),Z2666,Z6288,(R u26 Z869 26)⟩,⟨Z1182,(R u63 Z3231 63),(R Z7064 u44 44),Z1182⟩,⟨(R Z1762 u100 100),Z3862,(R Z1762 u100 100),(R Z1762 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1928,(R (R Z4983 u45 45) u109 109),(R u65 Z62 65)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z2370 u45 45),(R Z5968 u4 4),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1023,(R (R Z2821 u117 117) u120 120),Z6492,Z1023⟩,⟨(R Z1496 u94 94),Z3433,(R Z7561 u44 44),(R Z1496 u94 94)⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1990 7),Z5266,(R Z270 u5 5)⟩,⟨Z656,(R u121 Z2535 121),Z6032,Z656⟩,⟨Z1105,(R u121 Z2959 121),Z6656,Z1105⟩,⟨Z1637,Z3656,Z1637,Z1637⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2058,(R (R Z5578 u56 56) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z746 71),Z2640,(R Z6228 u11 11),(R u71 Z746 71)⟩,⟨(R u7 Z1148 7),Z3102,(R (R Z6802 u4 4) u44 44),(R u7 Z1148 7)⟩,⟨(R u36 Z1723 36),Z3801,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2183 u110 110),(R (R (R (R Z5765 u45 45) u56 56) u109 109) u120 120),(R u65 Z424 65)⟩,⟨Z897,Z2694,(R Z6316 u80 80),Z897⟩,⟨(R (R Z1233 u84 84) u120 120),(R u126 Z3302 126),(R Z7124 u44 44),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z3873,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u36 Z1824 36),Z3878,(R u1 Z15 1)⟩,⟨(R u26 (R u12 Z452 12) 26),(R u43 Z2200 43),(R (R (R (R Z5820 u45 45) u56 56) u109 109) u120 120),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z916 u84 84) u90 90),(R u53 Z2735 53),Z6404,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3326,(R (R Z7223 u11 11) u44 44),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z69 65),Z1957,Z5016,(R u65 Z69 65)⟩,⟨Z599,(R (R Z2449 u107 107) u109 109),(R Z5988 u4 4),Z599⟩,⟨Z1054,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6568 u28 28),Z1054⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3550,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨Z293,(R u71 Z2010 71),(R (R Z5290 u45 45) u109 109),Z293⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z2589,Z6068,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1123 u94 94),(R u121 Z2964 121),Z6712,(R Z1123 u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z3713,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z2082 u100 100) u120 120),(R (R Z5709 u45 45) u109 109),(R u7 Z343 7)⟩,⟨(R u65 Z840 65),Z2647,Z6248,(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),Z3120,(R Z6867 u4 4),(R u71 Z1165 71)⟩,⟨Z1755,Z3833,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1893 u5 5) u45 45),Z3882,(R u65 Z23 65)⟩,⟨Z473,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R (R Z5835 u45 45) u56 56) u109 109) u120 120),Z473⟩,⟨(R (R Z966 u67 67) u84 84),Z2772,Z6452,(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z3372,(R (R Z7287 u11 11) u44 44),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z1974 u110 110),(R (R (R (R Z5033 u45 45) u56 56) u109 109) u120 120),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R Z646 u69 69),(R (R Z2475 u44 44) u64 64),(R Z6004 u4 4),(R Z646 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z6584,(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z1601 u91 91) u127 127),Z3569,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z2018 71),(R (R Z5304 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z705,Z2608,(R Z6172 u11 11),Z705⟩,⟨(R Z1128 u94 94),(R u121 Z3046 121),(R Z6732 u4 4),(R Z1128 u94 94)⟩,⟨(R u65 Z1692 65),Z3759,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z2117 121),(R (R Z5727 u45 45) u109 109),(R u71 Z364 71)⟩,⟨(R u65 Z856 65),Z2661,Z6272,(R u65 Z856 65)⟩,⟨(R u71 Z1172 71),(R u126 Z3197 126),(R Z6897 u44 44),(R u71 Z1172 71)⟩,⟨(R Z1759 u100 100),Z3859,(R Z1759 u100 100),(R Z1759 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1924,Z4931,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z490 u76 76) u90 90),(R u62 Z2365 62),(R Z5956 u4 4),(R (R Z490 u76 76) u90 90)⟩,⟨(R u20 Z974 20),(R u126 Z2815 126),Z6472,(R u20 Z974 20)⟩,⟨Z1487,Z3384,(R Z7542 u44 44),Z1487⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R u7 Z1981 7),Z5258,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z651 u69 69) u109 109),(R (R Z2506 u80 80) u110 110),(R Z6020 u4 4),(R (R Z651 u69 69) u109 109)⟩,⟨Z1079,(R u121 Z2956 121),Z6636,Z1079⟩,⟨(R (R Z1605 u91 91) u127 127),Z3575,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z2024,(R (R Z5560 u45 45) u109 109),(R u71 Z330 71)⟩,⟨(R u7 Z725 7),Z2623,(R Z6200 u11 11),(R u7 Z725 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z6760 u4 4) u11 11) u44 44),(R u7 Z1139 7)⟩,⟨(R u65 Z1703 65),Z3776,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2159 u44 44) u58 58),(R (R Z5761 u45 45) u109 109),(R u65 Z415 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R u20 Z2681 20),Z6292,(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1206 u56 56),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7078 u44 44) u80 80),(R Z1206 u56 56)⟩,⟨(R Z1764 u100 100),Z3864,(R Z1764 u100 100),(R Z1764 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1945,(R (R Z5004 u45 45) u109 109),(R u65 Z63 65)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z2401,(R (R Z5972 u4 4) u80 80),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u53 Z1032 53),Z2825,Z6500,(R u53 Z1032 53)⟩,⟨(R Z1497 u94 94),Z3437,(R Z7589 u28 28),(R Z1497 u94 94)⟩⟩,⟨⟨Z287,(R u7 Z1992 7),(R (R Z5269 u45 45) u109 109),Z287⟩,⟨Z657,(R u121 Z2541 121),Z6040,Z657⟩,⟨Z1106,(R u121 Z2960 121),Z6664,Z1106⟩,⟨Z1639,Z3663,Z1639,Z1639⟩⟩,⟨⟨(R u7 Z336 7),Z2071,(R (R Z5609 u45 45) u109 109),(R u7 Z336 7)⟩,⟨(R u71 Z748 71),Z2642,(R Z6232 u11 11),(R u71 Z748 71)⟩,⟨(R u7 Z1149 7),Z3106,(R (R Z6808 u4 4) u28 28),(R u7 Z1149 7)⟩,⟨(R u36 Z1724 36),Z3803,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨(R u65 Z427 65),(R Z2185 u110 110),(R (R Z5766 u45 45) u109 109),(R u65 Z427 65)⟩,⟨Z909,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6340 u80 80),Z909⟩,⟨(R u121 Z1279 121),(R u126 Z3303 126),(R (R Z7133 u28 28) u44 44),(R u121 Z1279 121)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z3874,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u36 Z1830 36),Z3879,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u26 (R u12 Z456 12) 26),Z2280,(R (R Z5821 u45 45) u109 109),(R u26 (R u12 Z456 12) 26)⟩,⟨Z917,(R u53 Z2738 53),Z6416,Z917⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3333,(R (R Z7244 u11 11) u44 44),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z70 65),Z1963,(R (R Z5018 u56 56) u120 120),(R u65 Z70 65)⟩,⟨(R Z620 u5 5),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5992 u4 4) u28 28),(R Z620 u5 5)⟩,⟨Z1060,(R (R (R Z2875 u117 117) u120 120) u127 127),Z6572,Z1060⟩,⟨(R u63 Z1568 63),Z3564,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z2012 71),Z5292,(R Z295 u69 69)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z2602,Z6100,(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1124 u94 94),(R u126 (R u121 Z2992 121) 126),(R Z6713 u4 4),(R Z1124 u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),Z3715,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 (R u43 Z2086 43) 57),Z5710,(R u7 Z344 7)⟩,⟨(R u65 Z843 65),Z2648,Z6252,(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),(R u126 (R u121 Z3157 121) 126),(R (R Z6874 u4 4) u44 44),(R u71 Z1167 71)⟩,⟨Z1756,Z3835,Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3883,(R u65 Z31 65)⟩,⟨Z484,(R u62 Z2360 62),(R (R Z5840 u56 56) u120 120),Z484⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u62 (R u53 Z2777 53) 62),(R Z6456 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1461,Z3376,(R (R Z7303 u44 44) u80 80),Z1461⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z1975 u110 110),(R (R Z5039 u56 56) u120 120),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R (R Z647 u69 69) u109 109),Z2497,(R Z6008 u4 4),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u121 Z2950 121),Z6592,(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1602 u91 91) u127 127),Z3570,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z2019 71),(R (R Z5513 u45 45) u109 109),(R u71 Z320 71)⟩,⟨(R u7 Z707 7),Z2610,(R Z6180 u11 11),(R u7 Z707 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z6733 u4 4) u80 80),(R u7 Z1132 7)⟩,⟨(R u65 Z1694 65),Z3762,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z2119 121),(R (R (R (R Z5729 u45 45) u56 56) u109 109) u120 120),(R u71 Z366 71)⟩,⟨Z859,Z2663,Z6276,Z859⟩,⟨(R u71 Z1174 71),(R u126 Z3201 126),(R Z6928 u44 44),(R u71 Z1174 71)⟩,⟨(R Z1760 u100 100),Z3860,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1925,(R (R Z4934 u56 56) u120 120),(R u1 Z41 1)⟩,⟨(R (R Z492 u76 76) u90 90),(R u62 Z2367 62),(R Z5960 u4 4),(R (R Z492 u76 76) u90 90)⟩,⟨(R u20 Z977 20),(R u126 Z2816 126),Z6476,(R u20 Z977 20)⟩,⟨Z1490,Z3385,(R Z7548 u44 44),Z1490⟩⟩,⟨⟨Z263,(R u7 Z1984 7),Z5261,Z263⟩,⟨Z653,(R u57 (R u53 Z2512 53) 57),(R Z6024 u4 4),Z653⟩,⟨Z1082,(R u121 Z2957 121),Z6644,Z1082⟩,⟨Z1606,Z3591,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z331 71),Z2030,(R (R Z5561 u45 45) u109 109),(R u71 Z331 71)⟩,⟨(R u71 Z742 71),Z2632,(R Z6212 u11 11),(R u71 Z742 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z6762 u4 4) u11 11),(R u7 Z1143 7)⟩,⟨(R u65 Z1704 65),Z3780,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2162 u44 44) u58 58),(R (R Z5762 u45 45) u109 109),(R u65 Z418 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R u36 (R u20 Z2682 20) 36),(R Z6304 u80 80),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1222,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7091 u44 44),Z1222⟩,⟨Z1765,Z3866,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1950,(R (R Z5009 u56 56) u120 120),(R u65 Z64 65)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u63 (R u43 Z2407 43) 63),(R Z5976 u4 4),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u53 Z1038 53),(R u63 (R u53 Z2836 53) 63),Z6524,(R u53 Z1038 53)⟩,⟨(R Z1498 u94 94),Z3446,(R Z7590 u28 28),(R Z1498 u94 94)⟩⟩,⟨⟨Z288,(R u7 Z1993 7),Z5271,Z288⟩,⟨Z663,(R u121 Z2542 121),(R Z6044 u80 80),Z663⟩,⟨Z1108,(R u121 Z2961 121),Z6672,Z1108⟩,⟨Z1650,Z3675,Z1650,Z1650⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z2077 u100 100) u120 120),(R (R Z5625 u45 45) u109 109),(R u7 Z337 7)⟩,⟨(R u71 Z749 71),Z2644,(R Z6236 u80 80),(R u71 Z749 71)⟩,⟨(R u71 Z1158 71),Z3114,(R (R (R Z6844 u4 4) u28 28) u44 44),(R u71 Z1158 71)⟩,⟨(R u36 Z1726 36),Z3806,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u65 Z428 65),Z2186,(R (R Z5771 u56 56) u120 120),(R u65 Z428 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6348 u80 80),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z1280 121),(R u126 Z3306 126),(R (R Z7211 u11 11) u44 44),(R u121 Z1280 121)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z3875,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10944 ok10944)
