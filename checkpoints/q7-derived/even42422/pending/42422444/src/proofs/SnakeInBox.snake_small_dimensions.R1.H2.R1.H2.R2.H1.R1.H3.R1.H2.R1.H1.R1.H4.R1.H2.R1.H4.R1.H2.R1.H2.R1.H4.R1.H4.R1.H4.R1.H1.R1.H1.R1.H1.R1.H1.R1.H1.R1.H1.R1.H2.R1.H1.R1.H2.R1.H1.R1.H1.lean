import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31948 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035922481624170540) (lf 855785094336987158) (lf 155653)) (node (lf 58826892337187) (lf 116554004594728) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448519) (lf 15435874362) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 138001058709546) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 12885426187) (lf 122060286967896) (lf 1269899)) (node (lf 11215841098488869093392) (lf 116559775957036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288981) (lf 1035944470984310868) (lf 6510288981) (lf 6510288981)) (node (lf 3326211) (lf 8191020976244990836744) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 85765531172892) (lf 855785096081817648) (lf 10403111059)) (node (lf 21475369008) (lf 116556688949300) (lf 21475369008) (lf 21475369008)) (node (lf 15369789603) (lf 15436071014) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 8781695088973470040072) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 10469687324) (lf 6375596059) (lf 6375596059)) (node (lf 15638077637) (lf 8456421430) (lf 15638077637) (lf 15638077637)) (node (lf 61030076801067) (lf 1130488178931875862) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539307) (lf 104463537258516) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597575) (lf 9328869428) (lf 90170288537626) (lf 1597575)) (node (lf 59926403964965) (lf 1117015860944044072) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206733) (lf 123158187999296) (lf 15101206733) (lf 15101206733)) (node (lf 1693419988130267224) (lf 1130534360165761072) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7526974222789667537028) (lf 123154631229526) (lf 8781442902787499622436) (lf 7526974222789667537028)) (node (lf 12013813906) (lf 1008900882987483180) (lf 12013813906) (lf 12013813906)) (node (lf 104576584825608357357961242) (lf 1035953265466703958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 12349145096) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 918820090991247388) (lf 936856486981271620) (lf 116558232961156)) (node (lf 5570617411) (lf 125351439925300) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132933) (lf 1130480481410842632) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 91268860657676) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 10470015004) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 1117018059967332406) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 1130496975293464602) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 8191102047635353419796) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 9328836662) (lf 127554355527716) (lf 2483200005)) (node (lf 130303739076749) (lf 954857684640104492) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 1008918473160179788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007707) (lf 1130517868833275972) (lf 1007707) (lf 1007707))) (node (node (lf 1302667) (lf 9329000538) (lf 8781695104366632828964) (lf 1302667)) (node (lf 34638576115739) (lf 125351036895284) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 125351439925338) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 6494001586253917896712) (lf 3227941) (lf 3227941))) (node (node (lf 1261056275651919880) (lf 1035913683047727132) (lf 8191246185913173721150) (lf 1261056275651919880)) (node (lf 11953940565910645915652) (lf 126450682773558) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 1130525561388253192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7969759128750899150860) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 136347495333928) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1035933474257109050) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 16845881406) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 84672461881366) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 105562444922938) (lf 13289062470) (lf 581639)) (node (lf 7449468967) (lf 94564040261676) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 13691240524) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 1130534363252768862) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 126452897923174) (lf 8560145025396877279270) (lf 5436219409)) (node (lf 69823216705591) (lf 1008911876090232884) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1035951066711900256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 8781442887394336833544) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 8265060165114212745244) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1035940071326974006) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 675621316220600340) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 82473304375316) (lf 3490145) (lf 3490145))) (node (node (lf 126455045701766) (lf 125351036928040) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062963875027697860) (lf 7114244154) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 1130517866685792292) (lf 2023635) (lf 2023635)) (node (lf 94560953106443) (lf 7674584207470803320854) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 999900282413105174) (lf 286739)) (node (lf 90067113590792198824411146) (lf 116555346772008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 16643981370) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 1130514568553513002) (lf 8523800679) (lf 8523800679))) (node (node (lf 42333143932933) (lf 116557292945492) (lf 828753601907441700) (lf 42333143932933)) (node (lf 106114751766673) (lf 94565114232876) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 14228111444) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 6124994647185017716744) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1008892084880736284) (lf 1044936280431722544) (lf 7748434236364146507923)) (node (lf 106115557171377) (lf 126450683002932) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 16644030584) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 6124994649384040972300) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 10469720092) (lf 12819095707) (lf 12819095707)) (node (lf 15637979273) (lf 7114276918) (lf 15637979273) (lf 15637979273)) (node (lf 109412288176133265261609002) (lf 1130496975025029142) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 9329000500) (lf 104463939911706) (lf 1335443)) (node (lf 11068532859376786292748) (lf 125352782102568) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 126456722931776) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 138002669437008) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 253969) (lf 126453166162006) (lf 972878685588357156) (lf 253969)) (node (lf 1387172460461588500) (lf 1026915281496997932) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321755) (lf 15435874390) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 114358336749576) (lf 3293463) (lf 3293463))) (node (node (lf 3691241495) (lf 1008892084880834588) (lf 999907981276201030) (lf 3691241495)) (node (lf 13624713411) (lf 15435874356) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 16845438984) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244363) (lf 104463000387596) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1117019159478976566) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833839) (lf 1130511268944838682) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375485) (lf 7010555462912068419604) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 123154362794038) (lf 118758396592166) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 11543150636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400518164) (lf 1026932871938129996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 1130517868967493702) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 8456454155) (lf 7969786164642314584102) (lf 1433735)) (node (lf 11585104751532957909018) (lf 8456159284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 15435874394) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 8191102041038283653128) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 918820090991296540) (lf 8781695118660283990078) (lf 50029725442067)) (node (lf 125907840311491) (lf 8456192054) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643239) (lf 1130488178260787212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539287) (lf 8560081960708442816524) (lf 3539287) (lf 3539287))) (node (node (lf 1026915284114751620) (lf 112155286749224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 112156226453562) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007699) (lf 16845979722) (lf 1007699) (lf 1007699)) (node (lf 85771235524636) (lf 91269531746326) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1630343) (lf 9328869434) (lf 14899675230) (lf 1630343)) (node (lf 12819243183) (lf 11543199788) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1026937269984608340) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 6051162634893771505672) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456905) (lf 136348770959466) (lf 8191246172719034187814) (lf 11879456905)) (node (lf 96114251527134608856825886) (lf 105561572507700) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025179345) (lf 136354475212896) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391797) (lf 999900281473581064) (lf 3391797) (lf 3391797))) (node (node (lf 1279072873654468620) (lf 954848888681562140) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 98531217821735768159698950) (lf 112158642372662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 16845537300) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 828744804740546580) (lf 3424613) (lf 3424613))) (node (node (lf 22542605918217) (lf 8456192040) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 123151745499194) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130496976098770982) (lf 2056371) (lf 2056371)) (node (lf 116557292929064) (lf 6494001593950499291158) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 1106053) (lf 9328607284) (lf 7969849206241004863510) (lf 1106053)) (node (lf 783720904639398026) (lf 136347495612456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 116561118134336) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1130534359763107882) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 8560036937906308562980) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 1026915279752085548) (lf 105564995960976) (lf 105564995960976)) (node (lf 52233044189259) (lf 7114276950) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913))) (node (node (lf 5704491029) (lf 774704901304713244) (lf 8781695110963702595632) (lf 5704491029)) (node (lf 1153027620231151800) (lf 8456421428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930430971941) (lf 137999716098084) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 6125012663782550487052) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 15638143113) (lf 1035951066443415606) (lf 15638143113) (lf 15638143113)) (node (lf 7315742821) (lf 1130512368188047382) (lf 7315742821) (lf 7315742821)) (node (lf 3473779) (lf 7305649324896429572116) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1089541) (lf 136348502523956) (lf 828753601236353050) (lf 1089541)) (node (lf 130304007577771) (lf 868392) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 136352327729216) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360920) (lf 1130512370872401982) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 647199) (lf 1106006) (lf 7453340379872779288612) (lf 647199)) (node (lf 11437512780695877238806) (lf 94566456573996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321749) (lf 136347495776342) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 6125057697579801018376) (lf 3195163) (lf 3195163))) (node (node (lf 86871553228934) (lf 1116978477548339228) (lf 972888582535184458) (lf 86871553228934)) (node (lf 14161633475) (lf 1032244) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 1130500272620437512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 828752500785184780) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 11543085096) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8456585270) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361574202983892762670) (lf 1130525562596212762) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473789) (lf 972878684514615316) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 9060565046) (lf 107763951239216) (lf 11074117765)) (node (lf 3288719403) (lf 864785690750533676) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 9150593979034708475980) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056381) (lf 1130517869235929162) (lf 2056381) (lf 2056381))) (node (node (lf 1695919) (lf 15033491552) (lf 855785095410728998) (lf 1695919)) (node (lf 12684992669) (lf 123151745237044) (lf 12684992669) (lf 12684992669)) (node (lf 15034212558) (lf 8456585306) (lf 15034212558) (lf 15034212558)) (node (lf 3522857) (lf 7010528434717234380808) (lf 3522857) (lf 3522857))) (node (node (lf 85231410240267290920763402) (lf 85769020981276) (lf 8560289158177139441734) (lf 85231410240267290920763402)) (node (lf 15369674949) (lf 1026926274868150326) (lf 15369674949) (lf 15369674949)) (node (lf 128108608413863) (lf 1130496974353940492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 909828289194442764) (lf 3473755) (lf 3473755))) (node (node (lf 56628540153895) (lf 126450682740776) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 1117004865827602490) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 16846274670) (lf 679987) (lf 679987)) (node (lf 85771235803164) (lf 118757322850326) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 9740061023700435124228) (lf 9060565050) (lf 118760007204926) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 105564659515436) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 116556688965716) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7010393326728413020168) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 16644104312) (lf 8560289140584953397286) (lf 1812111379)) (node (lf 12886466734) (lf 13690830900) (lf 12886466734) (lf 12886466734)) (node (lf 140752589668560) (lf 15301689444) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522869) (lf 7453340364479616499720) (lf 3522869) (lf 3522869))) (node (node (lf 86321998758028) (lf 8486457122796149047324) (lf 86321998758028) (lf 86321998758028)) (node (lf 15637995717) (lf 14227767350) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 1130500273425743892) (lf 16712016103) (lf 16712016103)) (node (lf 3359079) (lf 84672327663636) (lf 3359079) (lf 3359079))) (node (node (lf 57727112241161) (lf 1008911876090232872) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 8456454202) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 1130512369261789222) (lf 991349) (lf 991349)) (node (lf 126453166161960) (lf 7969741119849947774998) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 1597573) (lf 9060401204) (lf 8191327228716233981974) (lf 1597573)) (node (lf 1417261) (lf 8456454184) (lf 1417261) (lf 1417261)) (node (lf 1513254010252525584) (lf 12885639232) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2039929) (lf 1130514568956166192) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 9060434006) (lf 828759099465662500) (lf 95118293049477)) (node (lf 3557187603) (lf 8412724198492798189612) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 1026943867054456918) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7305604282303086018568) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670533) (lf 8412490002516081475612) (lf 999903583229689918) (lf 117108525670533)) (node (lf 1597507) (lf 8456454196) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 138001997799494) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 7453178237092054122508) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 126454307012636) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874094915720) (lf 123153758814262) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315693613) (lf 1130534358420930582) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 8560027921910960783380) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 116557292929078) (lf 96768029491236) (lf 4630585349)) (node (lf 97318390243469) (lf 136347898544168) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 8412670172889455689804) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854496202495295672) (lf 1130525565012131902) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187975) (lf 9060728918) (lf 8781587017975575740452) (lf 1187975)) (node (lf 2031801) (lf 116553870131252) (lf 2031801) (lf 2031801)) (node (lf 6241820701) (lf 136347898544214) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 7305649318299359805448) (lf 3391773) (lf 3391773))) (node (node (lf 5972877333) (lf 918820090991263772) (lf 1044957171689521246) (lf 5972877333)) (node (lf 55530505150531) (lf 5771837494) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 1130512367248523272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 8781388846397831544844) (lf 3391829) (lf 3391829))) (node (node (lf 55528357437477) (lf 105557411659816) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263389532298) (lf 954868679756480570) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040706222) (lf 16845717546) (lf 16040706222) (lf 16040706222)) (node (lf 3383707) (lf 8191264177221939052564) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 1138742) (lf 118759067680816) (lf 13221798021)) (node (lf 3154468903) (lf 94565113970732) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 13691076684) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153058959936815292) (lf 1130531063778312272) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 3288473613) (lf 15301640203) (lf 999900283486847014) (lf 3288473613)) (node (lf 35738356211759) (lf 475188) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269275294) (lf 8486529217773582450784) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 7305703361494888349704) (lf 3260715) (lf 3260715))) (node (node (lf 711654513434574986) (lf 864776898818342940) (lf 8781695125257353756746) (lf 711654513434574986)) (node (lf 117111747289221) (lf 1116998268757737526) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 1130514566540247052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8781541968785162420236) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952419553286) (lf 105557411708968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 116556688949306) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 1130507971080994852) (lf 2007267) (lf 2007267)) (node (lf 10469212167) (lf 6272631657866327261206) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 221195) (lf 136348770959418) (lf 118760812511306) (lf 221195)) (node (lf 8781505959783715651750) (lf 9150503889449974857772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 8412724220483030745172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 6051198663690790535176) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1032203) (lf 8560081977201117233194) (lf 10134659219)) (node (lf 12819218590) (lf 1026937269984591924) (lf 12819218590) (lf 12819218590)) (node (lf 7181475939) (lf 15301853284) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 8781541966586139164680) (lf 3522871) (lf 3522871))) (node (node (lf 103364630315148) (lf 85767947468828) (lf 103364630315148) (lf 103364630315148)) (node (lf 14027382921) (lf 125351037157430) (lf 14027382921) (lf 14027382921)) (node (lf 61030211084331) (lf 1130514567077117972) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506535) (lf 91269397528596) (lf 3506535) (lf 3506535))) (node (node (lf 57727649128457) (lf 105561572507688) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 15301640250) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1130525563401519142) (lf 2040053) (lf 2040053)) (node (lf 9060728872) (lf 8781415873493153955862) (lf 9060728872) (lf 9060728872)))))) (node (node (node (node (node (lf 286725) (lf 94567328989228) (lf 891813891356016662) (lf 286725)) (node (lf 58827831877675) (lf 116554273030184) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 126452293746746) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 1130507971483648042) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 127557845188696) (lf 1400971)) (node (lf 11215908654132681342992) (lf 94564040491052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901717) (lf 14227947604) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 8559955857719852957704) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 918820090991149084) (lf 891813893100847152) (lf 12013723795)) (node (lf 106115691421881) (lf 6040502324) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 16643981418) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 81373255860236) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 85770363387932) (lf 4228112407) (lf 4228112407)) (node (lf 14027366537) (lf 123151745499190) (lf 14027366537) (lf 14027366537)) (node (lf 61030076604459) (lf 16845553686) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211631) (lf 108861583835156) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1204363) (lf 123154362794036) (lf 91269800181786) (lf 1204363)) (node (lf 59926403964941) (lf 125351439925288) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432081) (lf 1008911878103760960) (lf 14027432081) (lf 14027432081)) (node (lf 141303956300009) (lf 138001461477438) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7527046280383705464964) (lf 125353386082390) (lf 855785095276511268) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 1026915280154820652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357895706) (lf 125351439925334) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 104462731952136) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 954848888547082268) (lf 999906881764573252) (lf 954848892909928580)) (node (lf 5570650179) (lf 15301640244) (lf 5570650179) (lf 5570650179)) (node (lf 130307766132901) (lf 1130484879457419272) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293511) (lf 93467883945996) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 94561624227880) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 125352782102582) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1130500273828397082) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 8560036929110215540756) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 9060433974) (lf 96768163708966) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 94563771777068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 1035940071327055948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 1130525565414785092) (lf 1007675) (lf 1007675))) (node (node (lf 1433739) (lf 737291) (lf 828755801064947750) (lf 1433739)) (node (lf 34638576050203) (lf 126450682740788) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 15301640282) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 828753600028393480) (lf 3162407) (lf 3162407))) (node (node (lf 153937533648904) (lf 10469425180) (lf 8560181067388035842110) (lf 153937533648904)) (node (lf 14295802051) (lf 7114014774) (lf 14295802051) (lf 14295802051)) (node (lf 65427854647335) (lf 1130531058946473992) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 8560054939110678544396) (lf 3408215) (lf 3408215))) (node (node (lf 125905692565637) (lf 8456142888) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140427) (lf 105560230330426) (lf 51132727140427) (lf 51132727140427)) (node (lf 974931) (lf 16845930564) (lf 974931) (lf 974931)) (node (lf 136348770959367) (lf 6125012669280108625942) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1122439) (lf 116557561364538) (lf 13557497930) (lf 1122439)) (node (lf 7449600047) (lf 1026915279751823404) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 1117004866230616140) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529118) (lf 1071984262515638376) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 126452293746699) (lf 8781505954281794551846) (lf 9731940489)) (node (lf 69823216705583) (lf 1026926274868150324) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517712) (lf 126458870415456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 855785093397463048) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 8412634117704157593628) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512300269574) (lf 112157300195382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1130485979774369812) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795))) (node (node (lf 126455515504774) (lf 126450682773544) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062963875027697804) (lf 704570) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023603) (lf 1130525563267301412) (lf 2023603) (lf 2023603)) (node (lf 9060122664) (lf 7969732112650693017622) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 548883) (lf 94567329153068) (lf 1044936278686892054) (lf 548883)) (node (lf 90068884478223274941366282) (lf 14227767336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1032250) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1130517867088445482) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217805837) (lf 116554004594699) (lf 7010510435711887654948) (lf 42334217805837)) (node (lf 864788446912544912) (lf 11543429164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 123151745499222) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 6493929528659879837704) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 1026906483658653724) (lf 1071957878195994672) (lf 1220629)) (node (lf 141300197695665) (lf 7114244148) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139264581) (lf 137998105485324) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 6272568601973985820684) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 85770363420700) (lf 14966579355) (lf 14966579355)) (node (lf 15638143185) (lf 737334) (lf 15638143185) (lf 15638143185)) (node (lf 109412288167125515646877738) (lf 1130500273559961622) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359091) (lf 6125057704176870785044) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 1105972) (lf 108861986488346) (lf 1597587)) (node (lf 11068532857727317475340) (lf 126450951569448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 1035933475868033088) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 138003608961118) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 385041) (lf 7114244107) (lf 999900283352629284) (lf 385041)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 1117019159478976598) (lf 6241869909) (lf 6241869909)) (node (lf 3408153) (lf 118756383326216) (lf 3408153) (lf 3408153))) (node (node (lf 5838921751) (lf 1026906483658752028) (lf 1044943977549987910) (lf 5838921751)) (node (lf 13624729795) (lf 868404) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1130493675550572552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260747) (lf 108861046964236) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 1008900880973791272) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 126452293746742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 1130512368456482842) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391869) (lf 7969786154746709934100) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 125353386082358) (lf 122056931524646) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1116987273641361452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 13690945612) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711434936395595868) (lf 1130525565549002822) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695879) (lf 9329164378) (lf 8191147093527231856678) (lf 1695879)) (node (lf 11585104751532957843482) (lf 105557411708980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451359) (lf 126452293746778) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 8560036922513145774088) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 85767678803996) (lf 8781695121958818873412) (lf 50031738724379)) (node (lf 125908377182403) (lf 954868679756480566) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 16845471756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 8781442889593360089100) (lf 3359067) (lf 3359067))) (node (node (lf 125355399856260) (lf 116553870131240) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1035940071326974010) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 16846028880) (lf 1007667) (lf 1007667)) (node (lf 85771235541020) (lf 12349259798) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1122313) (lf 123154631229498) (lf 15570763880) (lf 1122313)) (node (lf 16040468655) (lf 94566456180780) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907479) (lf 1035944469373567060) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249018049) (lf 6124949611188743929864) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940553) (lf 9060728938) (lf 8560199068592405823526) (lf 14026940553)) (node (lf 96114251527134608588390430) (lf 954875276826345524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1153045214564909264) (lf 15033417824) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424565) (lf 1044936277747367944) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 954848888949997596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177349128326) (lf 116554273030198) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738601) (lf 1130493676355878932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457381) (lf 7305586274501646270484) (lf 3457381) (lf 3457381))) (node (node (lf 57727112241189) (lf 918839882200645672) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 126450683035706) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1130500274633703462) (lf 1859795) (lf 1859795)) (node (lf 9060401192) (lf 7231871356900223533078) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 1138821) (lf 105562444922932) (lf 8191210135125922136086) (lf 1138821)) (node (lf 95669055742090) (lf 126450683035688) (lf 95669055742090) (lf 95669055742090)) (node (lf 8781650092566125297862) (lf 954868682575216704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 138001058758704) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098442) (lf 14228217940) (lf 828755800930730020) (lf 81000834017453136398098442)) (node (lf 105564995944592) (lf 1035922479141044268) (lf 105564995944592) (lf 105564995944592)) (node (lf 52233044189211) (lf 737366) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 8191029983444245594120) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 7527046286976412385308) (lf 882809992917844030) (lf 5704687637)) (node (lf 1153027620231151792) (lf 123151745499188) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139018789) (lf 137999850315814) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 6272586616372495335436) (lf 3522881) (lf 3522881))) (node (node (lf 999903581552459926) (lf 1008892086894460956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044953874766020804) (lf 123152416636982) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315742797) (lf 1130514567211335702) (lf 7315742797) (lf 7315742797)) (node (lf 3506547) (lf 7453223277486374420500) (lf 3506547) (lf 3506547)))) (node (node (node (lf 872488965) (lf 9060728884) (lf 828755800259641370) (lf 872488965)) (node (lf 95119232770189) (lf 8456585256) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 12885934144) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 1130514569895690302) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 647215) (lf 704523) (lf 7969849213937586257956) (lf 647215)) (node (lf 1573049) (lf 136350985551916) (lf 1573049) (lf 1573049)) (node (lf 6510321741) (lf 8456585302) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 6272631650169745866760) (lf 3244315) (lf 3244315))) (node (node (lf 10134634630) (lf 85770363109404) (lf 999913478834339920) (lf 10134634630)) (node (lf 15235375299) (lf 105557411708982) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 138001058430984) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7453223273088327909388) (lf 3211601) (lf 3211601))) (node (node (lf 8338730055520019054755) (lf 1116987273641295912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 16643981366) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040902862) (lf 1130534358689366042) (lf 16040902862) (lf 16040902862)) (node (lf 3506557) (lf 999900282278887444) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 9329000502) (lf 108863462883376) (lf 13221601413)) (node (lf 3288719399) (lf 918828887084285996) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109332) (lf 125358016593996) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105581) (lf 1130525565817438282) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 15033171979) (lf 891813892429758502) (lf 7600842271574581133446)) (node (lf 1564735) (lf 125351036928052) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 16643981402) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 7305676339897124077576) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 10469457948) (lf 8781650087062056714310) (lf 85232590831888008332066826)) (node (lf 14295801989) (lf 1035933474257109046) (lf 14295801989) (lf 14295801989)) (node (lf 127008828350631) (lf 1130500272888872972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 936849886958714892) (lf 3490139) (lf 3490139))) (node (node (lf 56628540203047) (lf 7113981992) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 112158642372666) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111830139851395718072385586) (lf 1130494776941264932) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1026906486276390940) (lf 122055857782806) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 79174032212100) (lf 9329000506) (lf 122058542137406) (lf 79174032212100)) (node (lf 12819226791) (lf 864785694911365164) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1008922871206723668) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7305541231908302716936) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 16643981323) (lf 8781650069469870669862) (lf 1812127763)) (node (lf 12886466718) (lf 1117004865827602484) (lf 12886466718) (lf 12886466718)) (node (lf 140752589619408) (lf 1117018059967381604) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359031) (lf 7453376393276635529224) (lf 3359031) (lf 3359031))) (node (node (lf 103364630364308) (lf 116558702215196) (lf 103364630364308) (lf 103364630364308)) (node (lf 13356277897) (lf 116556688949302) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 101165002874900) (lf 16712016101) (lf 16712016101)) (node (lf 3408231) (lf 6125012668180596998164) (lf 3408231) (lf 3408231))) (node (node (lf 26940786647049) (lf 1026926274868150312) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 1026943867054456890) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 1130514568285077542) (lf 958565) (lf 958565)) (node (lf 1105960) (lf 8191102048734865047574) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1138823) (lf 5771788299) (lf 8560289131788860375062) (lf 1138823)) (node (lf 26941055131685) (lf 1026943867054456872) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 105561572720704) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872496543863466164312) (lf 1130517867491098672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112711552835717) (lf 6040502283) (lf 7305703376888051138596) (lf 112711552835717)) (node (lf 3959873587) (lf 1008900881645305900) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 15033172054) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 90169080578056) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 94568469331996) (lf 1044939579503476798) (lf 85771907383428)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 138002266234954) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 8559982881516640485388) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 1035913684658733084) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766020744) (lf 1035953265466703926) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315497005) (lf 16845586458) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 6494001592850987663380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 116553870131211) (lf 111061680865316) (lf 1409392645)) (node (lf 130304007577765) (lf 94561624293420) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995624981) (lf 954875278302806092) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1130531062570352702) (lf 2056315) (lf 2056315))) (node (node (lf 1302673) (lf 8456421387) (lf 8191327236412815376420) (lf 1302673)) (node (lf 16644571321) (lf 5771804724) (lf 16644571321) (lf 16644571321)) (node (lf 6241755165) (lf 1026943867054456922) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 7969732104954111623176) (lf 3440925) (lf 3440925))) (node (node (lf 5972877321) (lf 954848888547098652) (lf 1071978769453793374) (lf 5972877321)) (node (lf 55531042086981) (lf 6040272950) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 1130514566271811592) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 6494001588452941152268) (lf 3424597) (lf 3424597))) (node (node (lf 55528894308389) (lf 5771788328) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163810721930) (lf 105559156588602) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407076245678) (lf 16845766704) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 8781559987581718446100) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 136348502523958) (lf 127555160834096) (lf 73735)) (node (lf 4228243499) (lf 11543167020) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587207) (lf 1117004865827848268) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975227999) (lf 1130534362313244752) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5435957261) (lf 15301959780) (lf 1044936279760633894) (lf 5435957261)) (node (lf 35738356211743) (lf 8456192052) (lf 35738356211743) (lf 35738356211743)) (node (lf 14966964382) (lf 125359358771296) (lf 14966964382) (lf 14966964382)) (node (lf 3309867) (lf 7969786148149640167432) (lf 3309867) (lf 3309867))) (node (node (lf 86871888846986) (lf 7822338307344378200092) (lf 8781695128555888640080) (lf 86871888846986)) (node (lf 125907840311429) (lf 105561572507702) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 1130517865075179532) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 8781650055176219508748) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120685952352403462) (lf 116553870164008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 6040502330) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1130511269615927332) (lf 2007251) (lf 2007251)) (node (lf 10469212171) (lf 6493992586751244533782) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 352267) (lf 954868683447631936) (lf 122059347443786) (lf 352267)) (node (lf 1450033) (lf 954857685043019820) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 123159530176596) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 6124985639985762959368) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 136348502573176) (lf 855785095679164458) (lf 10403094675)) (node (lf 1581121) (lf 1035944469373550644) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1117018060370149476) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 8191327221019652587528) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 1008892084881113116) (lf 1302559) (lf 1302559)) (node (lf 15638143175) (lf 7114244150) (lf 15638143175) (lf 15638143175)) (node (lf 59930565173323) (lf 1130517865612050452) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391851) (lf 93468420816916) (lf 3391851) (lf 3391851))) (node (node (lf 10920940892388331929636) (lf 1008918473160097832) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 1117018059967332410) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 1130531060959739942) (lf 2007269) (lf 2007269)) (node (lf 954857688331354156) (lf 828759098526138390) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 909828289865531414) (lf 548869)) (node (lf 58827831894059) (lf 1008922871206674472) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 868410) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 1130511270018580522) (lf 8121147479) (lf 8121147479))) (node (node (lf 1663115) (lf 112159514902604) (lf 127558247841886) (lf 1663115)) (node (lf 11215908654132681310224) (lf 1008900880974135340) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120967257) (lf 116556689129556) (lf 8120967257) (lf 8120967257)) (node (lf 3416479) (lf 82472499068936) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 954848888546983964) (lf 972878686393663536) (lf 14161207443)) (node (lf 106115691389105) (lf 123151745466420) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1032298) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7453151215494289850380) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 1008892084881145884) (lf 6375858207) (lf 6375858207)) (node (lf 15638143173) (lf 125351037190198) (lf 15638143173) (lf 15638143173)) (node (lf 58830516477995) (lf 1130493676490096662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 111060607123476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 123154631229492) (lf 93468823470106) (lf 1335435)) (node (lf 26941055082509) (lf 15301640232) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 125357211287616) (lf 15101206673) (lf 15101206673)) (node (lf 141303956299993) (lf 138001998348358) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7527046286980976582794) (lf 126452897726550) (lf 891813892295540772) (lf 7527046286980976582794)) (node (lf 1387172460461703188) (lf 125355869110316) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584816600607743361050) (lf 15301640278) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 108860778528776) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747780) (lf 85767678754844) (lf 1071964475802632260) (lf 116558702747780)) (node (lf 6644392003) (lf 1117018059967332404) (lf 6644392003) (lf 6644392003)) (node (lf 128108474179749) (lf 1130485978969063432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 96766418878476) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 94561892663336) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 126450951569462) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 138001058578458) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 6494019607249497178132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 6040240139) (lf 12349390886) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1008900880973856812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974708232082422267924) (lf 13690912844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007725) (lf 1130534361507938372) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 1138778) (lf 828759099599880230) (lf 1695883)) (node (lf 32439015923739) (lf 7113982004) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 1117018059967332442) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7305658325498614562824) (lf 3211559) (lf 3211559))) (node (node (lf 153937533632520) (lf 85770363125788) (lf 8781541996272953114686) (lf 153937533632520)) (node (lf 15369543875) (lf 475190) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 1130534357481406472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 828759097855049740) (lf 3424599) (lf 3424599))) (node (node (lf 94569074278532) (lf 3892756520) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162635) (lf 1116998268757737530) (lf 59928820162635) (lf 59928820162635)) (node (lf 974899) (lf 16845946950) (lf 974899) (lf 974899)) (node (lf 85771235426332) (lf 828747003898052630) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1237127) (lf 9328836666) (lf 13960151120) (lf 1237127)) (node (lf 11879702699) (lf 1035922479140782124) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 116554273046612) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902529086) (lf 1130534363923857512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456909) (lf 868363) (lf 7453376409769309945894) (lf 11879456909)) (node (lf 69823216705567) (lf 105560230330420) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1035951068054077536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 891813890416492552) (lf 3309873) (lf 3309873))) (node (node (lf 51129237069845) (lf 918820093004709916) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027736546106338197510) (lf 13690830902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 1130488178797658132) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 6124994653782087483412) (lf 3375461) (lf 3375461))) (node (node (lf 1035923583015338118) (lf 7114014760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 136347495612474) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 1071946879120293924) (lf 2056419) (lf 2056419)) (node (lf 9328558120) (lf 8560027923010472411158) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 548899) (lf 3624304651) (lf 1071957876451164182) (lf 548899)) (node (lf 90068884532267570048622602) (lf 123151745466408) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 136347898544186) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 1130525563669954602) (lf 8523800631) (lf 8523800631))) (node (node (lf 80999653353768227677749252) (lf 116554273030155) (lf 7305658340891777351716) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 1116987273641639980) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950553) (lf 125351037190230) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 828744803935240200) (lf 3383707) (lf 3383707))) (node (node (lf 46732801122323) (lf 10469310492) (lf 8191246178216592326704) (lf 46732801122323)) (node (lf 869299194305118384) (lf 704564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139264549) (lf 137999045009434) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375425) (lf 6493929530858903093260) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 8412724189696705167388) (lf 12819095703) (lf 12819095703)) (node (lf 14564335753) (lf 8456454198) (lf 14564335753) (lf 14564335753)) (node (lf 109412288176132714901618730) (lf 138001058545686) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391859) (lf 6493992585651732906004) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 425995) (lf 111061009776666) (lf 1597603)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 12885770304) (lf 6107603027) (lf 6107603027)) (node (lf 141303956054201) (lf 127555697860712) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 253963) (lf 9329000534) (lf 1044936279626416164) (lf 253963)) (node (lf 11437512784544503578662) (lf 11543593004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869901) (lf 126452293746774) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 122054918258696) (lf 3490073) (lf 3490073))) (node (node (lf 84023517546408279781031942) (lf 1035913683047710748) (lf 1071965575314260038) (lf 84023517546408279781031942)) (node (lf 14161600707) (lf 8456585268) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1130494775062216712) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 111060070252556) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 1035922479140667432) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 868406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 1130514567479771162) (lf 69826438291535) (lf 69826438291535)) (node (lf 3416479) (lf 8560081965106489327636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 126452897726518) (lf 127554489745446) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 94566456131628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 8486511192379956658252) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105595) (lf 1130531063107223622) (lf 2105595) (lf 2105595))) (node (node (lf 1433759) (lf 1026943869403299936) (lf 8560081975002093977638) (lf 1433759)) (node (lf 12953559213) (lf 5771837492) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 868442) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408169) (lf 8781397851398063046664) (lf 3408169) (lf 3408169))) (node (node (lf 50031738740763) (lf 85767947239452) (lf 8560199086184591867974) (lf 50031738740763)) (node (lf 14295867589) (lf 105559156588598) (lf 14295867589) (lf 14295867589)) (node (lf 131407277777063) (lf 1130493675819008012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 855785093665898508) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642884) (lf 6040240168) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 112157300195386) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 16846094424) (lf 811091) (lf 811091)) (node (lf 85771235573788) (lf 104463671476246) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1140924421) (lf 126452897726522) (lf 111063425695806) (lf 1140924421)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 116555346788436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248821441) (lf 6272523563778688778248) (lf 17248821441) (lf 17248821441))) (node (node (lf 14027202705) (lf 8456585227) (lf 8781559997477323096102) (lf 14027202705)) (node (lf 96114251522628260181950494) (lf 112155958018100) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958062288) (lf 1117015861346893920) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473717) (lf 1071957875511640072) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 8265096193911231774748) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382981) (lf 1026937269984591926) (lf 14027382981) (lf 14027382981)) (node (lf 136904835916005) (lf 1130494775867523092) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506533) (lf 7453160227091591118868) (lf 3506533) (lf 3506533))) (node (node (lf 26940786663433) (lf 954868679756480552) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 7114276922) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 138001058676774) (lf 1728691) (lf 1728691)) (node (lf 123154362794024) (lf 7305658333195195957270) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 1204357) (lf 116557561364532) (lf 7674755344256643710998) (lf 1204357)) (node (lf 94569476931722) (lf 7114276904) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 1008911876090413120) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 116557293273172) (lf 7969759141945038684196) (lf 112710479126669)) (node (lf 3691421747) (lf 94565114265644) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 136347495645270) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 84671522357256) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 7822194192156302082076) (lf 891817192172601406) (lf 46732801187861)) (node (lf 1153027620231119024) (lf 7114276916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304280644) (lf 138000118751274) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 828747003226963980) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 972891882010476680) (lf 15033172022) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315742765) (lf 1130517865746268182) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 7969732111551181389844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 9328607286) (lf 999900282681540634) (lf 1409359877)) (node (lf 103915460059277) (lf 16643981352) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 1116998269160849472) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 1130517868430622782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 81605370723245044590002182) (lf 1138774) (lf 8781532974780047196196) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 11543756844) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 16643981398) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 6493992579054663139336) (lf 3277083) (lf 3277083))) (node (node (lf 10604437638) (lf 85765799723036) (lf 999917876880851032) (lf 10604437638)) (node (lf 8338874188302428700867) (lf 112155286782006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 1130507969201946632) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 7969732107153134878732) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 94566456066088) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1032246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902830) (lf 16845668388) (lf 16040902830) (lf 16040902830)) (node (lf 3539325) (lf 1071957876316946452) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 1105974) (lf 111062486171696) (lf 11074183301)) (node (lf 4228259887) (lf 94564040228908) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 126457528238156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105533) (lf 1130534361910591562) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 123154631475296) (lf 909828290939273254) (lf 1187857)) (node (lf 35738356244535) (lf 126450682773556) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212510) (lf 1032282) (lf 15034212510) (lf 15034212510)) (node (lf 3195179) (lf 828759097586614280) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 85770363158556) (lf 8560289160376162697290) (lf 85232590957989897477251082)) (node (lf 15369543813) (lf 105560230330422) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 1130507969470382092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 7453340366678639755276) (lf 3539291) (lf 3539291))) (node (node (lf 88858040197222780681601030) (lf 442408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 116555346772026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 1130496975964553252) (lf 2023669) (lf 2023669)) (node (lf 1035913685531148316) (lf 127553416003606) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1138699) (lf 475147) (lf 111063828348996) (lf 1138699)) (node (lf 16040452263) (lf 918828888023990316) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1026937269984641108) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 8559919828922833928200) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 16644137080) (lf 828759099868315690) (lf 3422773267)) (node (lf 105565935485086) (lf 116554004594740) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 125352782151780) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 7969885227341442498568) (lf 3408183) (lf 3408183))) (node (node (lf 103364630364300) (lf 9150539909450900865052) (lf 103364630364300) (lf 103364630364300)) (node (lf 14564335815) (lf 6040502326) (lf 14564335815) (lf 14564335815)) (node (lf 136355080093924) (lf 1130507970007253012) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424615) (lf 6493947549655459119124) (lf 3424615) (lf 3424615))) (node (node (lf 57727649128485) (lf 105560230330408) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 15033172026) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 1130517866820010022) (lf 958549) (lf 958549)) (node (lf 327691) (lf 6494019608349008805910) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1204359) (lf 9328836660) (lf 8781650060673777647638) (lf 1204359)) (node (lf 26941055131661) (lf 1035951066443415592) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076880) (lf 8412724209487914467392) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1693419988264583272) (lf 1130525564072607792) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112711552966797) (lf 9328869462) (lf 7969786163542802956324) (lf 112711552966797)) (node (lf 3691405347) (lf 123156845821996) (lf 3691405347) (lf 3691405347)) (node (lf 50033349713947) (lf 1117015860944044118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 91268592222216) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 85765531271196) (lf 1071961177267748926) (lf 954848892909928580)) (node (lf 5033730115) (lf 15033172020) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 138002668888144) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 8781343810401557757964) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 10469851164) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874766004360) (lf 125351439925302) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906676941) (lf 1130493676758532122) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 828753600833699860) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 116557561364534) (lf 118758262374436) (lf 2483134469)) (node (lf 130304007577741) (lf 94561892728876) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076869) (lf 116561923440716) (lf 51133264076869) (lf 51133264076869)) (node (lf 1040507) (lf 1130534361105285182) (lf 1040507) (lf 1040507))) (node (node (lf 1433745) (lf 123154631229530) (lf 8781623046772594769956) (lf 1433745)) (node (lf 16644571321) (lf 6040240180) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 15033172058) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 8560027915313891016712) (lf 3490077) (lf 3490077))) (node (node (lf 5972860937) (lf 85767678771228) (lf 1071984267011932264) (lf 5972860937)) (node (lf 11953868503918561476612) (lf 123151745237046) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 56631493189671) (lf 1130517864806744072) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 8560036924712169029644) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 123151745187880) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 1008911876090232890) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 2007224) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441023) (lf 8560262109091584475156) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 136348770959414) (lf 12752191550) (lf 188423)) (node (lf 7449468971) (lf 94566456148012) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 112158642618444) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826975227967) (lf 1130531064717836382) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288473609) (lf 15435874315) (lf 1071957877524906022) (lf 3288473609)) (node (lf 69823350956087) (lf 918839882200645684) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8191147077034557440008) (lf 3457325) (lf 3457325))) (node (node (lf 85772310036618) (lf 918820091662532636) (lf 8560289168072744091736) (lf 85772310036618)) (node (lf 125908377182341) (lf 112155958018102) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 1130525561656688652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 8781695091172493295628) (lf 3408225) (lf 3408225))) (node (node (lf 95668720124038) (lf 5771837480) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724033677) (lf 123151745466426) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 1130512369127571492) (lf 2056439) (lf 2056439)) (node (lf 10470121500) (lf 828752501456273430) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 614411) (lf 105562176667712) (lf 127556905664586) (lf 614411)) (node (lf 35737416605737) (lf 8412670155297269645356) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901719) (lf 125358553464916) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 6493920521460625080328) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 774704900767809564) (lf 8560289142783976652842) (lf 12013707411)) (node (lf 175926223028272) (lf 14227767348) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 15435907174) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 8781623031379431981064) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 1026906483659030556) (lf 2080595991) (lf 2080595991)) (node (lf 14564253833) (lf 704566) (lf 14564253833) (lf 14564253833)) (node (lf 59930564976683) (lf 1130525562193559572) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 96766955749396) (lf 3441003) (lf 3441003))) (node (node (lf 10920940888539839889416) (lf 112157300195368) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449862223) (lf 125352782102586) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 1130534359494672422) (lf 2007253) (lf 2007253)) (node (lf 94567328825388) (lf 7305703369191469744150) (lf 94567328825388) (lf 94567328825388)))))) (node (node (node (node (node (lf 286731) (lf 11543863340) (lf 972878684648833046) (lf 286731)) (node (lf 58827831861283) (lf 1026937269984591912) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 8456585274) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 1130512369530224682) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 13690830859) (lf 6494001601647080685604) (lf 1155085)) (node (lf 106114751783085) (lf 1026915279752052780) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272277) (lf 136353669906516) (lf 15101272277) (lf 15101272277)) (node (lf 3449251) (lf 6051207670890045292552) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 85767678656540) (lf 999900284157935664) (lf 14161240211)) (node (lf 141300197744825) (lf 125351037157428) (lf 141300197744825) (lf 141300197744825)) (node (lf 1035953273856082082) (lf 136347898544234) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1026906483659063324) (lf 10671579287) (lf 10671579287)) (node (lf 14564237449) (lf 126450683035702) (lf 14564237449) (lf 14564237449)) (node (lf 109412288176133265261609034) (lf 1130494776001740822) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309935) (lf 118757188632596) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597579) (lf 126453166161972) (lf 12349292570) (lf 1597579)) (node (lf 11068532859376786292772) (lf 1117018059967332392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322190992) (lf 1026926276613275712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456473) (lf 138002266783818) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7527046286980775231620) (lf 126450683002891) (lf 909828290805055524) (lf 7527046286980775231620)) (node (lf 11363716796102272647188) (lf 9150611975841031946284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825607806998102042) (lf 126450951569494) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227927) (lf 111059801817096) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 85767947190300) (lf 972886383511928902) (lf 1237015)) (node (lf 13356277955) (lf 125352782102580) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1130488177992351752) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 12349177868) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 864785690750451752) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 15435874358) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 1130507970409906202) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 828759098391920660) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 9328869430) (lf 111061815083046) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 94565113954348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726246480931749908) (lf 1117004865827684428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007709) (lf 1130514570432561222) (lf 1007709) (lf 1007709))) (node (node (lf 1302663) (lf 9060728922) (lf 7305703377987562766374) (lf 1302663)) (node (lf 11585104751532957909034) (lf 442420) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 126450951569498) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 7969741112153366380552) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 864776894657544220) (lf 8191327250706466537534) (lf 1269787)) (node (lf 117111747289283) (lf 136347495383094) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1130485979237498892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7969786150348663422988) (lf 3490135) (lf 3490135))) (node (node (lf 125355869642914) (lf 105557411676200) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 105561572507706) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 16443326538) (lf 1007715) (lf 1007715)) (node (lf 774704907143184412) (lf 90170020102166) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1368199) (lf 9060433978) (lf 14497022040) (lf 1368199)) (node (lf 11879702695) (lf 94565114003500) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907527) (lf 1008922871206690900) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902398014) (lf 76974940848136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14026940557) (lf 1138794) (lf 7969885243834116915238) (lf 14026940557)) (node (lf 96111964126363120197550110) (lf 12885426228) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401323098192) (lf 15033253984) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 972878683709308936) (lf 3375413) (lf 3375413))) (node (node (lf 1279072873654468628) (lf 112160655638556) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12027736550504854511622) (lf 1117004865827602486) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273498665) (lf 9933119508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391845) (lf 6272568606372032331796) (lf 3391845) (lf 3391845))) (node (node (lf 26940786663461) (lf 475176) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027648652) (lf 8456421434) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 9060139048) (lf 8781388851895389683734) (lf 9060139048) (lf 9060139048))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328574516) (lf 7305766419586253045782) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 704552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 112163071557696) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 1130531061228175402) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 1008922874092453972) (lf 7969741127546529169444) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 1008900880974168108) (lf 97318457409680) (lf 97318457409680)) (node (lf 136354476007636) (lf 126450683035734) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 7010438362724686807048) (lf 3178761) (lf 3178761))) (node (node (lf 3557007381) (lf 1116978477548240924) (lf 8191327243009885143088) (lf 3557007381)) (node (lf 9445602264933595545776) (lf 136347495612468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 55531981545509) (lf 2056309) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408193) (lf 8781325796003048243212) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 15638077577) (lf 1026943867054456886) (lf 15638077577) (lf 15638077577)) (node (lf 1941613) (lf 1130507970141470742) (lf 1941613) (lf 1941613)) (node (lf 3424627) (lf 828752501322055700) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 1138740) (lf 118757591285786) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 126452293746728) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 105561572851776) (lf 5704933443) (lf 5704933443)) (node (lf 136904835801273) (lf 1130511271360757822) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 385055) (lf 704519) (lf 1071957877390688292) (lf 385055)) (node (lf 11437512784544503578646) (lf 1116987273641803820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869853) (lf 868438) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 127552476479496) (lf 3522841) (lf 3522841))) (node (node (lf 86871553228934) (lf 10469408796) (lf 936859785516154954) (lf 86871553228934)) (node (lf 15235342531) (lf 16643981364) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1130496974085505032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 118756651761676) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 94565113888808) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 136347495776310) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538181550126) (lf 1130517866014703642) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441021) (lf 855785094202769428) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 126453166161974) (lf 111062083518506) (lf 10000375941)) (node (lf 1433647) (lf 94561892745260) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 123158993305676) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 1130534361642156102) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 8781442903887011250214) (lf 1695903)) (node (lf 12953559197) (lf 6040272948) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 136347495776346) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457321) (lf 6494019600652427411464) (lf 3457321) (lf 3457321))) (node (node (lf 50031738707987) (lf 1026906483658801180) (lf 8781560015069509140550) (lf 50031738707987)) (node (lf 15369609413) (lf 1008911876090232886) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288167) (lf 1130494775330652172) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 882806691430170636) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 125351036895272) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 13690830906) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 16846143582) (lf 811059) (lf 811059)) (node (lf 954848892238331932) (lf 111060741341206) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 2751602697) (lf 7114014727) (lf 114361960628286) (lf 2751602697)) (node (lf 12819226795) (lf 864785693569187884) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 14227783764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303889002688) (lf 6493884492663606050824) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1204243) (lf 9329164394) (lf 8191327237512327004198) (lf 1204243)) (node (lf 105565935485086) (lf 1008918473160097844) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668568) (lf 126459138850916) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506485) (lf 7305766411889671651336) (lf 3506485) (lf 3506485))) (node (node (lf 103914386137229) (lf 8412670146501176623132) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564253893) (lf 1035944469373550646) (lf 14564253893) (lf 14564253893)) (node (lf 15638257893) (lf 1130496974890811412) (lf 15638257893) (lf 15638257893)) (node (lf 3539301) (lf 7674521155976508391444) (lf 3539301) (lf 3539301))) (node (node (lf 57727649128487) (lf 105558888153128) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 737338) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 1130507971215212582) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 126450682626059) (lf 7674593214670058078230) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 1335429) (lf 5771788295) (lf 8191264178321450680342) (lf 1335429)) (node (lf 95668988559498) (lf 737320) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 12885606464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16645021926) (lf 1130512369932877872) (lf 16645021926) (lf 16645021926))) (node (node (lf 112711552868493) (lf 6040502279) (lf 8560054952304818077732) (lf 112711552868493)) (node (lf 3959857203) (lf 11543461932) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905995) (lf 8456454230) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 7010456377123196321800) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670547) (lf 774704903854850076) (lf 972881985465417790) (lf 117108525670547)) (node (lf 1153027620096901296) (lf 737332) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076773038304280612) (lf 138001460928574) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 7305604284502109274124) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 1035913683316555804) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476048404616) (lf 1117015860944044086) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315693645) (lf 1130525562327777302) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 8191093040436098662420) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 112159514787894) (lf 91270471270436) (lf 2483101701)) (node (lf 130303739125901) (lf 1032232) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 9187586568371679461560) (lf 1130522266477199422) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1187979) (lf 136348502523990) (lf 8781541981979301953572) (lf 1187979)) (node (lf 16644571321) (lf 1116987274044571692) (lf 16644571321) (lf 16644571321)) (node (lf 6241820749) (lf 1032278) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 828752500516749320) (lf 3375389) (lf 3375389))) (node (node (lf 1543675913) (lf 864776894657511452) (lf 1071975470918910040) (lf 1543675913)) (node (lf 1613893) (lf 116553870164022) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 8560027917512914272268) (lf 3375445) (lf 3375445))) (node (node (lf 29140078370853) (lf 3624304680) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 136347898544182) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 16845684774) (lf 131407076245678) (lf 131407076245678)) (node (lf 3359103) (lf 7453340371076686266388) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 442379) (lf 114361021104176) (lf 13221666949)) (node (lf 7449485359) (lf 1026915279751790636) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 1035940072937799756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1941693) (lf 1130525566220091472) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 15301927012) (lf 972878685722574886) (lf 1140957193)) (node (lf 69823350956091) (lf 7114014772) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269275294) (lf 136347898544218) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 7010555456314998652936) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 105563585773596) (lf 8781650089261079969866) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 12885426230) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1130512367516958732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277151) (lf 8781532961585907662860) (lf 3277151) (lf 3277151))) (node (node (lf 88859811084653856798556166) (lf 8456159272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 14227767354) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 1130500274499485732) (lf 2056437) (lf 2056437)) (node (lf 85771235967004) (lf 6125057705276382412822) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 106507) (lf 1138746) (lf 114362765934666) (lf 106507)) (node (lf 16040583343) (lf 112161729380396) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 14227816532) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 81372987424776) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 1106046) (lf 7969786166841337839658) (lf 5570256915)) (node (lf 105565935485086) (lf 116554273030196) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 136354743648356) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 8191246156226359771144) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 954848891365916700) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15638077639) (lf 123151745466422) (lf 15638077639) (lf 15638077639)) (node (lf 61030211084363) (lf 1130512368053829652) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 90169885884436) (lf 3457383) (lf 3457383))) (node (node (lf 57727112224777) (lf 12885426216) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 123153758814266) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 1130522264866586662) (lf 958517) (lf 958517)) (node (lf 1138728) (lf 828755799991205910) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 1335431) (lf 6040223755) (lf 8781695096670051434518) (lf 1335431)) (node (lf 24741897609229) (lf 15033172008) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 8486511185782886891584) (lf 15101206735) (lf 15101206735)) (node (lf 1693419988264583256) (lf 1130531061630828592) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6346382602072256233604) (lf 123154362794070) (lf 8560081973902582349860) (lf 6346382602072256233604)) (node (lf 3691405331) (lf 9150593961442522431532) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357961290) (lf 123153758814294) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 96766150443016) (lf 3244303) (lf 3244303))) (node (node (lf 116558702747794) (lf 85765799706652) (lf 909834889216999492) (lf 116558702747794)) (node (lf 5033746499) (lf 123153758814260) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 138004682154094) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 90169349013516) (lf 3211591) (lf 3211591))) (node (node (lf 6644129827) (lf 136349911810076) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 15301640246) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130494776270176282) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 7969741118750436147220) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 9060401206) (lf 122056797306916) (lf 4630618117)) (node (lf 103915460010125) (lf 864785690750517292) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 112156226535500) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 1130512371275055172) (lf 1007723) (lf 1007723))) (node (node (lf 1695889) (lf 7114276875) (lf 8781650068370359042084) (lf 1695889)) (node (lf 34638576115755) (lf 123151745204276) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 1117015860944044122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 8781388844198808289288) (lf 3178789) (lf 3178789))) (node (node (lf 153937533648916) (lf 1008892084880850972) (lf 7969885257028256448574) (lf 153937533648916)) (node (lf 11953940561512599404548) (lf 125351036928054) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 65428391780423) (lf 1130522262853320712) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539285) (lf 828755799320117260) (lf 3539285) (lf 3539285))) (node (node (lf 88253503491431971867082756) (lf 426024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 1026926274868150330) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 2056376) (lf 1007735) (lf 1007735)) (node (lf 3506559) (lf 8560289130689348747284) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 9060728886) (lf 13154844740) (lf 319495)) (node (lf 4228243495) (lf 864785690750566444) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 136353133035596) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826975096895) (lf 1071978764957499486) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5435957257) (lf 15436177510) (lf 7305766428382346068006) (lf 5435957257)) (node (lf 34638576148527) (lf 105558888153140) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051153) (lf 1026943868799320160) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522861) (lf 8560081958509419560968) (lf 3522861) (lf 3522861))) (node (node (lf 86871821664394) (lf 918820091930968092) (lf 8781695136252470034526) (lf 86871821664394)) (node (lf 8412670172895966150788) (lf 1008918473160097846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 1130534357749841932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 5682272796012252938260) (lf 3440993) (lf 3440993))) (node (node (lf 1035923583015338118) (lf 6040272936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 126450683002938) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 1130514568150859812) (lf 2023651) (lf 2023651)) (node (lf 85770362912779) (lf 7453223278585886048278) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 1155211) (lf 105562445103168) (lf 127557308317776) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 954857686116761644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 126458065109076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 828743704423596040) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 85765396955164) (lf 8781695107665167712298) (lf 14161191059)) (node (lf 21475369022) (lf 1117009263874179124) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 136354877866086) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8560289124092278980616) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 1035913683047989276) (lf 4228112411) (lf 4228112411)) (node (lf 15637995657) (lf 136347495612470) (lf 15637995657) (lf 15637995657)) (node (lf 61030076801099) (lf 1130534358286712852) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457387) (lf 12349243412) (lf 3457387) (lf 3457387))) (node (node (lf 1400875) (lf 13690830888) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 126450951569466) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 1130500274902138922) (lf 2023543) (lf 2023543)) (node (lf 94567328858156) (lf 8191147084731138834454) (lf 94567328858156) (lf 94567328858156)))))))
set_option maxRecDepth 524288 in
private def p31948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36aa8bec5d30c9645f43c5468d8d1a199a944ce4922ea395a943c0e72473014404f467b80fa19ec02f818d22ea38340c09239031a45d4706849b030201f402f8677016a19ee07080dd1c160de46974677843201f402f869d0d3e19dc33d86b10e4e1b1c0eb8009001a47ec17c81530756030c0b083bf011602946a852858d8a4a0e3d386d4a503017c93651a39be634ec93680dd234549fe34d87a50d2549f603f8047013d49666648c01029626620bbc651008e01240bb471d806619fc03881d70d1e0034339871d06c948561ff92148e470fdc1fd8e468d071c9405a86830d4919fe36186cb0ce619fc347872324b149ee33d869f0169494e929825724aa36847038d2f07f63324600814d24f302d434d869f0ce619ec347872124b3496403852778f2a1c8293ac233042549ce02f80611be149c603d825724e20fc467e8cc91802080c14086e10ce61a6c36180b524da05346cf52719bea392493683fb0d9619fc3918365063e48a4728526f832a085a936c19b03ad485603f921486d30c7c2348368a4d715041b252698052085a933c26f042d49961fb83fb24c738648d48e16a48f46a472546859ba21a1492352619b5646a46d6525f81c20fc414146e38f4e1b8a92ec04900e5496e04283ff01a5491e918920904e6019c17c81dd0182033c0c88189005a06841de8dbb1b723724923821b043a3532342c27300ce47d434246a78f2a1a9a372c6a70f2a1a7a141c0b50d460a0c33f86e4a4b300141b252578b06364a92ac07900f63682929c0e101ba34f2928c0510389493e6d0817d1b1149360dd8a48a493019c03946858d0a2796139872b80ce0772342c6510c9e09cc03f9243048a374400b802d0d0a48dc05d80cf02f60644051809f077a0efc0b08db90052486400b86510c9e09cc921824500ce01ec4f28db52492368c70e8e1901e60ff424d8583075e1cac0a9524b8f0a1ad2924c1f30436491c0398d3aa48f160c54a8d9b248b126c6e749e58ca2193c1399243048a0be40149219005a033c0c8818d077a362c6c28d811b26365c10d858309362a52342c6851ba1278e10189e90b4a278a4d6c9af136a16944d64685805a09cc03f9243039e0b4c17c80cf03220ef4328864f048a36e46e4858313a618ec2c189af13ca2854519829b0c1a0ab437a86850dfa0b2424d8de304363872921c1a9042d49060dd8c98a47f0c14178523d84de0be291dc25300be48e690282fb05e148de13982f8a46b47ec8c65233a3f601ca918c6510c9e0924126808304de48b2917c24d245b068c10b522b877e46a41ed83d91c9e391472d831b244a3984914c40909b5489e3d2871ca44b0fb40308181016a1a6c34f86730cf61cc43908417097e0d8a911c7a70d391cae35a87850e55056e040815aa443194432682f1243f0be41348316a43b0c1417a80bb0515486e0718072a43306248f7521781f204ba904c083241148561ec83b8a32702148c95213808e01ca908c7bb241f1eb43bd520d84d20394147520b8d9602d433f86a2a41309bc10941c7838e005c0e6410181020402903c19b03a90406080815ea40b09fc901c0b50dc21e9434d520187f20fd48ffce4f235239528fec0c701920be28fdc0bb017a0be28fcc06723ef09cc8fac1a103b947ce8b9861a8f6f006401681c48d1b1edc34687a98f52192a8f8c5e70bae0d4422851ef8102057a8bac40d09b50bce300917485e30bcc06682f08df317f41a684508d171a2c37c51d385921bec37e868d0d0a1b9c3cb86f5054618740f582ac835b474c37d41ab835606b42f751ed83a23fc28f5c5f9091615c4318461f88861cf430f86898d121e828f4c5fd0cb1479e25a84e4812b02541f351c7a38e1bea8f2c7990dd31eb437446878f361a1c38882fca3c719cc3988418a3c3034426c51dfa32e00ba386c68d0e1947763068666a3b71c34379c7b90de5476639c87ad0eb9475e31e86668dd71bac17f86870e2147563db91d38f721b9a8e8c2a52333192c8cc86eaa39f17c430f51cd82560aba3c7c78f0ba51cee3ce873a8e971d2c3dc86b68d5b1a2435651cb8e6e47263dc874aa38f1ee43cb51c58d0e1bdc15751c38e6e1d063dc8740a3831e7437551bf8c2611ec8dec12b08dd17662f285d9230146ee1368210a37316741ab83e0a36f186c8dac4e30ebf1e6c3ce875ea36717ec22851b18c1a0b7415651af80c646b60748072a35703f408d43b586560ed28d4c085080e0cac1de51a781f2046a31cc6690c71469608d80290395468e14086c323431e94370519f817602fc269519d859a19628cdc0c5019600ba3b4c64b0ed246663ce87aea32f06940d385eea32b02146a0919388120ef28c8c0690c6218541b5518f8c2a18da8c6c06300e5462e2468638a31317e431c518784d616ea1dac085080e0ed28c2cd3b0936350226ac08506524612268c4d5019e13428c2c3d707fe0ed28c1c2d10cb146061678658a2ff12b432083a50b26127c325874b22fb1ee43d4517b8be2187428b91798f321d9e3d687668bb7179c2ed85a10cb145de32084ad074a12928bac61d0cca45ce3cb91718f721eda8b7c5f10c0a11f430f516da2da31ec23a8c9aa2db11e423f8c6ea2d717c4303861ea2d310cc21a802ea2cf165451851658c860a6c16a82c6a2c706a413681e4a2c312a432084bf0862127a30dc5f10c35) (ReplayFast.packedGroup 6 0x2fb40d68c068df71944326831309e21a2613592c88baf04040568c070086175c07d91ef019a033c0c58d970cc216e46cc45d7815a04042eb85e70d12114c37d82b91b191bee5f68c0709122f84268923a8d132f5408080ad1ac6044c56b461f8be210b424184ab0c3d199e344873c8997099c8fa41298ebe1392056cb4302562f82021cdc1161602b45a18ad705e228c44398871008604a43288d6502e6043c4a840438ca2193c4d68da5247e368c2658d9d036e079c0218d9f048a09cc92144cb935a48fc6d191fb23ee01546cf81ed00e6349a0d6c4c717c102b631d8667035a06d40568ac4835b1bec386866715ca132c0c482f904de2d541828a310ca218ec3278245158a29642fb8297036e06b2265cb55060a28c458a827709964aaa58acb8917620be40c892e51b612b9658586fb9c46199c5628d1725be199c5d88a310bae179431d864f052e0b2437d87b90dce1e5c15182a5036a06ec5ce852b0ac6278c5d7862f027238da4f1c6010c39199e386863b0536199c0da89e305e2345c0d68ae493c7278c7118b0ba44206246d249e3946237048fe830516160be413b92ab099626b409444cb9b4607b469384cb13c52c2e6e081891b351d363dd86ff8f5a1d32333cc850c1a0a6c518863b16422c2c2fb82c90df61bfc38087b90f3a1c5437386f70f820a8c15681bb03a22c546588666962b18ec8ee85d70bca193c6518b15198e131c6534ca39982131c6514b158ada14aa585cc850c762c2c8ee8e130f752c2e58a84c716152c863068a310c7617c46838b210c3a1e64709c7ad0dfa4b32590c5d70bca193c2b1856b0a562c82683c5f10536474a642c29b146218ec6428d070be2181c8e98b2c825304041828189243247ec17c801504ee01cc6c181292596278c6984c8585362cb42fb8a310c760b2437d87b90dce32147118da503120be41398269165a37b470981e7054532162eb85e50c9e179c59682a3054a06d40dd810b022633d4642852b0c5e114a386c2fb05e22eb4682863b05360b2437f879d0dee1bec3dc86e71a2e28c438691b103ce0a8c5954cb19a0e333c2638cb0a5cb131c5bd479b8f3a1e6a971c6a301694b7e6d381011b1d36366c681011b491d1e3a387630f7d1ce63d68738a34317dc14b82a4985f0bec61792df180d1b4e36991a104fd4b865e18c2fa5c20b541708c2ea5c32ec416b8b548e1b4b3417e870d0df54b7e16e8b42a5bb083c36b87950d8e4b6e93692d98a6616ca96bc60b0986199a96ac29705454b4e71983f71c794b460408215042600a406691ee830f065410a4101830e0402967c08101f605b40ae52cd85360b8416452cb826e35a2964c4050b714b1e6d085831b5946168c28d26a58310442dc52b5880a034a951c31f001d4a7652382f8a52f0fe41fa92a2a477131c6cb523383120be2021c04304f64aac9198277253948ce021827b2556465613b85b8935b03ec90c41cd9ad2366c0b18d4a815b17dc0564043839a010c13b827b256a018c03980bf0b7107364d6804324124a6c0e68015243249548ca81ed1a511f86032818d025d073690487e1243249540218277253626b48ca81ed03de4ae46a181cd0ade16d28cac277135e48ea3f0c04304ee1f84523c0cf0b711f86014804304ee4a6c4d6825300be0bd417d81c525721f8490289af87d216e24d6c04304ee05ec17c4043808637440e792090bca17746dc8583156a16946e491a90ac22aaa265c06302f648d400a812f252d010e0218063258205ec54a89af14ce079c0a684cb1b3a012c91944cb94ce0b4c31d91ef005200540e28d11148e02b614b81ac80874b04056817b04a6017c90489ad152a26bc5338ab103da07bc95c814d099634bc6a18d27033647bc1058029002a00ac07780fb0dae07248ca8d230f2a149469d86791a6e0c74021800e935b4b040bd8dd104a6073c02f92090bca17746dc8583135a4a5c8f78029002a071495c92c6a52f4a5c6c149ad9ba248249608db90b0605ec08082f901a226b40c084db1b9d26b60e785e50bba349c6d681ed235215844d652c7935a14cc962c5612352468a960c27b13c54ade02f86a10d9202d42d681daa54f02d491186d4a5274adc9498d50a4bf064426d4a2b9c1246a4703467380be095c05a869b0ce61b8495349e3a556017c6e882570d0a17942ee925f253634a40f692c11b9246a42b08dc507f615043f78a2b258636e44f19202a583017c12b807d07ee02d434d86730dc24b02961c08304de084c10c923aa583095c95352bf87720f641df8033011d4af60cd854103b54aee3ca86c6a573079c0f68d2aa56f089410e8dd4a4bf018c02f8257256a01cc05d80bd01c603ac17a92311a96372c17d920900ee497c10e8db8a56b194400a80470096012490c92311a9605d46da8d691b36058c11281e711f94ace0c692aea5631e5434852af80ca04d2956cd3b235234e2955c6851b6d4aa62c18df2a54f0bc417d8284a54b0fdc1fd92a39be646a46f846e580ba02d4372812ca543038405a41ad854606b4164529f8f721bea726c5370a82393294ec0cf05f10f6604291a90772355c1ec8e48a537037469452998bee0a8c8f2861c8dc71b8c34a529782fa366a94ac6d50dc71b8c140529384363532948cdf30a82391a947c7a70d29480e9018280a51b37d490a8d4ea517367c6d685412352)) (q (ReplayFast.packedGroup 6 0xdc1fb92ee82671c14093817b00b60ff40998b55256e01e405a869f0f2a1c8471b8db7019a480460d81ed03d2375a900c0cd0182480260dc3fd02f6016c03c864d0ca2063418986cb0a824bfc3308c1b1b92126c5dd52ff8a66033c06680c7018238c47018217005a0daa60dc07907fa306c97f849b1c312d561758b551b3504ce1fe870505d605ec06780c100b604cc0218d9f260e49546d092c7016a160c8d483bd0d3e4a2c6d583190f2a4c263908364a60f0bac0bd80cd00b608bc6b28d491b3a01dc01981e925df02d4910c69b0f4a1a3c0384133824e033406380c116aa36e410b80290265482e7018e090cc2126c6654e37819e0334060805b073e0ef40168319042e37a49358a2a96ab1c1406080cf024e06341fe817b00b601e405a86cf077a0c648d4869f0f2a1c846db926b1b891b3e3678dc0962b160c5f64705824e063427482eb019a037406b80df1b3637046e78dd11b76352c6e5822f242a36e4367cdc90586160c24d8bec8d97482c0eb4127824e360a274c127031e360a093c17b019a016c6db92211c6e097c15586cf256e1b2c06b812709d24bbc6a586c7045e1e546dc870525ed049e169812705d6064a365c17b0556097c36792b700f2033c066805b25de1b2c3ac86a3016a2c54364c3f707f61b22274c2ab256e0b4c328864d06262d342748b54a5db4bb405a52b785d6366a367c2eb1b3607a40f682ab04be05ec06780cd00b601e46dd86cf1712066c1618b4905ce1c1438387950f0a1b1c95b81db25e2374271bce371b814c162c18e02a5ff098402d80dd016a1a6c3d286e1050938de97d8dcf1b6e38dc17882eb1b3601e40bd80cf019a36fc1828dbb01ba2c546dd83fd0ce538de05d80cd03da36fc71b8dbaa5f706446e05221a4420bec1788dc08f1b1eb43c685d2a4430bec6db82eb0556488461792fb1b3613a497f930393ae4c0616b89c4a5ff02ec06681ed05223872274c2ab04be049c03584e910e14bf60cd82c304320822274c07909d2371497e92f31b954bf60bd80bb019a016c06f83ed016a1a7c3ca86c725de07b41488dba89d301e40bd805b2352372426883a7074a13742748dcb01be02d434d87a50e62105a97dc2d3024e0bac25e81929777488416a82dd17e12d365a68c1b05c22eea97cc12b17cd4bde16182e6a5eb033c06685b8a5e713a426852f18a6616f2974ce111aca379a973c07b1b714b3e12d82511c2915562aa85bca3eb160c72942eb85d636dc6c691f51b714a6e1318e10a3eb051c02180cf019a47d42c18b14a3eb033c06680c70182077401683bd1b9135a606680c723e907960f2853306c9341e29981de973b0bec14842eb80d60bac5ce929b1b752e761758b9d03da36ea5ced2e9031604040bd80cf0182016c973825f1a0e35a46e792cf01f6352c0ae807702c24bbc365875917394bbe06680c1240e0754900d26f1b710bae0c582eb1b9d2c861fe920085d70bac97392e913ae033c0668b20a4432e3416b8b3a8d9337248d48dc485d7033405d829103d21b3c974818b02f6033c06680c100b60bec973825f0d924bbc6ea8de3045e085c6a681950b7201dc9108de70cc20baa977c18b1aca38346b2817b019e02ec066828f0b7208e47088d5107fa198403b80b505d64bb635092eb8f0a1c1a5c4cdb91aca36d2367c0bb019a035c6da86cf1a951b2612f92e9028e010c0c5817b019e033402d86c90f0a1c1c5c482eaa5d34ba40808d82a5d306241558dc0a5cf06246e052e59c2a0aac6c546c984b2066c03d86a10d9202d40ed85330b4e16f49008e60a48709a4919523b998236fa911c00f016a488c33a522d8eb21b6a6ebcdd71bfe020c916523981f247da910c7050e121e543ac86c70d46076c05a853307fa461c90051d3a3a636ca6b2c1a31ac947de032818f0261474e1618e108e371e5438d51b184ca37a28d6c065026538de1828290845f01fc11782129c4709ac2dc4e13a4fe02d26e6c69d016936966ff82c31c293636041826c9acb020c11682149a0f04dc6c1487190e23732660c619057132ce07c87e099630b0c0a84ca785860822651c4a9086212fc2504c8580ce132a572c0cd15c9317603d820893c717c44f14be1a3de03ec0bc4bd584fa0c025d7c265042d2e763518697016a0fbc1fa83f9257e37225c4cdcf1643198458ac5b91ba11bf63d686fc96171e1436c4ae581760a4256bc063009246b234cc70b0d312b1636d87590d2d23b603f80e5047248e23c1c79b0e2109b60d4826d042d1d7e26e84d08cfb1b6c00787590cf91bee6cb86611b311b3e11c828e8b63099c0ee43a18c3a0b7e32587990f5a1eaa056c7890d9d010e37d8043015a1d7c61792e105a628c4328864d158a0b7c1708cd111de23b41898d9b0202360c1558db704ce078c92184cb03ba14cc6dc8db5005200b40ca8b2d036e05740af8ab1041605e4067809d0daa0ef42dc8c5d0f4e37246e883a10f0616c2562c8530df6010c056875f185e4b8416986510c9a0c4c6cd8d690202360c09b8d2901d201cc475c015008e05e40ae46fb808602b461792e105a6366c08080fb23de062c6c18dcf11d62ec45c4866109821bec6e848eb85c204ac65946fb8df62e4a438cd83027634a23afc8eb05c22142386c0bb018e49722ebc065035b03e409940ad815a175c6c081ad1b62063c4388134835b) (ReplayFast.packedGroup 6 0x16c1f780b50d3e1e54390869d0f4e1b54358869b0f4a1cc403280ab018a02fc2078e471a0e0824912815101de04c2683c05b032a00340cd83651a0e37ca912c1610c9e0864912809f014a014c1f052259ca20fbc32783e31ab2022c5e984c1082d488624d818100f238f499a9221145538f672883ef1c79053e0a6814f244a4c2c13b92a31c714c2e05592a305f238e2912c14b029a01e402d930b244a105499d824f04d609dc138846b1c061c1470a80d700660874709808ca67300840695225a61601e43279339010a102c1dc83bd077e0c6419483e7010e4cec127827708d64894992533ba6664ce6985849b015638cc997c27705f14c2e24d82c3265e007c00d80210192032c10b930aa54701e41618e0d010609b41389335042e37e472981950346097c6f181e9006e4a8c9648e56a547016c06f83eb0d9602d4299869d0b7a1e9c20786752546392a999c40b0b714cbe24d814d00f20b0c9979323010609b41388217032a068c99a8e47266610042dc533781ce093299ac08304e2085c016840b07794cce02d8e471ca237cc6ef840f01be0fbc12f81e90b7a14cc365532f8586488271ec05b1c123944041826d04e2037c71e5221a4424c3c6dc5315849e16e2987c40524a309c42dc5221893602ac3278dc9010a102c1dc83bd077e00b418c832907ce021c9109247024e09c410b524780f2489606f9224a443093c12a80d3042e03946ff4e3d842e37cc0d1825f05d7377c0eec0b503d200dc91040ab819a033c17581dd01ae037c0558d491b5e48542dc93149b8739842348d989b7f380c6c48e0d1c2211a43308c9697cf357490a8e568d9f357c90a8e5a8cfb3954729866117cd11ae71c8e351aaa126c92341279c1a3544705849b242a3822055c1dd01ba36ec6df81dd01ae352c06f8dcb242a37240938d8d1b724bd46e885831b8202ac161831d17da370c1d183dd179902ae0ee80d71a96037c6e592151b92049c6c68db925ea37442c180dd1b7602ac17592551b821b3c1618dcf031e360c079846b1b6a068411c925088d7016c01b81990cfa083a0eec12705d6033c06681dd08d636ac8d48555262932c66cc8e3d01e60b0c0ab446ba5ea11ac0c88cb103ba4c3c9978dc523524b4c998c2c317e22fb42d58dd0a65f4c3c97a80cd019e049c0ee846b03224bec0c78cb105d6363492a817b00b602d434e87a70d621b543938dd11b8a46a499780f302ae0b0c6e0532f9b1e364c93c83b0a65748fc700446ba5ea049c23581dd196236346df8db91ba237041618dc517e22fb48d493298cc247d2352c6a501694c9e6cb849b1b2532c60ee8127019e0334994819125f632c49938555265d4bee97d825b04ba38c42aa8e3ca5f736347018e070aaa4a6a658d32b2652063c0c881dd05d6049c6c6925502f6033c066805b016a1a743d386b10daa32c48d48555261e4bec0a8800901e6083c92b8d98a5f74ca498782c325f532c66c88e071c6203cc658532ba6564bd4997c6c91ba14cb651583f71c214cae9948191024e3634995932d26434a6c990532da6524cac0a5816103ba0bac0938d8d24aa05ec05d80c100b602d434e87a70d621b54393930f1b8a46a46e892fb1b9249e42c183ad041a0efc0458219014a352a995c1dd024e033c06685551b894ca66e7849b264e46a46e4532783ba3712992ce311c7246a424d8e32a64728ac24d8e0ca643380c12e8e3c83bb07742358dbfa47e36fa0eec1dd1b811bee92a932117e2055c07986faa643474c1618d891c1a198423484ce83cb07941de531f877e0ee2987c1271b1a36e2986c3bf082d07760938d8d1b724bd4987931505d6049c6c69255261a05ec02d929b016a1a743d386d5058607741048219263d077609380cd018e06540ee531f88d64c7605d80cd051d4c6e02d80b50d3e1e54390831b06ca4c6629981e2a62f005c0ef4be797e22f9c24d84691b254c560938d8d05d64c4e02192c71b650ec62c183b0a623198424d898aa537096c94d530f819e03041de802d261d079634f87950e420c64016805b03c94c3e09380cd018e0772986d2f507f63742985c3bd1c114c1e3af841ca4f3096c161800b001a055c1d4820e88d736ec06780cd0b7211aa617c1f9178f016c93c446b824e1a146e0846b024e3634342920105d649540bd805b0ca219346e886c9016a1a7c6cd8db906261e541618bc717861c842c1930688d7374402d82eb024e1a146c692011b8249540bd8c2f1b72160c36480b50d3e1e54390930708d6366a983c6c9019e030402d85a51b9246a41de8dc506320d92235c2c3024e3634328864f1ad236d4122821b14d5119633080f3093615fc2bb815702a6133426782c1096a11ac232917ca5ff46a472952b788d21b92391c7231c9e0fcc72a52618d3602d2923d2151c65480696782551c05049e06780cd0b72049a60dd2551b42066c3654b5587ea0fe4930454b9c3e152c70b470587ea0fe47198133a35238c2093c127031a04cc274c4e904c2098c6f744e99bfa097c71e41339ba21c14093818d09d20bac0998df91c7236c45aa8e0d0586306c1fb83fb1c6f491c7294c1b96aa38340cd82eb1b6201e40bd80cf0182016c05a869d0d3e1e9c3ca86d50e42083c2c18e5323520ef4725831924d52d561758db100f205ec06780cd0182016c10b802d03460ef46f18e5303d2))) (q (q (ReplayFast.packedGroup 6 0x1a8c71292bf25260ffc1de83190f0e4c2295fcb2100f206046e8825d00b602d434f87950e421a6c3d28731257e150498552bfa55637ba712cdd11c6237c43398e168d47053c59080790302049c1ed8dd104ba016c05a869f0f2a1c8434d87a50e624b748d480ab1c0a4a4c71286a28f0f15046db46a380f2060412e805b016a1a8c3c34e25a35202ac24c8ded9c620bd41828e248d471a8c6e24787815637bc6f682f48d471a8c3ac878704ba4d22702c0851c094a4e05582f91c690f6e0a792dd024e060403c82c3074e0f6a92cc329248f03941f343db87b6035c06f86ce87b737f40cd825b0bba46a42f28561010a2c8402d80b50d361a7434f86a10f4a1e9c3ca87850d1e1cc436a87210e0e08249238e21245608741948d5f07b60eea923d1a91c9e021459080ab0f22126472d8e0587fe03b499c83bc8933016c24c479198060bb40e889e88933021426384c106c6105c18c83bf0775049e05581270932363491b8e028933053c0938dd11642060403c84990f22093c1378265264a37bc70a854101ba07b45e347918932053c6e892dd01564d3c3c884e904ae098417a8deb1bdb0c146f64791810a085c01683bb077e0ef41ff81a3042608642ee91a90bca1584590818100f2016c05a869b0f4a1a4c3989351269a0f6c04e934b0982496420d8df50a82392224cc1271c064cfc0a78e111bd209840938e0326464b7404280d104d20ee41de83bf0632491c9a04127a5ba02140a78b21030201e402d86510c9e1264068824f07720ef41df802d00320c6419487911b1a099c9918e051bfe491c01c80dd024e02d4043869b04921e94349871701220cfc949850903911e4696e8085093203441de802d049e1e441328215257e4d4e06e80df266f354c90a8e1aa57f08640a792dd010a0ef419483b91642060403c805b016a1a6c3d2868f245619849a58415242a302c03c805b016a1a6c3d28693010a0ee41df814b01264afc6a78541266d4d2e32783e7013a4d4c4d0522b80b637f47108e4503da2e7601c80708f234b74042849901a20ef418c83b9077e093c0a793231c22491c9a580d7024d126696e8085029e2c840c0807900b64d3c91580671b1a4c8c94d80b509320ffc0f244998932126c29dcd8d1c22198429d8c0a8b5f363494d8b9d05d114ee6c68e0b164201e40c0805b253602d435187590f0e1a6c3d287311c22198468a863b058216bc29d853f0ba61e443c4877f1a0a10642c9858aa69f021405580d501ba035c06f8127042e007c06983ff1c3608bc6ad522b829e0b4c27492dd23520214590818100f2016c05a869b0f4a1a4c91586612696084c10b802d03460eec9a793538296302a9a8c03301214d3e1df821900b602d434d87a50d26024c9a6809d13414d366a78d571a9a15040f48bc6a69719840a78b2100f2060416984e900b602d435187590f0e4c8c6f493498a8216ba915c08500f202ac7088213042e086401681a30776379c1df922b006e02446af5337816a1a8c3ac87870b5d4b7624d8dc88cfb100472380cb058604d433e52b1817e0a4271ece550bca177471e467383da19ca71ec5612522300a175c05b010609b410b8df30346098417543a78cc2302a0a7c07900b6053c71e83a7010a46a42059335077a392c70683291c8600e496e8e57242a357406b9333049e09ac13a8e1d1bf208740cd81ed041201c495886d6a5bb01e402d80df07da16e4127826b04ea09dc70e8df91c7207b40bf92ee874f38f40a7807900b6394c99b84052692093c135827504ee09c470e8df91c72383406e819b03da05fc9a583a725b94d2e202805b25454d269649336a68f03741f98c2ea66f38f4729807900b6395c06f83eb266e0344127826b04ea09dc1388e1d1bf238e470681ed033605fc9515337a66e16e29a2c3eb00b60c7c1b2534380b60d9299bce3d1ca6395c99b8e39267f02ac17c53379c7a103c725831f018a0fac06f807900b605fc0ee8e0d04b602d434f87950e420d94910c5330b69077602d826d042e37e40d1825f03ba378a71ece3d082a4884138827504d6093c06880c3093606040a78079267e46a490a83bd06324d046a9805b0b6614cc93d8df1266e385a93dc05b07f249ec9844d5381ba035c6a9530980b64c229a0c49b030201e402d81271bfe28ac6f480d700660fe40f692eea67f09c413a826b049e034402d8e091c3237cc06e933783da4cda99ec0dd07f214e46175337833616cc29986cb0992302a71ed22104ee093c06880c3093638f49928e331c6a0ee41de83bf0632491a71ed22104ea09ac12780d10186126c0c080791c7a4cdc8d483b9077a0efc18c92d9030201e499e8df51c3639240f680dd07f22f1a99ec18100f2016c06f83ef248e37c470b819b267707b4365533780b6394470c8df301be0fbc0cd81ed25474b6436552218b72488424d80ab08160be47195221a5924882912c083042e007c99b5221a66638f412d92a3093606040a7807900b64c9c72880f301be0fbc05a869b0d3a1a7c3d287a70f2a1cc435886d50e4205442dc8e5107de037c06280cb017e103c7238d07244a082271ec49b030201e471e9221010a102c01083bca5474b2495153378ca2193c0418213042e034c0d19336a54701940a7922104b64ccc95185b8a6170fbc06f805b083a12fc1b352a380f2126c72880df0302) (ReplayFast.packedGroup 6 0x1cc41618127097a03442018e511a0e083c72e836508320c848bf419f817e0344147419d8586096c0bf80790c76127424a92790b060eb41078873041a301c1df859b001206640cf819d043219740a88161011645f46858d1100a2029a3bdc5430b460d840ec825b00f205fc02d80b50d3a1e9c39386d50d620b0c2f285dd0ac21dec98bd29118011dee2d185dd06c217942b082c304b605fc03c863b093a125493c8583075a083c5ff820d0b36066c0cf819d0a7e344c8be4543824e150c3bd8e5508224b0613a85b88ef7049c0559325262d150e96081d904b601e40bf805b016a1a7c3ca86c70d3a1e9c36a82c3024e12f431d934f1be638640cd81ed041e0824936859509f6161c2a1877b0f5a1eec33189e8a583049c9aa8267262e4b0472a531780ce076412d807902fe016c05a869f0f2a1c8434e87a70daa1a6c3d287310586049c055934d268a09b429983bf074a0f1c98b8873041a136c10c80bf0822028c6af5355824e4d3c72a93538822388a9a7c1d904b601e40bf805b016a1a743d386d50d361e9439882c3024e4d34055826d074a083c26d819b082237f29a6c0ab09b61d7e20184111cb509b63af841683b3049c13681d89bcf021420480ab09ae0ee41cf8a2b07da1084705426d815648a20ecc1270156390c6f3826d04c605fc093807900b602d434d87a50e62076499ccd8d26724d2e05584daa673100c9838e0a83b309b4131817f024e4c2c0a481d926714d268ba8e46a673049c0bf807926724d0605591751be14ce6131805b016a02ac99280830156084c10c91750d361e9437082631c2e07b414041d98106098c03c817f00b602d434f87950d8e02ac1b093371be64a4470c81ed03ae07640ca82ab042e364c0648134a66f01e402d80b50156053c6f5930d264b034426d530d81061a6c3d2868f00b6085c0d18dd3006e07cc038414f8106016c05a869f0f2a1c840558541268a136c0688403042e386c0ca933a8293020c03c805b016a049c05582651aca08bc1098217043206540a491751c8e1a743d386750d361e94349807900b637746ab8037029d052603c805b016a1a743d386750d361e94349930d006e4c646f98d4f063e052298cc05b0a8207a4365530d8d3a1e9c33a869b0f4a1a4c03c805b1bbe353418f803302930524046530b84c601e40bf805b016a1a7c3ca8721015638246f4930b22ea381a985c0ab0a824d1470592758806136a136c1271c8602ac1368de7a2ea1c8a136ce11010609b46fe82d309d205fc03c805b016a1a6c3d2868f25d238840f680830156016c0388033006e136c6af8de701a249d2974c69f0f2a1b1c708808304da37f416984e90156016c974826503d2065c10b81d5003e00a41559309825e366296ed2bf1c8e381c1f5930f1c914afe1f983ed1c124c3c728529384aa097c6f5527b80b637c47038e17010609c410b81ed032a075a721c0ab17cf104426d486d97ce01e40bf82c310d92f9e06b80df17cd21b6730825d2352392c1fd805b016a1a7c3ca86c710da49ec70e8e431cbb302c2d28c049c87016c05a869f0f2a1c8434e87a70daa2f1c1b28c2f03e6003418d8e5d1bc6082472181a10a4a016410c81c8a4f746a47308e4b07f6097402d80b50d361e9434f87950e421b1c43680670e6202ac1338e051cae49ec946d319268549ee0428319077638961df841890db398412e8e4b0156016c2f285dd1bf215840cd854103b621b415581351b2d049e0938dce8d9f14d45ff446b9bf239842f285dd1c960f6e2b083a78a822ffa117c265045d0e8e055923c829f4d4404683a3029305240074127829e02ac96e812707b60e9c36780d701be11ac13986a30d091b3e093814f25ba0f6c1d38dd104ba0214590818100f2016c05a869b0d3e1e943ca86930e621c8436786851c2a4c9424c8e351c4a11aa3c8c21d0f211b3e0a78b2100f2060409392dd07b60e9c6e8825d00b602d434f87950e421a6c3d287310156099c70286cf2352371424cc08500b61262935c08500b649aa367ce35247e38a2265c0b50d361e94398869f0f2a1c840428499883a106425f83bf06c60c641dd43a7830201e4161849904ce4d4c24c8267074d126624c80d701be1b3c330806f13d1126612d81ff09960e9e1d38498a4d74d0c1b38319097e4c341dd44999642096c02d80b50d3e1e54390869b0f4a1cc434991a91c9e38849358499181549ae04286cf1cb6389610e83ff0f234c7c9a844cb9642016c05a86a10f0a1c1c3c8866105d20bec03386510c9e0a4407284cb04960a323c8c0ab1c0a2c8402d80b50d421e14383869f0f2a1c8434d87a50e62019c8d48e4f1cb6126417482fb2632016c05a869f0f2a1c84042934306324ac41de43db824e4b740a783db0f22389406e80d701be11ac13493369c4b053c96e812707b61e446e8808501a20ef418c824f23522c840c0807900b602d434f87950e4249ac1348e2524f61504955526b829e374402d932524d637ba3c8c08501a20ef418c824f0bba46a42f285611642060403c805b05861e4405a80d701be0f643678661180615049464791849e06041d386a10f0a1c1c34f87950e4217742f285611642016c6fe8e4f0f22131c1b143dba5ba02ac1ed80dd01be4cdc351ce051b950f6e093814f07b6374412e92dd23520214590818100f2016c05a869f0f2a)) (q (ReplayFast.packedGroup 6 0x82c1d7865b0b3638fe1e1917c9c5308bc1098d5504320f1c0484e0187620eac70183c7045e3552232d1a91c66016c002831d00e238bc0f883711c7507761f48699011e01e4055805b02fe380427480b50d3a1a843d387850d621d5c6ee91a903ba1192712c6611ca5344e7298e0d075608bc1e38d5c8e4b1a743d386d50d6205fc03c91ff25d249e4712446582fe0fa403c863b1a2637e46f98dfd0cc2334423287251b0d07768d4869d0f4e1c9c0478b891c4a0774713c66119a907760bf83e901a20314047807903b9389634e87a70e4e1ac40bf83e9017e0314047807923fe4ba41d582c3077e0f041e381551c8a357c0b08053014107760ee8e5307623832267c661099d2e2634e87a70d621a6c3d2868f02fe023c03c805b000a002c038815703d20b0c5c44ddd811e392c6f88e4f0cc22fc41618e071aca37740f48a189c0305fc1f480d1018a01e4205840f1c8e37c412f80b50d361a743d287a70d261ac436a87271b860eac00292791c0e08bc1098d57043202426e1c25f017e031403c83bf07820f1c71f8d57045e014c70392fd01451e1e0bf807900b6001493c80711c0e07a46b28ddc8d33023c03c805b0bca17741b083ed0d32388c27485610f0e38e46f78dd10302150405a8ccb0d361a7c3d287950e621c8420e84c30df51e1e34c8e2309d20fb403c805b02fe1e1c05a4d8587620f1c6f4822f1a9d346e3308cca8f0f0fb4711869f0f2a1c8434d87a50e6237443c380851c4a0ee23c3c3ed024e1e1c9a146fb86c20d8c1b38319063e1a549488e548d330fb41b0808f00f2016c2f285dd0d3238e46f781810df6374427485610a8202d4665869b0d3e1e943ca87310e42107426183668df703441f6808f00f2016c2058e33063e1bec91093448df71c7c39087a70f2a1c9c34f83ab016a0f1c12c8d55045e380a34cc3ed00f202ac02d817f0d3213a405a8d1b0e4a01e40bf805b016a1a843c287570d3a1e9c35880d1018a023c0a386fb1b8607746b2821708d236140ca93191b0d346e34f87950e421a743d386b102fe0fb4047807900b60d8c1b3800b02ae0b0c3c392e88d3305fc06880cb018a0fb403c80ab00b61a6468d80b504b6097c6fc8de908d2085c6c38ded805204c2392c0cb02691a66205817f01a203141f6807900b637b405a825b04be37246f4831f045e084c1b18d4f04321c941e3869926a137b602d869f0f2a1c8409383629a37102c06883ed03b31a7c3ca8721024e48849a14127863e3722047c0ab024e076404780d501ba035c06f8dc11b76352c134807f1b96100c0a64bd3a32a374229fc5e50bba37c429f8e16811f049c055808f09b52f3617c8dc0979703949a646a384d21a8a34ac085077905368fe80d2811f076409385e50bba10342088dd1011e38c40a68e170d0a37c429fc56103da0bd65168a310b4a28da0a6c0ab01a20764093840d1bda023e0ec81270822374420684030bca17740478e35029a386c3428df50ac215040f68a2c829b02ac06881d9024e100c0478e3505ea0c14714408f83b2049c2088dd108120fa425e807900b618ec047825d17961a543428e331a2e12542c18c051a0a053405a869b0d3e1e943ca87310e4210649a283c50a7e1a3234ac1270822100c5e58dd1011e0974204840d07d201e40a3805b0bca17742b08bcd0b061a5405a814d18092f36055805b1c3237cc94881ed24e12f2e0ec812708122f2c719923f1c4d2f2e5e581270822374468d808e97970fa403c812708223744047825d00b6053405a86958d361e943989306811f049c20881d9011e1a546c686851c051a5609384110806023c6e88409081a0fa406880c5028e17942ee85610d2a084c10c8bcb029a39746004bcb84c201e402d93371c3237cc0f6920284c3095c1308dea8d2b016c0358dff1bd207b42a09252811f07640478d8d2656380a047c12708223744204840d080617942ee8561011e4c5c92381498c9e021c1e383e3179a2f4c2d28bca811f076409383e901a201e4055814d02961a540478149045e380c17a83051c01052609384111ba210241f48d510292353a34ac1270822374420483e91c1237cc0a4c2610291023e01983c7011e1a543d3873304d9076609380ab03b24d568ba8dc4a69f0aac9a4c58316853906201840d1c9107660ec80d701be352c03f80dd1b76491c16180d5015639049a69349242a372a9a6c06704ce034a720c127081239029a4c3610bca177471185611b9237446db8583074d0f6e7288e5b0b060f6a923cdb9045e352a8bfcd5b045e382a720c1d901be035c06e812708061d7c7288e1b1ab608bc70582c31a37160c602419d8d621b54393819c87b70d842f285dd07b637d2688c08508120ef419483190056008405584d70772388c21080790156016c6fa8e1b1c82066c0f6803900e21a3c3d28671001e03cc0978d9483b3049c055922903b1342e04283bd065200841dc864f04ce381492380d283b3049c05581d91a0f0fa426d455584ea1552106c3f31b9107660ec825b02fe049c03c80ab00b602d434e87a70d621b54393820d1a0e06749a44d07841a049c055877b875a136a2a5c2670b71150e02d85330d9607b40f8854a875b10342088e4e841b049c05584db03b2096c03c817f00b602d434e87a70d621b543938543033a346c3bd80670d3e1e54390869b0f4a) (q (ReplayFast.packedGroup 6 0x79619281331b1a023c03c80ab00b607942a59321016a1a743d3872710da380c6e883c51a1638ca436c69d0f4e1c9c0998d8d0156136c392c08f00f23984706886d078a394a0f2c3250266099c6c68067011e01e402d865b264202d434e87a70e4e1afc7018dd1078a38cc04281e48d7f04cc6c6808f1bba374232dc3250a97152c099453b878e2212192c13304ce02ac17c8324878b0c7c1d843c397e22fa42618bda864b14ec192817f0302103471843258a7604cc6c686bf2642023c03c805b0c7602d434e87a70e4e1c9468b8e031c6237448d4840d1c6638e4191c5831c022fb466883af06460c94162865b07860f148be47258266363435f932100f2016c05a853b011e1c946fb8e251c530b0c5f74e259c1a10347034df79b1a37763308bf1058636e229dc133015614ec0bf817d1bba363a29dc1331b1a1afc990808f00f2016c05a853b0d3a1e9c3938df71c7237442048e33063e38026fbc1331b1a1afc990807900b602d434f87950e421a743d386b10a76099c033808f1bda0b0c0ab800b251937b66c68e0d0d361e9439893388a771afc099808f00f202ac02d80b50d3e1e54390853b1ba237746c7846919220d9c2d28c968a7701e402d80b50d3a1e9c358841506c212f420980c50266099c033808f0a760b0c5f8931b02aa055c3308e4502c203bc07883291afe0eec02b834d023914ee35087850eae0e7c20a8133011e4ba426784630a7537760338ded0b611afe0998d8d011e01e402d863b0822102c20781810d7e38c468c8e071c96391c161825b17da2fc405a857d0b0a197c34e87a70d621b54393815502ae49e43c3c787075506060bf81811c711afe20581331b1a01e402d86bf016a370412d8db88d7f04cc13381d8824f1a7c3ca8721024e4d0a175c259240d04ce09981dd8156076e13482f88267023c0ed81dd07d2388c96982eb026507760ee81db1c6a02ac35f92751c711afe0ee81db1c6a03b468b8def011e01e4055805b0c76060435f8e2309d2374405a869d0f4e1ac436a872705d638c403491a91c66231c06982651c06066c2c183b117da334410583af00160c8c19282c50cb6166c0a98dc3897645f2463c083260a2302175cdd11bde17942ee836105d51afe0ee81db1c6a37bc04785e50bba10042028e310ac21afa0edc08f0156076c1f484db118d36161f480ab09ae1c8c7248bc7810a10841dc48c7918e2c8473083fb07ee4bfc71448c787d2388a0edc1db03ba4d2c04785e50bba100c20684110ebe39046fa82eb8ac209b20edc1dd011e02ac0ed8e2305d637e46fa8dfd0cc203b45f888c71196034c16191b085d705fc03c805b03ba076c71184e9016a1a843c287570d3a1e9c393808f178e0d848d48d8505d60b0c5f6932917e10bae8d4836100d205fc03c80ab1bba370c515826505d5377672b8e0d01da1bea6e1c06902fe388c04780ab0cc2232c2668ddd01a6099470584dd011e01e46e183ab077e109a6eec0ed1b95370e03485e50bba0c641b585590ae248ec66b4d8582fe01e402d80b50d3a1e9c39386d50d62023c72d92e923fe03b4161819b24f20eac434815504120efc0458161043202946af4bc7811e17942ee85611c521afe6e8826d8a8233220edc17f03ba023c03c805b018a034413684e9016a1a6c3d286930d7e076c6ee84011cae37d472d866117e20b0c705917f1aca085c10980331bc2005c0148195043207a40df808d021e058408d8d7a83b705fc03c805b016a1a843c28757011e17942ee83610ac2076c6fc8df51bfa2e2633084cf1996117429a8df7071637ea0edc17f00f2016c05a869f0f2a1b1c06880c5011e2e242a08beb19960b0c17086611c1a49bc0ed4b8982fe01e402d80b50d3a1e9c39386d50d62023c055863b1cc2347c72d92e907fe19f4161927917da2fc40aa8157075615f42c2865f0f0f12ec07b80f522f909b606880cb02fe077403c80ab00b6102c202840f1ca2395c6fa8e4904be02d434f87950e4248841b481351b2907760ee826d07d24d2a136c26d1bde077405584db011e01e42068411081238c46e88e330a820c7c9a28e010e3e1e9c393426d84da0fa41f683f107d6388c8ff426d83ba02ac13684da8df7020c13280d28d3302141dc446580b61bea136c17f03ba023c03c805b081a104420484e9016a1a6c34e87a50f4e1cc439384651be237cc6fe831f1b0a09b2232c07902fe016c05a869d0f4e1c9c36a86b10d361e9434785dd0822179420685610812032c04784651c8e370c3c383aa88cb01e40bf805b016a1a743d386b1011e02ac23282c302ae2fac07780f30a824c22232c07902fe016c05a869f0f2a1c84974930b0a8235945e3934503d2377a0eec08f00f2016c34c81dd1a262e2471c8def1c6206048d48e331c4613a46e880b50d361a743d287a70d1e1c9c2328e009a270fbc1f58e369713077434c808f1c4613a47148db700f205fc02d8b89016932c60988cb0971346a434e87a70e4e023c03c8b891a260b0c5f88dd107623892689d1a90d3a1e9c393808f00f24ba47138d129c53392c7138e4e8007016c05a869b0f4a1a3c03880030d95077634c808f00f2016c31d80c501a20fa40ee8e391a2e38c40c091a9081e38cc2748dd1016a1a6c34e87a50f4e1a4c35886d50e4e3804002800b001a0c8c19281571c52380c162858319a2) (ReplayFast.packedGroup 6 0x16c0188dd11bde2f3468581ed010614cc0c3d2030d9608640c3403181ea13a403c805b016a1a6c3d286e1162a049c04780311c4e33545f782d7050a07b49a08df88063152c04180f509d201e402d80b50d361e943478127162a47fc6fe81ed000b01c403c805b016a1a743d387270d62023c0188005000200cc1d581531a3a357c1df81610432029a2a5c41d0156136c68c441d81ea049c047841d1b1a152c5e6cdd11c62380c8d48bcc8a97363407a8127011e051c6c7840d0a9637dc68b4d8f9c52381a20ec0f5024e023c20e840d0302023c09380f5162a10748d484e901a2031403c805b1b1e37446f78e3303da333490185830432084c7014d8f811e049c07a841d081a03440628d190426086468e8dfd1a3f389c6fc4d1d80f2016c04781ed1776481268cc0f5024e023c0a3854b1c4e345e8e98d1e883b17942ee841d1c9d2c5609980f5024e023c70a8e171c422c5407bd34b01ed2c56099808f081a03de7138e1c81eb02ac99781270266023c03c805b0c76345c58a8d8d25824804208840b081e060468c8e471c9638c470380b505861a745f68bf10f4e15f42c2865f0d621b54393927902ae0eac07b80f51c7d2c560938d170156347419181271a2e347409980791b1e37bc9288253162a380a6c7c1271a2e095426e81271a2e34742dc827106413476099807900b60344208840f030237c4718825f03da02d434f87950d8e48846f8805b24da49ea68bc13300f2385470b817f081e49442aa8dff1bd64a4c58ac19b03b3150c2d941278266023c2f285dd06c2049c0ec86851a3910762b08d0a83b307640558323024e2c546c69321011e076403c805b016a1a6c34e87a50f4e1cc4393841d1ba2380c1e288c508324c7c719441d824e2c546c6932100f2016c05a869b0f4a1cc404781d90156107426ec2c31a3d10767088cd5083a198426e84d71c192c560938361011e17942ee8d1c910b0d842ee85e50ac238546f58e211c3a04d633085411995049e0ec919503b24b04055832303b204cc03c80ab00b6049c96780b50d361a7c3d287950d1e1c8436381e51a3e0b0c6f781ed0006481c0388533000a16f41b180c9025604d46c741e580f2016c09992cf016a1a743d386b103fe023c0558da510ce055c07780f31629049e09981e5024e4a4c1298dee824f07940ec807900b602d4190933504e24bc4093432180f237a40f692d9000507960998e151bfe4cd4138888483b304cc04781e51b1a0764342832102fe06046e88e0308122f3671983678b063332190c08f026607946c681d90d0a4c8403c805b0c7602d434d869f0f4a1e543988721179a347c16182c51ba2345c66a8ccd083a10642c085790b4a12cc9a183670c160c848be4d1f811e2fba5e6ce031c22335466686610b4a38349a284091c11076606880ab08222f3406880ab05f20762192ce1d08d2362a0ecc40b01a204cc03c805b064a102c0f28d8d01a204cc03c805b1c0637fc12a81d883cb0d8404785e50bba079468ec5611ba2342e66a8ccd0b4a3322130c2611ba1079606880ab082207945e6c2f90301079606880ab05f2079258ac1311b1521b616189de83cb102c06880c5026601e402d886d03ca085c0d188851bde38546ec825303da00dc9774885826601e402d929303b121b620580d1026601e402d8325a59e07660ec80b483cb034409980791bfe380c6f4825503da48840014133811e02ac099806704ce07941f483250b7237441fb84d501da034c46585ab11811afe8ba8d8489ab342c728432587d20fb41f883eb23fe15546858e4683cb04cc13380ab064a04cc13380ab05f213540f2813304ce3634033808f015619f42dc88850d7e2f3443648859c6a37440768e05110a034a436ce111c06382c33080ed1196034a33ece410cfa21b458a8d1d17d2152a68ece35080238c25f4c2c30cc22fc258ac67d1cb61004727486d9c161004703467d880a103c72444d58266099c05582f903ca04cc1338d8d011e01e4055805b09aa16e499080b50d3a1e9c393867d10da01e402d81331b1a099c0f284d50b724c8405a8067011e02ac58a8bcd85862fc4434866101a603b472d44d583ca04cc6c6807900b613543c39321016a2f3471a84031c712f3634e87a70e4e07943c381331b1a023c03c8ded0e4a100c204875f078a39423c3c411080a395a26ac1e50266099c6c6808f00f202ac02d8787264202d434e87a70e4e135433ece031c6a374470283c51c65135603c805b016a1a743d387270daa1ac425e81e50266099c033808f015618ec58a82c317da2fc498d815702aa198432f8e450016002407b80f51a3e396c26a82090cfa16542c28dc307552c5635087850eae1a743d3872703ca04cc1338d8d011e01e4055863b25d2382c68a8661099e38145f88cd1099a119c2318e09058215fc2bb831f075612cc8be478780f218ec20584051ca238d468e8e0b063e096c16180b517da2fc434e857d0b0a197c3d386b10e4e055c3c3815483cb04cc13380ab03ca0c960bf8bcc8647136c0c041e583ca04cc055826705f1079619281330156079419192c10d7e38e48ba8e30910b231c71946bf9b1a023c055865b89b6152e7258e0d1cc246a41618b151ca50c8e03c805b064a04cc13381e525f602d434e87a70e4e3634047863b0cb61afc68b8e031ba238c48d483231c65))))) (q (q (q (ReplayFast.packedGroup 6 0x35c92340f58bca177470d8e351cb645fc1618be917da2fc472b85830b4a39445f591a9081213542b0400d81ea1014711800501ba02ac04780df001a02cc70a40f5800a037c06b80dd011e386c71a917f01670b0c4ef803180de001604780ab026600141f480b3006203d46e8868501ee09841fd92a507e24cb40f6818681eb00c400283e9232900c6002808f01ea08349988005041a2c8401892d31ba238e48d483fb1b090836002820d04ea26ba106c00507d202ac106870509b638e2106c20d01564d54191808f01ea0b0c13f8df903da277a191c00504fe4a5c0f680f50586023c4ef420d864609fc07a800507d202ac1f983f9041a38e47198bc709ad083600283f907e600c4099808f05860d9c688820c86cf07fc328864f1ca648541248d5d043a2982191c0f5000a00c405583231c9246a472883f525110c8e00283e9258200c41f983f91ca2344472b427f800a0fa4960813301ea0014055827f1c2e498c1fa8366850b2eec5a6427f800a00c409983f307f238646888e1c81eb001401880ab01ea2c846e883fb07ee1afc71b4261800a2c840188e5b1cae0fec1fb8d852352394207bd2651c4103d600280f501ee28ac1fa8e431c1903de1fc92bf1bce383207ac3e924a1003670d8dff04e24892002c133011e03dc002800d1ba21a1413080f50646061e02d806b0bca17744ef8a19142a16941018583258a284a07ac133000a003434282611ba203dc018808f00f2051c055805b0bca177407a818707e237a40f68a19142a1694509856106c228ac33d924f016a19dc901418781560014093c0d105f103d61d18e0a801b0014005c277267d001607b80310266023c03c805b064200146c69201016a1a743d386b10daa1c9c07a8127030e38a471a8dd11c6246a471988c70b060ec41d7800b001a0efc0a9820b02c2086410e8d5501ce02920c3c12701ea00c4190807900b603dc09980051b1a480405a869d0f4e1c9c34d87a50d26023c0c38e351ba20f147198085242a0ffc3c88d54830f1374093c0051b1a380c099808f0ca219345dd8313169903d6018832100f2016c07b8133000a363490080b50d3a1e9c36a86b104ea03d40938e35080a16f42aa85330a9a38c46178e3a824f09d4018808f00f20b0c434815702aa002407881610412086410e821b259235ec6ad8de12582015405f809e81eb09d46c68e0b080a16f42aa85330a9a381c6178e0e800b00c419080f7011e01e402d80f509d202d434d869d0d3e1e943d387950dc21ac436a87270d8e049c00281871c6a38c46e891a91c660ec418e836d1c5d061e047803103fe19f4274832100f20b0c5f681570012082410e83d9030e09b69548dfc830f0c8403c808f0586055c077886717e202ac02d81ed24da09b46584005824e00c4190807900b603d427480b50d361e9434780f7000a38d47188def03da0db45ce8e2e800b049c07a808f000a37f49a08d1e800b049c190807900b603d427480b50d361e9437080f7011e07b46dc8083030e001450c826d8b4a2fb416b8284800b03dc0f6807900b602d434d87a50d1e00148ff4187810602d434d87a50dc21b2c0ca8bbb042a086413f412780620c8403c805b01ea13a405a869f0f2a1b1c34e87a70daa1ac434d87a50d1e03dc047836104da049c0c382c31bde37440f6854124d9061e2ee85e50ac204cc047807917da2fc4434815702aa2fac00480f102c216941048d7f2456086410e80571abe039c04f412781ea13a419080f700f2016c0938def1c0637440f680830a82061a29fc195042a08649014127811e00c407a826d0bba17941b08561064201e402d84e9016a1a843c2875701ee049c6fe8de90a7e4d2c5c48df88a7f0344986412781ea0c8427481270bba17941b08561011e342c0478133006209b403c805b016a1a6c3d2868f01ee4d2c9158e61267a0e047324127811e00c407a826d0bba17941b08561064201e402d84e9016a1a743d3872701ee0314068840307fe14fc09382128a7f38443928541241509b62ee85e506c215846fa826d1cb503d607a832182fe370207ac32101ea04cc96780f7011e01e402d80b50d3a1e9c35886d50a7e37bc161886902ae055400481610412086410e821b1a9e4a1c6e9453f8d3e1e54363840500b607b496d40f581ee00c40478df501ea38d2190c0f70a7e101498793151c0605fc190453f81ee00c46fa8e0b1c6a097c0418271042605fc093c2191a3903de0188133011e02ac70d80f7024e38843428deb03ca385c931841d88020fc46ff8583142a07c41bb8e1e87e309bc91241e58d0a37ac71086510bca177432783610a8215846638beb142607a40f281ff0b06080c70c8a93242a09220f2cdff04de375a093c0f7006204cc70d85a3080a2f4a07bc0310266386c0f281271c2e100470a8e21011e03da093c1331c2a05fc0f28031011e0fc46c6812687e3386c4428403269507960998e1502fe00c470d930f024f07946ff403180620fb41f883eb1a26390c8ff40f583da21b2018c133011e03d40188127142e0c8e0f692aa824f049c09980f500621a146e883230a7d0d9e8ba8e1c864702ac191923d1bfd0c8e8d48e19011e0d9a018c0f5024e023c055841d006236345e683231c4e196a191c0f5006236340478127179a051c68b4031883a02ac19180f509d22c54093808f00f2) (ReplayFast.packedGroup 6 0x2ac006832302020b8c13282631ba2160c9488e531b2619841d643238bba17941b08561000a02ac6d78db31b3e36c405980ed0cc21504041826511c2034a006c0f506c21c8c002808f09d200dc02180ab00b6037c00680810202057c17180fb04ca098c20e807b016a1a7c3ca872108ca119c2349256801b037c1b08723000a36cc6cf8dad0a820032171c651064502ce0029312806f00dc05980d1019603d46c682e3099f001402180ab1b5e36cc70292c68167001401b83b101a2031407a80ab0166133c080815f005203ec10b84cd2352381472444cf9b5e10046d543b181a2031400280430156100c3af84091b5e39440af85830052085c70540b38bba03d42f283610ac200dc0688005015602cc7028e5b1b5e37d472b8541020219846ca83ad88d232b2059c005011e03d427480d1018a02ac059810102be00a407d83a3842e1332131c5dd0bca0d842b08e0d07e20ec2059c3e901a2031400280431b66367c6d692c700fa359411782171b3a35240ca80d7263100de06580c501ea001405582630166023c1d68d8d25360e8c01b43ad800a098c059808f01ea13a426740b381a20314002804301560eb48ba84090166160c72344cf81a2031405580370202057c01480fb042e13348d4827f84fe3642266c00500860f14233858306cd00de06f83e901a20314002804300b636ac6d991a9258e36b46b2822f042601f46ce8d49043202d401b83c724fe0242131c0f504c609b406582e3818a02ac1d1426d81a20314055815f0052085c07d8101000a010c171840904da060c6cc8d930997160c6c4426da5360014021841307e209b42a084679b32118e09b8d7e8827037c1f4800d06cf0d9c6c942e382020d8406880c50156057c0148217253603ec01580df082a0fa4002805b011e104c1dd83bf083a0b8c6df807b016a478c34d441d9b2e04dc6be42e3a536037c02d82e307e201ec26543f19c2215046f442e386c217742f285612536037c02d83b100f60b8a1d8ce111bd2362433082ab1755098e06f83e9017e0344002804300b618ec6868db304c60ec46c692551b424b1c2c085790812023c6d880b50cc21a6c34f86a10f4a1e543c287310e421c1c3ab84990b5e133426782bf09be119c231917c876300146d9826306c2037c1f480430bca17742b08d9f0a820fc496384091b620ec468d43f1800a016c6b2822f1b3a35240f4871c876300146d98d9f0a820d842ee85e50ac2098c06f841507d2016c04784131b62198447182e3816a1a6c34f87a50f2a1cc4390926a81eb0ea413580f50b7104ce327808100fe02146a483e30a7636b207ac1330d12053400280ab018a0fa42058411011e0fc407a8daf0f0e3944080815f00fa36540778469192e2f6c17183b087e3001420780c501560f666d5810102be364407d827f826e35da07ac0050822023c20583e9018a04cc344814d04d602ac13f80f51b5a394c03d825b0202057c6c980ef08d2325c5ed83b185c21b9213fc27f1b1a0014208808f07d2032c0628689029a09ac05583b10202057c01480fb03be14cc006825b078b08346c443b184fe36340028411011e0fa4344814d04d6368412d803084ff0014208808f08160fa40628689029a09ac05583b11be603d46d68e5304be01ec13f43b1800a104404783e9018a09ac05583b102be00a410b83c504b6097c6f443c58d120534135803087630014208808f07d21a240a6826b1b3e097c018413382660ea600292df1b4e0204055836982be03ec09b8d74864702040ad815f003a03ec19180d2826709ac344814d026616e20a6c0df1b9504ce0028411011e103c20583e901960314099825b0d1209ac055814d07520da46d7810102be365407d83af826e35ea1d4c005015636ac1d1c15f005216c21b4c005015600c46d6810102be364c07d8367826e35e20a6c13300f6096c0028411011e0fa402d80b50d3a1e9c33a840f08160314344826b06d20d9c0a68e5086d301ec00280430156016c6d58df11c8e057c0cd83a901de03ec00780351aed0d9e0028411011e102c1f480c5015600c46d68e531be609fe080815f1b2603bc15592b682671a240998d8d04fd0c8e072817884ff00146d082618202362404080ab02be03ec106c1371add0796913868e8267388c0f2826b000a03142058411081e04cc05980f5011e097c0a641e581ae037c8bf414d80fa0fa4135800500b602d434f87950e4200c46d78787244204041b48d94816700140558dab0166381a099c0050156367c0598de881eb00140558dad1c1202ce934815e811f060c0c28d97020236c2018d221001b016c03e868326890016055808f000a035406e80df001a00c46a98e1b00fe48546e480b31ba21a140f28deb083a385a059c277080a0532018c1dd001b001406e8dbb026602ac047800501ba035c06f800d01ea02cc1338e05041a3744719858300622852106c0ab011e001406e80d701be003407a80b304ce381409980d505862fb4434934d080608345f491f4841b02ac047800501ba035c06f800d01ea03540598869269a100c730808f083e0f0a059c1330156023c00280dd01ae037c00680f5016635546e88def242a38cc2c18187142a0034055808f000a037406b80df01ea07c41bb8e3a830f37bc6e885e50bba15847188541198d02ce04780b30267001406e8dbb000a)) (q (ReplayFast.packedGroup 6 0x16c0068dd1251619fc936400d800609dc999400b800602ac006808102be00a4933820d0016000a006c003015648f400180ab001900c60018031016600dc05592368167000c05580df0d460da201bc031010a02ac01b815f00560ef406880b2806f00c400391a90006001402d85e50bba367c6d58da303da094c01b8dd10ac20fec2a08c1b0fde4b0a018c003015648dc001803101ea490c1b440f5800a366a018c003015600c412782f88063000c05580310102057c014926701ea001c002804300b601ac0eb8dd1029a0fec1fb92a50b4e16ac51581ed13d2080c8d141d781ea0fa48ca800281eb000c059826f01ea01ec03e8e0881eb00140218007000600c4059826f04ee05346e882610b0619cc6f940b381560be40014031800e000c0028da31b5a367c01883e907ee2f4a018c1ed000a36b403e800301564b0c006d32f0165001e0ee80038752003400280ab0062000c0338d8d05c6075c00391a9010a0e7c00280ab00b603d48ff92631b5628ac06e815f00f600ac1de83bb07d20ffc20483bf016a392471b869b1c4e19843d28cb70e6212fc20d40f5810a02ac02d826303b2057c1b4802b01f60ef41dd83e907fe0efc07a92e7016903d634d87a50e62106407a41d9800a02ac02d8da31b0249546d980dd07f602d434d869f0f4a1e54398872103b21a5418c836308d2136c6d84263800a02ac02d81011b4649546d980dd07f602d434d869f0f4a1e54398872103b21a54015813083b300146d983fb1b4603741ff84091b5e36c424c8e2683af102c9604003806200140558003000f48a40474003806246a4042800501560f640068031252600dc04280ab000604040af802b077a09b41ff84091b2a37d472d8e57055619842348b8080074a4c01b839f000a016c6d98da31b3e4a2c1fd80dd03da000c33f800703ad00de00280ab00b6102c99a869500560ca48f78da91b46367c6d0803901ba07b4038868f0f4a1b0c96d4031806200dc6c680b3010202ac0af80fb02020d9c01880371b1a02cc04080ab02be03ec0808005008636340ec4037806e00c40068005015613a4140810104c6060c04791751b21098e0068031006e13a414080810156057c07d810106ce00c4274800d006e0a0413f826307ee3742131d2d1010202ac0af80fb06d20404172832300fa098a172cd8b026e35c2140c005015636cc0598da31b5a36ac6cf807d07ee0a048ba808e850307b406e8083000a016c05a869b0d3e1e943ca86e10d8e0a046c082ab0a7e0752140c1ed01ba020c1728029042a086414042e5815601a40984037806200dc6c6820c84ff00140218101029e0204055815f01f64b2a106c0b3010202ac0af80fb020213320ecc14f041a160c231414f899636620a6ce191bfe160c71040378062003400284e9006e053404783af04da0ec20a6c00d006213a401b80810156057c07d80290202053c26d803109d2003401b8081020202ac0af80fb064600c400684e9006e040413f80810156057c077836906c21c8c0a681d925a2098e10c826284ff17741b085e50ac201f472a8d931ca64a4423488a684c707b402d920283b338649728d8b064a01f4372414d806e04041b483610e46016c0a68263075a386403d819b25224cea0a7c0d1074500de1b085dd0bca158439180051b6602cc6d68d9f0a8200dc60082e51a0100de2a0807d000a368c0f680dd029e36c43308a2e806300c49608031075e00c405584db001a00c401b81d901020404055815f01f60c8c0068031006e0764040810101560da40af801d01f616e4138802b25260f1413f836b06ce066c03d854307ea10720ecd293000a02ac6d68d9f09b600149288da1033601f46d180dd011e36c45aa81d88773125c248917c806f00c49608031006e04041d7800d06d20204055815f01f616e4138814d06cd0ebe00280ab09b6023a1b4c0dd1b75053618f83f300fa4a4c04080ab02be03ec080805b016a1a7434f87a70f2a19d43638261029a0c8e6c381371ad9053604080ab02be03ec077810100b6066c00780351ae2358c0f682ab240d00de01880051b5a4b0400680051b4602ac26d80051b3e07b42dc82711b42066c1f9807d04aa037402d808f254500c600680ab018a103c01b810102be03ec13f800d01a20314055803702be00a410b82e301f604040028411011e1014065803103be14cc2a6814c85c74b3c9008dfe829b104c72c8e0b1ca2386c03d934680630314055800d006e057c07d8101080a03d4018836681eb0ebc6ca403187d2003494980050822023c202814d01a200c201bc0050822023c202814d081e0fa40688da31b5a36bc6d582550061003600280ab001a369c96f808106d1003607a80ab0c9e00dc0068d8d04ce0b8c26780b3082a02141dc83bd24b24d32006c037000a02ac0068323010a46a41de8dab0056057a191c00d01ea00dc055832305c6136c1328101075a119471b8df31b2619841558bb488cb0204055815f01f6040400280430b060f121d6c0810156057c07d810108cd0c8e00280ab1b5636cc6cf80b31aca45d46ce8db103d2198451b400d806e02ac26d85dd01ea17941b0856109d200dc00280ab00b6023c006839f010a0ef4015831923de36cc6d8928b07f619841b288e30e421e5434f80b501ae053490a8d48801b177407a85e506c2158401b80050086) (ReplayFast.packedGroup 6 0x36d40f3920281eb15fc2bb8b3303ae2d6a055c005006202ac058c037000d02ae00580c9017a19440ba80071ba2373c988925d0399010e992800b81061944327922f042500263268651000a0c4c018929302fe01e413c80f50166001c031804300fe038c06983e9080610349398db90586049c055869d0f4e1ac436a800b0012066c0ab819d1bf9002e005820e808736dc0599275000a00c43268651062603d46dc82c30c9e092405880b309b6066c02f82c3252605fc03c83e9081a03dc3d3869d0086049e1ed8e4881ef0b0c03c86d5033a082410e8d5e81eb4a4c0a68deb1bfe369407b8e2110de301c5f68bc30cc20b740ce8e1d0f4e1b148ba92bd1c2d00c66e48005006209c4523864f0ca2020c1388213042e068c12681950052007c07a841101a6038c00340f59b76001c07180d3080a103c9398db700f205fc94980a90d3e1e54363864d0ca20c4c09782850936061c6f181e703a900c697a8dc90062101426d80b2816b1a8405a40b3800a001c01b86510c9e09246dc82c31b764914058ca61043a352a018c0311b6d02ae1f592a0806f011c031921a80630014003929300622f9c071805f02fe01e46dc82c3033602a434e87a70d621b54104821924fa00dc0b0815502a203cc99340a99b96010e1f580b501c236ea01bc0e300c6194493e921702e500c632880050c9e0f8c0ba8be70ca2193c1248db90586373c24d894d179229840458d4a800b366c0188037000a010c003400d89362fa40064043819e02ec06385e50bba01cc00c837f0ab20daa01bd2f5006100166e085dd0062033c71185e50ac200146f98e552522010c0678e231caa4a442ee85e50ac219440c78e530cc238f466582c3029638244cd822f02e9001601b8031019e388c2ee85e50ac2194400280b3015208bc0ba8133000602ac0588df11a5a14d41c78dfa816302ac003838f1c9902ae5a08b8702962502054c5dd0bca158405480ab071e02c46f88de91bf60b0c2c186ce816717742f28561000619446a28dfd1b32393c1c782ab1cca14e45a08b8723a6052c1178175128100de01b8dc88087364c1558ba6806f00c40678e230bba17942b08005006e08bc02180ab1b6e02c6155812705863622055c0ab015f0b0c9a440a9800634bc16180b0808717742f285610006193c6a28dfd1b32393c8e982ab16862cec5a083a5016500de2ee85e50ac237446db864f07c605240ec8180800b00c40678e23019a03040c78135006e03d40028e0c806300c400181dd1a4d00c6018800303ba34d2018c079008600c40418265042e007c1098219045e35940bf80af041a077400180a91a750836076840101a50776018808304ca03d607a82168153000c6a283f71a5a017c05441498c9e0f8c1558d951a8e36441e381490a820b8462b418183022e1a0ecc5411c92355c1e38b630b4a2da20c0cba5074a2d82057c0310106099410b801f1aca08bc1098219008601e40bf818101d202ba0ebc2c10cba45f20c0c72324e6000c69d80a9026a053e076840301a503d607480f4826b17742f28561000634b46a28d39230a04d46a040438062020c13282170006053c05f804301ea349a021c031029e103c05f808304ca085c001804301ea34d20a7c2650b71010e03c80430d1200c40418265042608641178d6503fe49cc96e814f1c4602fc041826501ea085a0a7c003015234ea07ac01f015f005c03940a9800634b469e8d2b1a42097c01e83c701b6023e70980908087010c6d39353011d010e9a9818080634abc0219313015e02a46e082c3006237cc6c98e5505562d2433091751ca500c6161836101ea00c40eb8bed029e160c1558dfc83af0d8407a84db030d00c62068030830f126c99382ab1bf103d61618b3b1686126c2c1877b1cc102a605780432626177400185e50ac203d469a8e331bde38c46e8806301d215042c180a9030d03d62ee80430bca15840579313255e0b0c07a8df31b26395494882ab168103d6057804326264abc01b84db080603d20afc93505ba251a093c2ab1b2236640a783a681eb0b0c07a8bed1676160c0938dfc81eb0b0c05880f5026736dc093c2ab1b0503d62ee85e50ac2193c5a18b410b060e946fe8e4f01672cd429c83e107123992058c0031a5a34949a78d44815f010c98992af1c0638246f48d891c220aac055836122ea38349918661171902ae7088d150bca177431d8e070ac20fc45a08b8717562e94160849d092a19742bf857722f9010e95780030c9e09ac34480ab0086369c6d68d271b3e36846c08daf00c603a415580b1081e034c03f80af026502c66cf8d810556010c2c2857d1a1a18ec9a98dab1b6211a45c08b3916ea197c15f83b881574abc0558dc126a61a24161864d09e202c49228dc881632cec1e18df90556365a055c68904d6000c3278d2f1c0638246f48d8900c603a415580ab081e034c03f8853108e02be1f183a5106d02ae6c493531c0e3834234849b16e900360068e6081532ffc0a5899702ee01ca01bc2c3006e160c603866108d500de730849b001900c66e48dcf09363704006cbe91ba1002e2c18dd0800f000c69440059c2217942ee8e070ac20fc490540038156000c91b80030156002c042800502be00ac09383bc800b000c00280ab000e48f46d04007800e00146d18d9f03da002c8d48dab073e00c405880a9015e))) (q (q (ReplayFast.packedGroup 6 0x7b43324001a08e066c0a680dd0002091c79640018002418c8fd8001208e05343388f8519663f3c09d9079009e371c06e80030c6205bc32e82190436028c81d862d0cb216740e3462d860e18b415b4631809e03740cd8251013e08643184671826e4acc7e7414da08e066c03d86651e5a087406c814c8cb7012c8c642eb85d61b5a1b2c31b06c90f7e200813283ab0f7c051414d829a075201dcf2d030200ec7c24247843a196a01dc03b0119090e12386570485199601b8ea68cc71da428d465f869e16742ec836a8cbb066c32dc2510c61192e04f8123014e039c8dc43b18b1a0ec408d851f01fe17bc31482b88c770c1c1784639807a066431bc08d158a082a31ac2ad0c671bcc3734631a52a082a310c049231906160b181848c3b114424b84e28ba703e438681308b631b8c04642eba5760baa0c2c0f1024d03de0c280f683ab09440ea408f80ee023a2d7c63d0d19049e12d81268b5701ec65342f38c7a0bca2d3c5f92321163602a91a48b1703a490945898c864b322c3c0032309161602a81c48b0318f48ee457f8bf2462a038c05b00e115de31f858c8aab18fc2c5454b8c7e16222a1c63f0b0d129e32084a689471904251449f8c82127a28cc5f30a31146e2f9851a82a301e40a8409180ee0242105c07b0415054e03c815286cb01841b2408d80ee02321b1c06106c504b602e812c875701f41d5409380ee024a153c5f7054d0a962fb82a4855317dc15444458bea1112224c5f50891111e2fa8446888717d422142a38bee0a8a107c07b041d14fe2f8861c8a7718f433142c78c860b1a252c6410949128632084a08597190c16542c98c860b22298c5f10c4111062fa84408a5f18f4332451d8be6147228ac5f30a29145e2f985168a5b1e743c7452b8f3a1dd2294c79d0e89137e3ce86f6883b1eb420e44dd8f5a1ae21f8c79507e1135e3ca86c089ab1e9493043eb8f4a0faa267c7150e25133638a870089971c5437844c58e2a1b7a24ec7150da1126638a86ae892f1d8c3b044958ec61d4a248c7630e7911ae3b186bc88cf1e243bf44658f121dda231c7890e5d11663c4876a87eb1ee41fa44578f721dc222ac7a70e31114e3da864a88a31ecc325441d8f56192a20dc7b10c95104e3d7864a880b1e4c2e943f58f16174a007c681001d0fc633c800e87d719c400742e7858605fc12d82e685d7017c17543db80ce16c21ecc5f725a90f163208ca2878718f496b43bd8c2a47aa1ddc08323750ee62fc8638876f17e48c743b180aa46aa053c07f014d028e03f80a2875f17ec29543ad810a0eda1d4c0850775078603381e083bf019c0ef41e380ce078a10bc083042d084604182108427020c1094215810608521d3c5f90c610e8e2fe8452814301fc050409f80fe027a052c07f014904c6032813086d717ec29443698bf614c21b3c5fb0a590cd62fd852e864b17f422c43238bfa115218cc5fd08a10c562fe8456861b17e431942e58bf218da171c5f90c690566040815882bb02040ae42c181062eba15fc00325590a1603391628503000c6a2427f8006350213cc0031a7d09b60018d3884c7000c69b4261800634c212fc0031a5d094e0018d2c849f000c695422f80063492106c0031a4508260018d2083bb000c69341d9800634d20ebc0031a850006000906c83ab1b4c10541ad8b3a19620cec4ff06690556032921680034154000904e806b1e2436e400180020554823902d00ca00d40d68f84806b095403d819b0586083c36b87950d22017c75380dd03da00d403841778b420b341224001a0aa0554823904f02ee0004816418781de03e409381819e5a058c7c240018336000410e8f2c8003095479680d90002058c0c080491f09000603d82c3041e1b6c3ac8697024e0004046418182c23cb40b191a71f09049e03d817f0586049c0a84177808e019490d4155a0da4154823904f1f9e05548164157817a16ea0aac2ab0306066c03d82550586083c36a87a70e064bdc0a6c2fb02930acc83141358b420f82097c079025d03de09a86e5025a132435480f705d904d626384c525da0bb2099c06906d504be0ab8127841e2c2c35a40f78eb21c22055c3150caa0c32039c4c31505010e385872c800b00140398043016501ce326865101560c4c159404381ee02a4031865100e6486c05d804281ef03ec38691ee81eb00ac1af40b3800634ca055c005000e46bc054c04901021944475404382f2056a018c1bb22f500160028d9a801b09d439540059b82372400280071b1a00c46dc82c30086003492480bb017e136a006cdb9001a373a018c00504ea4b2401840438c9e01240238177009a07341f2894d12a20e944a44031800a010c13a803102fe363417192551b7202ac054869d0d3e1e9c3ca86b10daa1c8493c85b5008602ac29980b306ca3712059c3f307d63922057d2a7041d00c60028031000d02ae0308dc48087103c2aa40318ca2002c07482671b1a019c327828f2426092a005c04b235d00166cd80051b81002613885bc800b372400480cd018219343288005062600c4021818f0156084c00582331b6e343c6dd8dd11b0636d415581e726060a1424a849d0c7603d497040ab9b6e36e46e88d83055602ba021c0ab016500266e4800500624a4c0bf8079001236ec05580431b6e374426d805f0d92020c06884030426372c10c823301c2) (ReplayFast.packedGroup 6 0x110a157c0c3004a1cac33586dd0e0e0abc382870b021e203a385c66b021e20443f2882102961c2c095881c8e1702047e181d1077a209a382c0230026046c06180250e561f2c3e487c509161f4409584c9077a1f4c0e587d5037607447eb42af8046004c08d86dd0106020438287cb0f9a1f2414d82a50dce1bcc3e8829b055d1c163828835101e0a5c15286ef08d61c2c25788468e17059c0a588468e0f1c2438388350f96203c41e8297054a1bbc24884b90e022102384c7090222043c40a47098f92044c3e742af8c2604ac38482ae8e0f008c009811b0186009439580b7231a1b7438287c51ef239dc7b082ab03da3e041828f7c8e0b008c009811b0dba1c147b0812b10c91c16011801302361b7406180250e560a6c04180810e0e0a9437387050e1204ac155889d02963dca384cf6705863d7a383c081104220740a5812b1ebd1c1614d86f3253e0b240a5889d0e07184c8e64701885611dc22146f78972184c0958477022211bc8e184428de312cc20946e588861b8e15286e189961cfa36fc07f010205d236dc6db05563f0236ec0c1004604c236dc08120451b66041808120491b5606180b705211b4e009802503951b460df854a8d9f190c20e46cb80fe02048148f8102c63ca2364d1c50f791b1e34582ae8d7b132c35e468b8d161e8a362c633055d1b0e1d291308d83030c05b828e867f0cfc20946bf8c72110235ec7a30a7d1ae60b18f2e8d6b099c35a41b180a6028a0d7c1af036217ba35ac1a103bd1ac626c86af8176109a354c0ed084d1a9e8bc853e8d4713e428d400f8086003a350c2b305c51a7e02a812082a305f407981508d3b125c228469b866a16742cf80a68d2f08f4149c0e501450a3614980bd05191a4e8e087108d230b848b5917323ad1a3e04e81788d1b2cbc341c9bf0ad62c8a0a7c14f062d1a0639b867fa2e214ea0a7c14f09e519f627b85168cf710ac239844288af115c3b241258cd6196208fc125002a047a33cc34d064919de2f5836a882310442dd467381ce028a338c3a70bbe0eba31cc49108a118b625484e48b1716440c044d78e721d9c28a85cd0881129e26384a685970b5c16544c986a20c92251c66d09d511b614a82dd055d10661ab8334876311d41d8844287fb0d448d943ef8a0200ba1f4c4c109450ec624887a1239d0cfe39d844285db18048e742eb88320cfc174c4550e650b9e3cc91ce835b17ec0d6428b8a0213fc017417b896a05ea0a4c4ab029108fe3c182fe841f04540b5420b88ea05fa0dfc4670835063622985bf239d061e16f861a830b068c108418180fa01ec0aa417f85be473a0bdc07900ee05a20aac4f90aa9052621684a4825b09bc9194127802a071207bc65707c103c602980a081af1a6434a832907cd0356947871e812316841f2406d84d20a3a02fc0db007e0f340484001a09e0004823805f01aa03dc03780df00da035c83b8f2d20c640b412c819b01e2049c2eb8fce824f049c339906c824f09640cd82c305560baa078d02d07fa3e14078818d20d903c607882c3024e083c0b0810f0dae23b426b903b037e086404f8015235903de816805f208e000407b8ad71d4d03de0cd8ea720c6018c06a858b03020ec433b405f80be40b2057c0bb051d017e0c29047000202bc33c8001208e06140a4812d00be175c0c9405f82aa18b483682c304b2066c02f807b01ee3f3a096c001208e0614057814902f6063c096417b82aa04b2097c40309b104b67e7813b25e641e2057c2590336017c057812d017605ec0c8826900f6061c83192e3060a0a2a096c0af029204b40aa863904d209640cd805f00f6061c83192e3060a19c2096c149247202bc31c8d070336096403d805f25c648b4105821904d2487483140af8292175c0a4817f0c5a066c02f827b20da064c05784bd03360964161820f0db24bac36b86a720ee3f3c1f680f302760aac097812d05ce0bb4305843108da0c04267874882ff055431682590336017c03d906d058602bc0bf823f01ef03cc155812f01ee41ea0bfd06d0c5a066c02f8d07015d052602f819b04b205fc0a44187a0ee0fbc83d417fa0c60ff417d83050c5a41b416180af030e083c066818f0db24bac17484c907d216e40bf44c981e204bc264907a830f019405783e90262008c00a80ef030e049c072816101a60a1c04f43fd9f9e04dc7c2428ba45a0a2a0bfcfb71f763ee40bf83fd015d08fe80a83ef202d06167539047000240b40748621001609640cd823f001603a4031858b030206141d8867a847f00dc0c08f51047e429a33dcf55047e42c20c2c127030a03c411f8f04865f0cbc19685ee815f01ec12d82c3015d19e6831867384d20c1433941d5847a075233bcf8501e2049c83642eb85d6083a33ac42d093d19ce07682908ce348b4105821905191996014811a8cbb0c2432c41859e6606147c94637a3b60bf2145c637051506360c68269060a0bba31cc17d1f9d18de10c820a8c6312a4209462d82fe41b21d8c30504d20a420a7c2690322053a123c31b06c5090620681328003000482a423f843e18e2019c03301ae18da046c0eb231900068168001209d00ee120823f0cb1000e18386588003411c0cd82510002079c0f681ef000637246e38f2d1d4e40ec831907d043a0364025820b245a1a5c01d83b102c20e24046803f20e9053619381328007)) (q (ReplayFast.packedGroup 6 0x7f241bc4f90b22145a411c4fd075d1f163e28eca8abf1ba4154455b8abe177c2ad480fa056058c79547ff8c0214ea3fdc5a1013a0f9a3f6c31f07551fa63cc87af8dd20a8a33fc1bb07b1111673b8e6702c63a5200fc01f088a18bc2b8885500ce01948228fcb02561ff2222c01f09161fec3ff87af026e007c238867f082a01a4031801d00220e5c19b87ed088a04843d987e8888b10ac22288038e721d7427247ed803a004409087b30fd9139625884e48fff1ebc3fd8137003e11c433f841500d2018c44f848b072e222419b84b109ca476422447fb818e032c03284d91fa51fce25485ae8f5f032c063806309b23ab205cc59f0cb1007e33f841500d2018c1cd85730fe61ebc05c8011003e072c40781e920791fbe08984488f5f02e403187ef1df50326215844081731fcc05c867f082a01a403180c9073618a43f140c98cd60e9c3d78802817319fc20a806900c6004400f87fb073603242b981cb01721ffa3fdc82308f62062064c41500d2018c1cd857311ad02e60dd80b901920a4403280630ff63ad409d8fda8ff701a4032806303da3a1c3fd8eb8906b11847eb4827a11a07cc863482183ce07a476d48018e420a8a3ffc011003e072c40787ff100211ec3f6882303762332407c06720911ffe033806500c61ffa401c5731002004400f81cb00ce019423d88490fda208c466812b03763f5a400c011003e072c033806500c61fac40c88a303761ffe758813b1fad1ebe2b888030ff919fe3f7867f00ce0194008801f11621ffc400901921de1ebc0f881e922ba42ec2b981ca900320040328fd290171854403c571074d200e23d8849119e07443f648018cfe22c409d87ff80d201940318efb1d26118477b47fd914a20fc0e887ea8ff7118445847ef8196031c26c47e380ca1f8c83387e782763f2a3f2c0650fae1f8e0318ea08faf3dfc09b8fca8fa73ba480481371f6519fe06380cb09b21f5c03287e50cfe1f4c4268749114919fe06380cb09b21f5c3f2848b0fce018c03287ef1d26406c0f8862b018e032c26c87d7091611c43f587ed0fd219fc3f187a789621e9a3f7c62b018e032c26c87d70fca122c2388063003a00443f7867f024204ac7408889022620623f7c7e7026e007400887af024207c47df47e780ce0194031801d00223b247f9813702423e823f2c0cb019201a403385330b761f9487890e90a6a43ca3f2c7e522a214dc8a947e58a7215048af47d78c5e0e2c89947d5a252150489d467f80d2019c4248839107e217c42684b10c16157c27185a30cfe1d6a3e9c0cb019201a403386150f9716e42af47c785ba160417e87c1899e1f023e2c1e71dbd1ee6168868e8f6b1ba415247b380ce018c7c48f7903e239da3d8cfad1cfa07c47cd47af8fd604ac3f347ad83da07a484c47ab83da440a3d3c42b0f4a470c8df47a5822619ea3ced1db05fd17b62f585ed03651e5618c81208e5300640108027005a45a4191471b87560cf438d87288f2708c41474157817e055a3c8c1ab0e551e3e19985ee8f170d7402a83348f1308fc298478785a22f840ba47518c0a181c5be446788ce1d42285c5f30dce132c1fa87a30a16186a3c2c785021e044c4b747859256044457c47839f223e542308f628e971e643b3851482d31d2c0b4477f8cda46721efc39907be0e723bdc48b0df11dde2e782a68eeb13e428a47718b861714372476b9ba209dc2da47638cae05d40b9804f01451d1627e874487ab166c045841b08c60f523b0c2d10b420274124475f868a0d5401740f5802a03d23acc2dd05fd1d5e02980a68e2b10a48be46f78bee1c522dbc0c3004a1cac15780c5010a020c2db88590fee237c47381d1218643542c190dc8d971854111c66b061900060008876823b1cdc3a0846e80030abc36e8859000219b438682230d961ff408e82e30eae200a08ec7c7010a008c0098081091204743fd842b022204ac37b8f5f1eda126c3ff4757818a030c0608615100216f417c880b0b4a0b8488e46cb855e1c3436e86cb0fa21f5c101808302563fda365c2af018a030404086cb0296136c81a8757040622b426388ee8eaf020c04090328d970abc36e86cb0eae080c46046cb85a61cf438686ca8eaf030c060808305f243ea3a9c4b902221c02111c22311e91d162b7836a89a7089479f4001844623d438687530fa200043a982af018a0304040889d09a61d12000c753055e1d5c3ac889d0e7a021404080830002126c04090268eb322743fe80830102080c3e8814b20651d5e167866b055e030c06080b705f20a3c18747538ea60abc42c86dd018a030426987488ea71d4c45e84c311951d4e25f84c711a91b2e011801302361b2a3a4c12b20111d160a590348e7b030c399c0250e551a7634e84e48447216436e82af100e1c343ee88c50be2030c03f8083004a0204257814b0536190c8198f151f8a088c22984cd05920aac39590308e6310842794405880a1244220472f896e05fa396c1bd07b108a613d82288e4f0a9436dc4cb0f46473a365c6d90d960b0c36d4725890e0c62391c5170e431164376471d852a043c1524719852a0a92179c5f105c20bca36dc0810db61b2a38ad19907b11c4e3cc86e907b11c4627c8516855f0abc15c46d981061b6438881631ef51c4603f80831e450abe157870d859e1b7a385c3a5093d1c1e2408705885a) (q (ReplayFast.packedGroup 6 0x316e62d85930b2a29e262dcaaf0b36316a6aac56d05c9354e2ca8a5a977710a42e88bba8897178422583a69a9f06dc15148a3898e228a6a5c42906312d6e2ce8b5a97772eec18a4bed88622fb2668c63d0c8233426a4c10b02e5351e0db878e9a8b181c62b46bf8c821afa1e9c08b07a5200e23988029a87130c8f34c5998b2166c55647438dd21d0a294c5290e9d35066788599155934fe4f187afa2f61e642e787ae9a7b17144004a2b945614c269dc7210cf9059e25a81669a7310c424f49ab837a06ec4d54d37821e2cd269ac1bd037626ca699c4c709823272698c2950e4d34be2f8817e995b180c3028cac830f17c40c34d2da2f2186a695c10b0e31286e0db8a1a9a531c8c1544aef89762422494cd2915de12ec4944d29896612d44904d258bee10724b6cd25095212bc4b64d2598e612d44b546878d0e14fa353c5910d4e1dd2685cd0b2422349250cc4ab1431269e0de81bb134d349e25c8d2694330cec50c4bff97fe186a624c4ab096e3122690c4cb1a41349e25584b1130934962d286090a751afe21686be85cf0a543c682e689af0cec26b4d23837245ea690c5c50545347e0898b54940f06dc5034d1d8dc611224dac1bb136931e6261853a87df0a5430883f486b70da41d7835b07dd26a60dd89a8971b2e3463c4d1b8e420aa268cc94704552cee2158b3b0e311afe2fa86be9a2f17d468984509a2b06f43f4c7e922d5344e24888a69a231b8c4534d0f82561cfc24c813e8f1f0a54151433186621e3a42ac85508a5343623a847f1931342e27d85a50a85341e26582a6986f11fc4b0c11516a9256e4b08c3712b612cc4b64c37896a12ec61b4961896e12c425c8960999701440504cc78eda1dbc265849119620a9a5aac77116a932ce23f863f0bea05fa59ac2dd166932c62e884468a0f039c05043338666141a653d1e50c35328e0dd867c992f1bbc265849108a617242234c578bee05fa401c4c3100608aa617c393009a0e6a60dc42d1665301e3b485168fd30a543f441078662041c8cd869487af0f5c1ff831908661a525ffc7990dfe45825f8d1a1054a0a5459f4bed898e127a5f5c69507fe0f9a17bc0cf05ed2fa63ae91e697cf0b340924be18be217cc5924bdb85aa25025e9c2dd12812f3647b8bc991a2130c45847f58c0a1fd25e3c0290056085c068869496d303340678b68978700ac00c81209777042c1524baf852a0a9a5d2c11305492e762fc86690cb12e3623c8c688c3f044c30f41558b220552519c56b146514be30682dd0a5d2cce31f84fb0c061e345994b898856324a5c3c4910ed92da610b802d0d2923f647e87bc96b70d3c3a24b55a39e2d363cc88cf8dd21ce44674b438ba2110a372c4710dc92cee3708442966b1bac38c48ef8c7a23ba599c7990a7d2cb62b684fd16152c86473844290db15b44364b158c72111a585c6150aad2b1637382a2952716946714a618b4a31fa523c4c109863192517c5a5165128ae2af8798943310b40a491cb0881284e27c80318ad600c21d8c42b07611d6e8e4875a93bf00640e545d58baa1962092c5f9024926be27d85a50aed266e16b8be2932f15c42ac495f8842123427543b1822a0ec24a8c34f06690ec630283b0907b20f48b549478e7e132c38c4941847e45aa48cc35b1217070c19a48ff9f5e3ed43308fb291fb1e6c4f148ef883a1e644f143bb8a720eea476c7990c3523ae22488e78dc20aa2471c38b06ea156a46bc1a30395235659485a51661233e22185d105491aee3cd86ba919b18f4300817e91970b7c29848c78c02181c56448ad8c7a18fc59647f588f205fa3d2cb230b222caa1eac4bb07a91e2624287888d231834348464b809e192a3a5c5650e951ac620186b08e0f12c43d245ab89561c1a253c431094d0fa625483e884b7096c2d546a38316056233dc5910d4515fe16e8580845712c433d41d581ce07520c0c6690afd057603c807d1b5a46a46d5807b1b4236346cf93351b6617942ee818082b70574015815b019e1a540c480048043031c031806904da032c01084db04fd06fe32988ac806b239401a882c830315042b088dc806b17dc0c0863f0b1e201420d807700f600d411581b70fe9060631f858f0b3e23640df8180918b199c8b748bd82160aa2456c48709d5118e0d0872a87a7106c23183d2914f044c38048a58ca60c642f082e29147182c29d488584ce078a413c5670372166439ac1fd0cfa1d9c366471f805200540e5440b83420782052c0e70149002620580088b6b12ac2da46b98d7233c42cb8c588d73164c2c88c528b6b12e425b895e8b671ae481745058a0a00ba1ddc60123e614ea0d4c1a90775115641381ed1109105e20b8455122206ec48c4455836e06e4495441791fa242c0de88fe85d316cc06885b481b70f3401f80db07da0c6c17482470e3e49dc22a8735067a120420b42e9879a00fc06d847708f60cf41748416913f165c28a474b8c0613dc3a5853e913b12ac2168440913314ec8b991ce910b07a484d486f86d6161e2f58314804312f406580c700ca018c010801d045e1a548f784690b0e2262436c4fd06d521a63cf85308cbb0c2c32e48678406459242ac4cb0551214e30291ce909314fc8f282a4908f096494042ef85de3bba420c6bd0e311c1625587048db71b6c8d0483d8f321ba438c483985520744056c6ed015a) (ReplayFast.packedGroup 6 0x3786259841c83a7074c2a3484390fa0b7441f47e5a23a150488a47499bc2032c06384d9179a23443f288b10c3238540328749108538568b787a1092e18b26f0c7e5090a23423a4c2b90e9134ae08a8718864734ac19142c9852e0b226d1c4851c0d20ce14d82ac877715041dd47e591a21f946d188308ff3007c26188328fcb385447888d1003a004400f87f90c5604843f247f99c3a1854033801d00221fe444487fd024212040898f9e8ff3019c03284c31c3e378447091ed0ff13856468806900ce0194478801f0c2a387424588b10986387c47087f903a238547f84e1f80d2019c261846908be23843fc81d121cd23ee47d84c3116d387641f84c310bd1da63b4889e9c3704dc7574e198dd2190c14b8bbb07e9385e76185411dc9385622e8fec9c271e6439c80c89c23167c2c383349c1f027404845438b22150a6ddc5911b75349e33684f092db349c4b649198b4224623bac5910ee910662ce84189be7167c6f94be18bee2f82706c4ad08251b8e45382970dc5382e24384ee847f08fc29f4e07821e1c9a349c69313b13816681859318bd380e7d88ee7026e401a700c4c10b010f9603f808507c904262f085e3021137fe07180a29bfb13fc1a5836a8d7f12ac35f4dfb859e05e26fcc5931bef12cc3fa4df5886a47ba6f9c50103820eba61ac17902ea03ec34f49e993d230d26f8c4c30c3935be25e84ee953f35bc54f47d78fae3a826f7c34b08660c526f6c661214537ae32a817889a743d426990929bd3444c89186612249379e6f390f71e8e087c84e4de79bce086c1128f409bcf3cd410e90949bc70b7416b8a4e8427099410941278052049a010c02102ea05e40408c0d01f626b402b8005065200ba65fc3a909fe0ca419a4c959f0e3f44633c1371d5509be1378216981b00b401491ef2432033c5dcc69500092d666998c95098632fa375c6eb054527e6773910503da435a4f4cc0d05aa2eda4ecc2d705fd18ce88b91350cc244da236c78f0c6611b2363c6010d8e0bb23dec7bd16b1275e4eb89e905aa27e24e3c9d92602271a3d6cbb91d6e1eb48444c1b8be2306a599c5f116652ee66f18bb8978b2f1486581f91d912f160f781f11db9276616e82e113b12266300889896b32f141708b58948f291c6334de383e6079c7614de1912a11cc45c4ddd9dd6376688481ed21b531ce8b4802f022e0e8a633cc67098e31ca5dcd0c50f5a3b525a5c05702412d1e5dc82e116951ef616e82d7168d137e26f87bc81fb03f407f85ee9b2318046c848038226200a47ec8fd218a07c476a47138e26278a656c53f13c632b247ec1ef03f23b0a397c5f108ea1cba3ffc8fd0ffd0ece6ec83b29a5306f46944dd988ea324a6e9c40d07350f8e2418dd2876711f463240d787c6035c1d991929baf15ac4d84dd1890637426e9c47d18d9374623e8c6e8a53184c21883a5095a131c6e48529093d30be1cd8c2f231913b61a684210df210cc279865307c2464c2764d3f837a34fa2aac1ff073e15522a1c4f90a8537262638dc8971310b45c44dcf8256401a6e5cc77095a30f26e4c431237926a60de89a88d4319a424686a09b8f2acc0de8b2e9b23182c3068b7e900f1854334848d100d1cc6334848d0e6123362f88d45119a2e8a6afc2951abe35123fac5f10fe9357e23883a30216358a69ecd3d0a2d14162818504880b181c2024d4b866e352a3a3c347062911be305812b0afe1d1c2374aaf9abe0f12434c4f90b222aba400c8690a2d19ee400867a9a470cdc19247118b221c42557c56b1a4514b614a860d0a591cee39d8d90939716642c88aae90d31164434450b8ad6272a202c5f3052a0fd4202850b0f2e0a8c289861a85cf181c1734d49828e3522388c61b22f21c426e2c6e1088d128625086e68e870a943a1846e828307a40a04dc3997a12ac63d4a93952633aa5d2c295174926d60de89b49b8312fc65b49b5936a29326a0cd410b2a16445524073898201ca6dfc57f23aa1e3a6ddc4f90a9536e62548cc28e4306ec3904d95896236526dbcbbb0f191c863c787210e212a56320863f152936d60de88010e21209e0e888269b670bfc349c693054936c637486aa9b5f07442a3446788ce150a6d6c1bd152d0cbe19781329b572e1c28e46e382261b8a6d4c17302ea013c09048eb822623aa2d5c2950b550476215811c9b4f04148d64da58a5245826d1cb19003d368620486989b3f0ffc34c44a1a39212826c0c0171b01366e21884bf237d16ae08986e30b55365e5c58a97052a365a6ccc75f06d5365e6a78a169b2b12a463b4d118226344229dc41d0f7614ea6c9c63f0839364608985aa9b1f0a546b1419983320fc436b8c5c9b17194c1b44d1f8906347a6c4c4fd06cd082e302820a96c718fc6a24a5394a6166c2c98a5894a72d8c2ca8a529b0f46d48e74cd1885a45da2e2c63f19a105fe0c684cb0546172c2e2817e9b0b320c2ca8a809b070a5430382ac9b0300a40904d7f89861e9a6bdc601195935e626184c1192535de18c86530ced2c666bb8b19097e2c426bbc4c309822c0a6bac485163935c64df85691651232e2f888ca9adf11ec5464d6d96f62d741d28b749acb41cc270906e9ac717dc8e84d5f828e05ca667c6410c7e333a0c6c7a303192fae5f583e49abb18143038b769ab734142ca8ab498b331642c9859514ed355e68185951565)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c3e486d9058a3dc2177c81110ca345c4314291902621fc43d86e310c1059e03f80810026008c09081710e12081c15286ef0dd211ac387825b02ce21ac44786e31141096e3e887cf0dc61f320b3c0850db2059c7c282ff0afa0b0c439420780fe02040b880850f9220a4102c6d90afa3e120cdc07f0102004c011812102e21c246b1881d104a205411585f50c7105f639e89968187031406185b882a70004062802711ea201c09940f38b42460a060c61302561b1200dc2970d250006000801b11e902de78f902102c63dda00dc01b01e60aca00dc01b0182031405b80c30e6603cc2b180c3016e0a443a487f681e7158c15786cb0b6d02d60f881f903ee421a044c1631e4100062b187cb0b6e1b540004075901e3e0a000c0010186030417c404385de010c734821b1cdd010e10e821f1d6900060cd808500fe01d404180810002126c2de87c310ba23a444186dd10f2096c16a8e971da239c47788ed71d1e0814101820701b20fcc18f817d01e6010c05a9223074a492c04481528b7b066c24d884711be030c06285bd004a077c3f88e2e908f031406185b91659096e04180811da6096c74c47f18a72211a000c07f010600042cf82cd04911f2e05b801b0182031406187330b72156a0cdc19b093702dc009918c8337126c0cd80c10046004c01288470a72213c09887f103961f2c09581eb1d0d16be17085ae908f030c06285bb018600940ef8ecd0a6a237a3e5c5391151126e47a85630c2a0314061873d0f950bbe7368eb3044a3b3a0cdc8db033623d212dc2c31ddd066e0408e9901063b4c0428ef3018a030c06085630c2a066c18686690b72136477c849b1181066e29982af018600943958ec50026389c0418ed303d6066c94288468337020c769819b01023a6403f8e730186030410f825b05dd236e71488db0ace1fda460c583118138be77c85371d8938a63f880c3002600940ef8ec503d6389e0e58eb886b716741ad40ad815a0a9a712c48b0cf1388e2ce836a8b0f0d5c2c384189c4318fc2c984bb08391c862c887209a5b34b43ba4bf38ad62fca70fc77b069a10cc5f5490b8b3e0d744854e1d81ca028270ac50103821062522c59f06ae02743fd8e0f07ae2fac1c58dfc9437165c3d746bd8c0e1af43c749bd937a2c6c0dc8a44935726ac50d8a989c27490450645cf8b9e0a8a69fc5991a7d373638b834087bb489c38b40f187320e6c6e683dd01e108fe303823e9bff0b84049497592ea044c49847f98ff2337a6ecc56b1949373607380e3073536ce0dd87129b5f18446d74d658972358a6b0c5fd230534fe0de87ae9a7b013c053472da3821cb25f9c1bb0f5d2f362cf83ae90670d5c18c468b85c2181c2b487c50d16278a3e2c1d11065096612c87c51d79096612c81ed03d2427a12cd09103e6433206ec0dd1799094612e825904a2433a5e6c0e11d512f0632b817496ab18042cc8d3e96a7181425f91b6964b011c6ff4a3d80a219ca4d2ca63147a06ec4d24a5780ae0c62163c2e105360b1a51dc4310e1523864708f26945b16741b449c198562f041708b5284e309c410b47c18f8242b488481e721b51f063e081f503d643123e0d09903de42223acc7c10eb126ce2fa84b90839266e3348489074d263e60b899b196d242648490eb229a15048ac49099212439429a90ec921314e429b914e91c3058c81345658aca238451a48fb944e27040de89b291e306dc0dc8b248acb23c42b28a2491ef23dc56081b714ad23de0dd81b9147515962b28a2c91e315a42b58cee91c333dc2b38cfe8e671ccc06948d183da3cf245cc0fd023522de1678174842306bc108449b9dee126c77941dd82b60772458ca49234229a244cc18f255d225624384f291130e0c279487d8cd213ca42fcd6520e1216e49f890903a2263a231c463009602f48c648518c2a21360f180cd255d101e02481208657101c1958132909707dc73d484384d64ac48c3483f84ea078a3dac1130f6920c624184b91a5d1ebe3d785c11a791ebe3d7853e9057045425c8b548c5b12fc31646678cce214a173c5f705cd206608583a28ffb3fe410f8f0e8ff32fcc1708b8e8fd745a418c47b388ea384c176474980d623f46ec446d8c1a11b2364c5410a6e44aa352ca310757164c4ff40938c1a1b242c04043863e0fcc030807d02fa1a946e6804325064a3c1d58c5d0296024a370c1ab03c114f6099802d03c10eee1fc824680d34684033c6e10455007e00f882a80630d442cf8744803f1d2447b801f116200c4660801e8063032c06384d900ca00c40958bcd201100c623888d10196031c26c885f0c0a01a403384c3113244a486c85a3077621342b084fd09ea214442585910062275200fc8f7003e22dc29e801d0022122c090453d803e22dc40c88f70a7a044c24588888a7b007c45b881911721d24033853d0f663e7411185710ff91ece00f88f7116e18bc3d987ea8a7b20fc14a887d108636ca00fc8d1003e1fe4418401f91e223dc3a488d100d2019c03285f710b6184c14a812b11f6007c261848b112a10ac08987071ed235847b58f650e6e18bc1fa84f50a7a157447048fb90b604ac06580c709b2234403288fb0572402242dc85b11a2387400f48f191ee234400e8011024223c424588fa91e3007c4784bc98c161b241e148f791ee032c06384d9179222c4840847b11a1) (ReplayFast.packedGroup 6 0x2cbc00d8d08977b336c6528a93898633e24aac13b209124de5498ce681ab2ef44b384b5189d017e12380d500bd057e0af893712a9146627b81bb0a312c1658f84c71609270e83f84e1210526d64da89c3037206ec52646c9a27a1b2486d4c9794820a9246dc8db1a1131e622e845f201d10260c5840923de00ac34a4c71813a16845f549cb93962a9c2ca8cf298cf06ec33f85671a75309e21a811a8a33159c28c4833906617ac20c45998b320bfa609c38f07cd300e303884897fb329c8d048238ade208a5eccc830b2630f25e5c4fb1b5d255e4ab810f15cd2c062c98af08b7b16f44bb810f16012efe6028593179d2eae5e7859717f12bfe3a8884892b337cc6cc42ef86ee0bba250c14b094246820afc15f126f2eac4ac82e1126d25d64ba8111021e2bfa5dec4b3097626425d5c2d705aa25125d1cf891cee07e47be40d99f12386c7ea408f81b2023a5a8c38d07cd254e5eb8953022a2b625a0cd050b2233e259fcb9f0b222eb24b0c09b02351ef64ca8b2318fa258467b47b18f621ef23f0c1030fc10f0e17083c2967b36443098bb6965b2d6466b44d78b2e135a468c60911a129ce3058c78947712b451d47ed8ad636ca276c48709d914b631e852c841f12e410743f387e61fb252fc66d09dd091e1f6824694a301fc5e543bb88ba0eea4afc66912bd082e2fa820a82ff17dc0bf418d8be20632520c5f5192d00863288020941b182c6e449e98b2a36d2296c5f70a59270609c8c66937312e461b499780aa477a4b8c4f30ca60f822d8c0d90b6113ae244866909d5141608c81170a0924b62ce8421069e0f8248ac27303c5138e271849f082a0e7c1f048fd85aa04123e2c6110f891ad60ef86b50a020eba2d7c4c30b5d214e09588fc825304a44294911873a05341cd48fd85c20a6c5e444e589021392082c29b0e0503e607c81050745053e33682cf029e2052477c5a11ac1135e25b84d691d317c447748e1866e1d1205cc5fb0171237e23e8dce918b12e408888c50409236e67f85a51a05234627d85a50a8d23060db81b9164521ee2418c708db321ec36c8f0a916b04ac158413f825604fa454cd1b0cf922860878d8e867f17d419f4599a3b60ab228bc607074317c41d0405d8376017220dc64305361e3202ec5f70836114c22c84cb00b9050e2cc81bd0ece1ba402ec5cf0a2d016e02e805b0285227e0898a7c911f06ac1504883890e04822a6c54d107d21fe1a78a2c90f7021c36c8fd9044a3fd243cc087043a134a349c6930222043c57d46af819e1aba43bc36b09fe2faa283c04f0a0d21ce02780a0827f043c09f8db10e3121ae5ac8cec830f11fc0c3486590ca21ac74f81e9208521ae0f981e71d39219681c8e9b03da40da0e4c029002a07223bbc28b06cd15f63b386e90eee145a24dc865093615f2432d0411d5e07a482648638676227a2e3c5c722f5170e2e185bf09720cfa430c02b0032046a42ec85d0222044c497485d92e6043c57e485990b225ac0878af690b3044408989268f9f1f3c7a48f3704363d0a427c99f021e2cba423c42107cd20be65e8d7919a920a667184c11a0120960c591ee903b380c40e8f69027a3a3240ec13b027239fa40ac66d059e0c42409c2951c0d20462cf8334901f17841fe47f7972a326c67585ff08fa0bb43cb87411b9232f2363c2e1053604ac23e86c68feb080c16347f18ad62832220c42b067612dc22047e7852a1ed43cc916e8fbb064426c47d1859e0c4a3e7c7cf21f2087c84f47cf844a087484b4071807201c23e6cd8d190a092a3e5c04d23190d961f6836484d703b413592b481bf06bc10b407181be01c23e4c8e11efd1f0e4e08c0305aa2eaa3decba3184e0b545fe47b18f622d441708bbe8f630b7416b8b3e8eb3270416e82d716811d263a48a5114be0b8453947499bc6297416a8a6a8e7b419c3f38ea08e671ef44f4472fa2d62e8a384cb4f05c22ef236ec13b027a3d8236cc6d9043e086c78646d99e0e08747ed46d58daa245408989108dab043c0888a408d9701641af4123809e048a362c6c5215a436c0f48eea8d8b1b140f881eb1d6d1b1684481f71d851a4e4b88113125919de33b86931cde07bc735469383e207e479d46779e92234473a463991fa37722dec113022224ca2bed03703e23a6a24dc1f703d63a7212cc2d705ba2cf2011c7b100463a0c0f68fa28047008c0f78e7a816b09642be80b5093609642be80b51d6916de5b98bd905aa304a2d9c9b9134e27ca2bec25903ea07dc0f58ec0893707bc758446b859e047a233c1151962358a177c36d06d50b16286917c85231814397425b836a2152103c4b30c7e1fd2102c42b08ea110a0cdc1151ac90006000882e81031674040417da2d6471c8b241678b663e1a0a9c3510cee1c92040c35707c90006000816702fa01fc040810b02e2054a0bec00102fa132c3d1916b10b105f68d0887682cf11f445a4153821e1f72062c4870991009e3ac857e80270e942c98467093d000647a8001018a009c0098132818701fc04186530caa092a011c1f103f23e6a009c56300260abc36540138c2a008c0098153077a122c32a80c30dbe046c1d185eb02f9054e0a9807f0046004c040812102e225b403f80810026008c09081710e120214148819b02ce081c14b825b040a21ca0cdc0130046048403f808102e21c246b3819b05de)) (q (ReplayFast.packedGroup 6 0x3b0e66d8ca51646265409f8b9e9d833b044c884af19793b0623c84b513013af62548eb7896a26224dcc48519cd25b62428cda8fe32d6c1d847bd92da1fc43de8ae11a5e181c2858ac7172a26e44a14eb58c0a181c5bc4ae18c7e2eb46418ae1165539762b48ba68b6f2f5c2db82d7168d325e6228593195d2dbe2b58a1e95df16d45b78aee98eb37cc27e859f0e560bbc2ad4961869a168437c8679086610d44b08bea98930a545a24c3981aa34ba5b7c47d188a2c3468f8c6e95df1d4435c8a331a5d1ef630c87a50f7a144628885910fd22eb2566cd2b172928161958e5c80bf41a48328f2720be418402f8fca8f870d341f347598eb21f0a433cb2b15be2b345218867157502267bc80892045258e6248c39095a31d21aec96306b91c2e216870a86bb28144b741c586ba07124fdcb9108fe2dba49cc939096a12ec5af490395de27ec25a890292c712e425b896287ab0cec1ea4bb188fa2f7249cc939096624fa5b6c63d0c7e2ec23abc295022a0cec64b40a5814a1d5a519c63d0c7e28cc729450b8a162db2516c3571459347625c81151a3910ee21d883c9d6716848f44eb19d62259c25689889d6312ec2578c4a9d5f37dc5be4ead8ea234ba754c5c518b22b645e784b31a893a9e5958a4915b21fd45984ea599ce30845ca8a9d02fa2fd2698c11f1e052b863038d451a6218fc08a899c82fb080c0be47278c0e0a5408984830e4d10ee21d82e695bb2b842598adc9d3f0b4405c4c3781f62f021a4c3491c450ec66b88c370ad232a463f83b1133133ce505856918fd16d62da8cf29d372c045954e9980a201540bc4e6793da15a47334e979d2a15a43524e9599fa164c62a4e9386ae388a6e4c1b51ce528b62b1859d10de28b408b8dc89d1f19b48c04e8d95e22cac1d28b169cf713cc212862093eb12dc62549ef81fe2d2a4f6ca0b08ea283a4f5c9f513d627b414889ee9ceb287c50589b9121939ce1b385eb063130de7398c3692b3167c4ac4c37986e282a739ce710ad231fc2588ce29ce3287c2588a0a9cdf459c4d84e6b99fa16545554c37943e26fc61b890c9a0b02f40688426860734142c98c6080070c0c001435d802a0d747358dc98ac637f42fd800106d617ac2f285df1b9139b605f89109cd700042b18369075e0d7414542918c7e0a42734c47d090631a23abc757164a0e72733c48308fa31aa730c343158937862598d2e9a1b165c6f04b8d8986361a502c4bb187128061a9839d00920c923f8c7f1140215ac5c64a01940211e450247f19a1a11d423f87f09cbb00dc1cb4e5b848a32c41244a5794ae0e8a68fc4b71a3d37264cb831490f7372443d4e598972347a2e1c1110b85395e242847d1935128621884af09410ec625c83b09cab10cc1204e538c7a18fc67a4dc5895610b46e291a09ca30b44727c09d02e92f260958bc88fe713043f94e4d8256131c0494e4b8cda1f42724c1151091053e386814f14bd12962fe918082d305a4252413f88f604fa723ce9b207a04ec7e3406d80da0c424f4c29713d10f1e7238e49078e0f047a74e49a23e0f347a84e479ea644bc1e591209c8b3fec7ee81f31d19390e33984f29c830ae47194e3f8e3238f608587b89c770cdc701cbbb05cd1d0e30987428f3b0b543ce810496a712a45a9444185a211026ccc10102e503f60c481728023004407e4c73802236624cbc011132d256600889588a0b0044282414f8022053a3bbc0110eed2e1e008925a84d70044135428b80220a2a3f5c0110fd52b160088c7286b700441ad475f80221d7a37dc0110df5034e00880d2805f004401748ed802245a2473c8e7114d218e2d08be689af135c47647e3837613dc14a83ef158911062d0809d04950d1e4318b870881048e008807f024600bc8b480cb868e0c6202fc46900bd031e076934c803f118475240118fc6007c0088a5f0196031c26d47e39c061f8a19ec31b067938e614a810b109138de215833e9c6b449c86b8541226d38ce33682cf062d38c685d8efb03d243ba3f1c7e3003d389e2fd859f0efd1f8e15c87e3090e389a717c38b1a4d38a608587d68e8704ac14a87429c1b04446f3c1d11ef11b660f48fe88087010c6f3813b0db1266e4cd84890bc20e8a008c2b3002134ee2cf8d6098070a546884769a292438c29c91448ccf190470641299a76404a090c4790251032614a8c0280cb0b4404e85a10499018e23a86670972032200ec59709ee1da2008c06500c6007400881210fc6121c00f4e2780ca018c00e8011024304843eb4e1b8c2a0b8a701c48d003d378e85290890a8242ba064c475019137760f98ec69b1734ec80849d18c06181c4e8497b898e13040a5897a957f0a6c14b8abe90df16741ab886e962b0d3c7114a4194820a942e585d1162935de2b98351091635dc1d34b198ae6362c2b983a70bbe0d9a1fec5e109160ff207ec5fd01fa113c4cb4b138a0206841d749bd935626f24c9c98512f6131c4c94b0596322c145894dcf84363cc26e6c07700fa3c626e4c475191136d655a827d186528661d28a189b6709f45594cf399e625ca6d8c487064936668b483149acf26446bc89a09acb118422f910c9a7734ec234845f227d34ee8a08461228d135626a8dcc9a2f11748014cf38b6a12ec61e4cd7933a164c4b3432986520d3c1d64cb180a2072a577c4b315dd006e4278c091862) (ReplayFast.packedGroup 6 0x1ba43b3863f09f238ec3ba409b9a461dd202bc0190136015c5f5468384e2156a1afc05706bd10e62f884f90d4e10e41fa45c392d212bc6324569895212d44c34511895e145a286c8cb074212146ae450b9bf603ec45b41c5838a2c8a1e9cb9f041632921d8c48705cf0ae40a7420b890e03e446f41bf8be2170c418418d8ca619541224153895627d2031c1530416018c5ca8bad167e121431f87511a5e12a45c540638416054c0318e57031a1e9435c8d411c7a20f20c6c5c5037e06341a6860702a6395c8e787990dd2082c69786830fd22eec173850d1b72336a0c6c5c502a6181c72b8d2f0416063425983b0831b082c0a9818c8417054c03181bf145a082c5ca8bad16ca2df431f8df88417018c0df835102a6395c516856304162cac58e8b0d15e218fc5808df6841720f43f4810b036a0c542f58366840f2cac58e8b0d040e2bc20a9c1bf0ac613b43a8815304160f4c5d68b650c7e2bbc69784ad17150f4e0df848702a603e430c82df0572237a0a9c619037e13b4243856306a2054c39280f90572163c21985c507520f4c5d68b6515de1b0c5c543d391be31146498b0d095a0f4a202c5f122d61c9c3cc8b2b0f4a364a148c29115cd0c0e472858b11b10a4e46a8b2a85231f9c60b41bf8c320a440df8b8d0e4e1a3211cc23905250a463a8830316b637448e787990f2e1ba4379829116e2282c6378afd0f1e04ac14a81eb05610a46148872707ab347c5b2429196562c34580829115e10c0e67983030e4e35c21d8c9ff0ad6314a16fcdd9141d0b162578b8a8417121c2c786b908420d3416f839281f303e48d6420589062dc20dfcc7d0ad6282a0c6cb6f19b5018e0df8d71037e063403186190ac61a3427e82050bf6121c06291f1101e280445c4205837e18643468b5b07aa2cac57e8b5b160218fc10541bf837e158c102818d00c63ac4243834d072646a44b841bf831a081424380630c32158c162856502a603141a881bf10c209041c942c5831a1d442b18205090e018c50085c507622e3416286b912c235021d8c4870bfa031427e91f1101e22e216fd1a907c10b164508d2e840b0814679856906060454733883c840b0b145ad85b5076208144b987e7130108161628b5b076208146418bd90c7e21746c74205858a186415c83b1052a047c42e8d2b1ae61bbc248820505bd0ec65b88e5912850b7e0cd8b5b192d0b161628b8d052a19243238c750ad6243425c8a0a858b2e3416f856b1462282c31f84f9058a283a16fcc7d132a045469586ef0922081465242c588ea10ac20241c5973e31f43f38ca4831b018c2f882c5031a0ec428581c5165618fc58082df158e35d48b541c580c60b140c683b1038a142e1a8856316b616748dc8a0507cd0716162818d07620d440e28e970ac6142c2e283d28a170c0c0e2c2c5031a0ec40188c5906a2158c6c481b5038a05fa1d8c2c5031a1fc41d88b1d058a2cac5808ac70c0e32cc57e43b1858a06343f883b088cf2e5423f8b70876345b41d882c5031a17c43a884670fd2473c0da87991046163c570841c88cf2dc44a18b65175a2df408a85930c7e38da162cec10ea23af42338b1d102626420c6c6190d1a3b2c7618511171a35140c6863f0996096e38e899c838b0d442e283d31d91018e162825b069e158c711850110fe167403181c5058a096c21087f084b73ac412d43d587aa248c25b892087ab12e425d8aea87a717c438a425b858a0f542e2806318b210542f8825b14922bc44978e8d07a5096e2e283510ac6142c2e283510be2158c24380c51ce6042c12d450b8be2142c38ac4531a8a0a5426584711b920a8a1eac0630b8a31642f8845107aa1c5457e820b84162c3238acc590be2171422984cb1a8a1c544b9847513011c566958a811a8e27b21eac491158e2dc44a18115040a2df2162c61907aa1c541ea80631466350420a8421069a0b142338ec31d823af458e8d151d7a2a72233cebd17290b163a885f10a160b145988b1d161a35d46f842c58be2114c2658467052a1e3c5dd82c48a1717c45ca8bb516fa3b246f8446792da23321eaca3300c6350420a83d508421ef21eac5b50be20f542338a4915e22c8c3d98afc88cf17c422984cb08a2124414a878f18ea06f4289891b08ce2a021eacb9f0be2296c285894307aa2d923d9c3d5125d018e4ad886f0ac6167c0a984210ea23ac40314569921a15a44cc43039cba2752031c3030f662c3457e892f1ae2238403147b38b8a357c4b98981134224343d98569066e1d144cc4d5f8be234bc22884531cce1244265874510460cdc0da84670f1e2dc2181c6491d2e2f641818745066e1ecc64b4c7598fa066c4ca495b90de256c21086190e2b1a343a88a330d722e3438a8c53132a31d425d88a08e2b0a542f8856b146224344ff84f909761c5263acc53119a30e625d8994971b2e7c2b589d496c711f458648a188fa22844c047158e2a357a577c47d16f9256e437842115dd21be5c6859f0ac61d444ad835100620da46b881b51cae473c3cc86e916c622f44374b638ea2171474b8e571871256e5c687f1171a158c68292c918ea35c44ad916d16c615a473a4b6396523a545b14b8d971a3b2e4b6856b143e11e45074ec9972a3ab623c8b7c971b10543a88ec314663ab458e8b0d16623af45c64ead8ad614447568ebd143d2d8e67e8b63174d))) (q (q (ReplayFast.packedGroup 6 0xa5406e8ca48137121423e86070a7e1e64374876708e235d464c87190216026a06ec53f0f3218fc2f884f90d4e1e3419b817c807300e45d680dd0072018c303861b0f321ba412d8b2a81bb037403186070c361e64374803916562e9407088e51a8e2822070c0630c0e186c3cc86e900722cac3c781b5037e1c64085858701ba1e6c2f88c5901c2351c55641bf81ba018c303861b0f321ba401c8b2b0e2a288c6a38aa281bb00e459580630c0e186c3cc86e900722e9464180630c0e186c3cc86e907a6018c303861b0f321ba406e87970de600e40df829100b60b7467a41bf80c6181c30d87990dd238fc01c86b90f3617c4070c9fd0cce285206ec0391859016e0dd878e8073016c01c8b5700c6275452d80718a621e8c2678bd480b7018c038805b00722b1c29887a3099e1e84356894313aa0c040878a2b03e6051202dc03900b6187c563405b80b600e406e859301c1037602d803901ba03865228b6481bb018c298879b007217c43338b8a80b7018c01c89d5158e016c5cf407180722d5a02dc4f90b2206ec4004039838a018c303861b0f321ba431f80e1007214bc0df40398072081c070828d0c320aec2439105041607945074039840e071403880630c320aec833848f0c320aec833906b0c0e186c3d086ad00b61e8c267830112820b6c16c879909ba0a4c21b850906a20e2c1c8837b20be419406e8ea120c200e41f6831b09a90a4e469817b0fb5081e0e28063040d03860318071038a038430c82bb0c0e186c3cc86e90526217438c8afd125e23145864293890e0d444b08404837f06fc42e871881c3186415d906720d6181c30d87990dd2238428487a3099e0a4c1c2838b07220dec2c9905f20ca3a84830830100720c6c07083ed05d50a4e303861b0f321ba431f83650e320a4c42e4365925e12d458e42938c7e00c41a8872709f6181c2f889568523181c3c7868703ce360a0f2c27d151507160f281c500c6181c30d87970e821e64374829116622c345068b1685232e9446f41e58522071621c8365038a186415d807100c6181c30d879722e21e6437481e505260a34524827d090e4412149c031052510e61b2807100c6181c30d87990dd207944df43d38f1e1c640da810b07a50d960e2807100c6181c30d87a3099e1e64374863f06ca10e458e8bd51492291458088b915e110e603186070c361e64374878f0e3206d4085858707a63a9443f8ea887a70d4470843658c7e287c4df878f0e3206d40858587075622e44ff41c580e2071403186070c361e643748ae703cb1c6408580c4838b27dc03880630c0e186c3cc86e915ce351c53881c50f121c643c78357021606d470841c595ce308403880630c0e186c3cc86e90c7e351438c878f0966042c0da8587181d01c60e2807100c6181c30d87990dd2265438e8b22838b0d9403180710c0e186c3cc86e90ece20dc4c385910c7e06fe57e81bf125d01c603881e5038901c603881e50c320aec1e941e580c6181c30d87990ece20dc2c881e503722fcc1b2861b0f32483c524892115f90d96031861905760d94038440580c6181c30d87990dd2082c43c43658c0e186c3cc87670eea1ba431f820b0a1d079603186c3141610e44df417d88521c92038c06302fa081c7618619057601c4303861b0f321d9c2c8883717e625c2038d06b20ce15d41c8838b070a0dec2998ea120ca417c830807103ca0d92103c6070c361e6437488e082fb256c202872100c6181c30d87970de61e6437e8767040e05f4433883710d223f44d2420780c6181c30d87a3099e1e5c37987990dd2081c6528b2302560a543c7830103ce0ac2103c0630c361e64907859117e62334103492189ae23345784405924239c42028a0a9243018c51286c38d8626fa390c0630c0e186c3cc87670dd224843908c248517046408b828a82fb018c303861b0f46133c0be8a6317aa27824d3c1ed2201261e0dd84390e3a24124b8c6070c361e8c2678619057641ac5ed9067072225c475044b5896a232a4b8c971137607cc180497182563f2c44c9069159e12fc568495b8c32123c30c82bb20cd255e37482951b6d248649089f314da351c5714921906e22864d385b3037228fa390c0630c0e186c3cc920f0f3618fc2c888cd07422b74450872113d5187e3a88b710c3e2e2a472cba514fd238657389570e31237e5e98c888a5f16546c28ba514910a4e149852f16611e262c98c0e887316448b587970c7e181c14a843918ad05f60be82d50f122a62466c591119923562c98b64919b1c4427c8d2d036a0cdc2aa48b98966145a148c291182122862c8863f0be21b0c56e841290ff0b543c44879890e1c946d8843302160ea438c913115da0e9458145a9960e1c744be41d389f616a40e9486780c61b0c43347278e4e266243bc7271339143e58687e9066e143c701486f8bee3882418c6051679171e2df85c6902711e45a9435b86920d6a407c66d09e5113e22789ee869313fc1a447f180f237323a3c4330e8d1f9e328864f05830934160824a808f1944023804902f1138e25484e28f7b17dc70c46d18c7e1b420c3c4b1030d1ad613386b48f67167443b45c78c8a171a393c607102509ee13d8878802712b400943ef8bee0fba37bc6430ded1c5603185310f2e1bcc69f871514dd155622085551c1d1c5652c8a8911fa299a361c5310f32) (ReplayFast.packedGroup 6 0x99606e80390416081613282050b3e037401c85fb09ea20442f28e8f22d913d62e2815304ca11c4102859f01ba00e4103829500c617ec191882309ea2f6428b44f588fe339c65e8c1b19c50c8e3368e8f101e22241c081d684cb081410385c500c6181c30d87990b3e0a542f88265066e204427a84fd0f1a018c303861b0f3e11942b7842d064632222b7ccd5199a08fc664426580c6181c30d87990e7209943cf846506462274666823f10463322191c0630c0e186c3cf8465190608fc4118c7e852317940028811179a0b4c1c48d8301664ae491f826084cb335444e8c88840b081c031820504ca45b44204265840a31643038063152a061e5408187153908161038063040a351c42084cb0f46278c43d4205807208142388a5f097a181c031853f0f321bfc5568a7715022a5c0a9870a840b037401c82cf040e181c031861b10821e6439c86ff155a29dc5408205152d081e10382651aea2bc4303820704ca2cac5808b2b0c7e378458e426581ba00e4105c6190761081e0318b2b160218fc3038af115fa12dc1d0420599a2352438241bf85c238020a8c1150ee22d3430d40dd82a2018c2da80dd16e22b1c4a181150ea2081430d87990dd21ce440b40dd82a216d403181bf19062f6406e41bf8c0e018c0df853f0f321ba466b8d2b1d3506fe0df81510b6a018c4748b30837f05442da81bf00c6081a0dfc1bf1339081e303820a837f018c06e41518522018c103835102a215bc75681be82a3181c4008351052211c410380630a7e1e6437481510646181c29f87990dd2351c62c8265152a0e820a8c60700c624a459588ad02a12006148847106a215bc103806313a214fc3cc89bf10d61ba41a8806310ce0c8e40885eb06450a461038063100224e41488bac9003181c43788770c7e200406a88ca90df24a4595863f1602232a435c9c9120221bc4e9456f8ade3622433c60718b2240c1d085938c8218fc50a41bf8be22d7c4178b930a7e164c0df48418c0e329c6a3482f8c06181c5c8420780c60d4439287511d6217ac2e28811040d20868548ee703e6441240ec84910820a5c5a248178e320a945a18b70900323542c982951c0e259a1facb2b15fa2c74563863f07e906fe3cd86670f3218fc71081bf0839190e321894c8f13062c0694741a14643440f391008e4f292448d871d14b5135e7178a5e8907120c26b472188f6350a362c6c5235e1f0238dc47d196d0c7e18f8a3487b70f6c5184709870e1c2238ac59d12a115a62b48a9e8e13195c01b8b508d8f00dc005824887e7115476281e71db10c7e6d98c30801f0c7c00783f28d8704ac5b84239910a1f42028c0510471160e2c188ca8d0f1acc0e886868c3f187c51245838b060e82359cc550b2e33ba343c663173d0ce63438969086225aa0ccc33903311ab62428bb08d0f10b421589788d071cdc37982b0803b0cec00e46638b2e2d9230fc59713fd17362e68b7f0c1e2ea22e6c6110c2632aa2b4c48508fa2a120e2c569038917066e989108a0f17cc331448f90e6141c05f848e8b53336c2cb8c4e8b17170426a40e181c20f82162c2c51285160e301860713f514766ca8dc284b3147412c87088af33634341413b9d4604ec7e64543827a3b8a29dc4ab097225e217bc0d105ed14ce6448a61190514be29b853521bd14462888cf68a3b2fdc61182d51731145631e853a8a23165c62f450f968e0b5c16e8b3689ab17cc60344b58a3a19f419d8c54891f04cc1ca444591b644ea21cc4d10871110646d876a887344d4202cb5910d62cb425f8cb887ef11f42428c4087eb181c0c3426784ce1e4205bc0b708890fb681e81e920910f6e2c88a2487a72fe467c8b9f0d8e329205bc0b703d202221b2c66b1c350c762a08efc85d70bac29b853922590bae869853521b90b6e1ed89e506250b6616c88211d7607b484e42d9a1923774847427784ee4a7214fd15f21fa160c8aa429d853a0a7a15bc12b172d0a7e64d8ceb098e20ba14ecd791b8220ba057c3170622076c13480ae82a7054c6e5429b987e12bc4ae40e78b0e02041ab859d1bde2fac0288c731c2a027c05f80e70d2a46e2132c265097612b448b4265922612bc53a40df80ca110413280de82ab05546dd831d07ee1c6a149cb7309722512148c63f11aa232a12ec5cd088d096e1798579058d08fe27d85a51b5d082e14a8e48840f31641d041998b16150c0aa825d0331071665d84af131906fe259898482fb1654524415196020e8209cc92f095e2c5a070c32b0729026e31f84f90a2a352c1fa40398072026c070847d16f5038601c848308fa026c303847100c6186463680f90a7e1e643748471056e2cac38c810b02720c9440e83892015026e01c809b15dd0376303863f0741026e04d8dd10071026e01c847d090a026c06e806301c22f74303853f0f321ba40be40dd813600e4242847d00c6305430380c5021614fc3cc86e90e322b7a04dc063007211c404d847d02a2058430c82b701b9026e01c8063013505f6062810b0e322c320a8c6070a7e1e64374863f0b5216443538337064a042c38c89250a222c0a070c2d5047d0376276860700c603840a88b07053603720a8c6b90c0e018c29f87990dfe03e40708b0715da205c40d84f901ba1a9c8bd85d1053e0a7419b804506721c941f8843316061acc1d483a522ee054480240e18c0e)) (q (ReplayFast.packedGroup 6 0x140628085050e490d6e6f9802f03860d6a280c59f0a02070419a45058bd6242c476442386ae145a1fec3510e490f7627d86d087af30346d443c58bea17dc57e43c3944228e4487872114210d662f98d0c867b0f143ad862c845708ac8ec8720861709f452442f985f249344d842f9837206f44df42c990c21d1a162c6530cae0c5a00ec5f3096e0072148c0cb158a0d6408c832484ef14244504203945e2caa0c4c3dd0679061e73087ea82ab1be4613867882871ba437e82c8820b019401c40fd9b5a2c5a04ac42301290196031806481bf487c18840658522061c1a68165030e0a4407e86190ff61ee470783d7071a113408b870d0bfa0e141ba81d711de037c30b906b06161d8403281a30af1037e06f9197132e0a8419840fd8c3203f43eb816481fb03f40c38165059e186437887990f2e1d9c8b8810502861dd419b86ad05724c7405541439656050c54d8a67151229641e1856a820b0a443788799241e1ba43b385091a8217143a88187086e0efc08585690f0e20dc3ba8045020a0b142e3850d0e3212a45268adb04060552082c7990dd21d5c45840fd82ca0b3c1488187020a03f41a686ac820b18643a885690c361e643b3810b0f0e1dd419b8165030e0b3c38681050e2206d40c487f70ea214246a085c50a1a12a440e8b168313141408c811704ee48248fd92b30bfa0ff413982f9031205d43428559089a0ae401b873c8d0b09cc14786848ab3223c2f743fd8ab215841fe85ed11d90ff61bd8318820b059416782d30ea215a430d8105030e14246a0874b066e0ff408580fd0d590ff63a8856907fa186a356c78d02e515a630c86ad137215a44f48d7487fb1e5c37987990dd222c40a18ac707fa2c32082c7970de61e643f18ac31612041456a47e38dfa1ba40a182c914c91e366fa83148f0f2cac0a18bfd14cd1bc64f185310a7e181c378418782ca0a440c3809d0b421ee445b80fb07eb2f0c5a58bea870b0e141c587fa830f1e1c2848d410b8a1d441fa8d3f030d03ae07580948bab17742ea478782ca0a443f1809d116e1e340c587868fc7059433682cf0c3202ba3ebc66d059e02be15c80ae8f1b10846934291824206d43c68121036a0a44463917b09f22caa3d7c02d13bd0b268d08d490591171e2e38b1e8e4f00ec61a42c5858a2b22378cb9908f22e02321d1430a8243820b2c03900c60592300c421112905960b28b31176a1af40dd8a368bb71904321456b9a7e2ac2162cd3f14b9059637886010f5e1a9c19b872713c615ac2c887990dfa1ba431e88e91366059435282cd0cda176c18c831508e2042c162883d027105965eb8afd16e216240b291a08de31ebc2c886f1125d1ebe59589e30f321ba45d6805b14611c9e3d789e30f321ba439347af8c022d545958869137d1d5e4f187990dfa2d547538ac68d4b1a9425484af13211a9675b8cbc8adf1214273456b8d4a15ac2b789fe8d4b1d5c35281b50f1b1af435281b50cc61eba3abc56f15e11c2e17d80388adf018c2b74705852e31222b7c7050976165c35281b50add1c16031892f0d4a06d450d4013898e004a223c33b088d1a9609080388ccf12ec2cb87568c3f2c6c4c6871d171d171e69f8aa087fb041456c4215890e19b40c884f3083e136a0e9c11311cd058e30881d2819710cc06540a987fa35da026d18d008e00dc02580170fce01242f3804d062a35ac36a82151baa376c00c864f17d60ea46ef8d4d079602a46ce816312ca080c4a445b58c9a134427984211b3e001420f925e8b5f182c2d74169895e05a2091c04f0245162e2fb87e28afb26b40bc42918b2e2bc2105cd3f136106fe14a82971389004e21880128243018c10581bf02420a445f98a368523165c630420b837e030c67c41bf8242030c0df861f04160a442da89fe841704840df820b17ea1fb450f41bf8186314c2be84b30416278c3cb80c3037e23a22bec20b0186336a105c58b0416278c3cc87670242030c35c86a50b8e27fc0dd88370afa044c61d45c782421a9406186b913c61e6c3cc863d0b8e17c45f9866714051a9606186b90c0218f44b183a08b8f12dc2e3461f8b2e16d430f458b8242030c35c858b0d4a2fcc4ff46f18c022434509899c8d4b2fcc47484bb1219162e6298c390b15171e2cb8d248b6b1fb45e7458b8c0218f435c83a0890704b45e041219662030c30c868d09062bc458e84b3161a130c09044838b16278c3cc86ff0cda2bc42418b2b1c162c3425e8a3b162d120e300848315f906fe8b885a917562e7c0df8cc28b17030c591456f8b8e162c1d045299bae2a9227ac1b721310a2e2f5828b06290f5619a8389075d0c8e0028305016508167cc8fad03e63a0a06eccbf0009030e061861901ba081401c826507622db45b28eaf17290a4625988e884cb23545d6420581862dc41ea8ac68187030c102860700c6171413286a50741099650f84b313fd081606e820508e200e4660814e840b037403185fb040a167c01c877f0bca20445e683850645081603186070c361e6406e8039040a0b3c37486190e32042c6fd8173164a0404103c2b90fad081658b8af116622cac2948b0c8187018c1038205018611c43038e390991030e13280dd040a081c30380630c361e5c37984f50b3e32fc1488d3b01860d4428bc8110516384227ac6070c361e6c4208a9518b217c454e86f114ed) (q (ReplayFast.packedGroup 6 0x262a286c5c720b1092e1258fc88a0f141c286904303ea4132286c1eb03ce416a283d039206e07bc82044df852a36fc16e87c703ce137a280c4530a0e132c2e74357852a18d438c405586ae039c419805501fd13d6031853e89d313dc02d81bb0ace1c8a07fc0ff064911e641980c288df165c259805c88af1eb406044478bbe2c52060c9e7141e030450f89bf052e28dc3ad89d484b319a412c400d8a9a003220dc40b0ad10f6e1a88500875712dc22342e7895619d210acd7b0b9906fe0438b2e8137164404d40c1946e03044fb841b13a9030606089bf07b6121c50540c181820b9c1d540c18182122450583db137d030650783ab137e0f6c50581d51336042c51b89bf13aa0a544f381bf05c203020eaca5f101e22642fc82cf071e1a144388117023220940ba821503a90eae4df890d142e12bc237845713aa042c2c983ab1b1d0f6e23c8a3507b61cc44ff44798756018c51b88e90956285a1edc4b713aa0a546888a0e87570f6c23c8a311cde023c1d544799c4e39ba237c90d146a26fc08789d500c6032222bc9d5121a26fc507866d0e3a1bbc24887531416122407c832511121a1220dc41b141d108e5e485d108dd106e16e8a171c9a0a544df43ff8ada36221fdc5f10b010fd698e92ae87e7115c11f43cb9b6a28da12cc66b04b10e16595838507961dd456943cb965604ec1c2877515820b8459343858eca45c458e8b31161a080c53941d5901e3a3c0ea8e4a856f0adc64e435d9b4a366a1a4c1b50216143204bc56d012d0cd61a880c5090e015407f432188420f9c01b80e0863f4acc189430b86ba24ac4be894f0dc625ba175cded21550b7e4d38ee285930bac36441bd91ee26dc4d181bd139d0b164da8a29155206dc59341518972054215fc66f1ac10ad62eb8da706290a062eb8d98823b047445340819d260d5c040828a84c725d469842618222043c55c417d958e07444df408780c62cac56c808715fa2c5c21685f104c22c040be892f0296231c29f87990dfe05242bd841b158d09860438afd162e12ac320816b8ea20e8209cc0630d4d021e5b18b17010e2bc425686410ea23a6c697408784c2021c1318b30810f2d8c3a88063010e1aec30d408782722c5c073810b06ae167449782c917d6021c0b5814b15b109c63028063102611e420a839f2371098e0428a4900c6278c3cc86fd16562b643fa8ac682fb2cac3d2808502f909860828b2284bf074482242579f2e3e840f48e8083db3bb40f6910a84a7385c776424b92aa3a72124c9bb0372290a105c1c704162a9459182bd04a5082e12b824b05f2082c52486bd14b5082e125825704160be40e3828d04be2b9c185824884bf092c12b8d3e8417082c4df42578496071c294868d056a2e341298d1508fa0b7a129c28d0a0a13d4512424b851a0c7c0e3878704930af484c41bf837e0a92123cf8f1f4e07cc73f42338466091c78081f32181091e0fc81f51d7d08ce8888ee103ee4282000c00100fe020c36087cf101101b632b865300da0b12116c9c32109082630183f283b3452c7ae83cb22b1070e11281f504ae16c20c4c247007e0f340c441c1880a05160828bbc81ff047c08d80ff0631041e3558144801b2c4c00640d38cd615cc32f40c7831e04ba04bc615074d02467cc8e8303d23e8a007c06100fa003a047c5e50b3e023c1a7836a811f02141df859f0432025c6c680c7038208b4292823304de09c404883e709d20e7c8d4838f057e49cc13181dd04c2082414083fb007e0c8404740c78bd217942ee85e7069e0cd204bc5e512321944042859f012e092c34d8389000d025e32885e50bba02142cf852507ca041c04b824901220f9c34491a907fe03b41c7828104da034c06381dd04be09a4129856103b215041618c00812f179448c8097231a001a083c5e5123215640034085810a0d242928e0f0382070c16887b91c9e03ec08383850f290d6e5b491ee810b021421187b905a2393c07d809d0b3e0fd21a4c349010b02143f1434986920b441ad87b901f6393a3f1c34f1c1d1f4e2fa8a408a37183417087f284bb0a9c66386ef0a36124412e47278952114424a8aae8d9f1dbc14a8d06867b11ec19e45fb8bee1b3a19ac5fb066a193c2f743d78e3e3a6439383d703951c9e39381c68f8b1ccc08287b087e718443048bb685b30fcc16c41298252362a332c0170cc91e1e3c388fa8f1b046447647878f0e23c469a8a4a8f0f289c4788aa68ec318546aa458188a634841d04093825635bc04944df8c1a0ab426f85808eb70b845e4475785c21f12282c50518491d2e26789d88a3f147c38f45b382f205d407d840684ef09dc2d98ae3036e29b23a3c66b0fa11bee32a8653051a2b9437d824a8e4329f45038af888f311e45ff47118bee2152378c4870cf11b7621087c28db3047c7bf46ada35a4abc00a85598176463222ad10f1aca3ffc22e8ffc87e7156422a86ad03ce0fcc2308e888d5b3ae42308e8688ab11540f981ed10691a1664a86dd0d0a270474246858dba39da316ca8104fa30422fed0bb221e079c87745598ab211847ed86d91d1504ee09d9070825331e409445c7a0ae3c9482880db20a515e64e389d683cb283c0f28c168ad7034495845699b1a2214121455987e6426a28bc29d0fa514362c380c2888b0ba426884050889075e2ba856503ad1416512827d1549) (ReplayFast.packedGroup 6 0x10c029c66b1015010e654806f0086020c02980a7036a01ac35c8b7d03a2042465240539952026c085808300862c340298b5d16f2165c078c1bb0ace22a2029cb0d0136042c041866b0c2207440298ad703320b3418982d306ad014e0e8806f013619940f08053010603c4125409b80de020c04d897f1612328408781bb1eed026e04d8b0c8213159c39a409b80de014c041809b021e260204dcf77013606ec20d8de716f103c695981010bae46b4356802903c202dc4a58925127a25fc4be898303a206ec170908a810719ac2b983a70bbe020c5e683af0cae03c4957931d063d03c63358573074e177c04183af0cae163c0378b1906aa17fc054811f0d0a463444480e906260b4c1e28320810701bc054811f0086014c0418b0d130231140878f0301162a2a041c66b0ae60e9c2ef859f06d60d1419b80a90086102c037811f01061a1495780cd019e04cc2dd832910ba3de40788b0918d6323c6e28bde81e324240e88d6c8107167c16685df0d5a1b1c0058083062625640968108808719ac02180a58ae6111c1d3404380de010c2c681c70e3e0b342d091ad0d0a012c46b86c680870294035804301e2066465440f195762c245218827160d010e0528053008601bc16685a1049a2b5c3988679130203c455d8b091c1a2bd2078c10f1eee06ec7098b7918d216ac64640a580a6010c03780a51b4e04042eb877b016e249449e897f12fa0ce42ed858a814b0294166866b04ba21c475940a5814a0fd45458e47013606e458340a580a62194021c28503c2102c0f188850836005c01480bd235a46340218a8a80a701bc3358037014a014c14281e10816078c4428017017a02840bb809e814b15cc1d380f10bbe2c54052859f179a0bbc7368cca80a700dc0378053014f163438f91ad0d09014e01b806f00a6029c12e8679009e055212ec06f023e1a12053d2b3235a4abc00a802b0176033c04f8bb910c5014e037866b00a646b41308015059a029a029c03700de09740298e1d10c9097601b806f04ba1a12130d1ad063e005470e425d90c2123a0bec17d165109562cb8b9e8493098449d81131239091e28681e71eed090e25b81bb0b2e0cec12e4239974e33bc63f86b30376044c36784b480df01bc11c8571195108e6037866b074e185465441fd81360924583409b8376026a0fdc915047101be586806f03f615cc0cc41fb961a19ac1d385e10bfe2df465b81fd03a20d5c1708be2833332dc6a08198830702d448a8746829f2f0c1ef835f169630dc1d74137849a120c12140ad83762dc461e8611052a074409b406f829e15cc2b18219161a0bec65b86090c7a2df445988af194a0a6414a81d109ee06ec21481fd0abe02b436686f50ee601bc0fd82ad0562151c12a81830b5a0a0a0fec10b02260c3a09bc5970cfa1d943b786f3093a132c15881fd026e2eba0a7cb0d029e163c2cf8cb703332df46528caf0ace06ec1f9867c829f19ac1d385dd059e049208dc7af0d960f7a055c0ab0cd6462408d85731645046e08d80ab052e0d9433582e3158e04ac060825f0536102c4288fdd059a0be208dcb0d0157046c14b81990cd60b8c2f080c10156091c0e88bb516fa3ec418c811f029e2e5426184d12269091e08d866b05c6178418c83650332030405582470cd611ac16b4247848e3e7a055c0c102360a5c0cc866b05c617841b280ab029e0c6408f824704be2df423b8b70848f078420581e3110a005c05e918d048d02ae06080ab07932df423d8b9482370f2414b81990cd60d948c4838901820744822829b03c2102c44282cf002e00a408d824687930f2433591890ae62e7a1e4c337052e066406085190376346a14bc66b231215cc14b43b38632147214bc0c106ca2e9c14b83b3037606645d786ed08b219ac8c48563052e06ec41b836519f90ece1b28cee87570cec6d583aa852f0d94594419986ca0a5c5948199052e0d940898c7e864332dc64d87f319250c3e1d18c6e85af411414dc915110a0c3a14bc29706ca0304055c1d1208a245444280aa8533283c2c58ca4852f06645b88113158d066633582e30bc220620b5cb230f4e2e7a09cc2d71689032e32685b509dd026e0db8a8680ab395c38d84711ba2015423c81b500c618644f187990dd2031408582a9037d015602a847d1949015602a847d195d01562c8863f00aa018c0b54055820a015406584ed013612b402a847100c604e423c84c9036a042c0cc86bd0552132c3d1853f0c0a2d720ccc47d15d904e604d84ad18a5026e065805509da0a5c031875100aa0a6c09c853f0f321d9c41b8045066e17c42388797013613e4907847d160630fc44b8d3f0f7a0a641e48198853711f4648429780aa018c14b847d19190a5e3a8853f0f321ba42388479036a132408582a908fa2c0a02ac3b3095a12ac61e8055019611c4734859d069e2d6c190405587c6018c02a843d0ea21a9a02ac15309f201543248063052e31bc302853f027245ec3cc8337036a483c2aa429780c62a0469f808680ab0594238829707ee11d44bc897d095a015414d447587ee12ec2578c3f00aa32321fbc53b0b850a5e2388475052e12bc63b84af1d620154661429792e63ac402a899481971a9428e848508e2018c23e8c8b095a0fdc065834d0cf231c40858b1d150a2fd469f829712da21245ad882e8a9b46845fa4529897e))))) (q (q (q (ReplayFast.packedGroup 6 0x1474307803b171e229c14a812b03a21a0a01dc51d1946344c3b640338022007c01080c1015619ac019803b023602d4184805300b21aa4200839901ea2d2c34240598cd602ac010801f002200cc01d80c1023602d4184805307360e741938088806719ac00f8021006600ee0ea81e31a0a0e6a019c021003e016401d80c1006602d201dc19f0075016633583a70bba167c5f34053803e008433592af063e033c01dc6a9122100ce0088127235a06c2008c66b10160044029803306320c9408c82cf0dbe1fac33581fb0bda179c252806f046208dc09b8312806700cc335817700a500ce335880b015600cc1c48563066e00440298043059e0a0400f80c10cd60dc405282d9094a0c142908e4705d20e140dd813b0ff211ec04d83ed1dea3b1c18e8b9a8067014c335844b0746295c0198ad7246a1f42019c0c100a6004433583a70c2a112c1d1811714ae0d0c019818300a619ac2258a57059e0e9c2ea85df0bc6004400f8021032203b436f8427033e2b1411881b28067014c33582cf074e175430a85df0bc6004406089110736034405f919b03aa06cc3c980b48023014c167866b002200cc18c85270a4a17541d340338022014c33585e10bce0e9c29184a48023014c33585f90e3e071c00883190bce129401d823b0cd6014c18c85e7059e129418992191781004605586d30f5e071c0298043059e0a0433585f900b2072c0d380330c520e241b880a5002200ec0bc40338cd61ebc01080591016072c0d081a3032a014c2fc81c704320b3c0b0801f01820e9c2ee85d5007608ec053867700661ac42e0403385d20ea405b829d053e43f477f8251006502de14e8bc4814f19ac02981c700b2202c1d3844b0746042c16785d50476072c0d081b500860a0400f80c100d6196c1b98383233e029c14e845503de412a053c01f018208b458e8b951072338a029c66b00a6029c02580a90b1a03fc1d183890895029e02980b701aa149405340d580a602dc33583a7089617741d186650b1a16142938be6816f014c054858d0649014e029832500a6053c05480430bae030406d80b71c8e03e40dd810b003e008406a8e53177a38c423d8b950b52363a07cc665003e0304021866b05b604241668097050502de00f810f0085014e00f80210156036c06a80c1008619ac2fc816701f2064402980a906a6387405b81b903d2042c32e858f0b8a391c0f58b1d160a11ec71841eb8bee06ec8cc8bf083d3059c335802101f2064406083531c3a010c06d8053003e02dc342413d8862162a05bc1010bae02dc09e8993098614a209ece3104ae11ec09e885b1d390646405888481f3059c05580db0cd603e40c881e90c52202c02181b90bf21b84227868483d319ac1d3844b0c2a078433283a283ab08bc30a8551074d064607c81670182010c05a837105b1059e060866b07121f2c40580bd01d2078c283414f809203fa06dc01f09a1034e124869303a204ac7f88fed1fd63c2406d8fee80eb2174011401f8cd613bc279814f003e071c16685b517ce08ec189819124e9007e03a82610cd6010c06988070182059c723824b03d23aac00f8e8482cf19ac136810983f619940f0408986be1a1203ac14f04c219ac27784f3084a010c06988070042030403580371cf6196c8c6838f133637ec00b801503c21ae408486a300ea0c2c0dd892e80eb0ba40b3808900ea11dc0f584610a66407a0a7c66b09e610940a788890cb62c620a7c66b09de16d471380a901a6053c09381b18d3e1a120a7c0210cd613cc21284ef0b6a389c2b981d5100e0f7c0d883a70bbe02a40698685029e047a0eac66b09e6109400c918d01a607541a18bc30d0909e60f5884a83ab006433584f3084a4634130839904da21840ea8bc284db19ac069868484c319ac27980d304c20de41b6802b00320cb43ca868484c3201c335812d0266107c251422f83c6034429e41098f060924349878503a20422010c7310041084e01b8dfa804313440104177901607ea010c0430042043e58e847b160a4202010c7310041034e44c84ee814b09e4117846104d900863358213004202940e340218cd6202c10980d30042043c130817701562214182804301820a0c98e92af049e3e54859908f1fc60aac12441778426034c010810f0086093c0bb42618b3a15cc33841778182010c13081b70daa3eac0fa8fbd0ae605da141c41711ee04fc4d5426190ba3e5212ecd8d110a0912127c47708f631ea109c5a1059a034c010810f0182010c33588630baa134404783a704260974106824f03761e1212ec5a1006e0e2460942138f5e1c7c8d681b9006e0e245f541b984fe09e422f822e81a700843dc80c1021e034c0218021059e0a040dc8213038e044c63d847b0d863f8a109c1b70376227a0dcc1c702ee3e547b1845f09a23e5a096c40d048215c42d34021821e047c0698bc30bf219ac096802108d606e402180c1021605dc2eb8e46804319ac2fc80f3013a008463841b9823e066601b85b282ef06dc0dd89ab134a01a453e412d823e1a7c093871f011e03ca087c0c1008619ac05483bd0cf21be408585e10bce0e9c4318563038e043c81e83c9175e1bb437384590de604b40bb883708f633820bbc47b19b104b614a861303a222d2087c1b703762a9204dc12b07da3a42041c51d027e300c63d406fa412084c3a340438182) (ReplayFast.packedGroup 6 0x1ce306851d00ca0044238807318f604ac08e40739afe31da00ecc19162e007466a8b8b052a0b745e48c92803b2e2c00e8cd500ca0a5416e8cbd0cd212240498c92803b31dc00e8073036e27340898cd502fe324a039c11319aa0aa437386f317160a5416e87031925009e14a82dd0dd5007605b801d00e60b4406a8cd50c7a009c5ba8c8d05ba2cd417f810b01ae1c3a013c01d004e335200ec01d1979035e1ac868f187d009e261802680e7007406a8cd515222a3c2688a8300e6200c23d8a7b01ae03f40e390ba81af122c032401d952e0354032866919aa123400e8b8502ca323200ec065016e035c00e4165852a05ea00ec06505f61a842f0848d100e335415981810ac605941c087250039059643e8064804f009c5c540d7813a16844af842101ad03560328cd5171602a459a811318ed0196669803919a6019458b8cd319aa018c4f187990dd2330c6cb80b719a6021406181b5162e3354031871317dd02de4c48b1719aa02dc60c8d371715034e05a875c816f02dc0698cd302ca330a069c0b719a62c5c5c5898900c60a540b580d518ed02de008848b091a335408f851d10b213440ce80b7035206c40d980d3130906ce28e801108e218f42618e371afa163c5f341b18022122c246819d016e216428e847116ea25e438e86ef09222e2422141a98022122c246819d19aa11c406080b710b206a40d881b308561d0c5c1419d99aa067449341b390b202dc68c8067036e29520d8c51d1606322c4bc8c65016a2fa20d4c51d160a291c6b38c9301a7060c069401d8c7a312c664801d18ed069e00c91ae833b0044245848d15ee2c740c18b02832b00dc12641918bf20ae46de418b99e2169467c4183822208aa0bfc295054a1ba416e86f50e0504de09b845282f70b74049417785d642ba0b5c6bd069203220b4c28d2131059e74d83d9177d05763f48a5302fd053e2c5864509d101d608f80110c5e01d406040ad89a602b46e78f448087015429887990dd21864021414b859e15f445b40438086021a0a4c51d18f604a63718bf4823704a4654811b0ed104ee0a5833c826f0b7426782fe825b1904318411b8a5e190a08acd630ba20cfa087c4330339023e0478e2682130fec2df85cb2531002600483ea81f300241f840f58816097206ec59f011e0372076c2f70fb9036e244801081ab045457f40d398062e0a05bcb6b12d6020c63240b58226233a056c4d304f6087c84c40ab8c720302021c7050085019e03382a8814f2dfc12f8a10812f1c54061408ba27214e4894408988061e2203ec51d0ded01ee04e8dfa80ef2bcc498808b14950026004870b001201dc03cc75109e901de44080770012019446c40778f321ba426e882d10ae01dc4028d47018101de004807900ee1e3c38c81b50216030c04285870fb6083c4484035836e0302004c03500121f7c464807900fa01dc0564035814e234c03d80350f0101ee479866900f201f403d8089015626bc18188dd012e230c2448149112102ae03c807d117e129c45540898eaa00d626680890069029e053807900fa01dc05588c9015b05a421888ba815701e403e817b0d6e47241f488c2814f00243ed403580f201ec43a82cb110100264798089001200d204dc11318f500d603c807d11a6220447c88c307d2130424a87bf0afe215a004c07d00f60024168809b173a029c11b8035209d029e055803585a2026c2fc866901e636846cf84eb0069026e03e807700f605740538d5101363562053c15d181a0274973826f042e00140688698801319a403e807700f600240ae92d11aa2382490a840909e10026246887d00121cc4212848d0cd213bc3b180a702da3684055c07d00ee3cb2053c48d084a1d8c32b8179164a19cc00a866909de062c098868480131cc42468669173a21f420f84ef0012062c26d40098cd212342778807001205bc5928673002a47dc342400991ba01e403b807b1e261fc40d480091e223c742a085371e2e0ddc78d4089811223cc052c48d0021026e5e3835a806b17e45ce80f3006a224425b88868113234c47980890136004403e848b11160d7441d409b813601f440d835d1019026e03e807902921cec3a740899136207c008808909162232044c4b1114e1cfc2658ba5108901662a68b1c80a72e8466e8cc519f6146c5fd4043854606fa01dc7af058100ce17c8aa4804336444188cb8802319ac4058010803f06846584011806600dc0108ad71bf6010c00f80110066093c0108ad701110086021801f0022093c01986ad006e0084060866b00a618848c687cb0cb6005c00c81e1007604b4358805901a6091c7cf40598066014c31082128077010c060801f006600441278053231a005c0f0865b0075014e02180c1003e00cc008824f006e02f48cf81e300a601646fd808990ba3e1a02cc4070e3e15cc14e915d21de07bc8874053817a078c021801f0022093c8cf80c100770a742fe4033806615cc008803b15fa2c8c01d8b29008600ec00f8011049e0084019856309ee0d1c578403b80860304010801f002200cc2b1851d00b2014c27b80890856229c01d87370c8a0fbc33140898022030401080330ac601640568053802231f402180c10042007c00880330ac6014c037ca9302d501660608021002200cc2b1823880a72c7463d85a90856014c66c8c4d0376044c1d540538b52)) (q (ReplayFast.packedGroup 6 0x2a32044c00f190d021e0078e04810b003c5d94079801e2aca038c18b19dd018e62984b319b501562db809480872aac13e8c2880732fe41708b9e801f03f40078025018606d40318042801f18640df80fd0072003c02a859f104606d428e806302121af41328b7108ce021405b405581fa003c01c807109fa025c02a81b516b614740ae8b2a80e318fc01c851d00c601c447489e30f321bf42ca8a6904b6354a038c0390a3a018c3a88d5b0741003e01c851d00c6171403c800f1cd6160a007c071077e00e407e8063001d01e603883bf007203f403180c1010e003e0428079195a1e64374800e810f018c656879f0f2e11943798089155a021c52d8757156902262e28d7b0a3a018c0448c050742356c3458bac811314740444071807201c407e40898b2a160a043ca6b047e293a038c063195a1e642e285f10a3a1ba4038400f80c6021c007847f011101e65b88063195a1e7c23285330182320c5e58c7e80e3030c0da8167083900e603880b10c321f5c01c4071811e009403880b11ab603042f880df00f21e64374841d0b9618fc5588d4f1159037e03180df0f3214fc303829281bf191c6ad89a113663222058c08f00e203f4042802500aa186464489a1105606fa047c0fd018606d40388063010e01543a8861b0f321ba43c78bb480e3023c03189e30f321ba4060808700e20aa40db88b080e301c407e810b018a2172047c0fd0072023c06181b500e2018c4f187990dd218f40b380c3036a021c75883fa80e301c402b803880e3037c07e8085003a00942ce8063018224b45ad834f108e10841cf91a9016212f42638d27006e0e542388c1700e22a2a06fc0fd010e018c06181b513c61e6437480df117a031206fc08700c603f406181b518b2054c08440b180c6278c3cc86ff01f20b9c29940958c5a0bf46084089959a2642005c00b059e02c432782c1181a05d2005c007001619341678313006e052a02bc057010a389c2cf80a50112208c061844101b9022602b870d07b6389c05880de80af19b402b80370a1637ec73d80491105015e02b80a51c81015e0528057050e02242ee85e503ae02540888d2709ae0dd496485568223368419140958b6a297a044c28705121c341678095047a05d4088880f0112297a088c2cf012a08f40ba801d028e08ec052805708e2121c0908cf7190e340c50c8c5e821b18dc381410582221d4c23b8d0e81ff17dc3d440f980c61ffa079c5a10129039e2a4854f0075038601181f903ea47e473c40df85a230d206bc19107ad03560c882668007064400140c983223a3a059c191042102be0c880f2814f0644197409d8322197204ac1910efd02060c881aa80f706443c84073832206ba02cc1910cb100ee0c885ee804b0094245801105660094245803b069a0ad47128119114a02548c6873c80a71c446c781bc807700942458011069a00ec15988a480770094712877b086a122c33281231c3d00be30988b4804b0074012802f007601cc5ad806300a60854238861b0f321ba4073810b00b209c40df883d0db62ce2039c02f0076041475a8025038a25b400e8641069a07048e78d2f0f32163c08640538b3a00941a683190cf203fc2f5878a807700bc012801d1812267c674813b196900be01786530c0100be37886dd009e121c0aa802589da0d3415a8025064a00bc04082b90722134428b402f869a009418a84d1038200ec1678179013a10a41928471003a2f84017810500e61e643d0879b0dfe125c029812d0b1e138a029cb1d00f62e3a017cbe1003a272c029802f17ea2afc15b8b971bfe33b2017c6410e4e04b45878be50e5a2a32012c0af03221344017802502160d3415a801d16b61674516828b0832085430b80950572068432d81a5016617bc22680e1082a0bbc064840519fe10e4804912908c2029a064c53f0f321e84374849700b212a42b740af8382134415c906880770bc406f402f869a02bc06483e505221f0c1c587b3023211c408b8415005e0354168803a81ab2f8407e8d4101f233a2064c10b0b420322057c10b013a02bc064c58f0b3a2f8400e864101fa032402940af8232045c03f802f05221e34150834d01aa02bc178828b0a06176418380fd088903560c8809d02de1344238816d00fe0d3415a80d50c9a035c2f783310516140c1f08be11a820ba407e8415080a236c07c82b72039035e04e861716b60ae406b40df85761f1488c40d5a3d213440c980df057600e406a40af80fe045c04e878d02de0a8417880af0322193431d85ef0c2e2d6c06bc4d101ae0514834410d8dd21bfc4b6861f1b0e10541f0839f093e34e42e88b071b4625f206fc2b901bd03f608283d281f300742548641080a187206bc4d1038e10143c3903e81ab101471540c9837e33a46e384a90e2101064d48720801f35ec30d879f08ca1e649078619037e17140a8899d128626644d087d9052a1af406484fb02c616944688b330082043421d854505e6065c217842d01f2232c00786d70b2a31742bb40b78c3206fc41589428127310c0958b6080f71ba43c786fd19be2a645fa82c70b121a4411084930bf501ce176872e80af064433682cd0b4201ec079809d1ca2015c60681cb058101960f780c0803b01cc032848d00220072039ccd500e62c0c58e8abd10a62b3a039cb8b00ca0074008848b19aa324c03984c30291) (ReplayFast.packedGroup 6 0x2b9c5988151158d015e63e806f19490096000804f0ac60094028848b076d009600085670152009467c8bbd194a30945918c5300c618f40a8847b0bee095434e40519a0230a46548151174d00360008615061a194c1db84fd10da0dbc2ae800d1615013e58e8c2119d6326c5ca829505ba04ac08681f508d90116806913b08be44da01fd0451c6a1f5422f8d16806b12fc2398533227500c609c8b5680431184654401b9dc6428c0f991008033000400882f1131e217c64d40138f62159c2bc400f9052339450e84df172100263208c17183a27c45a7813d183d00060448009001e00040a583da8003006400080090112003c0c882bd00250066000801a801f00740a98031022e06fc0188149001e131c06f400f8c8203fc8e4811114760472004c0df00320254007800905a206fc000802102ba475c0a187ba803300742638148801f00c40c0816b003206fc04a800f0be60554229841323821d2c0844031804a022200cc001027500261058001803a00240df81490002037c263810a801302240c980018112009400e80010222021c00481bf0062003c27c85f7032e055400c40098222065c0588155037e17dc22987a9001213348e483a51a7202da00cc41301be052404284310a59004e00e80b109a238aa004c0c30242046409685af012d0006009808901e2000402b859f02ea058c0048dfd01120d4408884fb004a021c0aa83610412158c1bd854500321dca004c0010112015c0b182e9004a05d41048009003900660df85f7011210cc1d9841c80270ba4078800100ae0224012817502c600740438111011208240588009021e0e7c06e4009810e004a000c0f101120d440008563001219b424380c507fa10cc73d83de801305d400080f101120d442b1816305d200940b68209008a0d9c27f80348003058c1748001011205d410480f1001200fc00c80250cda121c062804f1c850066044802502da00d404480250032043c05180bf0d3100fe03f8089004a05b4078835106560ddc1bd8061007e00b401580190e52061c325400980020224012816d01e20d44028800906ee0dec030803f08660c6201fc03f02e901861fe8e5509450146044802501e2148c02280cb019201da022c1750f6e0224012816d007f082401ac01d002704441d480b109a2065c8ab8e5f0a2a0e940614009811200940ba811109f6002407e808f0246004c00e400982ea0224078811109f60004012816d041200242a5877d0f0214ac2628547007e01140df8035044d011604480f1022205d4012816d06a208940b78de5216a0f3c1ee403f82220224012816d0a961e042628f3904523d2c0f380c080130d44284843703fe080401f8f391eae3d64022821b00c20c6c1a08f4b0e2e4c740cf9227001203bc26d8f5b07f20d8c23481310ff900fe1a88509086e087c10e90b5216e428401f806106364c740cf83410e2e489c00480ef00a242f41dd84db217d014621b84870716136409890b9217e3f9c234818880030224012816d01e20d440ba811105d2058c27d8e6301f201440008367218217ac1458315030234f43688079043e3d72028c089004a1edc0a29111033e01441d681d9023905168a58089004a05141d6915902de07641e08a3d22b505be0ce8088828b022401280d1017e033c0c290ff028a28f45c381d91eba087409141458cb60e5a07cc08906a2058c174914b02ea044427d802504120d841da854522b21de424b80f90f6e04cc200915b0782047207cc08906a2058c17480011ce60d9c0a2848706fa0a2c0cf823302dd03c606f863d01e215940df800f011203e4060846f033b009408e40cb890e032a0c5c0cd23c105ee30586810e0102260df8089012a062c371814882e70b3c02c41679cb606840c64165852a18342cc4147899e0c02084c67f0211045e256811c81e71c4421f819c81bb342c06f40db822a17245904077836a036c0aa833502f605b40c0807680af19b40788057059a02e406e81630ed5015e078805701b60ba419a811f02c60ae47da40f181e215d42b2811701e6058c1748e64822f15940ba800f01b6059c08b40f1801e05ac060817501b603c40df411789ee045a0a2c133029a00ac00c8776822f01e469481be816f051c04780b70fea0512085c0db022e0254250814881b7042c06d885c8217042c16781731bf602940808037040d01b618b805901ca08f403640db81b6042c0b28dfb1c66205402b920c81b7036c15c416581b6059203bc71100ed06762f9850082a311ec26182dd084502c60a880b1097e02da0cbc4a9095a04620c9c0db076100f601e81c2821f0d2c08741918b3e0afa0c5c4ab003906060c580250301062e08e84bb022d060604484b9022d05fe73c81f11f15003e0078cf680ef003c03b4021801e0082000c00f000105ee007826282eb003c67f416f801e0f0a0b6c00f18b505ae007851082cf003c4e5401b801e006a0b2c00f109d058e00788da82bb003c3994155801e333a0a9c00f1aad05460078d328297003c47a4149801e32d20a3c00f16fd05160078be48277003c618412d801e2d9a091c00f14f104860078c46823b003c62f4119801e314208bc00f133d04460078d028213003c51c40fd801e2ada07cc00f19d1037e0078d088187003c63140b7801e32e2058c00f19d9025e0078bd0812b003c604408f801e))) (q (q (ReplayFast.packedGroup 6 0xc178407d8006309203dc00315d101e62b8800080eb000c5ab406f80060a32034c30d0001019e172800080c70b8c000405b800630aa02bc0031595015616880af02f2016404c869680a718f42fb8136809f001c49d404d800603b2020c003182d00be43e8000804b001c491402380060aca008c003079605a2005cbed0e9a228a003cc890006304457e8d3716e1001642e86d8800700040348005052a000c02a80a50a3a0094060801108e2217403a8d1d089200bc4c0400580c601d4002805a8007018c02d80750006001601280528007000431e8011000e0e3403a86ad006e0154012811f00d20a54002885d1e06000c00583d1079a066c7b7812b1301002e00080a5004a01a402a896701063112001c001014a000a002c0010c7a002c008807500aa029428e80250c5e0014034885d0046218c0374023804a01a46bf804e800f0cdc003802300aa009442e800100160094052804d0cd60c4c000800b00aa009408f80c1002218bc8fc8057040a038473e40238002002c01280550182321444283ff00ea2174031802300ce2602003c041000e01d600080a500aa31ec012806912e62dc409f8c6e800f00040058025014a013402a811f0182004431780050cd6217400381b500ea02e40008055004a217403f80a50a3a01a403d871080eb0004008800b0c5e00140e3823b0249018e00080a5004a01a402a89911936020c5ca405b80020294012806900aa26845da8083196d014e03c8942809f260465286671889010600080550016009403a4003804a167400140258002029400082cf0022002c317800500d20154335851d004a06b40318d41009e010437b8bd6809f0004008800b0c5e0014012866b0b8a018c16781ad1a8201a402a851d0226014a012c05500d2009439f84cb009e2dc408991a11689013e00080c100d2009439f84cb1a8e0044005862f000a0154335804f00b63a7c540405b974a01a2027c0c100d2009414a8081009e044c121802f1949013e0608069004a1cfc265805500b631f2012c0550a3a0204042807d010e31f40278025011201a414a8069018206ec02a867b19050226000805518de04ac63e82cf0cd60cdc1e083cd0502035c0008069018206ec00580110c5e3f7c7838037076a0e5a027c00100aa1474040808500fa021c63e8c6f025601a406081bb11260044005862f000a18ac1c68d050d5e0dd495780891fca3a1c0f881f91fae3f6c135804e8113000402a8088804b015428e8081010a01f40438c7d18de04ac03480c103760b3c047800101820044005862f000a18ac7f086ad1b4e009424d408f8002015403e8089859e19ac06b408780d2021414a80c102261c041218ca4810b01a402a8b7102261c045be407d80020044005862f000a19ac74f80550a3a01a4042807d1502044c3808a8a810b01a402a8bd702261c045f1407d818201a40db80810b36015403e408180aa14740348c3d022602043808c44810301a45b28055187a044c4a3404180d20154020400380020044005862f000a000a03fc0010c8e172c2e480690dca004203dc0010b1e0044005862f000a19ac0b98c59000704943848002805f000439f84cb00d20a9c24c87370de60044238812b028200ba03cc18316f9002e005805510ba015400586d880cf03040348d1900ce06ec5cf4077a5f22d22037cd4100a501b62b9800080d716ec1d682c9078e024c7e5400b8002002c03582cf0cd60c4418b8269051e039445b400b800201ac167866b001601b445b406b800219ac167831124860c5a034c001014a2c745868ad9158e214c5984063800219ac00580ae80c3026c58e405780d6081407081f71f19013600080110c5e195c001402380020044317816100aa047c00380050c5603546d38023009a07dc06c404d82c2015408f8f768047058402a811f1ced001e048827902fd000e0008005000602745f38055023e001c02680231746276c4ee81051389008e02682af00aa047c060802300ae018410281f903ea39e2030c40b038e049c0d0875f0e89015e0118d8d1f5a39f47d48fa503ee0b0c7c68f75024e35a40ac4007800e013602a885c800f015428e8007009a2c7448f892510a624ca026c055023e0a5438c86e70de601344b48905005e073c011404d80021c6437784910dce1bcc14a8055023e00442388771088610ac483894b0046073c15682e11305001e49d891d126a24fc034893c800b000402a8011003a12342688007023e001413f81dd041a254c4bd85bc800b0004003815b0bba088c3278055023e00442f2838d070e00dc1b583e7039a001491f91fb2462105c02640058002194433580050626069c1d440078ca201540cc800680ab00042458010809f00040f1807b0bd62c2a012c0010cd6020416d400d8002013c012800d00c20f1428e856300a2159c02b80630b1e194c2cf9189061a171423885df00de114c2288367099e124419b87ef00a9018e0008563009e009400680510ace015c030851d00ee177c172807906d20cdc1aa838700c61b140fa81f70d6a3b5203cc51d00df06d40374077875e0dac0da833700c501be205806f04be2df2031c0771822018c6374077890223aa013c113016a041a006c563004a1474027800d00ae01840dd806f182e32dc0138b7c80df018c6088c331afe2d5a031c1d3191205445b84061961a) (ReplayFast.packedGroup 6 0x2400080830a3a004c00b8b110f3a2b6a00bc0090002020c28e80171952300c6404017852a001430881d104be1664442840b05aa01dc72240138002020c5b88b8108e22b2438381d3004e1cfc0f981468023130c0208ca901822df4007c1d105ba003c8224005800a00dc0088deb002646bc037804700a9004e00083910026005c0f0804b01b9004e0008009231a0e441be80bd017e078c2dd82c900a10046000838d006e0e1c002804901060e441be918d080e36045e180bd017e03ec0f08bc101d601aa002c00101060012007c915110a102c00d400b971e2cec64c4009812a0006000800b013201b40e38009071e0ddc00f809701820044076800f0f5a429442684611c89002e00f80090002419c005806d06ee0e3c0e380c1001e0044852846108ba391406390aa80232304019400ba0ce025c004802100220d8422e8013208a0064026812f015a063c0054019803e025c000808b0032441a009c02120ce004422e8461012e078c426818b201100460498653012e0004008802d003200bc0f181e1122a08bc41f818b162602a48a08013225500be0169045005e0194895402f803e00241bc80aa805b007c04b802d0011008600f80970012000465480d922120084016d103045e0de4174863905ea442a010c01f012e14e429a9045107e442a00fc00100dd006602180c08013025c0178008801f00040e3806f03fa036484c4009a0ca0064000806f20ce003c036809300ce0e6c83086530bbe0f54004846305d20b24060804309a2441a007c019001e030400081c700de004400f82f9215642640c580ad0086078c6f1401f81aa2e7c3e3807c80330004037822f003204cc3db80c10f820dfc3d64019881e103405c822f000201bc00c806d0126019c32985df06d60dcc31c805c8033419c0008011038e05dc0de80a5137a0b742709118801f00040e3906700de13844de90a501de4262004c45d01e1000600f80010012003c06780cb026203043d6863900da1c7a007c00f0012000400f8097002222648d692af0bae00ac06680c5026616ec00c863311fe03242a14019a08a0b7c07c80ae801f4acc004c73d0003025c00f8001018a02740ed8009001600dc00080e90196025c0a6837f06f2024c02280d680174114008803120021f9488a8021222d002601b8001019603140ed8097013a007c82285d3020204c40b887c9005602d409987e513310006000809100be0e3c279400180be01b42b1801f208a025c00880390a3a000406086870059000602f8389071e02c402f803920ce0e3c832837f00da007c82280970002002c268801d00322c74004800f007e326a00cc4e1006a1f54654400b812e0ba2000c5a100e200e428e906700be0e3c1c4806d0002025c00f80110ba6018c0438059048a03dc03f839f001601743a080530135002e2d180ad003a002c00c40598bba168411a805880c7168404b80630c9a06341f08073266a0234199803a811b419c00881030fc204c400e818f1bd223fc21f8c7b006a31ba038c0010bc2018c3298655032900e6833805f07120dfc0008097064a41842e9807f05d200e202fc001003e0372000c04b011a025c02f8093008a0dcc04c9067003e30bc356815723f6467c08d82c9000211ec65440458132419c03385df0bc2024c32981b5012e004431e839306d60ecc18c832b05d21ebc38f8241026a04cc35c80cf017204c40228071040603cc299405f809601b40e581a300be194c32a86c680bf012c02f918c806302bc06481d1006102c62d083e680bf0e24036871f071e0dfc10c80bb017e038c09884f309b2017a00fc0d11b1a037c05880850186018c00f818c8163034406f8d8d00222454205822f107e21340c6809300ba02dc01c9137215202c488b40b780ba004489690a5222a02c610181bb00da02c201cc05d002203841018039214606ec0724039815e02dc2d2845b00da00e40a78bac81c34474082900c80bb0bd402e40df818a032c52840d19b1a106c04280c300c6194c32a87cd02cd0176064911c80a7417c21f8f7e805b05f4060802d0376014a016c63d02fa00b4029c07d00a62e7a016c4d500ba13dc5944011812e340407e80d1005a024c03386530bbe00441b583af029a102c17482c8802300b404986550ca6030400880f501bd00b607080fd04e603440f0802d04ea0304099884d00da03fc896911d201a44dc082c461016d03fe0388b3118162d0463340fd83c6038207cd04503da094c2a087aa8023071c162801081e3138464d40ef88ba036204bc079012d03b64fc840b10410396036807081c3030406fc25f176901460288ce2815b062c20840a9a25a198488a4045a23a011405b403d807a02b40549100807b02b405490a32236447401e8f4c81bb1f04060400d8bea17dc012400380060032028c00300a100c600180308027000c009400980060022021c0030085036600181e48003096400040d780061bea06ac0030a09032e001856a8193000c2bc40c580062b92061c761000102e600182f6816f000c4c740b58006057a058c0030f6102be00187588153000c3a440a5800609da051c0030b6d027600188428137000c28740998772000204bc3b70001025624680008127462400040918cd20002047c627000102263128000810f188c00040858c2a0002041c48b000102060018c1080ff)) (q (ReplayFast.packedGroup 4 0x2cc0e487c90079003e00191ad005600a495780cd0002004404492b3019e2ee408181df0b76029c0074011800646b40158029255e033c06692b300d202140ef85bb0266003e16480af20b9002e35680028013000c3568003235a00a495780cd00121c7c062872b08ad0026004800300da4abc6f980cd0d5a031439580aa8013000c000800900f20e44036806f038e213422b40099a82316400192af019e03348d6802b00522d6c0ef81330b760b24735400598f614740308b1d000211c400580db0fa604542898e2c80070304004800500f2000c8354005801200040028083002200640078041010201d4009807b10a6015a009c7a700e9003e0608009000a004400c80010106004c00d800f19522bec0a88016803700040418b7080270024002801100320004041851d08e2006c654800f1576034c272400f801200140088019001e004a00dc009000a004400c800101061474272875d0e7238a438040198002020c28e8c7b003e030400d8061003224dc0bd401b99522ddc0078c9e8023002400080830a3a00140088c7b0036007c06080211952003c5bb4021898e007200fcb1d0252010200dcc9f003300040418b1d18f614746018b988023001400880c10027000404180130082020403a807b052a184c09587b50dea0ac40e8805a8027) (q (ReplayFast.packedGroup 3 0x407381de8003000c95791ad2566001400080031b4e033c081802b1772023c01d800b018a147c22b4005800646b401592af019e005405d80cd0002004432986550502003c2dc869500260284002855b06de238c1f04005801e000c8d6810300564acc95780cf177200046d38011011200ec2a981cf09fa1954140801d0c820244005800908e2020c28e800d000a10743ae84e7082a0e5c19b86bf010200940278007014605944bb4013800646b40158029255e033400080110caa040c95980cf1772369c044803b001e04042eb828109fa16e400986530e3e0b02009c02b002a000c06680cf177202ec6d3931d013e) (ReplayFast.packedGroup 0 0x46000c6d392b3255e46b406680cf005200ac0818bb9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31948 : (runProg 6 (evenMask 217) (s31948,get4 s31948 0) p31948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31948 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R Z7248 u28 28),(R u1 Z5 1)⟩,⟨Z1030,(R (R Z5148 u84 84) u107 107),Z1030,Z1030⟩,⟨(R u71 Z2010 71),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R Z6456 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4459 u56 56) u120 120),(R (R Z7483 u16 16) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5274 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u12 Z2255 12),(R Z5782 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3327,Z6745,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4906 u84 84) u91 91),(R Z7688 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5381 u90 90) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z6883,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1856 100),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2732,Z6172,Z2732,Z2732⟩,⟨Z3809,(R (R Z7073 u16 16) u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4284 u90 90) u109 109),(R (R Z7293 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1083,(R Z5176 u84 84),Z1083,Z1083⟩,⟨(R u100 Z2067 100),(R (R Z5635 u56 56) u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6532,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z295,(R Z4596 u107 107),Z7521,Z295⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5297 u127 127),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2318,(R Z5802 u107 107),Z2318,Z2318⟩,⟨Z3386,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4941 u90 90),(R Z7743 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1674 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2598,Z5956,Z2598,Z2598⟩,⟨Z3645,(R (R Z6933 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,(R Z5497 u91 91),Z1873,Z1873⟩,⟨(R u126 Z2818 126),Z6248,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,Z7104,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4336 u91 91) u107 107),(R (R Z7409 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1121,(R Z5198 u90 90),Z1121,Z1121⟩,⟨Z2157,(R Z5718 u107 107),Z2157,Z2157⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6612,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4636 u109 109) u117 117),Z7566,(R u71 Z324 71)⟩,⟨Z1459,(R (R Z5321 u90 90) u91 91),Z1459,Z1459⟩,⟨Z2404,(R (R Z5824 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3491,Z6807,Z3491,Z3491⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4961 u91 91),Z7779,(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1736 u36 36),(R (R Z5426 u91 91) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,Z6020,Z2632,Z2632⟩,⟨Z3716,Z6978,Z3716,Z3716⟩⟩,⟨⟨Z897,(R (R Z5086 u84 84) u90 90),Z897,Z897⟩,⟨Z1925,(R Z5516 u93 93),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R Z6316 u16 16) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3886,(R (R Z7173 u16 16) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4372 u93 93),(R (R (R Z7446 u16 16) u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2198,Z2198⟩,⟨Z3231,Z6708,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R Z4706 u127 127),Z7603,(R u7 Z344 7)⟩,⟨Z1566,(R Z5345 u90 90),Z1566,Z1566⟩,⟨Z2459,(R Z5843 u117 117),Z2459,Z2459⟩,⟨Z3545,Z6838,Z3545,Z3545⟩⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨Z1765,(R Z5459 u91 91),Z1765,Z1765⟩,⟨Z2665,Z6103,Z2665,Z2665⟩,⟨Z3762,(R (R Z7038 u16 16) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5109 u84 84) u93 93),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1971 u110 110),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),Z6384,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4123 u84 84),Z7210,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R Z7254 u28 28),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5153 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6472,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z265,(R Z4554 u107 107),(R Z7491 u28 28),Z265⟩,⟨Z1222,(R (R Z5281 u107 107) u117 117),Z1222,Z1222⟩,⟨Z2280,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2280,Z2280⟩,⟨Z3337,Z6751,Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4914 u84 84),(R Z7695 u28 28),Z436⟩,⟨Z1643,(R (R Z5385 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2560,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2560,Z2560⟩,⟨Z3611,Z6904,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1860 100),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2741,Z6188,Z2741,Z2741⟩,⟨Z3830,(R (R Z7080 u16 16) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4300 u90 90) u117 117),(R (R Z7298 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R (R Z5182 u84 84) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,(R (R Z5644 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3106,(R Z6552 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z304 7),(R Z4604 u107 107),(R Z7527 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5302 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,(R (R Z6788 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z499 12),(R Z4945 u90 90),(R Z7751 u28 28),(R u12 Z499 12)⟩,⟨(R u65 Z1692 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R (R Z5972 u16 16) u80 80),Z2607,Z2607⟩,⟨Z3665,(R (R Z6937 u16 16) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5501 u91 91),Z1888,Z1888⟩,⟨Z2838,Z6264,Z2838,Z2838⟩,⟨Z3873,Z7119,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4342 u91 91),(R (R Z7419 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1126,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1126,Z1126⟩,⟨Z2162,(R Z5726 u109 109),Z2162,Z2162⟩,⟨(R u62 Z3191 62),Z6636,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4647 u109 109) u127 127),Z7584,(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2415,Z2415⟩,⟨Z3503,Z6815,Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z4968 u93 93),Z7796,Z606⟩,⟨Z1744,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1744,Z1744⟩,⟨Z2643,Z6040,Z2643,Z2643⟩,⟨Z3724,Z6990,Z3724,Z3724⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5091 u84 84) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1929,(R (R Z5534 u93 93) u109 109),Z1929,Z1929⟩,⟨(R u57 Z2943 57),(R (R Z6328 u16 16) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4060 u90 90),(R (R Z7189 u16 16) u80 80),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4392 u93 93) u109 109),(R (R (R Z7450 u16 16) u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z5755 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3302 126),Z6717,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u117 117),Z7615,(R u71 Z366 71)⟩,⟨Z1577,(R (R Z5351 u90 90) u127 127),Z1577,Z1577⟩,⟨Z2485,(R (R Z5850 u56 56) u120 120),Z2485,Z2485⟩,⟨Z3564,(R Z6845 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5012 u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1791,(R (R Z5463 u91 91) u127 127),Z1791,Z1791⟩,⟨Z2675,(R (R Z6112 u16 16) u80 80),Z2675,Z2675⟩,⟨Z3778,(R Z7043 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z973,(R (R (R Z5114 u84 84) u93 93) u127 127),Z973,Z973⟩,⟨Z1977,(R (R Z5559 u93 93) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6404,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4150 u84 84),Z7216,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4260 u90 90) u93 93),Z7261,(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R (R Z5163 u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6492,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,(R (R Z4579 u56 56) u120 120),Z7499,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5286 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2297,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2297,Z2297⟩,⟨Z3353,Z6760,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z453 12),(R Z4921 u90 90),Z7732,(R u12 Z453 12)⟩,⟨(R Z1655 u80 80),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2573,Z5898,Z2573,Z2573⟩,⟨Z3616,Z6919,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5039 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1864 100),(R Z5489 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2777 62),Z6208,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3839,Z7088,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z35,(R Z4306 u90 90),(R Z7322 u28 28),Z35⟩,⟨Z1106,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1106,Z1106⟩,⟨(R u57 Z2095 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3118,Z6576,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4610 u56 56) u107 107) u120 120),Z7533,(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R Z5309 u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2360 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z6793,Z3443,Z3443⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4950 u90 90),(R Z7755 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,Z5988,Z2612,Z2612⟩,⟨Z3689,(R Z6949 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1897,Z1897⟩,⟨Z2851,Z6284,Z2851,Z2851⟩,⟨Z3877,(R Z7133 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4354 u91 91) u117 117),(R (R Z7436 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5209 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),Z5736,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3199 126),Z6656,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4662 u56 56) u120 120),(R Z7588 u28 28),(R u71 Z332 71)⟩,⟨(R u126 Z1546 126),(R (R Z5333 u90 90) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3515,Z6820,Z3515,Z3515⟩⟩,⟨⟨Z620,(R (R Z4975 u93 93) u117 117),Z7830,Z620⟩,⟨(R u100 Z1752 100),(R Z5437 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2649,Z6056,Z2649,Z2649⟩,⟨Z3738,(R Z6995 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z926,(R (R Z5097 u84 84) u91 91),Z926,Z926⟩,⟨Z1943,(R Z5540 u93 93),Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R (R Z6348 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4088 u107 107),(R (R Z7198 u16 16) u80 80),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4406 u93 93) u117 117),(R (R Z7457 u16 16) u80 80),(R Z164 u36 36)⟩,⟨(R u71 Z1171 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R (R Z5760 u107 107) u127 127),Z2242,Z2242⟩,⟨Z3317,Z6722,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4722 u56 56) u120 120),Z7630,(R u1 Z392 1)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3570,Z6850,Z3570,Z3570⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5016,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u100 Z1847 100),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2700 100),Z6128,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3784,(R (R Z7053 u16 16) u80 80),Z3784,Z3784⟩⟩,⟨⟨Z980,(R Z5120 u84 84),Z980,Z980⟩,⟨(R u7 Z1987 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6424,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4172 u84 84),Z7223,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4278 u90 90) u107 107),Z7287,(R u65 Z23 65)⟩,⟨Z1076,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1076,Z1076⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R Z5629 u56 56) u109 109) u120 120),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨Z290,(R (R Z4590 u107 107) u109 109),(R Z7512 u28 28),Z290⟩,⟨(R u57 Z1245 57),Z5292,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,(R Z5796 u107 107),Z2308,Z2308⟩,⟨Z3380,Z6772,Z3380,Z3380⟩⟩,⟨⟨Z484,Z4931,(R Z7738 u28 28),Z484⟩,⟨Z1659,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1659,Z1659⟩,⟨Z2584,Z5926,Z2584,Z2584⟩,⟨Z3633,Z6926,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5048 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1868 100),(R (R Z5493 u91 91) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 Z2790 62),Z6232,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z7093,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4330 u91 91),(R (R Z7400 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5192 u84 84) u127 127),Z1114,Z1114⟩,⟨Z2141,Z5711,Z2141,Z2141⟩,⟨Z3123,Z6592,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4618 u107 107) u127 127),Z7560,(R u71 Z319 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5317 u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2367 62),(R (R Z5816 u107 107) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,Z6799,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z550 12),(R Z4955 u91 91),(R Z7766 u28 28),(R u12 Z550 12)⟩,⟨Z1718,(R (R (R Z5422 u91 91) u93 93) u107 107),Z1718,Z1718⟩,⟨Z2623,Z6004,Z2623,Z2623⟩,⟨Z3708,Z6958,Z3708,Z3708⟩⟩,⟨⟨Z877,(R (R Z5075 u84 84) u90 90),Z877,Z877⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5511 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6304 u16 16) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3881,Z7160,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R (R Z7440 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6684,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4683 u56 56) u120 120),(R Z7594 u28 28),(R u7 Z337 7)⟩,⟨Z1558,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1558,Z1558⟩,⟨(R (R Z2452 u107 107) u127 127),Z5838,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3522,Z6832,Z3522,Z3522⟩⟩,⟨⟨(R Z646 u93 93),(R Z4990 u127 127),Z7842,(R Z646 u93 93)⟩,⟨Z1756,(R Z5441 u91 91),Z1756,Z1756⟩,⟨Z2661,Z6080,Z2661,Z2661⟩,⟨Z3756,Z7021,Z3756,Z3756⟩⟩,⟨⟨Z942,(R (R Z5102 u84 84) u93 93),Z942,Z942⟩,⟨Z1954,(R (R Z5550 u93 93) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z6368,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4109 u56 56) u120 120),Z7203,(R (R Z4109 u56 56) u120 120),(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4416 u93 93),(R (R Z7475 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨Z2248,Z5768,Z2248,Z2248⟩,⟨Z3321,Z6734,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4727 u56 56) u120 120) u127 127),Z7641,(R u65 Z415 65)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5376 u90 90),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z6868,Z3579,Z3579⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5021 u107 107) u109 109),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u100 Z1851 100),(R (R Z5475 u91 91) u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2723,Z6148,Z2723,Z2723⟩,⟨Z3791,(R (R Z7069 u16 16) u80 80),Z3791,Z3791⟩⟩,⟨⟨Z989,(R (R Z5126 u84 84) u127 127),Z989,Z989⟩,⟨(R u7 Z1995 7),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6440,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4186 u84 84) u127 127),Z7237,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u117 117),(R Z7250 u28 28),(R u1 Z6 1)⟩,⟨Z1032,(R (R Z5149 u84 84) u109 109),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6460,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R (R Z7484 u16 16) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5277 u107 107) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2258 12),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3328,Z6746,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z4910 u84 84),(R Z7690 u28 28),(R u65 Z427 65)⟩,⟨Z1633,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1633,Z1633⟩,⟨(R u121 Z2547 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R (R Z6886 u16 16) u80 80),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5028 u107 107) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1857 100),(R (R Z5481 u91 91) u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2735,(R (R Z6176 u16 16) u80 80),Z2735,Z2735⟩,⟨Z3820,(R (R Z7075 u16 16) u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4286 u90 90),(R (R Z7294 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1086,(R (R Z5179 u84 84) u117 117),Z1086,Z1086⟩,⟨(R u100 Z2069 100),(R Z5637 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3102,(R Z6536 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z296,(R Z4598 u107 107),(R Z7522 u28 28),Z296⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5299 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2319,(R (R Z5803 u107 107) u117 117),Z2319,Z2319⟩,⟨Z3388,(R (R Z6784 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z491 u90 90),(R Z4942 u90 90),(R Z7745 u28 28),(R Z491 u90 90)⟩,⟨(R u1 Z1677 1),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2599,Z5960,Z2599,Z2599⟩,⟨Z3649,(R (R Z6934 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5058 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R (R Z5498 u91 91) u127 127),Z1876,Z1876⟩,⟨Z2825,Z6252,Z2825,Z2825⟩,⟨Z3864,Z7105,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4338 u91 91) u109 109),(R (R Z7412 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1123,(R (R Z5199 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2159,(R Z5720 u107 107),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6620,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7568 u28 28),(R u71 Z325 71)⟩,⟨Z1461,(R (R Z5322 u90 90) u91 91),Z1461,Z1461⟩,⟨Z2407,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2407,Z2407⟩,⟨Z3498,(R Z6808 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R Z4963 u56 56) u91 91) u120 120),Z7780,(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u100 Z1740 100),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2633,Z6024,Z2633,Z2633⟩,⟨Z3718,Z6980,Z3718,Z3718⟩⟩,⟨⟨Z909,(R (R (R Z5087 u84 84) u90 90) u127 127),Z909,Z909⟩,⟨Z1926,(R (R Z5517 u93 93) u117 117),Z1926,Z1926⟩,⟨(R u57 Z2940 57),(R (R Z6320 u16 16) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3966,Z7175,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4384 u93 93),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5229 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,(R Z5752 u127 127),Z2200,Z2200⟩,⟨(R Z3232 u64 64),Z6709,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4707 u127 127),Z7604,(R u71 Z361 71)⟩,⟨Z1568,(R Z5346 u90 90),Z1568,Z1568⟩,⟨(R Z2475 u64 64),(R (R Z5844 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,(R Z6839 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z657,Z5006,Z657,Z657⟩,⟨(R Z1787 u36 36),(R (R Z5460 u91 91) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2666,Z6104,Z2666,Z2666⟩,⟨Z3763,Z7039,Z3763,Z3763⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5110 u84 84) u93 93),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1974 u110 110),(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2957 121),Z6392,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7211,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4252 u127 127),(R Z7255 u28 28),(R u1 Z16 1)⟩,⟨Z1046,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6476,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z267,(R Z4555 u107 107),Z7492,Z267⟩,⟨(R Z1229 u84 84),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2282 100),(R (R Z5789 u107 107) u109 109),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3339,Z6753,Z3339,Z3339⟩⟩,⟨⟨Z440,(R Z4915 u84 84),(R Z7696 u28 28),Z440⟩,⟨Z1650,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1650,Z1650⟩,⟨Z2563,Z5878,Z2563,Z2563⟩,⟨Z3613,Z6905,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5035 u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1861 100),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2744,Z6192,Z2744,Z2744⟩,⟨Z3833,Z7082,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R Z7300 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R (R Z5183 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5646 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,(R Z6560 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4607 u107 107) u117 117),(R Z7528 u28 28),(R u7 Z305 7)⟩,⟨Z1358,(R (R Z5304 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u62 Z2354 62),(R Z5809 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3433,(R (R Z6789 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z503 12),(R Z4946 u90 90),(R Z7752 u28 28),(R u12 Z503 12)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z5976,Z2608,Z2608⟩,⟨Z3666,(R (R Z6939 u16 16) u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),(R Z5066 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5502 u91 91) u127 127),Z1893,Z1893⟩,⟨Z2839,Z6268,Z2839,Z2839⟩,⟨Z3874,Z7124,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4346 u91 91),(R (R Z7420 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1127,(R Z5206 u90 90),Z1127,Z1127⟩,⟨Z2164,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2164,Z2164⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6644,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4648 u109 109) u127 127),Z7585,(R u71 Z329 71)⟩,⟨(R Z1471 u30 30),(R (R Z5327 u90 90) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2417,(R (R Z5831 u109 109) u127 127),Z2417,Z2417⟩,⟨Z3505,Z6816,Z3505,Z3505⟩⟩,⟨⟨Z609,(R (R Z4970 u93 93) u107 107),Z7817,Z609⟩,⟨Z1746,(R Z5433 u91 91),Z1746,Z1746⟩,⟨Z2645,(R (R Z6044 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3733,Z6991,Z3733,Z3733⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5092 u84 84) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z5537 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2944 57),(R (R Z6332 u16 16) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4064 u91 91),(R (R (R Z7192 u16 16) u28 28) u80 80),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R Z4396 u93 93),(R (R (R Z7451 u16 16) u28 28) u80 80),Z141⟩,⟨(R u71 Z1165 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2208,(R Z5756 u107 107),Z2208,Z2208⟩,⟨(R u126 Z3303 126),Z6718,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4718 u117 117) u127 127),Z7621,(R u71 Z367 71)⟩,⟨Z1578,(R Z5363 u90 90),Z1578,Z1578⟩,⟨(R Z2501 u110 110),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3566,(R Z6846 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),(R Z5013 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1817 u107 107),(R (R Z5465 u91 91) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2681,Z6116,Z2681,Z2681⟩,⟨Z3780,Z7046,Z3780,Z3780⟩⟩,⟨⟨Z974,(R Z5116 u84 84),Z974,Z974⟩,⟨(R u7 Z1981 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6408,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7219,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4264 u90 90),Z7262,(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5167 u84 84) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2024,(R Z5616 u127 127),Z2024,Z2024⟩,⟨(R u57 Z3034 57),(R Z6496 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z271,(R (R Z4580 u56 56) u120 120),(R Z7502 u28 28),Z271⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5287 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2299,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2299,Z2299⟩,⟨Z3372,Z6761,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),Z4926,(R Z7733 u28 28),(R u12 Z456 12)⟩,⟨(R Z1656 u80 80),(R (R Z5390 u90 90) u109 109),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2576,Z5902,Z2576,Z2576⟩,⟨Z3619,Z6920,Z3619,Z3619⟩⟩,⟨⟨(R Z754 u80 80),(R Z5041 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1865 100),(R (R Z5490 u91 91) u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2780 62),Z6212,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3840,Z7089,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4310 u90 90) u127 127),(R Z7333 u28 28),(R u1 Z36 1)⟩,⟨Z1108,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,Z6580,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4611 u56 56) u107 107) u120 120),Z7535,(R u7 Z316 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5310 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,Z6794,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4951 u90 90) u127 127),(R Z7760 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5418 u91 91) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z5992 u28 28),Z2613,Z2613⟩,⟨Z3690,Z6953,Z3690,Z3690⟩⟩,⟨⟨Z859,(R Z5071 u84 84),Z859,Z859⟩,⟨Z1898,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1898,Z1898⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6292,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3878,(R Z7134 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4356 u91 91) u117 117),(R (R Z7437 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5211 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u110 110),(R (R Z5740 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3201 126),Z6664,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4663 u56 56) u120 120),(R Z7590 u28 28),(R u71 Z333 71)⟩,⟨Z1553,(R (R Z5334 u90 90) u93 93),Z1553,Z1553⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3517,Z6822,Z3517,Z3517⟩⟩,⟨⟨Z621,(R (R (R Z4976 u56 56) u93 93) u120 120),Z7831,Z621⟩,⟨(R u100 Z1753 100),(R Z5438 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2655,Z6060,Z2655,Z2655⟩,⟨Z3739,(R Z6996 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z935,(R (R (R Z5098 u84 84) u91 91) u117 117),Z935,Z935⟩,⟨Z1948,(R (R Z5541 u93 93) u127 127),Z1948,Z1948⟩,⟨(R u57 Z2948 57),Z6352,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4100,(R (R Z7199 u16 16) u80 80),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4408 u93 93) u117 117),(R (R Z7458 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5246 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z5761 u109 109),Z2243,Z2243⟩,⟨Z3318,Z6724,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4723 u56 56) u120 120),Z7631,(R u1 Z398 1)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5371 u90 90),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z5858 u117 117),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3572,Z6863,Z3572,Z3572⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5018 u56 56) u120 120),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u100 Z1848 100),(R (R Z5472 u91 91) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2706 100),(R Z6131 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3786,Z7055,Z3786,Z3786⟩⟩,⟨⟨Z982,(R Z5121 u84 84),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z5566 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),Z7224,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4279 u90 90) u107 107),Z7290,(R u65 Z24 65)⟩,⟨Z1077,(R Z5172 u84 84),Z1077,Z1077⟩,⟨(R Z2054 u56 56),(R (R Z5631 u109 109) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3092 u64 64),Z6516,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z292,(R (R Z4591 u107 107) u109 109),Z7515,Z292⟩,⟨(R u57 Z1248 57),(R Z5294 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2310,Z2310⟩,⟨Z3382,(R (R Z6779 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4934 u56 56) u120 120),(R Z7739 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z5930,Z2585,Z2585⟩,⟨Z3635,Z6930,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R Z5050 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1869 100),(R Z5494 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 Z2792 62),(R (R Z6236 u16 16) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,Z7096,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4331 u91 91),(R (R Z7405 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z5193 u90 90) u91 91),Z1115,Z1115⟩,⟨Z2143,(R Z5713 u117 117),Z2143,Z2143⟩,⟨Z3124,Z6596,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4619 u107 107) u127 127),Z7561,(R u71 Z320 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2368 62),(R Z5817 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,Z6802,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z555 12),(R Z4956 u91 91),(R Z7767 u28 28),(R u12 Z555 12)⟩,⟨Z1729,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1729,Z1729⟩,⟨Z2625,Z6008,Z2625,Z2625⟩,⟨Z3710,Z6960,Z3710,Z3710⟩⟩,⟨⟨Z879,(R (R (R Z5079 u84 84) u90 90) u107 107),Z879,Z879⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5513 u93 93) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6308 u16 16) u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3882,Z7162,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4362 u91 91),(R (R Z7442 u16 16) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2191,(R Z5748 u117 117),Z2191,Z2191⟩,⟨Z3228,Z6688,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4684 u56 56) u120 120),(R Z7595 u28 28),(R u7 Z338 7)⟩,⟨Z1559,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1559,Z1559⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z5840 u56 56) u120 120),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3524,Z6835,Z3524,Z3524⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5002,Z7848,(R (R Z649 u93 93) u109 109)⟩,⟨Z1757,(R (R Z5442 u91 91) u127 127),Z1757,Z1757⟩,⟨Z2662,Z6084,Z2662,Z2662⟩,⟨Z3758,Z7035,Z3758,Z3758⟩⟩,⟨⟨Z943,(R (R Z5105 u84 84) u93 93),Z943,Z943⟩,⟨Z1957,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6372,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4111 u56 56) u120 120),Z7204,(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4432,(R (R Z7476 u16 16) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5269 u109 109),Z1182,Z1182⟩,⟨(R u12 Z2249 12),(R (R Z5771 u56 56) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,Z6735,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z4730 u127 127),(R Z7643 u28 28),(R u65 Z418 65)⟩,⟨Z1606,(R Z5377 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z5862 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6878,Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z5022 u107 107),Z705,Z705⟩,⟨(R u100 Z1852 100),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2725,Z6152,Z2725,Z2725⟩,⟨Z3803,(R (R Z7070 u16 16) u80 80),Z3803,Z3803⟩⟩,⟨⟨(R Z992 u28 28),(R Z5141 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1996 7),(R Z5575 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6444,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4216,(R Z7238 u28 28),Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4243 u56 56) u120 120),(R Z7251 u28 28),(R u1 Z7 1)⟩,⟨Z1038,(R Z5150 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6464,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4524 u109 109),(R (R Z7486 u16 16) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5278 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u12 Z2261 12),(R (R Z5785 u117 117) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3331,(R (R Z6749 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R Z7693 u28 28),(R u65 Z428 65)⟩,⟨Z1637,(R (R Z5383 u90 90) u107 107),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z6895,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R Z5029 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1858 100),(R (R Z5482 u91 91) u109 109),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2738,Z6180,Z2738,Z2738⟩,⟨Z3823,(R (R Z7076 u16 16) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4288 u90 90),(R (R Z7295 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1088,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨(R u100 Z2074 100),(R (R Z5640 u56 56) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3103,(R Z6544 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z297,(R Z4602 u107 107),(R Z7524 u28 28),Z297⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5300 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2320,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2320,Z2320⟩,⟨Z3390,(R (R Z6786 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4943 u90 90) u107 107),(R Z7747 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1678 1),(R Z5406 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2602,Z5964,Z2602,Z2602⟩,⟨Z3651,(R (R Z6935 u16 16) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5059 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5499 u91 91) u117 117),Z1879,Z1879⟩,⟨Z2836,(R Z6256 u28 28),Z2836,Z2836⟩,⟨Z3866,Z7107,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4339 u91 91) u109 109),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1124,(R Z5201 u90 90),Z1124,Z1124⟩,⟨Z2160,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2160,Z2160⟩,⟨(R u62 Z3181 62),Z6628,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7578 u28 28),(R u71 Z326 71)⟩,⟨Z1464,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1464,Z1464⟩,⟨Z2412,(R Z5826 u109 109),Z2412,Z2412⟩,⟨Z3500,Z6811,Z3500,Z3500⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z4965 u91 91) u127 127),Z7781,(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u100 Z1741 100),(R (R (R (R Z5428 u56 56) u91 91) u93 93) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2634,Z6028,Z2634,Z2634⟩,⟨Z3719,(R Z6982 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5088 u84 84) u91 91) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1927,(R Z5519 u93 93),Z1927,Z1927⟩,⟨(R u57 Z2941 57),(R (R Z6324 u16 16) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4052 u84 84),(R Z7178 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4388 u93 93) u107 107),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5230 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,(R (R Z5753 u107 107) u109 109),Z2202,Z2202⟩,⟨(R Z3233 u64 64),Z6712,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7612,(R u71 Z363 71)⟩,⟨Z1569,(R (R Z5348 u90 90) u117 117),Z1569,Z1569⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5846 u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3550,(R Z6841 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z659,(R Z5008 u117 117),Z659,Z659⟩,⟨(R Z1788 u36 36),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2668,Z6108,Z2668,Z2668⟩,⟨Z3775,Z7040,Z3775,Z3775⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1975 u110 110),(R (R Z5557 u93 93) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2958 121),Z6397,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7213,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4255 u90 90) u91 91),(R Z7256 u28 28),(R u1 Z17 1)⟩,⟨Z1047,(R (R Z5158 u84 84) u107 107),Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6484,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z268,(R Z4559 u109 109),Z7494,Z268⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5283 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),(R (R Z5790 u107 107) u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3341,(R Z6754 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z450,(R (R (R Z4918 u56 56) u84 84) u120 120),Z7715,Z450⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2564,Z5890,Z2564,Z2564⟩,⟨Z3614,Z6906,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),Z5036,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1862 100),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2745,(R Z6196 u28 28),Z2745,Z2745⟩,⟨Z3835,Z7084,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z7301 u16 16) u80 80),(R u65 Z33 65)⟩,⟨Z1103,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3116,(R Z6563 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4608 u107 107) u117 117),(R Z7529 u28 28),(R u7 Z308 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2356 62),(R (R Z5810 u107 107) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3437,(R (R Z6790 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z519,(R Z4947 u90 90),(R Z7753 u28 28),Z519⟩,⟨(R u65 Z1700 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z5980,Z2610,Z2610⟩,⟨Z3670,(R (R Z6940 u16 16) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R Z5068 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z1894,Z1894⟩,⟨Z2842,Z6272,Z2842,Z2842⟩,⟨Z3875,Z7126,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4350 u91 91),(R (R Z7421 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5207 u90 90) u127 127),Z1128,Z1128⟩,⟨Z2166,Z5733,Z2166,Z2166⟩,⟨(R u126 Z3195 126),Z6648,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4650,Z7586,(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2425,Z2425⟩,⟨Z3509,Z6817,Z3509,Z3509⟩⟩,⟨⟨Z615,(R (R Z4971 u93 93) u109 109),Z7821,Z615⟩,⟨(R u100 Z1749 100),(R (R Z5435 u91 91) u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2646,Z6048,Z2646,Z2646⟩,⟨Z3735,(R Z6992 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5094 u84 84) u91 91) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5538 u93 93) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R (R Z6336 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4068 u93 93),(R (R Z7193 u16 16) u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4402 u93 93),(R (R Z7455 u16 16) u80 80),(R u12 Z152 12)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R (R Z5757 u107 107) u117 117),Z2210,Z2210⟩,⟨(R u126 Z3306 126),Z6719,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4719 u117 117) u127 127),Z7622,(R u71 Z370 71)⟩,⟨Z1579,(R (R Z5364 u90 90) u107 107),Z1579,Z1579⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z5852 u127 127),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3568,(R Z6847 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z683,Z5014,Z683,Z683⟩,⟨(R u100 Z1845 100),(R Z5467 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2694,Z6120,Z2694,Z2694⟩,⟨Z3782,Z7047,Z3782,Z3782⟩⟩,⟨⟨Z976,(R Z5117 u84 84),Z976,Z976⟩,⟨(R u7 Z1984 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6412 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4162 u84 84),Z7220,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4276 u90 90),Z7278,(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2030,(R Z5618 u107 107),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z288,(R Z4586 u127 127),Z7508,Z288⟩,⟨(R u57 Z1239 57),(R (R Z5288 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,(R (R Z5794 u107 107) u109 109),Z2304,Z2304⟩,⟨Z3373,(R (R Z6764 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z459,Z4927,(R Z7734 u28 28),Z459⟩,⟨(R Z1657 u80 80),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2581,Z5906,Z2581,Z2581⟩,⟨Z3620,(R Z6922 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5044 u56 56) u120 120),Z811,Z811⟩,⟨(R u100 Z1866 100),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2781 62),Z6216,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z7091,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4316 u91 91) u93 93),(R Z7359 u28 28),(R u1 Z37 1)⟩,⟨Z1110,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1110,Z1110⟩,⟨(R u121 Z2119 121),(R Z5652 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,Z6584,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4612 u56 56) u107 107) u120 120),Z7545,(R u7 Z317 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2364 62),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z6795,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4952 u91 91) u93 93),(R Z7763 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1706,(R (R Z5420 u91 91) u93 93),Z1706,Z1706⟩,⟨Z2619,Z5996,Z2619,Z2619⟩,⟨Z3691,Z6955,Z3691,Z3691⟩⟩,⟨⟨Z864,(R (R Z5072 u84 84) u127 127),Z864,Z864⟩,⟨(R Z1919 u109 109),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6296 u16 16) u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3879,(R Z7136 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R (R Z7438 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z5214 u91 91) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R (R Z5744 u56 56) u120 120),Z2186,Z2186⟩,⟨(R u126 Z3203 126),Z6672,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,(R Z4672 u127 127),(R Z7591 u28 28),Z334⟩,⟨Z1554,(R (R Z5335 u90 90) u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3519,(R Z6829 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z623,(R (R Z4978 u93 93) u127 127),Z7840,Z623⟩,⟨(R u100 Z1754 100),(R (R Z5439 u91 91) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2658,Z6068,Z2658,Z2658⟩,⟨Z3741,Z7003,Z3741,Z3741⟩⟩,⟨⟨Z938,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z938,Z938⟩,⟨Z1950,(R (R Z5547 u93 93) u117 117),Z1950,Z1950⟩,⟨(R u121 Z2949 121),Z6356,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4104,(R (R Z7200 u16 16) u80 80),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R Z7462 u16 16) u80 80),Z194⟩,⟨(R u71 Z1174 71),(R Z5260 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z5762 u109 109),Z2245,Z2245⟩,⟨Z3319,Z6729,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4724 u56 56) u120 120),(R Z7633 u28 28),(R u1 Z404 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5373 u90 90) u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R (R Z5859 u117 117) u127 127),Z2507,Z2507⟩,⟨Z3574,Z6865,Z3574,Z3574⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5019,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u100 Z1849 100),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6136,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3787,Z7057,Z3787,Z3787⟩⟩,⟨⟨Z983,(R (R Z5123 u84 84) u117 117),Z983,Z983⟩,⟨(R u7 Z1992 7),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6432,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7227,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4280 u90 90) u107 107),Z7291,(R u65 Z25 65)⟩,⟨Z1079,(R Z5173 u84 84),Z1079,Z1079⟩,⟨(R (R Z2055 u36 36) u56 56),Z5632,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6524,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4592 u107 107) u109 109),Z7518,Z293⟩,⟨(R u57 Z1250 57),(R (R Z5295 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2313,(R Z5800 u107 107),Z2313,Z2313⟩,⟨Z3384,(R (R Z6780 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4937 u90 90) u91 91),(R Z7740 u28 28),(R Z488 u76 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,Z5934,Z2586,Z2586⟩,⟨Z3642,Z6931,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1870 100),(R (R Z5495 u91 91) u117 117),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2815 126),Z6240,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R Z7097 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4332 u91 91),(R (R Z7407 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1118,(R (R Z5194 u90 90) u93 93),Z1118,Z1118⟩,⟨Z2147,(R (R Z5714 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6600,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4624 u109 109),Z7563,(R u71 Z321 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5319 u90 90) u91 91) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2401,Z2401⟩,⟨Z3456,Z6804,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4957 u91 91) u107 107),(R Z7768 u28 28),(R u12 Z561 12)⟩,⟨(R Z1734 u36 36),(R (R Z5424 u91 91) u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2629,Z6012,Z2629,Z2629⟩,⟨Z3713,Z6969,Z3713,Z3713⟩⟩,⟨⟨Z882,(R (R Z5081 u84 84) u90 90),Z882,Z882⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5514 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6310 u16 16) u28 28) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3883,Z7168,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4364 u91 91),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5221 u91 91) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R (R Z5749 u117 117) u127 127),Z2194,Z2194⟩,⟨Z3229,Z6704,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4699 u56 56) u120 120),(R Z7596 u28 28),(R u7 Z340 7)⟩,⟨Z1560,(R Z5341 u90 90),Z1560,Z1560⟩,⟨Z2454,Z5841,Z2454,Z2454⟩,⟨Z3531,Z6836,Z3531,Z3531⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5003 u107 107),Z7849,(R (R Z650 u93 93) u109 109)⟩,⟨Z1758,(R (R Z5455 u91 91) u107 107),Z1758,Z1758⟩,⟨Z2663,Z6092,Z2663,Z2663⟩,⟨Z3759,Z7036,Z3759,Z3759⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5106 u84 84) u93 93) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1963,(R (R Z5552 u93 93) u107 107),Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z6376,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4112 u56 56) u120 120),(R Z7205 u28 28),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4434 u107 107),(R (R Z7477 u16 16) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨(R u12 Z2252 12),(R (R Z5776 u56 56) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3325,Z6737,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4904 u84 84),Z7685,(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z6880,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z5023 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1853 100),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2729,Z6160,Z2729,Z2729⟩,⟨Z3805,(R (R Z7071 u16 16) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R Z994 u28 28),(R (R Z5144 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6448,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4220 u107 107),Z7241,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4244 u56 56) u120 120),(R Z7253 u28 28),(R u1 Z13 1)⟩,⟨Z1041,(R Z5151 u84 84),Z1041,Z1041⟩,⟨(R u71 Z2016 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6468,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,(R (R Z4543 u56 56) u120 120),Z7490,Z247⟩,⟨Z1210,(R Z5279 u107 107),Z1210,Z1210⟩,⟨(R u100 Z2279 100),(R (R Z5786 u56 56) u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3333,Z6750,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4912 u84 84) u107 107),(R Z7694 u28 28),(R u65 Z431 65)⟩,⟨Z1639,(R (R Z5384 u90 90) u107 107),Z1639,Z1639⟩,⟨(R Z2556 u117 117),(R (R Z5871 u117 117) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5030 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1859 100),(R (R Z5483 u91 91) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2740,Z6184,Z2740,Z2740⟩,⟨Z3824,(R (R Z7078 u16 16) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4296 u90 90),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R Z5181 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2080 u120 120),(R Z5642 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3105,(R Z6548 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z298,(R Z4603 u107 107),(R Z7525 u28 28),Z298⟩,⟨(R Z1312 u28 28),Z5301,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2321,(R (R Z5807 u107 107) u117 117),Z2321,Z2321⟩,⟨Z3425,(R (R Z6787 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4944 u90 90) u109 109),(R Z7750 u28 28),Z493⟩,⟨(R u65 Z1689 65),(R (R Z5407 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z5968,Z2605,Z2605⟩,⟨Z3663,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5060 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1885,Z1885⟩,⟨Z2837,Z6260,Z2837,Z2837⟩,⟨Z3868,(R Z7118 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4340 u91 91) u109 109),(R (R Z7417 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1125,(R (R Z5204 u90 90) u117 117),Z1125,Z1125⟩,⟨Z2161,(R Z5723 u107 107),Z2161,Z2161⟩,⟨(R u62 Z3182 62),Z6632,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4646 u109 109) u127 127),Z7581,(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,(R (R Z5828 u109 109) u117 117),Z2413,Z2413⟩,⟨Z3501,Z6814,Z3501,Z3501⟩⟩,⟨⟨Z599,(R Z4966 u93 93),Z7791,Z599⟩,⟨Z1743,(R (R Z5429 u91 91) u93 93),Z1743,Z1743⟩,⟨Z2635,Z6036,Z2635,Z2635⟩,⟨Z3722,Z6988,Z3722,Z3722⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5089 u84 84) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5520 u93 93) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2942 57),(R (R Z6326 u16 16) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4056,(R (R Z7188 u16 16) u80 80),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4390 u93 93) u109 109),(R (R (R Z7449 u16 16) u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2206,(R Z5754 u107 107),Z2206,Z2206⟩,⟨(R Z3234 u64 64),(R (R Z6716 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7614,(R u71 Z364 71)⟩,⟨Z1574,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1574,Z1574⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3563,(R Z6844 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5009 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1790 u36 36),(R Z5462 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2670,(R (R Z6111 u16 16) u80 80),Z2670,Z2670⟩,⟨Z3776,Z7041,Z3776,Z3776⟩⟩,⟨⟨Z971,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z971,Z971⟩,⟨(R Z1976 u110 110),(R (R (R Z5558 u93 93) u107 107) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2959 121),Z6400,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4130 u84 84) u91 91),Z7214,(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4256 u90 90) u91 91),Z7258,(R u1 Z18 1)⟩,⟨Z1049,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R (R Z5605 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6488,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,Z4564,Z7497,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5285 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5791 u107 107) u109 109),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3351,Z6755,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z452 12),(R Z4919 u84 84),Z7727,(R u12 Z452 12)⟩,⟨Z1654,(R (R Z5388 u90 90) u107 107),Z1654,Z1654⟩,⟨Z2570,(R (R Z5894 u16 16) u80 80),Z2570,Z2570⟩,⟨Z3615,Z6916,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1863 100),(R Z5488 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2772,Z6200,Z2772,Z2772⟩,⟨Z3837,(R Z7085 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7303 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z5186 u84 84) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R (R Z5649 u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3117,Z6572,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4609 u56 56) u107 107) u120 120),(R Z7530 u28 28),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R Z5308 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2358 62),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3439,(R (R Z6791 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7754 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1701 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z5984,Z2611,Z2611⟩,⟨Z3675,(R (R Z6942 u16 16) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5069 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R Z5504 u91 91) u117 117),Z1895,Z1895⟩,⟨(R Z2850 u56 56),Z6276,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3876,(R Z7128 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4352 u91 91),(R (R Z7428 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5208 u91 91) u93 93),Z1129,Z1129⟩,⟨Z2171,(R (R Z5735 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6652,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,Z7587,(R u71 Z331 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,(R (R Z5833 u109 109) u117 117),Z2427,Z2427⟩,⟨Z3512,Z6818,Z3512,Z3512⟩⟩,⟨⟨Z618,(R Z4973 u93 93),Z7822,Z618⟩,⟨(R u100 Z1750 100),(R Z5436 u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2648,Z6052,Z2648,Z2648⟩,⟨Z3737,(R Z6993 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z917,(R (R Z5096 u84 84) u91 91),Z917,Z917⟩,⟨Z1942,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1942,Z1942⟩,⟨(R u57 Z2946 57),(R (R Z6340 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4084,(R (R Z7196 u16 16) u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4405 u93 93) u117 117),(R (R Z7456 u16 16) u80 80),(R u12 Z158 12)⟩,⟨(R u71 Z1169 71),(R Z5243 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2212,Z2212⟩,⟨(R (R Z3315 u120 120) u127 127),Z6720,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4720 u117 117) u127 127),Z7627,Z387⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5366 u90 90),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z5854 u56 56) u120 120),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3569,Z6849,Z3569,Z3569⟩⟩,⟨⟨Z695,Z5015,Z695,Z695⟩,⟨(R u100 Z1846 100),(R Z5468 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2695 100),Z6124,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3783,Z7048,Z3783,Z3783⟩⟩,⟨⟨Z977,(R (R Z5118 u84 84) u107 107),Z977,Z977⟩,⟨(R u7 Z1986 7),(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6416,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4171 u84 84),Z7222,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4277 u90 90) u107 107),Z7280,(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2052 u36 36),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6508,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4589 u107 107) u109 109),Z7510,Z289⟩,⟨(R u57 Z1242 57),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2306,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2306,Z2306⟩,⟨Z3378,Z6770,Z3378,Z3378⟩⟩,⟨⟨Z473,(R Z4929 u109 109),(R Z7737 u28 28),Z473⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2582,Z5918,Z2582,Z2582⟩,⟨Z3632,Z6925,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R Z5047 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1867 100),(R Z5492 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2789 62),Z6224,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,Z7092,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4328 u91 91),(R (R Z7398 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1112,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1112,Z1112⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨Z3121,Z6588,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),Z7551,(R u71 Z318 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5312 u127 127),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u62 Z2365 62),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z6796 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z548 12),(R Z4953 u91 91),(R Z7765 u28 28),(R u12 Z548 12)⟩,⟨Z1712,(R (R Z5421 u91 91) u93 93),Z1712,Z1712⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3707,Z6957,Z3707,Z3707⟩⟩,⟨⟨Z875,(R (R (R Z5073 u84 84) u90 90) u91 91),Z875,Z875⟩,⟨(R Z1920 u117 117),(R (R Z5508 u91 91) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6300 u16 16) u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3880,Z7139,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z7439 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5216 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),(R Z5746 u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3208 126),Z6680,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4682 u56 56) u120 120),(R Z7593 u28 28),(R u7 Z335 7)⟩,⟨Z1557,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1557,Z1557⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5837 u109 109) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,Z6830,Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R Z4988 u56 56) u120 120),Z7841,Z625⟩,⟨Z1755,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1755,Z1755⟩,⟨Z2660,Z6076,Z2660,Z2660⟩,⟨Z3754,Z7015,Z3754,Z3754⟩⟩,⟨⟨Z940,(R (R (R Z5101 u84 84) u91 91) u127 127),Z940,Z940⟩,⟨Z1951,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2950 121),Z6360,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4108 u117 117),Z7202,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R Z7474 u16 16) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2246 12),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3320,(R (R Z6733 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4726 u56 56) u120 120) u127 127),Z7639,(R u1 Z405 1)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5374 u90 90) u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z6866,Z3575,Z3575⟩⟩,⟨⟨(R Z703 u110 110),(R Z5020 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u100 Z1850 100),(R (R Z5474 u91 91) u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2722,Z6144,Z2722,Z2722⟩,⟨Z3789,(R (R Z7068 u16 16) u80 80),Z3789,Z3789⟩⟩,⟨⟨Z986,(R (R (R Z5124 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R u7 Z1993 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6436,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7228 u28 28),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4283 u90 90) u109 109),Z7292,(R u65 Z26 65)⟩,⟨Z1082,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u100 Z2061 100),Z5633,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6528,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z294,(R Z4594 u107 107),Z7520,Z294⟩,⟨(R u57 Z1251 57),Z5296,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2316,(R (R Z5801 u107 107) u127 127),Z2316,Z2316⟩,⟨Z3385,(R (R Z6782 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4938 u90 90) u93 93),(R Z7742 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z5402 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z5950,Z2590,Z2590⟩,⟨Z3644,(R (R Z6932 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5054 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6244,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,Z7103,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4334 u91 91) u107 107),(R (R Z7408 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1119,(R Z5195 u90 90),Z1119,Z1119⟩,⟨Z2151,(R (R Z5717 u107 107) u109 109),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6604,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4635 u109 109) u117 117),Z7565,(R u71 Z322 71)⟩,⟨Z1458,(R (R Z5320 u90 90) u91 91),Z1458,Z1458⟩,⟨Z2402,(R Z5821 u109 109),Z2402,Z2402⟩,⟨Z3488,Z6805,Z3488,Z3488⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z4959 u91 91),Z7778,(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R Z1735 u36 36),(R (R Z5425 u91 91) u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2630,Z6016,Z2630,Z2630⟩,⟨Z3715,(R Z6972 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z885,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z885,Z885⟩,⟨Z1924,(R Z5515 u93 93),Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3885,Z7170,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4366 u91 91) u127 127),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5222 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R (R Z5750 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3230,Z6705,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4700 u56 56) u120 120),Z7598,(R u7 Z341 7)⟩,⟨Z1564,(R (R Z5343 u90 90) u107 107),Z1564,Z1564⟩,⟨Z2456,(R Z5842 u127 127),Z2456,Z2456⟩,⟨Z3534,Z6837,Z3534,Z3534⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5004 u109 109),Z7852,(R (R Z651 u93 93) u109 109)⟩,⟨Z1763,(R Z5457 u91 91),Z1763,Z1763⟩,⟨Z2664,Z6100,Z2664,Z2664⟩,⟨Z3760,Z7037,Z3760,Z3760⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5107 u84 84) u93 93) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R (R Z5554 u93 93) u107 107),Z1966,Z1966⟩,⟨(R u121 Z2955 121),Z6380,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4119 u127 127),Z7209,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4436 u107 107),(R (R Z7481 u16 16) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R Z5273 u117 117),Z1203,Z1203⟩,⟨Z2254,(R (R Z5780 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3326,(R Z6738 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4905 u84 84) u90 90),Z7687,(R u65 Z422 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z6881,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R Z5024 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1854 100),(R (R Z5479 u91 91) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2731,Z6168,Z2731,Z2731⟩,⟨Z3806,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3806,Z3806⟩⟩,⟨⟨Z1023,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6452,Z3018,Z3018⟩,⟨(R Z4224 u109 109),Z7245,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31948 ok31948)
