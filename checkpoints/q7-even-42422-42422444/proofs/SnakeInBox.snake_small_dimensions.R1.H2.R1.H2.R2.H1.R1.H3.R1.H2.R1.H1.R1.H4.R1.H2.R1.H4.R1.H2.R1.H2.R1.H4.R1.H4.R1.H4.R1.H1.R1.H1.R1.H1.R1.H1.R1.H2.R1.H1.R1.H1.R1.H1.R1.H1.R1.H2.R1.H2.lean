import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28611 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83568521052171) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1026904284635758616) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 105560230330422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 1138699) (lf 15436177510) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 102266124582956) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304900) (lf 9150621000632472748108) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3187075) (lf 972870988067061782) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 126452897726518) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184537) (lf 15301640276) (lf 136902151184537) (lf 136902151184537)) (node (lf 141302345441489) (lf 101165002874900) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 7453277332776530870314) (lf 3457325) (lf 3457325))) (node (node (lf 972878684850651272) (lf 119856096428122) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 46734412128323) (lf 8265123224305089069100) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500755045) (lf 14497022075) (lf 66527500755045) (lf 66527500755045)) (lf 3342687))) (node (node (node (lf 1138823) (lf 85770967089180) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 10469670940) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 1008926169741606966) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 1116987273641295879) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449485359) (lf 704564) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 1008926169741606998) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1044953870872936470) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 918839882200645643) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 15033253984) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 118757323137046) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 118760544862278) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539877081226) (lf 702645108377616408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687948871) (lf 136347495350324) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742797) (lf 14497218683) (lf 7315742797) (lf 7315742797)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 85771235967004) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 837755296490618908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 918839882871832640) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 828744804740546580) (lf 1007707) (lf 1007707))) (node (node (lf 1187979) (lf 5771788299) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 868406) (lf 16040583343) (lf 16040583343)) (node (lf 999919527894007962) (lf 9150612004428334268512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 108863999754272) (lf 3408153) (lf 3408153))) (node (node (lf 47832447000599) (lf 112157300195339) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325103) (lf 1026915279751774252) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 1103489671851704356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 1044953874362597450) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 126454038577176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638143175) (lf 112157300195380) (lf 15638143175) (lf 15638143175)) (node (lf 16040911023) (lf 114358336356360) (lf 16040911023) (lf 16040911023)) (lf 3473785))) (node (node (node (lf 73735) (lf 13690830855) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 918820093004709916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206733) (lf 9150593972437638709312) (lf 15101206733) (lf 15101206733)) (node (lf 16577847519) (lf 118757188173844) (lf 16577847519) (lf 16577847519))) (node (node (lf 1140957193) (lf 102263909990454) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 123158187999296) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195679) (lf 1103463281961631756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 972870989140803622) (lf 3277089) (lf 3277089))) (node (node (lf 1261025489527685140) (lf 136347495596043) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 134704671309866) (lf 135805726957799) (lf 135805726957799)) (lf 3391829)) (node (node (lf 12819095703) (lf 83569997676568) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874094915720) (lf 1117012562409111604) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1007715) (lf 999917873659625480) (lf 1007715) (lf 1007715)) (lf 9060122635)))) (node (node (node (node (lf 155659) (lf 981868290710913048) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1026904284635775000) (lf 11208532131) (lf 11208532131)) (node (lf 1495254455082893380) (lf 1117004865827602486) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 958549) (lf 972859992279531532) (lf 958549) (lf 958549))) (node (node (lf 614411) (lf 16644104312) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 11543429164) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 7114244180) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 136348770959414) (lf 10403094675) (lf 10403094675)) (node (lf 16644513944) (lf 14630469718) (lf 16644513944) (lf 16644513944)) (node (lf 1153045214564942032) (lf 1103512760522489876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244337) (lf 1044953872215113770) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 123154631311456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940561512599404548) (lf 9150593961442522431532) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257893) (lf 1103509464806129726) (lf 15638257893) (lf 15638257893)) (lf 3490145))) (node (node (node (lf 1204363) (lf 85765531074571) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 125354795368476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886822541) (lf 1117015860944044086) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583272) (lf 7453277316283856453644) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049477) (lf 9328574516) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 15435874356) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844702937114) (lf 123152416637014) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293453) (lf 855768595756744730) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122309) (lf 105562176667712) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816283967642) (lf 136354743648356) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007331) (lf 909811794976522266) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 14497218744) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 9150287705672744402968) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1116994970222805044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 892973) (lf 134706148081774) (lf 892973) (lf 892973)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 85769020932124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 105558888316992) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 6272586620770541846548) (lf 2105589) (lf 2105589))) (node (node (lf 1695889) (lf 119852807651339) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 12482936890) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305037) (lf 16443179131) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 127555697704992) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 5772050443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 864785690750533676) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229124) (lf 118758262661156) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 1071984269159415912) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 7527046284777389129752) (lf 2214846487) (lf 2214846487)) (node (lf 15638077637) (lf 123151745450036) (lf 15638077637) (lf 15638077637)) (node (lf 7315726385) (lf 7305658325498614562824) (lf 7315726385) (lf 7315726385)) (lf 3219847))) (node (node (node (lf 1122439) (lf 1106004) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 85769021194268) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322190992) (lf 112155958083660) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140753999085790) (lf 114361558532116) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 3288473609) (lf 112155286749191) (lf 3288473609) (lf 3288473609)) (node (lf 102266595197074) (lf 136352327729216) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070879) (lf 1103478675124649996) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507029) (lf 119856096297046) (lf 119307280507029) (lf 119307280507029)) (node (lf 6644359235) (lf 9150503889449974857772) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 101166881873968) (lf 131407143526599) (lf 131407143526599)) (lf 3539285)) (node (node (lf 35736342732825) (lf 83568655515672) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979623499) (lf 125351439925300) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 666609712812425228) (lf 811059) (lf 811059)) (lf 702645114081869848)))) (node (node (node (node (lf 548883) (lf 1026904286984699928) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1008889886529028120) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 7114227766) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 7010456379322219577356) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 94567328546860) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 126455380754476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104422856248672278) (lf 119853881704532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 1071957876451164182) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 102260219002891) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 868438) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1103473178237517846) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 118761215885360) (lf 3424565) (lf 3424565))) (node (node (lf 102814874558611) (lf 125351439925259) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311491) (lf 102258474139700) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 1103509465208782916) (lf 61030076604459) (lf 61030076604459)) (lf 3391845))) (node (node (node (lf 1597603) (lf 85771235786780) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 774704901304713244) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132620) (lf 918836585679126586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905775456441) (lf 1044936278015803404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7526974222789667537028) (lf 105557411659787) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 12885426230) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066955) (lf 126450951569494) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687))) (node (node (lf 702645114753925252) (lf 105560230330375) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 96111964126363120197550110) (lf 94561624293420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 59930162520133) (lf 16443179040) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309887) (lf 127557845844072) (lf 3309887) (lf 3309887))) (node (node (lf 1279038238836817932) (lf 102264782405656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035941177349128326) (lf 981890277923356724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 972854494452875272) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 1138740) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1026906483658768412) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1116998268757901376) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 972862191839690772) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 125351036878859) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 125356808634426) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 1103478674856214536) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 127557845188640) (lf 3391773) (lf 3391773))) (node (node (lf 83573018345606) (lf 123151745449991) (lf 83573018345606) (lf 83573018345606)) (node (lf 175926222913568) (lf 1008900880973873196) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074085041038983332) (lf 134702523793446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195211)) (node (node (lf 4228112411) (lf 8412490000317058220056) (lf 4228112411) (lf 4228112411)) (node (lf 15637979273) (lf 136347495596084) (lf 15637979273) (lf 15637979273)) (node (lf 202317522337840) (lf 891813890416492552) (lf 202317522337840) (lf 202317522337840)) (lf 3441021))) (node (node (node (lf 1122313) (lf 1138774) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1008892085552283676) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 112157300277324) (lf 6107619411) (lf 6107619411)) (node (lf 135255903944894) (lf 693636808134836246) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14026940557) (lf 9328820278) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 123158993305676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556818464) (lf 118756652048396) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 118759605190694) (lf 3326247) (lf 3326247))) (node (node (lf 119307280490633) (lf 126452897726550) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235326147) (lf 1035922479140995116) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 134704134488112) (lf 131407143297191) (lf 131407143297191)) (lf 3490135)) (node (node (lf 53330676293657) (lf 864774696976515096) (lf 53330676293657) (lf 53330676293657)) (node (lf 113813212455107) (lf 102260219002934) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267)) (lf 83571943833624)))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 10469425180) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 125351037157430) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 765688905285763084) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 94567328825388) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 12482723892) (lf 1433647) (lf 1433647)) (node (lf 15101272217) (lf 1035953265466703956) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 972888580253368342) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 981886982408585274) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 126458467762266) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6913024067) (lf 1103486372377247766) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 1044939579503476798) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311429) (lf 5771804724) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288167125515646877738) (lf 134704134701130) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 981870486713761803) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 8486276978811053899804) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 8412697184591615311930) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360920) (lf 1044953870201847820) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 647185) (lf 9060384820) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 14630469686) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253867210) (lf 1026940568922259546) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 101166210138144) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 981896874993221643) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 94563637559340) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139018789) (lf 134705744511008) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 999917877686157380) (lf 3473729) (lf 3473729))) (node (node (lf 121506572181645) (lf 10201251864) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277897) (lf 1116998268757737524) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 837755298369716252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 8265123235300205346880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249001663) (lf 855765297221861396) (lf 17249001663) (lf 17249001663))) (node (node (lf 1695903) (lf 136347495333899) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 53332690001951) (lf 134704134160392) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 828759099465662500) (lf 3522845) (lf 3522845))) (node (node (lf 18143619768341) (lf 126452897726548) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441922744) (lf 864785692092792876) (lf 140750441922744) (lf 140750441922744)) (node (lf 57731273252903) (lf 118758396878886) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)) (node (node (lf 6375858207) (lf 918817891967991832) (lf 6375858207) (lf 6375858207)) (node (lf 15638143113) (lf 7114244148) (lf 15638143113) (lf 15638143113)) (node (lf 1007735) (lf 1044936277747367944) (lf 1007735) (lf 1007735)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 15301927012) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11068532857727317475340) (lf 1035913683316555804) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 9150593979034708475980) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 972867689532129302) (lf 17249018081) (lf 17249018081))) (node (node (lf 936845489248239752) (lf 119855827861558) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638307581975) (lf 136353133035596) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212113) (lf 81372115107860) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 972885282792177702) (lf 3309867) (lf 3309867))) (node (node (lf 972861642219094152) (lf 1008926172358901850) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 1008900880974135340) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1103509463866605616) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755)) (node (node (lf 87046201075363972919787536) (lf 918817892505059352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8043708269824413548682) (lf 1116994970222805046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635)) (lf 837753097467133963))))) (node (node (node (node (node (lf 155653) (lf 83572212531224) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 1035911484024717336) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 1116998268757737526) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 8559955859918876213260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 106507) (lf 1106026) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 1117004865827848268) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195139) (lf 972874286601994262) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 126453166161974) (lf 1812127763) (lf 1812127763)) (node (lf 12886417560) (lf 15435874388) (lf 12886417560) (lf 12886417560)) (node (lf 9445746397716005191888) (lf 134704134258708) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522861) (lf 114361558712362) (lf 3522861) (lf 3522861))) (node (node (lf 1269787) (lf 1117012563684425818) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 981879283881033772) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121032807) (lf 122058139721822) (lf 8121032807) (lf 8121032807)) (lf 3375457))) (node (node (node (lf 1204359) (lf 85765396856843) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 10469687324) (lf 29140078338053) (lf 29140078338053)) (node (lf 121510062301325) (lf 119853881704502) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023655) (lf 7453232280287582666764) (lf 2023655) (lf 2023655))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 14630469684) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 1026940568519524438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 747682203089240090) (lf 3178765) (lf 3178765))) (node (node (lf 46730922074117) (lf 105562176651328) (lf 46730922074117) (lf 46730922074117)) (node (lf 104466155454634) (lf 136354475212896) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789635) (lf 1103509462121775126) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 999907981276201030) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 8412417942723020161048) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 918836583665713204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742765) (lf 134705745363048) (lf 7315742765) (lf 7315742765)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 1116978477548142603) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 918820090991247388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 8412634137495366893632) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 936831195797438484) (lf 1007675) (lf 1007675))) (node (node (lf 1187975) (lf 9328836660) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 16643981366) (lf 1450033) (lf 1450033)) (node (lf 15101305051) (lf 1035951066711900256) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 13960151072) (lf 3490073) (lf 3490073))) (node (node (lf 47832446984211) (lf 1117004865827602439) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819325087) (lf 1035922479140732972) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304034852) (lf 1103490771363348516) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 122060287901790) (lf 3195205) (lf 3195205))) (node (node (lf 120956816359564) (lf 10201415704) (lf 120956816359564) (lf 120956816359564)) (node (lf 14564253833) (lf 1117004865827602484) (lf 14564253833) (lf 14564253833)) (node (lf 131407076245678) (lf 118756382867464) (lf 131407076245678) (lf 131407076245678)) (lf 3506553))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 9150503880653881835548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027432081) (lf 1026926275271098432) (lf 14027432081) (lf 14027432081)) (node (lf 16577847487) (lf 972867689397911572) (lf 16577847487) (lf 16577847487))) (node (node (lf 2214731789) (lf 105562176487478) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 125357211287616) (lf 3691405331) (lf 3691405331)) (node (lf 15101321423) (lf 666609718919331852) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 828759099599880230) (lf 3195173) (lf 3195173))) (node (node (lf 1261021641035644936) (lf 136348770959444) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5033730115) (lf 918828887621337132) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1044928579890905130) (lf 131407277777095) (lf 131407277777095)) (lf 3424597)) (node (node (lf 14966579351) (lf 1116976278525083672) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766020744) (lf 123152416636980) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1007699) (lf 1044953869933412360) (lf 1007699) (lf 1007699)) (lf 102263641554955)))) (node (node (node (node (lf 286731) (lf 981868287690473483) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 83569997955096) (lf 11476967587) (lf 11476967587)) (node (lf 1495254455082893324) (lf 5772050486) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 958517) (lf 6125012663782550487052) (lf 958517) (lf 958517))) (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 136347495612500) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 114361558548502) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 864793392096739386) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261784) (lf 15033172054) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564909264) (lf 134700240994326) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 118759605272624) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044039) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940565910645915652) (lf 1026915280154820652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016103) (lf 134704134651972) (lf 16712016103) (lf 16712016103)) (lf 3514795))) (node (node (node (lf 1335435) (lf 864776899422322716) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 126454307012636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854109071898132676) (lf 125351439925302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 206716307161204) (lf 882806691430170636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112710479093893) (lf 102263641554996) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 868404) (lf 7449468967) (lf 7449468967)) (node (lf 12765696388194831515674) (lf 1117015860944044118) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 909811792090497050) (lf 3162383) (lf 3162383))) (node (node (lf 83417800140907063963435012) (lf 981890280943468608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 909811795379175450) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 122059750834270) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 94568200896536) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165251) (lf 918839882200645684) (lf 13893165251) (lf 13893165251)) (node (lf 7315693645) (lf 1103509466953613406) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 1116978477548339228) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040730831) (lf 981890277923520576) (lf 16040730831) (lf 16040730831)) (node (lf 2105581) (lf 828747003763834900) (lf 2105581) (lf 2105581))) (node (node (lf 1302667) (lf 119856096297012) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 12482953274) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101304989) (lf 1103463281693196296) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 118760543928352) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 9328836692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028272) (lf 918828887084285996) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 1103503965503078436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260743)) (node (node (lf 4228128799) (lf 774702704428941336) (lf 4228128799) (lf 4228128799)) (node (lf 14027366537) (lf 125351037141044) (lf 14027366537) (lf 14027366537)) (node (lf 202317522370664) (lf 972868788104249352) (lf 202317522370664) (lf 202317522370664)) (lf 3375485))) (node (node (node (lf 1237127) (lf 688139) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1116978477548601372) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1008918473160163404) (lf 1728595) (lf 1728595)) (node (lf 140753999085758) (lf 118759605043220) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 3288604689) (lf 112155286749195) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 13690896460) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008928926708908190) (lf 134704134193164) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462601) (lf 123151745466379) (lf 101715094462601) (lf 101715094462601)) (node (lf 13356277955) (lf 94563772039212) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 134702523875376) (lf 131407143526567) (lf 131407143526567)) (lf 3359063)) (node (node (lf 53328528777241) (lf 981868287690719256) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 1117018059967332404) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987)) (lf 10201653272)))) (node (node (node (node (lf 548899) (lf 1035911486239457304) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1026904285038542872) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 136347495596086) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 94567328563244) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 11543593004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104419007622332438) (lf 1117012562409111636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 972881983183503382) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 102263910203450) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 16643981398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 747680009770287126) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 999917876343980080) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 1117018059967332363) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369609413) (lf 105557411676212) (lf 15369609413) (lf 15369609413)) (node (lf 109412288176133265261609034) (lf 134704134668358) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 85770967367708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 6862963500321660567580) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854107422429315212) (lf 102261695610938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775325369) (lf 1071957875780075532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046280383705464964) (lf 105562444922932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 13690830902) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066907) (lf 136347495776342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 936842191316533274) (lf 3293455) (lf 3293455))) (node (node (lf 702645114753925252) (lf 105560230330379) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11732417495893935570974) (lf 837764092583641132) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 59930162520101) (lf 16443375648) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 1071984267011932264) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 105563317338136) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14027382981) (lf 1008911876090232884) (lf 14027382981) (lf 14027382981)) (node (lf 15906676909) (lf 828743704423596040) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 1105974) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 1035913683047727132) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 1026926274868330560) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 747678904554356756) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 9329000500) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 126456320278586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 134702523547656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 828753601907441700) (lf 3440925) (lf 3440925))) (node (node (lf 86871620378758) (lf 123154362794068) (lf 86871620378758) (lf 86871620378758)) (node (lf 106115691389105) (lf 94565113970732) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 134704134406182) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 6375596059) (lf 9150359763266782461976) (lf 6375596059) (lf 6375596059)) (node (lf 15638143185) (lf 119852807929908) (lf 15638143185) (lf 15638143185)) (node (lf 202317388120112) (lf 114361558433800) (lf 202317388120112) (lf 202317388120112)) (lf 3473789))) (node (node (node (lf 9739988966106397196292) (lf 14630838362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1117004865827684428) (lf 5839151171) (lf 5839151171)) (node (lf 2105593) (lf 101165136347158) (lf 2105593) (lf 2105593))) (node (node (lf 11879456905) (lf 9060401206) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 125358016593996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818464) (lf 1103509461450686476) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 119309428007061) (lf 9329000534) (lf 119309428007061) (lf 119309428007061)) (node (lf 13624729795) (lf 94565114216492) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 114361021456432) (lf 135805189808295) (lf 135805189808295)) (lf 3359067)) (node (node (lf 53330676293649) (lf 864774697110732824) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410416455883) (lf 102260353220662) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 828743704692031500) (lf 2007251) (lf 2007251)) (lf 83572212269080)))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849485) (lf 126450683002934) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 101164465258508) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 981879286095626284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 12885426228) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930329) (lf 125351439925332) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 118761215672342) (lf 3211529) (lf 3211529))) (node (node (lf 46730922074131) (lf 981886979388424203) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911276715) (lf 14630600794) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024035) (lf 855766400827375638) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 1071961177267748926) (lf 3408183) (lf 3408183))) (node (node (lf 6862900449933387776138) (lf 136347495776267) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026932878448541828) (lf 119852807667764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 134704671572042) (lf 1941613) (lf 1941613)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 1008892084880637963) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 774704904928591900) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 981886980462428218) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812360888) (lf 5682272796012252938260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 647199) (lf 5637570571) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 15033172022) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253867162) (lf 1035947768177016922) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 891803990382395424) (lf 3227927) (lf 3227927))) (node (node (lf 85772108734596) (lf 981896878281670732) (lf 85772108734596) (lf 85772108734596)) (node (lf 12953575611) (lf 94563771777068) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 1103475378200330276) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506497) (lf 118761216065606) (lf 3506497) (lf 3506497))) (node (node (lf 86321998758028) (lf 119856968712216) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564335815) (lf 112155823800372) (lf 14564335815) (lf 14564335815)) (node (lf 7449960551) (lf 936831194992132104) (lf 7449960551) (lf 7449960551)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 12483387450) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 837755299711893532) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448525) (lf 8412697187890150195264) (lf 14027448525) (lf 14027448525)) (node (lf 17248936159) (lf 891794094777696276) (lf 17248936159) (lf 17248936159))) (node (node (lf 1695919) (lf 136348770959412) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 12885590080) (lf 3691421747) (lf 3691421747)) (node (lf 12913148743045081579550) (lf 134704671031304) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 118761215787044) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 126453166162004) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441922736) (lf 864785692227010604) (lf 140750441922736) (lf 140750441922736)) (node (lf 56631493189671) (lf 1103509463195516966) (lf 56631493189671) (lf 56631493189671)) (lf 3490125)) (node (node (lf 10671579287) (lf 83568521281560) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874766020804) (lf 136347495612468) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974947) (lf 1071957875511640072) (lf 974947) (lf 974947)) (lf 83571943604235))) (node (node (node (lf 1188963496839159814) (lf 15301959780) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11068532859376786243596) (lf 1116978477548781596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1026932872340865100) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 828753600967917590) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 119852807667723) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 704596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179345) (lf 1103472078591655956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326251) (lf 972886382303821862) (lf 3326251) (lf 3326251))) (node (node (lf 972878684850667668) (lf 1008926169741606923) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15235375299) (lf 1026915279752052780) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 16443375800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139)) (node (node (lf 1335331) (lf 8412634115505134338072) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 105558753935414) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603)) (lf 864774700399067160))))) (node (node (node (node (node (lf 286725) (lf 83571944112152) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 83569997938712) (lf 6644097059) (lf 6644097059)) (node (lf 59928551710789) (lf 112155823800374) (lf 59928551710789) (lf 59928551710789)) (node (lf 991349) (lf 8781316788803793485836) (lf 991349) (lf 991349))) (node (node (lf 221195) (lf 868363) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308434414017740820) (lf 123151745466452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 9060565046) (lf 5570224147) (lf 5570224147)) (node (lf 16644571321) (lf 868436) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714764496) (lf 134704671129620) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 118761215836202) (lf 3178801) (lf 3178801))) (node (node (lf 50031738724379) (lf 1035951068658057312) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 9150566939844758159404) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 134705745166440) (lf 8121032805) (lf 8121032805)) (lf 3408225))) (node (node (node (lf 1335431) (lf 85771235524636) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 119857237147676) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 1117012562409111606) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 9060139060) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 15033172020) (lf 4228243499) (lf 4228243499)) (node (lf 12765696389844703002698) (lf 119853881704534) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 765696601867157530) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 105558753935371) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454618) (lf 126459138850916) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789603) (lf 1071939182941552662) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 1071965575314260038) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 8486204919017992585240) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 1026922976333217844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893029) (lf 134706148016238) (lf 893029) (lf 893029)) (lf 3375473))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1026906483658752028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 918839884214009920) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 972859992816402452) (lf 1007725) (lf 1007725))) (node (node (lf 1302673) (lf 119852807651335) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 105565599039546) (lf 4362477615) (lf 4362477615)) (node (lf 14832853197) (lf 1117015860944126048) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 14497021984) (lf 3522841) (lf 3522841))) (node (node (lf 47832447049751) (lf 1117004867103031372) (lf 47832447049751) (lf 47832447049751)) (node (lf 864796144299262110) (lf 94565113954348) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474425509) (lf 134704134389796) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 127557846040680) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (node (lf 15637995657) (lf 5772050484) (lf 15637995657) (lf 15637995657)) (node (lf 7449976881) (lf 972867688592605192) (lf 7449976881) (lf 7449976881)) (lf 3539321))) (node (node (node (lf 319495) (lf 13690830859) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 1026906483659014172) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085556881) (lf 9150611986836148224064) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577716415) (lf 828753600833699860) (lf 16577716415) (lf 16577716415))) (node (node (lf 3288473613) (lf 105557411676171) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 126456722931776) (lf 12550824099) (lf 12550824099)) (node (lf 15101321375) (lf 1103472078054785036) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 972874287675736102) (lf 3227941) (lf 3227941))) (node (node (lf 84122774184073) (lf 119855827861590) (lf 84122774184073) (lf 84122774184073)) (node (lf 6644342851) (lf 8412634126500250615852) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063)) (lf 3473749)) (node (node (lf 14966841503) (lf 918817891968008216) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766004360) (lf 1117015860944044084) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1007667) (lf 5534689831825006821388) (lf 1007667) (lf 1007667)) (lf 702645113813434392)))) (node (node (node (node (lf 548875) (lf 981868290979348504) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 8412697165899917639704) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 123151745450038) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 1008926169741606996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 118759605059606) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 918836583665713163) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261784) (lf 15301640278) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214430691536) (lf 1103472078725873686) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375413) (lf 999900284157935664) (lf 3375413) (lf 3375413))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758931139) (lf 1035922479409578028) (lf 13758931139) (lf 13758931139)) (node (lf 16712016101) (lf 134704671522884) (lf 16712016101) (lf 16712016101)) (lf 3539297))) (node (node (node (lf 1335443) (lf 85770967351324) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 10469851164) (lf 125905692565667) (lf 125905692565667)) (node (lf 8117504253868195217548) (lf 1117018059967332406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 206716307144808) (lf 114361558466572) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 112711552835717) (lf 102263909990452) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 16643981364) (lf 7449600047) (lf 7449600047)) (node (lf 122610379350219) (lf 125351439925334) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 118757590827034) (lf 3211535) (lf 3211535))) (node (node (lf 86321931657363) (lf 1026926277217255488) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1103509462390210586) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 127557308973160) (lf 3162431) (lf 3162431))) (node (node (lf 1279039888305635348) (lf 10200973336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15503777987) (lf 105558753935412) (lf 15503777987) (lf 15503777987)) (node (lf 7315693613) (lf 1103512766159634536) (lf 7315693613) (lf 7315693613)) (lf 3506545))) (node (node (node (lf 10000343173) (lf 1105972) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 837755296490635292) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198023) (lf 1026926274868314176) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 7010456383720266088468) (lf 2105565) (lf 2105565))) (node (node (lf 1433739) (lf 123154631229492) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 119859250413626) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738461) (lf 675614719150833672) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 14497218592) (lf 3277083) (lf 3277083))) (node (node (lf 711652314142883974) (lf 119855827861588) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028256) (lf 94563771793452) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003056068993060733092) (lf 1103509463061299236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293511)) (node (node (lf 6375612447) (lf 774702704563159064) (lf 6375612447) (lf 6375612447)) (node (lf 15638143173) (lf 126450682986548) (lf 15638143173) (lf 15638143173)) (node (lf 1657385143260479536) (lf 972874285662470152) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3391869))) (node (node (node (lf 1368199) (lf 1138772) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 85769021210652) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 112157300260940) (lf 5839167571) (lf 5839167571)) (node (lf 140753998954686) (lf 972885281584218132) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 9731940489) (lf 9060384822) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 13690912844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 114358605537292) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 119309428007063) (lf 123154631229526) (lf 119309428007063) (lf 119309428007063)) (node (lf 13624713411) (lf 981879282807242796) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 101166881923120) (lf 135805726941383) (lf 135805726941383)) (lf 3408215)) (node (node (lf 53330676293661) (lf 83569997692952) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 1117019159478976564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 6124985642184786214924) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10200743947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212711448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 119852807929910) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147479) (lf 972862191302819852) (lf 8121147479) (lf 8121147479))) (node (node (lf 42333143965709) (lf 918828887084204043) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248573974) (lf 123152416637012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 972885281718435862) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 102263641784378) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 123159932829786) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806339) (lf 1103478675795738646) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 891817192172601406) (lf 3506485) (lf 3506485))) (node (node (lf 120409073885339) (lf 1117018061242564708) (lf 120409073885339) (lf 120409073885339)) (node (lf 13758931077) (lf 112155286749236) (lf 13758931077) (lf 13758931077)) (node (lf 109412288176133265261609002) (lf 134704671539270) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457381))) (node (node (node (lf 1089541) (lf 85767678558219) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 774704903452196892) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898083468) (lf 102261695627322) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303956185273) (lf 7453376395475658784780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7527046286980976582794) (lf 112155286732811) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 688182) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 1008926170412744794) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 114361558581274) (lf 3326223) (lf 3326223))) (node (node (lf 85772108734610) (lf 112155823800331) (lf 85772108734610) (lf 85772108734610)) (node (lf 11732417495893935505438) (lf 864785690750517292) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 55531981545509) (lf 16443441184) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408193) (lf 118761216000062) (lf 3408193) (lf 3408193))) (node (node (lf 86322065875085) (lf 112160387203096) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564253893) (lf 1035933474257109044) (lf 14564253893) (lf 14564253893)) (node (lf 15906480301) (lf 936830095480487944) (lf 15906480301) (lf 15906480301)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 442379) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 85769020948508) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 105560230510656) (lf 16040714439) (lf 16040714439)) (node (lf 140753864851676) (lf 765693303332274196) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1695879) (lf 136347495333895) (lf 1695879) (lf 1695879)) (node (lf 105564995960976) (lf 12483117114) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034719) (lf 101164197568520) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473693) (lf 972868789983297572) (lf 3473693) (lf 3473693))) (node (node (lf 86871553228934) (lf 123151745449995) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197695665) (lf 1116987273641377836) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 118758396829734) (lf 61029942616135) (lf 61029942616135)) (lf 3391821)) (node (node (lf 4228112407) (lf 83566508015640) (lf 4228112407) (lf 4228112407)) (node (lf 14564335753) (lf 123151745466420) (lf 14564335753) (lf 14564335753)) (node (lf 958563) (lf 118759604944904) (lf 958563) (lf 958563)) (lf 3506557))) (node (node (node (lf 9739988966106397196292) (lf 14630871130) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532859376786292772) (lf 1026906484061798428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 981896876067078220) (lf 6107586627) (lf 6107586627)) (node (lf 2105569) (lf 114359275880470) (lf 2105569) (lf 2105569))) (node (node (lf 14026940553) (lf 5771804683) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461588500) (lf 126457528238156) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818464) (lf 1103464382010146836) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179))) (node (node (lf 119309428007049) (lf 136348502523990) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161600707) (lf 1116987273641623596) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 134704671359024) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835)) (node (node (lf 87045020344130017658339344) (lf 8043645190834743672856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410282221763) (lf 1026922976333217846) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219)) (lf 83571943850008)))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 7114244150) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986667575) (lf 855760899175350284) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 1026915279751708683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 13690830900) (lf 3288719399) (lf 3288719399)) (node (lf 16711884953) (lf 126450951569492) (lf 16711884953) (lf 16711884953)) (node (lf 3227913) (lf 1044949472826425366) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122323) (lf 1026922976333217803) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181459523) (lf 134704134275094) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 114362364133444) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 136348770959466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 125351036895284) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 1103509465611436106) (lf 893035) (lf 893035)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 1026906483658555403) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 9150359765465805717532) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 1026922976736215098) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812229816) (lf 675621310113693716) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 647215) (lf 9328820276) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 15301640246) (lf 12819226791) (lf 12819226791)) (node (lf 999920078253801626) (lf 9150621008329054142554) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 118759067353120) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 1026932871938015243) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 981879282806980652) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280644) (lf 1103478676735262756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 999917877820375110) (lf 3522881) (lf 3522881))) (node (node (lf 120956816408724) (lf 123155503644696) (lf 120956816408724) (lf 120956816408724)) (node (lf 15638077639) (lf 112155958018100) (lf 15638077639) (lf 15638077639)) (node (lf 13503516619794991923246) (lf 972859992011096072) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 864776897476165660) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 981890278997311552) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248936127) (lf 909808493555613716) (lf 17248936127) (lf 17248936127))) (node (node (lf 7600842271574581133446) (lf 102263641554998) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 12885606464) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 1103509461182251016) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 1044953871812460580) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768329) (lf 7114227723) (lf 18143619768329) (lf 18143619768329)) (node (lf 140750441873584) (lf 8043645201829859950636) (lf 140750441873584) (lf 140750441873584)) (node (lf 61029808136231) (lf 792727000757698602) (lf 61029808136231) (lf 61029808136231)) (lf 3539277)) (node (node (lf 12819095707) (lf 1026904284635496472) (lf 12819095707) (lf 12819095707)) (node (lf 972891882010476680) (lf 1026940568519524404) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 974931) (lf 118761215557640) (lf 974931) (lf 974931)) (lf 85770966892555))) (node (node (node (lf 10268844169) (lf 15436144742) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 11543150636) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860928987282) (lf 9150611993433217990732) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248821441) (lf 972868789043773462) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 123154362794038) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 14630469716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 1103478675661520916) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 118761215803430) (lf 3391789) (lf 3391789))) (node (node (lf 7969822186296669536392) (lf 1026940568519524363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8338874188302428700867) (lf 94565114232876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 13960151163) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 2617548835) (lf 83568655761432) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 981890277923356726) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 936830095748923404) (lf 1859795) (lf 1859795)) (lf 918817891967762443))))) (node (node (node (node (node (lf 548869) (lf 83572212547608) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 1116976278525345816) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 112157300195382) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 5682272791614206427148) (lf 958565) (lf 958565))) (node (node (lf 352267) (lf 1138794) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 11543412780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685190164) (lf 125351037157460) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 136348502523958) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261784) (lf 16643981396) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564942040) (lf 1103509461987557396) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211569) (lf 1071971071932874794) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 123154362876000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021381) (lf 1008900881645305900) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835916005) (lf 134704134602814) (lf 136904835916005) (lf 136904835916005)) (lf 3440993))) (node (node (node (lf 1597575) (lf 85770967105564) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 123155772080156) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 123152416636982) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583272) (lf 7453250294686092181516) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112711552868493) (lf 3624304651) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 15301640244) (lf 7449468971) (lf 7449468971)) (node (lf 12765696389844703002650) (lf 1117012562409111638) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 101165404782618) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 105562445086784) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155389082) (lf 15301689444) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007363) (lf 765696606900404250) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 114362766786634) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 702645111867277336) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504854511622) (lf 102261695397940) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 893005) (lf 134705745428584) (lf 893005) (lf 893005)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 4630683653) (lf 4630683653)) (node (lf 95668720124038) (lf 1035913683047710748) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027448519) (lf 9150503900445091135552) (lf 14027448519) (lf 14027448519)) (node (lf 208915397509228) (lf 6125012668180596998164) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1433745) (lf 119855827861556) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 112162668904506) (lf 4362477613) (lf 4362477613)) (node (lf 14832853149) (lf 1117018059967381604) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 122058139484192) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 9060401236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 1116987273641361452) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 134704671260708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 130856380924014) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 774702702281457688) (lf 2214846491) (lf 2214846491)) (node (lf 14564335813) (lf 119852807913524) (lf 14564335813) (lf 14564335813)) (node (lf 7449944113) (lf 828753600028393480) (lf 7449944113) (lf 7449944113)) (lf 3187075))) (node (node (node (lf 581639) (lf 13691347020) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 1035913683047972892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101206673) (lf 1116998268758081600) (lf 15101206673) (lf 15101206673)) (node (lf 16040845503) (lf 7305658332095684329492) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214731785) (lf 105562444922934) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 12885770304) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 1103475376589717516) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462613) (lf 119852807929867) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033746499) (lf 918828889097732140) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 1071950177655177258) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 999903581552459926) (lf 83568521297944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 1035953265466703924) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091)) (lf 702645106632753163)))) (node (node (node (node (lf 286739) (lf 1008889885857349643) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 981868288764755992) (lf 15235063971) (lf 15235063971)) (node (lf 1495254455082844172) (lf 125351037141046) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007269) (lf 828747003226963980) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 94567060111404) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 125355869110316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 1026940568519524436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326211) (lf 999900282413105174) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 102263641767994) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 15435874390) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 738672810515529750) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 972886382974910512) (lf 3391797) (lf 3391797))) (node (node (lf 120407194837147) (lf 1117015860944044043) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369543875) (lf 1116987273641803820) (lf 15369543875) (lf 15369543875)) (node (lf 136355080093924) (lf 118760410144836) (lf 136355080093924) (lf 136355080093924)) (lf 3375461))) (node (node (node (lf 1597587) (lf 85767544340491) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 136347495776310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905775456473) (lf 118759604977676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552966797) (lf 105562176487476) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 12482723894) (lf 11879702699) (lf 11879702699)) (node (lf 122610379350171) (lf 1117018059967332438) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657349) (lf 1026926274868150283) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738356244527) (lf 16643981418) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139264581) (lf 134701180551200) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244351) (lf 122060287705182) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305635340) (lf 10200989720) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15503843527) (lf 105558888153140) (lf 15503843527) (lf 15503843527)) (node (lf 7315497005) (lf 5460866824533992112136) (lf 7315497005) (lf 7315497005)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 425995) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 85767544553500) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 105560230494272) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 7453178241490100633620) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 125351036878855) (lf 1695883) (lf 1695883)) (node (lf 105564995961004) (lf 123157785346106) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008927827197264028) (lf 1103472077786349576) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3375389) (lf 127557308317728) (lf 3375389) (lf 3375389))) (node (node (lf 711652314142883974) (lf 119852807913483) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187619047604256) (lf 981879282806997036) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074083391570215076) (lf 1103478676869480486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)) (node (node (lf 2080595991) (lf 8043555118842196099096) (lf 2080595991) (lf 2080595991)) (node (lf 14564237449) (lf 7114227764) (lf 14564237449) (lf 14564237449)) (node (lf 202317522370608) (lf 882806691161735176) (lf 202317522370608) (lf 202317522370608)) (lf 3416479))) (node (node (node (lf 1630343) (lf 1106006) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1116978477548617756) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1117004865827668044) (lf 6107603027) (lf 6107603027)) (node (lf 140753462083774) (lf 118761215655956) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 11879456909) (lf 5637586955) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 119860458373196) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 23623114846) (lf 134704671064076) (lf 23623114846) (lf 23623114846)) (node (lf 3309863) (lf 114361558679590) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 125353386082390) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 1008900880974118956) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 114361021407280) (lf 135805726941351) (lf 135805726941351)) (lf 3424599)) (node (node (lf 53328528744465) (lf 7527136356769936703512) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385788735498) (lf 136347495776308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 6272559594774731063308) (lf 2023669) (lf 2023669)) (lf 774702708119928856)))) (node (node (node (node (lf 1106053) (lf 1116976279532273688) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 10469408796) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 123151745466422) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 747674506507845644) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143932933) (lf 94567328809004) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693858444) (lf 442420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711950553) (lf 1117015860944044116) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 972886381230080022) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 102260353220619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 125358956118106) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 134702523662358) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 118760007991358) (lf 3522869) (lf 3522869))) (node (node (lf 120409073901723) (lf 1117019159478976519) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369543813) (lf 5637586996) (lf 15369543813) (lf 15369543813)) (node (lf 109412288176133265261412394) (lf 1103509465343000646) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506533))) (node (node (node (lf 872488965) (lf 85771235803164) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 774704903586414620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1116994970223034426) (lf 1695823) (lf 1695823)) (node (lf 136904835801273) (lf 8781559983183671934988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 385041) (lf 112159514787892) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 704566) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 9150593986731289870426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 118758261948448) (lf 3277077) (lf 3277077))) (node (node (lf 83572884127876) (lf 112159514853452) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732417495893667069982) (lf 918828887084269612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 59930430971973) (lf 14496522272) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 1044953873557291070) (lf 3440961) (lf 3440961))) (node (node (lf 121506572230797) (lf 10201235480) (lf 121506572230797) (lf 121506572230797)) (node (lf 15637995717) (lf 105560230330420) (lf 15637995717) (lf 15637995717)) (node (lf 130307430383788) (lf 972858892499451912) (lf 130307430383788) (lf 130307430383788)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1138742) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1116978477548355612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1116998268757917760) (lf 16040845519) (lf 16040845519)) (node (lf 17249001695) (lf 101165002129428) (lf 17249001695) (lf 17249001695))) (node (node (lf 1433759) (lf 136348502523956) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 136351925076026) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690001999) (lf 1103489669972656136) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 972870989006585892) (lf 3490077) (lf 3490077))) (node (node (lf 1253401) (lf 125351037141003) (lf 1253401) (lf 1253401)) (node (lf 106115624272048) (lf 7527136367765052981292) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616103) (lf 134704671277094) (lf 61029942616103) (lf 61029942616103)) (lf 3440973)) (node (node (lf 6375596055) (lf 864774695634239512) (lf 6375596055) (lf 6375596055)) (node (lf 15638077577) (lf 125351037157428) (lf 15638077577) (lf 15638077577)) (node (lf 958547) (lf 999900281473581064) (lf 958547) (lf 958547)) (lf 3539325))) (node (node (node (lf 1188959098322862084) (lf 15033491552) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11068532859376786292748) (lf 9150611967044938924060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 9150566957436944203852) (lf 6107586579) (lf 6107586579)) (node (lf 2105537) (lf 118757322391574) (lf 2105537) (lf 2105537))) (node (node (lf 14027202705) (lf 9328836662) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 13691076684) (lf 34638307680279) (lf 34638307680279)) (node (lf 23623114784) (lf 134700106776596) (lf 23623114784) (lf 23623114784)) (node (lf 3244331) (lf 1071957877524906022) (lf 3244331) (lf 3244331))) (node (node (lf 828746454143238280) (lf 136347495612427) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235342531) (lf 981879282807259180) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 118759067967536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987)) (node (node (lf 87046200935750735069642768) (lf 864774698452910104) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416439491) (lf 102261695397942) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651)) (lf 837753102634795032)))) (node (node (node (node (lf 1597573) (lf 774704907143184412) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 112160655638556) (lf 29140078338083) (lf 29140078338083)) (node (lf 121510062301381) (lf 136347495612470) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040055) (lf 118756651302924) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 94567328989228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 688180) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 136347495776340) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260681) (lf 999917874599149590) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 1116994970222805003) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459491) (lf 134704671146006) (lf 7181459491) (lf 7181459491)) (node (lf 3522871) (lf 118760410644548) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539944263818) (lf 85772107743256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 56630687883331) (lf 7113982004) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742821) (lf 16443441360) (lf 7315742821) (lf 7315742821)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 1035913685531148316) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 85765531271196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 1116994970223198266) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 6272568606372032331796) (lf 1007723) (lf 1007723))) (node (node (lf 81605370723245044590002182) (lf 9060401204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 15435874358) (lf 16040452263) (lf 16040452263)) (node (lf 990912328639266970) (lf 1117012562409242714) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 107764488110112) (lf 3293463) (lf 3293463))) (node (node (lf 47830433718291) (lf 112157300195335) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575583) (lf 1008900880973856812) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280612) (lf 134702523777060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 118761216098378) (lf 3547567) (lf 3547567))) (node (node (lf 120956816408716) (lf 125354526933016) (lf 120956816408716) (lf 120956816408716)) (node (lf 14027382921) (lf 981896874993221684) (lf 14027382921) (lf 14027382921)) (node (lf 16040911055) (lf 101164196823048) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 1105927) (lf 12885426187) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 9150449837458353291292) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101206735) (lf 1008911876761583680) (lf 15101206735) (lf 15101206735)) (node (lf 17248805055) (lf 114359141662740) (lf 17248805055) (lf 17248805055))) (node (node (lf 1187857) (lf 102258474139659) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 15101321435) (lf 666609718516678668) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 9329000532) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 864785693569187884) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 1103478677137915946) (lf 131407277777123) (lf 131407277777123)) (lf 3375445)) (node (node (lf 14966579355) (lf 1035911484024455192) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476048404616) (lf 119853881704500) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 974899) (lf 1044949471886901256) (lf 974899) (lf 974899)) (lf 1105931))) (node (node (node (lf 684626317392527492) (lf 15435874315) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 11543167020) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1035940071595622476) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 828755799991205910) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 123151745204235) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 15033172052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709890961617) (lf 134702523645972) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 999917875672891430) (lf 3440941) (lf 3440941))) (node (node (lf 972878684850667656) (lf 119853881704459) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1613893) (lf 1116987273641639980) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 16443441336) (lf 7047274597) (lf 7047274597)) (lf 3318163)) (node (node (lf 2885984291) (lf 981868287690965016) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 1026926274868150326) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 972858892767887372) (lf 1859763) (lf 1859763)) (lf 83571944095768))))))
set_option maxRecDepth 524288 in
private def p28611 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e860278fa080ff013403f46c78f8e1b1a123c06d005a091a848c0fd02b2051a847c295211b03bc16a508b805e0e6a844c08d03be41fa7e8c06d1fa1421e10482bf1ff93db610482348d63023c7b640bf8d6202fa842c4990a19420e07b844701b942062368f6ea0ff03dc0b2c44901b901fe0b2807e8d6f1e8435b507d869207d283dc7450d3141e639f873d06a11d1e364874687df0d9c1f75003a00602fa7f3c2a31fcd41de07b90748ea31f243a85075811e0abc06e43fd81220ff2355c061017e1aac3e3869900ee00147f45007817e401c0a4440181221002839c06d05620372838c0c901b60b42837c2f9000541b630e8f6ea0c7418c200424d80da0932835c037013d41a606482d4a0cf03a421c8686a0cb03a421f85590d0d1abe35780bea0c7009c06e46af8d5e1a7403b46b58d6a02fa830c26b05a1417e06280d705a10fbe2c883ee8d0f0184343505d81ae0344123503982ba40e282dc6ab017d3fa67f482408f631f3c3d885ec9fe301847f850598d3a1c2203dc06100f53fc601d80728ddf0574073829d0005003e030803d00e9000e03080030efe1bbc11f800f000a3fc2001c0610d421afc0015003a006090a7f9c015017e3fcc3414ff5811e3fd282bc10720ab01ac0f1814ea0a7082c1495051820e05320a8c06b02a11d3e399874ea09f0d4c16a504d820e04da825c0550506082c11846ad8d5a02fa824ca4906a1411e80d81f4a08b0184070809b00ea410e34e86a6a083040c0a342578622095a81fc47109a6129a815c06d205540de06b9036a07b021c12b503b85660a42391c7cf0e4540e603080e7039207d40a386bb0dbd40de06282d4a06b03bc81a46f980b204da354c6f90efe1aa2524c7bd0e6d278681b89e1179e04845245037a06e047c0928a68a06f281409389a6a06b0a1c16850338562091a314c6292063191c3dd87cf0f9940be0938c10a05b01ac08381508c571814237862a8d2b1a543b3502b85623f42814ca5b024e30ca3bac7cf0ee91ef63df87bc8d671acc05f47618f9e1d82813c60b05ba0bc2812c2dd05dd1c8630282dd062a1c843ec87b90c51408e2378f6ea043112c06e414d80d607840a646f38f8e1bca80fc2010aba091280ec7b70dd5406e36f869d8f6e1a7280cc15d03e9405e03180bf200e052a808c7d90e411a963e486a49edf17b43238f6f0f5d401604380650402404412c86e90f921bd2801d0050dd51b9e03290108d1b071c0d380bf013a1aac3e386a28d031b9c37786810d1a1a643a690028e931abc05f4687817e1aac35786810d0e1a643a49003a00601da80ac7b70e91404e377877f0e9940461008240a01f0d9c24683a8800701cc0018146a01b026c16486a520171f2438350098122111406e46bb8f6e1aea803c6bb200b1edc357470b8d1a1c2a801c00707491ae63e386b8a003018c01d80e702ba3f9603980bf1fca1a627ffc2bd1ffb01b412346cd8f421b327f6cfed0dcd3fee2c482349ff31f1c3734ff780d201fa364c7c90d913fd610582688e8b1f1c3a24ff38f921ab2376c0eb03ea02fc7f286da833f02340cf46bd8d7a1e843764ff1828e01cc7f7c6b91fdb1f1c34c4239811e08e27c5c0911f153fae34686ee8f371f3c3cd4fe98dde02fc34686b284730ae413242338466007411c41a1811a06827f3c201047d068608681a08e0b0b2405f87051fcb1f1c3554fe380da0af47e8c209048d1ea62e686938d261ea23e5c7cb0c8d1c7e04681a08d2f1a5c38f42159fa21c82109c213042a180a176c119043a0bb2315c4830ece18ac34ac6950f853f8605284349fbf06140d64fdd8f761c3e3e7870e8d231ef4348873706953f56304846d090513ce32384f31faa1f327edc20f00653f660f8834c8e331f6438c4fd789de1d847eac7cf0f093f4e0f6834c8e231c441a686910e6d3f463ec870c9f9f0bc47c6c6471f1a1c427e6c6050c553f2e0a082fc8f671ecc2f64fc98da61d8e3df87628ee71dcc3ec86ce9f8f187c33546c38d2a1b0a7e2c75f1f871f643b94fc18ebe1dae3ec876a9f7f0c9419382e504c53ef63698fbb8f7e1c427dcc02d005e14aa7dbc4cd1f653ed610c82bb04c53ece05281be9f6318740a084909f5f17c47bb4fad857209827d5c2b704c51e1e27787bd0f7e1e1a7d4c6730c753e9e304846d09010836106820b06513e961928329011e082c15c82629f470cec1924fa180d203cc03f4f7b86e63dea7cfc091089a0dcc2004f9d818a0324275472d8f8e1cb27cdc6770ca93e663a58f978f421af27cac1e302a93e4e06780d500653e4630385431f1f191c3c98f8d8f7e1f42107c20d041e180a7c5c44f08013e2603786390c420ec27c3c45701b9042e085847c9f0b13242184f83805e04e27c0c4c908693dfe2da86549efb183430f863c9ef7024422683f889fb13f427c86549ef3191c1a587cd0f9e1cd27bbc4cd0ca93dd632083e90b423dce2528f718c8e1dcc7b7c7d90f953db615d82649ed708441304f698c8216841f485969ecf1eec3c8c7cf0f213d9632387010f561f4a7b1c5f31ec316d47afc4c90ca93d7632083e909553d6e22f846701b93d6630286150c553d5e08a819c9eab17f42fc85790aea0afc1234f538c0a185c3154f518c0a18ac2ef82ee9e9f16a416385d29e9b190c16f832d06253d2e32084d308e21292313c6050c4d) (q (ReplayFast.packedGroup 6 0x450e3b087910a7a179c24051118b4e44428a0c5a30f961e042cb513f8f6a1e642cc47258e4a3eec813513da266120a89dc4c7226d44e63c284eea26f065425d513585b20bc2899c7670f863f32898c085011243f42378777225f1d8c241512d8f763f32895c5a7081544a629285230065449e2418119038544962fc84b8a2470b1c13b5121824e06c288fc7990f694476195834ca23705cc0de51198c8e17647e651178f960b748088316a22b0b7418b51138416098a888c0890106102a887c089010e4402886c7bd0f39442e8188fcca2130b0c1ad51078cca0c92882c085010607b40d75103a07e1ddc3de8fcca203144c2cc50ff88a2170a87ec46f09551d36032874d202a3fac3a4800b048143ee2668fb701ba022c0df46dd898a12fa0fac1f50dba026a7c0c3fd08020db47c050f980b208d287bc36721eb0e9483d80769f33018c24687cd1f32052a879c1ab01350cc614f8349066143c63078234a1df00f4876c0e900ed43ae14f83490d661cc419850e98996070a71bc03d074a41ec03a4e359c6e157471a50e7809602c2872c2b521c7112c2e150e1811a138c26f80dd0046067286fc5b508653d5e2598f568a171264282c50b0c9a141286ec2b305a1051e0ea82f9028d436e0cd819f022a12e286cc053026d435e07b82d08adb00ec03b4569894213aa1bbc5690ada180a1bac37706ea180a7f6cfed048143567f48240a1a70acc1a990caa1230a2c84850d186aa1952867c46f094943360fe8ff11fda08fa865c0f705a943260d381f4a18f01ac0f080dca0b700dc03a47a380b2416c3d150c5a0860272861c0f32151430600d8ff6a153013485450bf856a0b4285ec3d902f53e1e15981e520fd1bde0f28f8684b307fc12c86f7045542ee1b083a2a173041c0aa509b83c201ac84d46dd8d4a1b7285bc45307613e1e1608f868d5309c435450b585ba0c4a859c2ef0e1e1cd41a550b182e60c222b1c563076142be1468654884703c40dc8423016142b680887caa15712340a5420d841a08c2854c16f1fed1ade35b868886d70dac1d850a7861e0d12852c68f0e19428e0278ff6a14315641b083a4a1231094059508388aa0372835c5a50f15419e26681bc846f00b411b4faf872616c47d78548a0cb07840a9505b805a04e2822c0f1084202ca354c04103fe026c354825886e3191c39e834c86df0dc41b78602a03f19cc7be46f78dca1bda809c7d1201f1e24277500d853a4016072804104e63e52801c4090eb61f42800c107029d3fa680983a49f07007c7c14f95810640327c4c0651fd11f6603290028e43185c390468d81c61a323ebc08920cd1f5614e90648d03019c34047d38392400212bc08704ad0fbe04483ee8f9f019c80f47cd8876403a3e4c08320891f1e3068f888f7f072484847b780de420a377c1c90ddd1ece041906a8f570a8c80247a380b208c23d0c06b1f2901de030807680f3018403c407580c201d22cbc63f0b2d166631f85988b2b18fc2ca45938c7e164a254c6410951129632084a48a83181c2a04187810a061a11fc065047d027e041809e84b3021c12c4189810a06220c5c08503150e9603383a48137020c04d43a380ce0e8a1d4c06707510e9e03383a6848b0194122424180ca0902121c0650485052e031814a8293018c0a4414780c6051a1f6c08907d90276041809c85e7182c17942f18c160bc217ac60b05e9121e3048486890b182424244838c12120a177c60b05dd0c4e32183128957190425544a78c82129a18cc64306310c5e3218316862b190c18a462d8c0a18b2240c6090901150e30385428a7b181c29e453f8c0e14fa03fc06b00fd1e7e3df87b28edf1efc3b7471d8f7e1c723c9c7bf0f251e2e3e787cc8eab1f3c3aa46fd8f9e1bf2368c7cf0da11a163db86848dcb1edc372473f8f8e416a33fc7c70cfd1cf639f873c8e571cfc39547178e7e1c5a381c73f0e051b6639f86d88d8b1cfc36247898f161e223bdc78b0ef51dc63c587708ecf1e2c3b3475b8f161d6a36bc78b0dad1e663d5879e8eb31eac3ac47958f561e52347c7d90d1d1e063ec87988e671ccc3c0477f8efe1e8a370c7a10dc11a0e3e486828e871f243a146e38f921b8a323c7d70c8d1f463ea86468f9b1f3432347b58fa6191a3d7c7d10c8d17b63da85ec8d1f1ebc2f640158d1e0052345c68b00291a2634480148d0b1a1400a46838d06005233fc67f002901ce073806100e53f9e0328fe6a12b071c84a509f81da012c7fb503380da40ca812c60b204940fe320903e9f6b023c7da4fab811e3eaa7d6c08f1f593ea63068fa887f302441fc40b3811602ca2a5c60f0a950fee04883fa87ff02441ff424b80da092a124c06d049109a6047826884c3023c1304263811e098a132c08f04c93dae0478f6a84cf023c13346398c1a18e20aac06b02a902c604580b0816b022c05a414f80d6053a2a4c60f0a91154630785508a9b183c2a6454f8c1e153a31dc60d0c7518f6306863c9eaf02347ab419d811a06720cdc08d0335427633a8654a1370b0481050998b62195284bc1672059411e0ab902c80e7411c0395095810a03fc0d281868e031eac380415380d6054a820c5b50521402e14f80eb06920b2237ad00b0de907460e8806505f241021d8c06f0761424e35d872e8e631dfc39846eb8dd61edc397400383aa000a3a9c7330ea5) (ReplayFast.packedGroup 6 0x20dc42082511efa023c24d87e9028239fa406c3550cfa46ac40681851efa00a400c849b026646ba406c3550cfa46ac4068251012202344c08973098612f425f895f09a211ac2fc91cb0c7a126c40a480d8052006430f863d093604cc406484582423f52010c9952356215c0108355114621144a284c9127623c44c1493b914616a48d5884505be061449d899c928b251404c899904a226724ccc08b011e38924cac0211c3a228c42b82df0c86258c3048f03239a16a43da8799133a094472c832b0cee47444cc86230cd616e42ca850f0a2626542d8915aa3a716242a451d18c36145c7b751cf865619aa46dc8db024e21128e6c091011a11ac23786dd13053c0e06780c108d20d540108e1d1146023c781899ca37f04642414f0384a23c0a8d2c3e91e4d454628886071edd410e048808d098e12f2725c4c7037d38fe066802b1ff938761aa867b019a0304168835c926f118428645ed8bda22f63b384809127133421847f389d619ba010c02106aa224c44b87f3103e022c0148019011a224409c81271cae392c0d38df29137130c47847f38c2e226a1aad1c10fe6223449b885b06aa224c45e82df0c2e225c40f8891024e381e17888cb8e2e1f147e648bd9126185c44b889b9f9a1eec3b0808b011a06fc0dd84c70232200c44d435590ae43ec066802b1ffa0d4c1aa88bd237e43e471f48bd903a410c7034355a1f603340158ffd06a60d54045808f011a183c2d982950caa087445e81bb1c0e207245ec1192086185c2638fcd0f761c3c3b09025117a200c4654e07901a38741888e06a1f7022c0478293051e16cc8d94fcb8a7e39763ca87129cab0b6c08f82f09c930b6c1784e3f811602340dd4937926e216a71dc58510f538668a886469c0f022c0468e071c39349e30b8613120525a67c6902492971eec38790249277094469349378fe62234010c021208620744068251110d23de289853e91e3024404684df097920360478e49101a069c0d48e54901b3924045808f1bde069470c4021819e03340658021011602340dd81bf21f6046426388f1204e1c5438b8767101a24dc401893a901b190c302880c91e3190c30288b7117a232c2d791a48fe70c048e187f291c30fa42c948a9824a0bc4418d1c5100520362d78646900f0fa4252480388de120a3f9c3010fe6201c47088a911e20b7417887150ece3f5447b47f3901a20c43f98127100520c6090811f117920363f48825024a20c2403c80700520c0400c81312382023c0468803122622f416f82f10e1a1c644a5861d028238fc17e4807903a216c0148301003204c4066802b1ffa4704403880c918738ec6f281a71c79203640682df011e023446182f10e1a397471f814105f225a40c28e469c7f38fc1888e3a9187023446588c3030a050471d4e5d85be1c648088315030a25a44b6c61d1f95203616f808d0fe6203417881850e1a38ec723901105f20c52403c3010122023440384bf08d60b7c8e48850919b1c543b38482900f0b7c01480190262130c2628807119a0bc438a87671faa25b2403c2df10a20bc438a87671faa201c048808b03d6121c6f48e5d080e219a8e5c61d028204842488fc10905472624191c785e2471638b8768a387022c0148019011a04dc0dd51bf8116023c04682951ce3194c0df4e07a37e0be471d8e710356381a8e0c0cb005205522afc55f0c0546fe045808d1d46391c0d58e0aa15b1ed434985ca9a4f190c047808d062e349c85651bd81160064047802b1f3646ee8788294a3731e6439347a98f521ed2752c7b50f2a14f2724c08b011e02347068ea5035639228dbc7990b2946d614980cd01820b5287bc43921ed46ce00c802b0469456e2c4915aa33b447c2ca51998f6a1a4c2e74ea98c861e2a44fc59d0b52227a72cc64323313876045808d1c23387470846978c2e1a5a70ed19d1cb206a470e4e119c223aa28d8c5a70fa1393638b8e4ca35f022c0468ea71c1e06ac725469785fa3f3434b87c4a35b0b747e750438052006409c47b3806e01d482187b2a357022c04684cb037d46a634a8482915b049c45651a7819a030416851a588de44be89787aea347451424051a18c0a189c3dd919f8f221e2c2f0853e9c9b1f143134e119c9a06ac708519d834a069c6fa519b8352387a8ccc5a304a21f2c8088312842f085c10c8602a32f1924172860304320ca28cac0c508d1464e07b8468a32301940fe867e83b30aa40ec8748a31f03bc13f80b2a31b077418f819a84c30abc13e820b04c145862d29160a31711bc25345418a2615028c4d17301ba023419451878c0a46168188f52a3070b1c7bc51818b9a45fe34987c0a2fb0c0c31e517b8ae209228bcc1cf0206061a8bbd043013545d63c487d0a2e7023c15c80dca2e303f40818de68227044c38f500780c6401a8b7c6750cd140f616685b5014e0a4a37ac29b05921bd481e516d83b604340aa516b83ba0c7c15c83449f5b0c7c7d642d7851603bc05942cf85ae031c16751699f761cda8b3c4cd015e070a8b2c4990a0d458e5568585154d4586288853ea2bf126c8aec4cb0a0d04ee33d8654826b04ec00d8134a2b70e4c2a451598b4a1f2a8abc6090f6945560788468a2a70c0431e51518db206c28a7c7930f39453630587b4a2971ed434985d2a29303c4059514785b61c5c17751458ece1f42887c59f221d))) (q (q (ReplayFast.packedGroup 6 0x16e443f85e90f96188c808866b062e0cec48e523f8c7e3d9291ed23d109216d4432523d8b36021c041822504f21c0e37f8fbb0e06182c17785e50c8d48ee19d890ca28318fc8a05239867619aa91bc2b1049948d6016801b046948ce104824aa463057475f522f8ba645fc316522d81d21a02915cfef00e942e60a990b9030148a607880b4a44f09b48054e3788a20aec2e146819c6e1a028adc20122b5489633a866ca447016409c5221870a15028cdc59d0b4e169463d4ead8b522dca70ace1523363ab28ebc0f305a9045608a91d6a43f07f4154823ea1cf03b4873521d8c060dbc90dc52900653eae1088faaa43328545148225142d485e33b83588667190c19952158b5614f2909c2db1edd47762ae91dca42313340e151f9835647e2372c6a70dca08aa907c46f090148363b0878509ed482e7f58240a2eb45d427b520989f615a2280c4b5033913fe27f8500a40f08c42a741f581c607d2902c8691032049c4264e158356069470a520389ee1e2439d520183ae47fe2468148a3fb0d1c18351f984e6026a8f7c2c706a1478e2d28646a2c31a6403a4683810e080434150f585f21bba859c273013d41be2908548a01f43448fc4fdd84a23d3234ac6950c593ea638b82f48a03140432a4f979b8a20127a1c1ed09ed3cf63138fdd05e13cee33a85069e7308047c446e785461b9a383c6e30e0d3cd680e82409e27187c31c4eff9c9a3922465c8cb204d3bf60b981369df7177c1784ef98f761c3c7244203840a080c3474ee58c4e1a3c3dc474b8e9640547cb87490012052276ac5210a951a36042868c8ea31d443744ebf855241ba743ce8702ba3afa765c5b5015e10d274fc7bb0e1e0bba72ec2250b5a150a720c023002e055c09b8dc49c6f004c00290f49c3b187c7d44de1807a01d43a1c3890e861a6a6e5c023002e127409b4dc580d601a47204d598b663e6a27ac5b30ca90e862c583e284770b6c859422186c238da0a2d0a505dd04161d08157028a187c27a86730c7215f411d860d0b1a162c08280d5018621dc429884d10fa21e416d8dc508d208846aad1610f5b3974177422190f2387442385b504423ddc42e806f103207b476542218b4a15742e5900f0f59041600b8025046a030c06982d500de01b4035806900be372c6ac8efd1cfa3bec6aa8ed51dca0f2401d80e91df201d43ef8853109a21f443c83610a6a14ec34c861b05b6088433f81051edd3716037806b1d363cec17c855d1e6a199c7a343a184760c0c8fe439f9cf237140ae8eb6847747f418091e310dd05168fe84f500d63a7c0a2830123dd051627a806f1e7a01b477f806b1d3e3d0c4378de100be1f7c42981450286187c339863923f2162c1e48f1310fa3ce414e80e904760e841cf803d1fe537860348de0a3fb13d480f4e419b7639046d9806b00d2395e0ac8db89c8301ac6dd80691b7d36ee6dd815d02be39026ddce5702b639ca0a5c2450d7a052a6dacdbb02b236d28fdc023002e04da8f9c4c7032a06f28f3c70f05e147968f38fb09c8705740af8e4289eb47cc24e87eb10de21dc43491e510ba07c427a87850ec2478442651f981a6030c16a4e25905a3892487c90f115604943fb51f7898e19528fad1c5204d47ce24e861f00d63ea41e991ef1d1547c617c87f49d8301bc03580691d1237440ae8ec0a3df1fac437814110a547b62d98550a3d701bc03691e98a4215e28f3c76b0f05479618091e390a61fac42688691f8311b48f08fc11f6147860928fd48663072c19846818d0209028efc4c7038547761558240a3b70e9405e8240a3b30a840728748a3af12cc38f51d584263ff28e9c4a3031547360e78103029547061bd8602a35f12d47bd515b85460912845c05b07353fb602c854e9f2311942844f7d837e43a4084871e9e6711441bd83fa9e071ed43cc859294cb1e643bc4a018f021c324eec183062914be303870d0e2e1a3c3e2852f0c4d268e4ee8a01134604945324a01823e049c50049dd93ba29140908bca9cff01ac03481789c4b1f943ff81270fe120b67128821024a20b2712c121023e22e270ec879044a21320d7c773035d349e3118668933b184c31349998cfa19524cac5130a79260e2ee85df23912606265850892e7192c1ad49698c0e22047c8878b04e61e9c2e9495f837e06f402980b2928b14848e948a38eb61e5a440c7b50eb2103a43dc5bb0a2e164a438c5b5015e0a4a42bc38f072e00ca420c01b2115151645188410c3e1512420c59d110d15161aa88a31082215c440861b10b60b7c010860d0c86022c014808f005621c443d85b3110e0a5417488510a2e1514301860b08d63dba438c8810c86181c2888871210221b2478c60b12d1228e451885b0042022c04788f10b1e16cc14a821d111a349c31387bb0e1e409442848f191460d5444080cf019a221c2e185bb1e65228e1aa857d114623c4420893b111923c645188f11277160c44048f18c3e2232451c62310b6190c010808b011e228c302858510f616cc443829510a2167410e896891470d542be88411119225e31088418cf618ea41bc7af1f760bba40fc78b0bc6120a40acfed00ed2036302910a8043008442d47ef8ebe1fa63b5849080430d548e08857132a19f48d580210fd222647be881f011600a400c808d093604cc44b87ef0242050446147e986aa19f48d591c1101a) (ReplayFast.packedGroup 6 0x38de339861f249619a41a090fe912b38dc33b8894a68b16a42d28b8aa6871854965534198ba2e0c65c8c23058e089411d525da4ba17642f28e06a67f16ac3e8533b8c824cea99ec225228d4cee3e58fc3117906b60f581aca67311c42525337970a4bbc6125335844a2a52999c329064a0ae4131525d8c0a4972998c2db1c0d4cbe193824f227d18a63028628a65b0cac1934a4983da2922995c5ff06454ca608c8e48a4bb4b2c3d785df24b94c9e2ef9286a26b046489a4c998c16451a5b8c60b19324c145b8526ba4d6098a992c47116d51a463488626a6473d2c645532188e2322a658c6130c2a32c245eccc519663d2c65f4797932a22f43cb531f88da329a98ec22515053f862668fe0a57b4af4313531b9f1e265298cc125090549ae292926aa5d302441f387bb0f8a1dd439e90fd0696060c974530b8e2e4c2a98bc38523454c563048f70a627168c3e8531188de468a987c2db0f6244b2986c38522854c2e2ef82eea6130494946530783060c9a982c22525894c0e2f785f10ae9490e2468e00a477194c91d826708a2490a980c24f2201225619d8894a5af4b5c3cb4197832e0d0c25d85f90cd9233623688cc8c370b6c30d868ea5ff167c2d18b40a5fb13140ca84bb0bfa18047d2854f083206fa97dc5ff1f494be623688cd1c91468e30491a2a5eb182497a87d0a5ef089474fce9f1ea54bae0ca92eaa5eb1d9c8f052f3a38e4782362c1410ed21b140b052f18c3e19a2977c22525db0b6c1775247870a168430487d10f5e491c3ad8793081a09c4859511f898e447a8e0c37923813ea67d4864696cb167c5b24b378b46168459b52eb897617cc32a52e986563efa8a3d1470c8d4b9e97385ad0b562d9a973cb8b0b5e31ea5b2c5a30b422d92972c5f909754b8e36c81b2a5c3049c94652df80aa02c21b8c1ed06e14b761618290a51b260c94652db8bd6121296cc0f101614b5e3b38486940328042cc52d586560d2a969c21d05dd4b462fd8fa2a59f11141fd52cd8e2a1c5c3b386470bc61212965c60b221549d62d09274a5934514243444d86e611341fd4895912a19b2963c30502ed4b1631f85130b3e4b0e7c7853e9d3f0b6c74f4f038c7e144c2cf8f02a583049c89852bf9f923f5295ec7bb0eea3d2a95dc4d309e54ae620084450869269e0f689a6a56f1e743c98994a56b18143038beaa56719cc92552b18c2a442a957c2af04d14a4e06b80d9252544e63ba9138a507169494152ad805e007c09b52ab88da1e7a231c46301b94aa609282f0a547009c95152a78c1a19e432a5049a0923f32315c1250c5544062cf9100a54b04648b352a381aa1002950c37b0801449e26687bb0ec2449a94fc6751a4d4a7633b8668a53718fc28b86131dc94a6631185210af5085610a90b4a35b190c30591aca52f1d9c3cb529588a20aec949523fa47e17542eb859914ca12aa91fc7cb227e3f0c91f42198432082c2a5529384d200c4200499d8b062672948c39312894a3e0ed810d03394a367e692498f761c3c3b09248a51708741bf854ea513188c7fe857aa50f3a7c3164e37867638da942c5850b994a0e2c29030a5031eec3164efb8f161ebc3dd8fbb1df6189a93bc5870a4249da93fc5110afe1694752506f8b0e41ba93ed145090949ee3cd92798f4e172a93bc6210ae949d628b913ea4e73d2c6444fc588de43f47e28480a2d339248b48350a4e3049c53a4a4986a22924313526588da4992937c01f046949b62f78654a27b11b489e50b9a17205fa71bc6771c6d04ee306813aa4d7082c2a75269824e3f52906c12703da48347ea526781a600ca281c461092e140a932c1272279498e1c9854ea27b185489e5261872a10d277ccef91ea5497e1cc822f0a9d49767dd82f0a4b718143048bd0a4b33eec724513f8c7e44fa92bc1770fe149562ec878aa4a71eec31352518c0e491a71bc66f0cda188c71b524f877a15ec2c7524d818e0314134802d0335492e30f866ca48f18fc2cf9246a493120c2f582f0a22f190c88b52478a2644fa91ec5a5198d40c6818862c974f190c31f8ba6a44316942ce8be89aab15fc6aa4f7d89963df27cac0e51f291c863218720a3f303ac8fc51bb8c9e46ea8ecc08323b1076603281d89f33075c7cc50e183be4382859c59f2441010602090b28d07019434151d383a6474a8e5c46d239543ce01f90f284af0a9412b43ef88720fba3e7c2a70f9d1f3603387cc8f9300dc3e4517b898e48f2280c1df0a013b2e2668eca8a83167c2a0487b8b3a21ea89bc2bf22f5424607890908f7f018c3df411583be0452789c6731e253d5e0ef8f568847014c2114fc78ce63f1a7b5c2b71ed524be49792450165099e1fe83fb00620de489b8266a48b007400f826301b60fea921c6530c9619a433785f9063e12ea920c55d0d0148fe2f384aaa47b065425e523b8ca6447e0ca8f6589761804194493d810a021c88a492f818e0324131803107f5248622b82bb01b90c5e18b884e913b182c32187b4912b17ec1914317910a166c18b863f0c16022404187b50eb2102a18bc60b0c96166c0448083010e0c5c2d985b11282225431f911f0b2e21ec2cc85b910fe17a4311866b113a3d9413b489d86560b1c4908e5924750c5e91e860b0c96166c0418087127a16d444e89910c7e48fc13b82c7125e447c31f80850112021c2cb887b0b32)) (q (ReplayFast.packedGroup 6 0x87496a537f843e1a12945c63f0ea916be2cd85af0c2e4a2a899c617226516be9bf85af0b422d4a945c46f0c160b6c7e687bb0e1e1d843d882ef241e143c945537f980e168c5a55133a266483a366c1870d131b3434447878f0e3f329bed37d0b5e16845b9537d98da168c5b153699ee2462a7d2d1691f4a153c97ec65303792cde59b9369168932de63c8987196e3d7466252a388de3d7265ac6410c7e32d2903d1691f4a152a2efd1190e2e0bbc2f285df22153ab62ce8eaca32f190431f8c90873313342d8801f01560e6495c46958d2a12128b4c5ff0a4a4cca7f6c1370379261e65b846f192d23f637f84cd0b6223f40ca89870cbe0c9419386010bfe0b9c04784bf232e02ac1cc8fed038126361f9842a930f16c497e917a91fb0e4c47e498588da468a4bcc06902fd097e9af83228437009410d825f01b9254e046802b266523f62d888fd24b64dc49038985111e235c2d4936f221523f637f84cd0b6219dc39b920725722614055802311fa254c09b81bd060e25e24a9c5b1099a4a8c215806b00d2009490392b9060a254a001ce8d1de237547858e6b1e2e0aa417c815b01d2000a4c2c6ff099a16c495c9169011602ac2fd865924d60c8a4bcc1831b8a201489c880892a705fc0bb83d3036a15242ff933291fb182c4c6895312f2261c47e898508de0b6c2c1929aa2d313342d892b926fa022c055916926c527f64fe903f13fd49ae93580d304be4d8a9bec5fd0c0211f42a781911f49481e018801f0a46481a9bdc1c3012622023aec61f06764b4c7e3845709d6032c3ae5139a07e134c89c5379973e2e6c9a68b98a6ef0ff49bac44f08a243fa9b9c5170b7616529b8c6410c7e2f7a9b7c6170c2a2e629b6c4d317b52ef62698bbca6d7181481853698b5e2f029b3c325064e023c9af5365811a023c1935363a6be00cc9b0c19126654d7e17282e700654d76046808b03814c461938325011e17ec9884fcf8c163f3a968d2d125a54d6e19d8358a6b30b1c5c753578c8218fc65f5355984a307c6048c2f269f134c7ba4c5d8c8218fc62e534d87d241e299dc6410c7e308a88cc7c522314ae695c8432a6570abc131475d83be1d72993c67322f94c4633b833b1f7e0c9c97dc2bb0cd5499e30a8617182d465e0ca86ff07ea195c32f919724ce3efa974c0db09d54b8e1918fb50c054b4e33b833b0cd94a463e58fc31eb94a261b683faa2d3183c17285250c0544d62c6854ca0f3134c89c8f4a9f6718fc9a14f338b3a16a45c14f078b3a4d3a71bce370b42168c5b44e37971e16bc6414b678b3a2d9a65dc5a916a529860c18f5c94934b4c2a648bd8a924bec2a8475d81ae07947df47378b624a4237fc60f0d2316c47bb42778dfe1cdc1a5832b0646070c127809304ed17168e38fd487ff3ecc06e434f844a4c9c8d04259823206f210cc60b07ce09641bf836d043222541ff839316ce0fec52480db0192111422882d321fe0d3c51d8a6114ba0b1c6b99002869f4b841a78c6687ff0dfc3058c95170e29c42d48127259a171210cc25906da024444a8393089a0ffc1fd84c7032a447c91d80db08a23efc7d5892f04c6086487f832b253207042be81190d224a34597469196e6313c64f82c719621a423abc6410eab185c96546fd8c824c4212cc3e704b2225479986fd16ce2924516812725c20d3c78387570ec63f5462a434f824e0f9c1a7920d16f90d3e0f682c722d21d74339924b0656301c1a788bd0eaa1cd23aecc8319760264971875c94932d9c5b98c6d14d2313c45e81ed058e41e43ae46fd912a16c471b8a491d5a16a437e8b8e9493292489a8a7b171e319c09381ed058e45a46175135a26a049c92e51358b6228ec52e82c7226a17642f28fcd0f761f043e2870f0d261cf4177834b043a0cac2a785510bee15f433892738b72173289ac5b12596184c9488a78949316c45b98a69189e327c1638a490b064d32799c895192a2e1c5388c5f024e0b1c89a928d198a19cc92590ff06560d042288f33184e08ec2e1821d0b0e153289ac5b11c6e4a346624f0796be22f46224cbb971e320c45ec09908151bf69708a3a8b8b3924613425984b2131c0ca84bb0bfa18047d2854f0b6248ea12cc8950c160f9c7cf825907fa0ffc5b380db01921114228803106f60b4c94490ff0b8a1f2c7e188bd0c1632c488545c58c822e0c62e82c71ae5096644a85b11c6e1bf475685a917062e3c5af928d02520964200837b0a92153c2be821d250e0b6c5a942598b5214b406d844508a249ac5a98f530f764ba438782c50b8a4bb412c8f068dfb16c471b9135112a182c1f386fd267632fa37ec5b124e64d545c18c5d058e32ec2ec85e30bca3f343dd87c5224e1bf4387873d01260bbc1a58277043a0cac127932b0a9d32ee9658613128a32ea9aac4cd0c160f9c320846f0f5e1f2c3b18fc3090643f49a9c119030606f2939c60b07ce324432087cb1f8649ca9a8c21d0a424b562be854ca26b2254305809107ce325465a8b8718be19042d482c70f961e2c7e1873521fa060c89a83fd01b64b547df5135912a182c3d78fbb18be13347bc832b037a44d4192534f8b522e3a9a6d2911939495699481bca43b188c90e4a4983da182c1a88a4924aa1cd29a5c70f0ed94d263bb876f1f612d9e2d385a916cd4d1e9768c2e9c6f41bc71b52f18ede1dda87fc67325e1) (ReplayFast.packedGroup 6 0x318a5abc3851cba14f42888b8c92d327645e08be9168a0e144b449f988de18249bb86731e2615f44ec89f913f60fa47ba84d1249643fc1a085c308963cfa4fdca85260a2bca4fcc46f0c12190454e8a9b13de4d445a049ef8c120e1498d49e58c3e4c9a454c5b70ca9087e10f88a9030e19cc30685b70caa131c57e421f9152061c10f8b1b0c12276431f89e50fa22bbc3b389ef141a4bd465149ef870a4e242438225024a273a4f2cbdd17a62efc4c2c3851309087e0ca84c7043e23f489d84bf2666139c1738fec9153061c4ec86411152279464d8cb10c0e1dac3e549e593ca19044ec83e913de27e430587cb0f161ebc7e187851f763d2c4e58c8725de302a4fccbcb178a181c238934e93df19044ec8c4d175a2fec62486070a260b6c238906c93cb2eec6368b6313f2182c3b8931293a331345d68b591393181c98248a98c82276430489c91152274437e87d1070a1d9c50991e1195927464f28be8915327644e4846f0c12128430f860d13a2060c9c682d911521bf41c2934f17ad22a6237860913b222a437e8f75070a134c50449e5870a1bf24eccb6525cd272623786090c8227bc3e887af0ece3eec24189c903e204945de84f2939327ec4ec89c925de27924f7c64113de310497a8baa9697310c5ab93051755272e4e58b6b03e2134c27849f197f627c462484712691274630483e925462d2c7e287770ef61e0c1c2876f17fe4c4c4e84bff88de18245ff84f12626134c5bd538da6660ca4016938ca693134c9a4903ea71b00c423e8216a717181c9624b4b9f861e045a553898c7e18247c790b298d70e143cb4bff83e2314c6358bfea70f3f1c15d8262a38f04948e350d9837a43640df53819e26446c70e537f857e47523f7c46d0fdd4df63b082591fa94de62c68f12a62718fc98947398d261ce29b6c5b911d643fa9a8d1991eea4cae2dc84d121fd4c8e06d82bb0fe54c4622b84eaa5fb1344195924a8fe719dc3f952f38222054293ac2c724e947968f284eea5ab188c3355275a3323de4935c5b906563f1a92ac2c715b549169788f4aa40f0b1c3d45199858e46628b4cfc3094d44fe0f884f29fdb0fec00f8fec9ecb1ddc3b1920e830f061c2d78f649f4b065445e421f832a131c10f4f65830e16346024c6989a227fe19592b2881b27fc634840c9ea30b1c5454c69858e2db2602cf131c3a127418149f998d2301464089f8996f015c0e04cb1982232245028c8188e231ae2698fb096970fa47ae84a90bce13442c985b921fd24be1f4860b0c7e1f2c3c087d10ef6191c38b851724ea164c2dc90ff1f8e134419584a51ef217ac13682ee91fb00740168fec903f0b1c6bb4695805a00c423e45af917a06543ae4397872e1532133c12525e5087e300847b266600747f64219824a3f3a0c3c8fd030e2d9c10c925b043e2f9440f8bee843f061c47e821924b62d9c2d78a61043e134440f892f173d087e0ca84c709763d9482184bd08d611e4133923b248a03540de821f24d604642be837f0d2929865e78b970c7e4612497c6170f0d16be47e821917c618fc92d8b670b5d22f619d9310843323f40c38a611c6e2d2c3058219103f18fc3c58785032a131c27784d1037e3d9449784bc843323f40c3819514c238dc5a584c70c1622f410c84d104b2207a10cc219097922f671b8c9f117a304a40fc4ef0f0a1d8440f4b4b94c223f471b860b030e06542638cc50c7e1ebc7dd925518512cde22783fa917b18fc16d88bc94c3061c47e899694930b6c12c8e06932f2d9c4c5c195098e096492e48bd84b23f3a33fc63f0f15061e47e818724b62cdc33f8be126e24e2233fc1870cfe2f4447e8bc317ca496c2378bef26da3dd233fc8fd030e496c33f88bd26e22cdc8c2937891d7134427748bd966e4dc49c3474185c21adc095467f966e4dc42d7d2b117a913560928802843f481c45e82e505ce215a0c3c8fd043e061c58e438185b63f3a0c3c5af08de182c9ab8e370fa21dec3b386fd0906046408e8129165e19fc0c38b6907d23d2c5bf41878c164d5c71b87d10ef611bc1bf87410f5e3eec0d1830f11d647444c58f5d07023dd40c1808509aa061c365899725fa25124cbc9972701262e64085210b122922475c46f26a91d0616c82db1f4a2984604467f86fe11bc3058e3726ae1ebc7dd87d10ef6068c1878c79131e262c5c48cb707023dd40c181d31f4a061c16c82ef26fe1b2a2d7d3570c1638dc3e8877b192e327c63783e92645087e47e821f16ce2c6c31f87552596185460a438b84164caa10fc8fd043e0e2a1c4c67f0e820e2210fc46f0c82182c2d787d10f5e1d5437e87670ef63eec3de837f0906046408e8129043e23ac0c191691f4a0b6431692d505dd255610e854c91d711bc7ae8fcd0c5a3d449a88cb091d314842a6421f86fe14b45a5821f030645a47a892d50c59087e47488eb21fa0d8c1c487410cfe087c7a845af8c8216ba4a8c4d10cd91b3616d82fc87174df41c58aeb160a0fa430586410fa21dec7a58755181510360f8835087174df4320860b034614b4187895512a22dbc64a8c6b07d21f443d7875b0ef63eec60682db0c2e0bc41778223043e1b342f3847508ee44fc33f82710e820e2c20646cd8c823dd43cf8f5d03a6147407f86cca71346145cd5387a30a2e529c2cf53172d4e0e26884a4a7031a1410f92eca5ab)))) (q (q (q (ReplayFast.packedGroup 6 0x134c3ae87670ef6462c5e18fd50306133412c423b963e265c10f819516b60ffc6178b8f26b20b6c112823b04ea0bba1ffc21f132e2d6c303863f0a261ebc7dd879307fe08945bf89e916a90ffe10f8195098e265c85992ed1812242448383ff11fa18042d784be96b7181c5d08bdb17de1874236863f0a26468c7b7838505b20ffc5e14b1f830e25a44cb8b1f0c0e2eac5d98b5b16be2d2430a846d0c7e144c16d85851dc92ece30382250b0a4684982861718012eae5db89cfa6de18fc4e74b1f932e181c10f8c5718ce2ee4236863f0b3e144c3d789eb180527d62d6859f16e5265e10f89f5163e265c5c6d19714c12e062c2930494c3181c9414997830e25a410f89f5163e181c530899707fe0b642c29283250e18fc1128b7287ff06541ff4b1f8c0e322c5ba8c9f17a216b431f822516a20b1c58f4b51830606544ed8c92963f304c11d92ed04eb0cac38983270e02093c13a49f598a231245d68b59189e185411285ad0b0a189c47bcf6711ed273e303910a93131dac3dc438d985e2d5460f838d184920de30e8836890b471424248a9a2d21c3241bc1410edf2eac253431b93ea3c4a10fc31b043e061c58f440d85e24d2c248431b843e10345f18c27170e08942d6831b196a0b6c303883686373e9410f840d18be2e1c163831b17c608944c48c2705b608ec6aa832b19863f1c2e08fbf031a282218dc8a9043e103462f821f081a2e1c163819517c608941ff8c2706364cb411d475d8c7e273a0a2c22505b60512206c76f0eba103259fc02d26c1283e30e90a525d91e3e347878f11ed2826339924b16ca13aa206c21f0c0e18fc2cf85130ede28242068b3f17022d445bc846f13e727ac3d7440d843e27cc24e859f0c7e181c789857d081927ce10f8a0f0afa27ca507c59f0c7e181c206d305081a2eca504c607191a2f246428c0d141211c430e82db21492836055921094132dbc9778c0c93fb024483145af898e06541fa85af26bd27ce1818e1c8edf131c30681870ce619543b785b693e30b6c95449eb85b618743cf49e985b61874955423780b208da4e7c3e9248d27363c5873523dd272e289859492d316749a247ad8c7e4c6a2d7c12f0156070210fc5af043d086616d863f04311dbe339860d1eee13340ca8bfa8e73190431f8b828d8708943d688f688b70b1c7a78739069510361639183072b1e2c19587a724e63f1a1bec6410c7e32e218dc2e506364e1a1a8c2bb1f8d0bde3da8513236d087e10f86730c1a3ddc2cd818706fa0bdc24e8351032a06340c18f130b1615f430583951882116c5b2832b063e103458d86410fa21dec81f8b10881b08cc305863f081a3de43e8877b1ea240fc76d8f0504da2a22206c40d150618fc30593050fa2314c3bd903e881b182c5ae930518b50d4624e8f130b16187c339860d17fa3dda17bc37d043e19cc3068f770b36061c17b86410c7e2ef40ca876f2676283c9a08ca525fa3f0217bc60b0b36061c47e8bbd03060d4420687d10f5e191c36187670ef63eec39e82f708de40fc2418125139a282497789e885ef0bdc50689eb25da08944e742f7824a47840f88fd902c20bc417b8c14881b182c4b487d108de1d9c3bd8483207e04944f9435193e2182c3e886470ef61e2439e89fd03e20d4420682c7139527c64f88c4a91fb13340ca88fc938f1c3c360437d86fa2aaa3b7cc89232e326c6488c4f140a134c303913e86fb087c339860d1eee166c0c38bc1030606540c6837d093a3c4c2c5863f072a31045b2832b0ede18245518a9b138e276e7b8903e8edf2f2c5e38bc51672181c1c6d03f0ef64c4a1becbc1031a0654046821f0ce60e541c6831d06fa31321cac67301b6321a1c6cbc1032a19cc30689db030e087c7bb859b0c7e0e543048183071a2d941958aa308de1dbc54d4b658ce63f1c22b924a8edf18fc3b789c7a3062cea3b7c4d3207e1ddc3bd876f26262cc47d889c693b7041446384d3117d0e564ed8bad03e22efa1c6c18d032a2d940c8808d0ce618342758c4124962e341c6839508fa48725c6c18d011a13342318b8d23112f06339860d043e3ddc266861f17824e042c58bfd97fa4e3462180cb019a033c6204c438ce60df462180d7190f0d04626c4eb2495310e7df834318810df617382e526ea0df41c683951f250df622d80d50bfe1804266842d01564d7c1d5837c988313ac2e190fe97ff059c0de4bfd899a2fee1ff86010dba10740df43ff899a2f744a9933306520c9401282b906860ffa5eec4e707e612f25e0cbbd043d2efe5e58bc7178a181c95d4bbd899a23f647e82e721b123f647e933296cb187c3068b6497574bc42484b8d814a10b25b2cb6521fe2dc622784ea96cb11448e0840088c7116c2314b63a1fa29942c94b5780de420a4fdc485252e26524fccf65231527d6177857d1f9522a60c386730c1a22a24f7c5b921fe1344809440987d21022454c4c7115125a65d889f518ba2ff40928380925f0fa41c2920f1f8a1d940c1879926020ca210fc5af0c1a19cc0c3821f093a3c4c2be858b0b6e1954263892f163625a45e38b6d1392323a4e8c2db1aa925a630489d9154627ec58b863f13dd24be789857d12d22c1432089d913a227e43058b7113f624bc54349f997962ce45e686070b7646624b4c6411e2615f44ec860913f225a43d7879315ee452c5ab8b8b058e) (ReplayFast.packedGroup 6 0xe861bd821b04f22f444978bc286f7086c4ec88f704f24d5c6498ca7130a31da13cc015099616dc953421b91ee0dec10d861f131627a447b861f26ae061c308860704f22e3c5aa8513242509e630388f70c3e4d5c0c386470e2e1f2c7e1898b002a19d44a9822504f2060c0c684a7095613441f383a106fe11f447e92ef120d11f61a08323057619ba1d0c6070f6a1e548d18541193d09e600a867512a60c9499983410686199401289da843723dc00a8675167e254c10d837b002a19d426583a10c8211f40c3827916ea2dfc97a89d30a07118484242798c82061c30387cb1f861ed438089e9002a19d411282790306129c2688461130109e647b80150cea254c192933306523edc9c683410686009412791730c9e119413c84e3012619a42288f8488fb0054306896912a62cfc47b938d1212180c287847d0a0611bc99245038306190433a860709961f2c7e184a709a2140a23ec6410c0e08943da87950a7e15f47898e1d07db126c18143a186f623dc30383a1030e4d5c1f643a191ee005433a8b3f12a6181c3068f33271a24244cb86030656143c9a0863f07422d3c5b68b7705b6187484043a18c0e4c142be84971e250dee47b80150cea2cfc4a989cf0c820e841bd821b917a0cec969835b031a0c8c33584e31f560abc7da8263004a00c4105821b08ca11f420080a5132e193c7c243a18c3e188c5f78b47130e2fb21bdc9cf002a19d44a9860709960dec0c38bd117de2d1c46b89e926261d9c3bd86fd09060dfc08c81bd0306063487e84a707ce134447e83410cd90dee47b80150cea2cfc4a9860d271a25a40c1818d1212265c30183410a1e0e845a28b39111e11bc1bd89f3168615fc2dd87970a562d8a1d0c0150cea18344a98b3f11ee4e34484899706820cac3018641074227e2295c37f07ce23f21d0c025004e01a403783a10a5527e60c6801512d2183447b89530c0e0dec4f9918313eb2edc4c38bb493e700540c684650a524d8c05589f309c64a84908805b11f927ce33a898093d311bc99049db88ca26021bdc36f06f623f21d0c49708c20e824e7c8f7002a19d459f895317c22f7c97f93710c1a187c9c68909139e2cf430392751761273e19d8997a5c619aa4c5c61f0c464d5c65f8b85197a261e2bf85bb047524260c686750bf211f4013836f06f223f41a092fb064523f633a84cb08ca10b4052898109c60372232c46508ba037247bc0150cea254c265819509be0c94999819722f64bac1a0802524763edc5ee80dc91ab29947ae48c58c0a4ac23f4cc2325ee2e0a3aec60722321c5c17782250e721d723cdc59314ca12a23b7c63f2521149e293921a8203185c080475d8eaa2d4a3abc7e90f711d0611282db141d0c2e0f881411ce5087e0ab830a830f16b42cf8b8e802b087c00a81870e822e2c31f86050eba2dea3a0c21f030e0054302875706fa1d04656875d92d24ac23a0c37d0c0a1d023abc195098e1d5c5f48cad1856185452447578c0a18fc3a0c5a3230a2e749a18c18843f00540c3821f165117b630385df0f161bf429c92808b5f1ce43038b5f16ba2d24289846f07fd14be11285de87db3e3499b427597864bbc60442598bb614fa11dc5ad0c0e1e2c3e592c50f4e1e042e6826d1395051695b89ca828723dc31641018c0e0b6c34785ed0a5e1ee417785390c4d0056080823b117a065400a8cb50c0e050c933814519522f5460b8ca10b3e144c16d9022828b08ec00a88bd032a04040a18cb50c0e11b40a2825904ea309a12cccb50c0e0ffc2898b870b5a1d520a2c0151549050e65a8607043e061c6628cab17ca261c61489690a2627ca080c23b117a065400a8cb50c0e087c64a8c9716de32146468c0d0a26499c23881451791005611d88bd032a09640a1801502020fb45be8c1d194a16b43ab43ed8c0e18fc2cf851307da11bc1ff8b8116990ffe30b930e87db1d5460a4101917a06540c18615220604042d6859f170504063038fb31706308c11282db05de1c5c88c4015917a06540c1833b0cee181c9b8936f002a2cec5ec8bd30b5a144c237912d0eea1e6c3d884a705b21344191866f049e16e42ca4015a6e2440c5ef8b9b0b3e144c236833b0c0e23144648f530f761d843cd87b11faa120416c82e102020e141c183870646005412787530b2a166421e83ec8287096411d88bd032a060c303821f030e068c9ab814312d20ffc5bf933d183d0ffe23693570c0e0ffc28989db197d0ffe3d787d113d61dec81f8c2482874d5c3038bdb17c2236446a8bef174211b4269903f0a2618749a489f90ede1ddc1c1838702861d8c3cf87411fa9096611d88bd032a060c30389f504b20ffc8cb89f50c0e4ac43038b6b267a302a1ffcbc7178a40fc3bb87bd2709096645e8195232e087c5a88c8a847708ec12c83ff0eba18fc2cf85ae8ebb2e1c97b8c268b5f181c3d792b11f762de49778c1687ff08ec12c860717c62f5431f82758b3e4ac212cc21f164508ee0c38969132e181c11d825904ea177c112838d8e724a0a13ac99704760964303821f030e4dc48b1903084b3262c0ca84c7139e2e7c5ec8f5326fa1eea11dc9970476181c10f935704b21ebc7dd933704ea1bf42898535268d09d630393570f5e3eec3e88767266e11bc241811904ea4bb44f5822516fd09d61c693550306419a12cc607168e2f6c5f08bef2626)) (q (ReplayFast.packedGroup 6 0x80e4268877179e080c199886e866b049c72443338c223f343dd848d09a60cd433b81d709a20ccc434462b912a12e2199c7611faa049c31583328dd71f7449e913b0fc50cce2f785f911f2209c263913b0caa23742cd83328c571c8c2fc862b0232055c1a3806b00d2481443984c7227605e425d885917aa060c17c86968c570464035806902ed0cd626886111f9a1eec3878761066a18ac37587210fea209c5ef8b6a8e43389472446eb91e6201441982db16d518ae30885fb01a2008c0ce8fa30dd60b74315880516d620ca315c4d30e4223e219ac6111f9a1eec391867709a20cd431588f309a623e2315c4d10cee18447e687bb0e460cd4390880512ca18ac4a3472189a6050440446eb922a134c48c43358c4617e4263913b0976060c5ee866f06560cd434b87f70282237234bc2dd06290cd64b888f3122a160c39043338c86231211ec06b12f1080e4378623109a21dc5e786050c22136426b823d12020b6c7ac86970f761ee4387871905fe080c236895884070d1c19982a90ed6124c101868f06d24352199c2a90c860bbc19a81fd1e6a1cba11ec87709a613645e784d1109a18141a3861100d601a45ec8fcd0f721f0c38c876b0f12124c19982db05fe1a5c2ad823d07fe190c6668e07066a00e4397869d00f2057c27b43338c223f343dc876b09261eec3b0870f0c0a0d1c47c8bdf0dd61844035855d0ab60ccc34786631a491bae036806b1a261a3c28b8904866701ac2ad868f1a360bbc19986eb243d2f7e2fc82dd11ba44ec413926911d92f7606a80d30b852f66236886897ab01bc034806d1b9205cc7338ebb024e04a40394bd3a03601d25e7c61f11112f267c79214978f45fc3134bc580de01b4775848d1de52f0632182dd0d1d2efe6e3855d1ba12ef68d48626976f0b7c19682fa976b272c10e824f052100fe01f91f8976719dc9ad4837815e20da295c4c90a55086e2cf821a9397167c4e54bb18cfa26025d7c5b524bd26562cf8994808303940204bad8cf2457a5d5c0e321e52dee3398b7a8327131c0c94b458b662d125d4c60b25692e7e3059212973718fc8e8474b839643aa217c0630e9510b6217865308592e4e2ae8fe923b92e3603a800504812e2e30492c8970f181c8cf4b85859a0b2c06e4b5d8cea130c5ae4b83a3c20b748e34b818b361eba5bec33b06b60b3445e4b7b8c3e19a4160924a96f3188c2e0866a96ef43943374b6f9fbe3ef48134b6da05e409a5b5c11f1c0d16be2c185ae96c70fcc25c4b5f867e0cf406e49738cea0cf433582b512e52d7626f850896b707b42784b598b3a169c6414b55852e0a54165826896a7023404884be96a317e42fd8116969f03b40594b4b8d921a6a5a4c56f0c052d16292822d0a952d0e0e181bf02121be259fc03303224d9a59ecdbb1b7e395c6d94b3b84da0d2a59ac24f21692c7e046808f0651283e0488a0e8ebb0794192419383261d72132c2af04c92996128831294c3076c086814e9493077438f4a0f86da00ca4fec9f91cc236dc0ae8e4493f327e46de815f1ced27e60ac815b1b8527d615c82689317262c5a347118e220bba4f9c60b24b5276e4f4931f1925275e0c784ba93a717ec8f5935e939f00e403a499785ba3962088c1110c05262e5d4825117dd261e02b9044930b181494d4937815e224a497c60b222d23f602d813691ef132c9534837899a437a3f4c4c709711e5e6b7914a8f2703740518f7c8ebb11ec25d45af8b4e18a22ccc0a3059a0a4a297c47907f50e3685f866a86f70ad4335427988a60f8a13bcf851f020fc47c54275882a195212cc4cb0a1908ee12783e70b31086e2898592830f11444fe4143830e08ec13b81430c4a22f40c1819504b217ec96984d104f211bc25387770f7a086a12cc0150cfa0cec1ac835b117a06440c691ab09960c8c1578263003a009412c85b7231e195487485ef04e9096633e84cb0a060c220a1c187028608ec16c896906f609e43ae864104b22d121bdc601126e005211dc23b030d096630385ad230a096213cc7e917bd09de5e78b7325ee30420a1c8f712d2061c0a18b8d0c0e0e3411d8607002a132c163827704b314bc5cf423b8c7e29820a1c18711ee25a40a18c5d0b0a25a4303823b176e2d7c11287af0c521e4c12c423b8b0a08ec2d78b348477317400a86750c0e132c11d93050b722ec44fa892f1a4e2ebc5a584d10a062e4c41b89d6828716145d68c4f16b208940a14277a30a3d4c2f187bb0f7a23f413b421b8b0a18b20c3c21b04f217d400a84cb030e16dc84e418785b2180400a8675126e061c3cb837b26ae132c281898505de0bc4112812513a526160c386071f190dee9ab8c8b16ea327c6098c9308e20dea3cbd3570c0e2f845f78bdb174227a4289906c84f31e5c13c4953844a2a1a3cbc797002924de26f913a9213089418d483788da18740a088370922060c3b681bd11fb1d848df47418c421d023c7c5130c0e089416d878e911f11c441b4797899614aa3a0c679092e15062c586388a5719e424b893688fb19e424d915286f7144c1bd43a186860634192437b8c0e1d0213ac33b064619d41ad82af06b24b4c83f8efd0a19086e10d837b04f209d45ba8b8f125e2da213ac37b043609e44f4864113b2181c23e85130742191c3d787170a5624bc13a452b93d2190464589eb182511f664f93171905) (ReplayFast.packedGroup 6 0x11c440348ed924623b447c492b8b621542494c6510379248e0d588f8923306ac0d28e0a8e8711049204363807a0d8c2038743122b038403b49138b86115c336490f857609a2485c67716be19b2482c5eb092524064808dec915b22b448941a79bfe39440d38e609203391c0d38e5291f3386c0d28e0e91db06a475348cd919a2ca42bf8b2c91c72ca499a8aac91bb2f1c2e948cd8b0a160c59248c79baa057474648b99b9a057474148af806e026a081c103029122ae10790f8914b07240ae8072912b416416448338ab21a021b3c36708720e92416c445251120ae0f18152904f021c0428e0c8deb07fc13686f4904305646f94813809e08d411888118b661522404c6790a191ffe10882b71ff91fee02681368fef1d341d2800d801a004c7c447f586da2cda3f8c06300ca0bfa3f2c4c309be12ea3f1c2bf04991f8609291e687ff182c1ff46af8b4a181c8d085db0bb24b0a111c22320491a2628987950f322ed429f455ba4f6164a29dc41722a914d63c584f30e6a13444ff834c85ef181c17b450189463aba239c29d24590d962ce85a715ed0cce12d8014862b018435742fd8426092a103c03901fe06940738189169601d20b2c0f500d207940b24205821a14020f9c1d7215503560788445082e02c400f83f881a321bc0988853040a213430582db01a204143398f1309a219b406a81410fd5035619581050c3a01bc036806b1d2e39f469082fd09121c6c3d8858b0ab621f2068c207062a21dc4298141102e213416d82050c3a035406883070ff63b140f98f2f03da13ac70387e50a7604648f9431590a6081c0a0820500da14ec19d83091de20be478b4207840a01ac1848e8c840b214c30e813110ee034c068805f093e041433984d109b2134c336832b040a050419987e1118e372c45c860908da11cc1a288ab0fc6190c16f871b0f621c8c3b08fd51f4e048c090811b06ca0c541898189040e1a22239c13110ee4b4c45791f303e2480c2394333840a05043398131020a1344336832b10ee134c30e82db05fa1c6c38787230ec247846e5894d1c9204c4339810509a219b4416833323e6243a199c4c70656035406980d1004e0c3c34b83450306070425e8333027508163398131020a1344336832b10ee134c26c861d00be1fc43ed88090c160b6c6e587ff08da1fd496987f70c86204c0d184c70276166c410811d0252081417791a30b363dbc1bf821d0a1e14d489a8810840b190c23682db0c16187438687150e324044347876705f61a5c7d3820503120d943444821919a409a409c7ff0fe2389497c47f590ee134c40480d301a201bc03587fb068a47cc3f28e2503da396c2468e3c8fc719dc33692d3065622ac16f82fc8e5f0cac4a8453b8fe2205c29d87f68dd74acc24f453b85ba190c30586151eb21eec3878761204a1ffc10e846d25623e9c3d8859b0a760dfc287854f10211b4607387bf007248aa245ce83091a3c3a185c5a72005080e2fd85f9032a441c89d41318c3e04c444441f380de01ac790848d1d1904c610181f3115e04c426886110bee17e4185892911c63a7c10e8fcd0f761d8416d8e9f1c0e248c0938fa710560dfc89d890b0c8623142cd853b0a9e24b2185c8771256134c49441f3826221dc30885f70fc63f343dd870f0ec207cc32084d3259623cc2cd92ed043a251c907837f0a76153c4b741f390e61f8c312820300d601a4011801703e6131c09c830b02ae127c4fe430b8046005c09c862500d601a418592e1258e1ffa185c023002e04e40358069258e1f920f9c61110ee1f8c7e687bb0e4604c426885f90976060c3fa81cd03e607b4245830b10420cb434b430b840604c43f185f909a212ec0c187f5039a21dc0f881f303da122c31280d301a21b4418387e522760d143fb832d06151b4643b81310fc6184410185f909a212ec0c187f5039a07cc0f6848b05b61cbc703448b90ee17e426886111f9a1eec36887230dd61c3c302805f11e6135c413881322762374476848b0c860b7434b9025065e4454236811d02521d240ff87b10a321a12410c83322762452409c62312011fd630888771f9a1f0c3c484f68dd7441437547e38262134443b85f9114a3d4c3dd87c30f8a1c8c3c4873d117e134c46387e3065a22ac89d8f4310411f8e239913b098e22ac25d82df13b911ce7e98820861701bc0358e85091a3c52098c6111f9a11cc3dd87610262080c3f188b90c4a01ac034830b1fa91f8e3088473040604c4245872f823218940358069258d122e7e687bb0ec23f5470382db11d911ce09882030c2218940358069117e23cc16d8e070617046496341318c4a080c09883071f2e04c43088119117e4cc447941318e5e184443b862504063f343e187890f721c64183806f0c4604c43f887fb10261fd42458b5b05b6198433287e51c0e04648f987f7065a2edc78d855d1e2904c631186110c4a3f343dc876b0e321eec38783070bf601ac01180171d82371408c81310616122c81386610cca11cc46e87dd832a0c92239c2db02823ec41798e9105fe11cc22081fd17250c2e03588af06162292397c20301a2189406a806b09d6188c183848b114a3a3c0a087f089171814037806d00d601a46c18e8f1e463bcc6eb8ec70916057440987f50ab60ffa199c41d07f5080e5e7887704060cca390c2db240a381a199c6110f0d))) (q (q (ReplayFast.packedGroup 6 0x12c4443842f1b5d12c63ff8def054e021c06b8ffd041237ac00e824d018a37cc2588ff702ea37fa258cdaf03ce1f4c70184410ace37e2109c0d901ae15942e141e78ae6079c7028daf01ce37d40e280d901ae0184670902b1bd600ec3f18ffd0ffe01d42a9856f0ae237bc34e82131bf2249c87b843f1bf612c4700457381ae37c4131cdaf1bea0d2414f80e71fa237ac44a826b04da37bc108826283cf052c6d780e703ce379c0ef8c531c02110c8158deb0fa60ec63ff80871bdd079e62981c51b5e02140f38df90aaa110434341e7827a060c0f3808518a603646d78ce120ba00c41048deb076215cc3e98213087a12c46fd4c5381ae0a9c6f782111ff9221e0f28de9110e3802217c42f18a637e2217c01d1fee08446f78e05054e0af401685530882329c1d3842f19223792217c1571bd20af409e81c9085e03ac6f88dfd07aa432c1a9817a994f00b46488de5194e12340f28e00994f37942468e0100560094628c0dd089237f2115c2111bde08246f5802b004a329c2b8822b18a237e2653c031111a37e4651c48d192f199c7004c938536323c6f84c9183c20552641c7ff1bdd1f360ab86e39ffa00b40a8414b8b8e37c2005c553056e37bc1588df1057e38140318927202a171c7018567074e37e2004c0090016052a122c2450d7a4732115c22b190636ba115c1ff043a15c46fc85651c06154c06f80c9007601dc87b869b1bf6323c3718df104da08ac3e6836d1bfa10441fd4111821e0442647c0f71bf932363338e04990f055c0ae814f1bc931762468c5c990b0eec6ff4c8381ea37f263bc1cb053e1cfa493c087054a1d22151c29d054637c483b8dee83a7075c0e9892698bb05546f24c53878637fa628c6f72485059621f81651c0130ee1b08df6982b072c6f44ae19fa237aa533c0871e71297e6f7916b1bcd291e0e481c7124f249c6f24a2787ae275e2e38e02934b15742209015203a0e9400991dc92b737fc0ba8df2905b10444164165887237ec6fe809102c91aae2ab86ab102b000400588149277054c6f9816d1bfd249e8b68de68e4b1c9434b4561850e261a2afc5610abd22de31f88b69207039c80c48e798a2297c0938bb891a7131c4eb48b78c82190c61d48b39d0e373a3d9c4550f6522b63078f6c8f6744dc2b880310761106607087b280af015c3078418913f016c09c441986da1062355c2ab0d552266306830d19fd22464d689b7024e267a446c4550761221e22187d290db18341868cd28c7718341828d84802300441d143ed8c720fb431d4867934a299c0928a4690b7077c257819e9097212c42d81f103d6287242dcae103d2289a425c9bd136607b44cf483f95364c74571482580b6413240ec12725b63f3a3b7c5a10edd0b4e1d985488463223471d823110da227c06680c1110e212c42d82d3103a100c4338825111a190430287af1f76160c2be883f0a4238fc448483f92b6240c19a883e9123190430287cb0f021e2c3dd83e90c4615dc2dc85930bb63f32412c89111660b1c412485b811a22f2425c81d0c822234436889f046218143e58781110e0334060885b05a22264128884a913320741f48091011e3da42e38f0090cf46ac00a423190da0064015857d10ce08c443ac393125521b644685b3103a1904302893b0e6e25141bf8867110e21461f485a120052096048808b11a622dc41283e9013238a240ec08b00520064046881d0272392c43a481d910e2234045808d037621b440e86050c7e167444c88510f5e3eec4568c1510b522b649381271c92239a44cc08b011a06ec436881d0b3a18fc1a388ad11322142456c0cd01820b5487d4899911a181445692b1113122b64468605183a0cac9b288ad18a521b6045808d03762074321885105ba221c4368c5b8b3a315e0938fce927724ec44641a79c2a069a629cfcf05ba216a626c4cb2139312e0458029003202340df813898933f5430491449887181c7814c418b6a3dda611c5fb0bfe15d260ec5a92305305e01b8f94911b223460b857d1809305e2be8c1506aa225c2a241a98352385a60ac33b26c9008606680cb00420d123e6cdeb0a7237da3a3c7cd0e8e474a606c031005e0ba2601c5b10a9125c6290897097fb18fc2d0878a87e70fcc26e84b897f716d41658b8508ca0fcc7c24bef81de02c25f4c63f0b3a20325eec3851329279e2d2928493ab2f745e849a193aa279c09389a097cb17d4327808f01162c7c149802097c7049c50c4bdf8b0a160c5f34bdd870a2f0a5ecc5f50056023c00c808b163e46ec0104bd581d235c25e7d0730aed228e30b8e4d25d9103e2d5840f1146150a5e3c5e905dd2ed61ad830497272e141ad434f8b5a0d3a5b5c1fd169f0a741204b4ba0f601e220cc41907351eb62cf87ac966f29cc0938c9692c729ac0928a4a91b70464328860d26ba236c4b140cf8ca217cc0678b5309d51afe35f82f90e620cda3cdc5a107d21e6a4ffc32d1e9a0d2c12792dc93bb0cb44bcc6431ef11a26161868892e31ffc2bd44b186f212c4200496f8b72473a4b2d14324a525464a8857a92b309741944951857a47523aec6410f5d152e2d9854a8e0f077c3ae422981d20a6c0ff803b04da0b243838228817f0184074829b017d25361a4829f2009251e10490f8912b22547f8492d8986132c0ce49238ca60a4a025c04b169d23e602a9148900f) (ReplayFast.packedGroup 6 0x37ba0cccc851bf21fdc2ae8242801737a412385bd0012380415b8def057e381404387f7056237c4115893b1bca018c15e8df503aa1ad43a981650e7e1b6c359873101b605241a4800b03aa13ac27681f902820cda0b2c1171bce32146fc84a1096a0fbc6fd4029804600a40a480df18a1002601680091bda3ffc6fa80091bda32a46f8822b127637940eb8c851bf21234016824b00163ff2004c93b1bca002417c821f1be900260b28df1190a37e40cc8e050aba07cc49d8de503ae12343fb80fb0efe002480b421f9bd205946f88c851bf20664702855d03e6134408b8de7127637943fb80fb1be60d4c8b58def21fe021c10f80e723ae36ba10fc1d7091a087c80341f3990a37e449d8de501f60abc1598def1bea0be435e81f284032b846fa419982ca37c415a818b033237a20c5c1171bce00bc0168087011237bc0c58dfa833305946f882b512b624ec6f281d7190a37e424687f701f6401c80b815d10420be46d787d31be9059649d8de503ae32146fc80630fee08ac0b28daf1bd2080470281990d6a1d3c3718dfe833300b40438def0332243a100c22b127637940eb8c851bf212343fb800d8aba00320ccc1171bce32146fc893b1bca03ec187831f1bea0be40f9909306610596115893b1bca075c6428df9091a045c6f387f7005e00b4006855d1c0a059404380891bde37ec15d818b88a209a40cc840082cb24ec6f287f703ae32146fc848d01f610bc803400d8e9a00341d44117822e080470280230052052415a8165191e03720b2c201124e381208bc2011c0a249c6428df9127637941008e051be2059408b8ded05f237d43338e01091a08ac0e787f7010a018c0c586b50e6600bc26d84a1094609120c5c93b1bca045c6f6816505f237d41008e05190a37e421f8c9682cb37c40c581171bda32146fc893b1bca1ab46fa86c902ca36bc3778de88d9337c43568df504560804702893b1bca073c0428c851bf21fdc07d8ca3202d1ab60c5822b022e37b401686c90e961ab44438dee8d9324ec6f280230052052421b80dd1bfa03d46d790f51bd1062e11582011c0a045c6f6893b1bca073c6428df90fee03ec01780db05820aec6fa8def05f20c44653874b031610e42508245880237ea100c1171bda24ec6f281cf190a37e43fb855d08821d1c1008df104562d4417c8cbf1be908063a380db190a37e408b8ded127637940e780fb02920abc1598def1bea080418882f9048a1f3c7008dff0dd21b246fe920903151d1e6428df9022e37b42ae893b1bca03ec01180290292289c06f822b0efe03746fe8df105f211242228df51be638046fd8353214e1d1a513cc851bf2110408b8ded0aba24ec6f281cf010a018c3fb86b30d6a3fac3a78b51198637c451391dd1b5e004c00283a902823f92661c93b1bca045c6f68b511be60be46fa8353219637f25a8cc851bf2110449d8de5039e1fdc04281171bda15743ec477f990a37e449d8de501f6008c014814901be03746fe8449088a38047cc8dfa822f045c2dec02d0495045e0168fff0aa637d408b8e030aca16f2356c93b1bca021403186ac8e9724ec6f2808500c60c44356c74b1bd116f66428df91c0a110449d8de5039e021403187f701f600bc0168ca91be208ac7fe87ff0d5a1acc06d8def0d921dfc188818b094210046fd85910b79045e49d8c85030615f408b82bf048d045e5a88c230aea17f408b4cbf85660ae46f88def0456299a65ec93b1bca008c01481491f0e03dc6fa907305f237b211fc077000a08fa65ac1c91bd1205640a87d8990b32146fe46bd8d7a456a658c14919571edc6fe4ca98562091a653c6cb203a080417c823e98a705240a94a27944e37f249dc149127530ee3558b49842636ba355c6ab1bf92b868698df292b7008c014814901be0374493c44b1bf922561928268910f0c3c13447f7853200b47fe87f68ad715ac5a447f7804637b4151cdfd055638140a4844b05450916155848d0aba09123f1cc151be91f4e16080f3209d1bc615a9020800f1bc47fc874f0d320e9400380788f9b48dc6f646f3856a170a0a4c1491bf91b8e1ec83cf1c0642846fb4149829236bc355c3d51bfd1a1e1de8df882930524153ce0307a637fa0a4c1490427039c6f44149854e05246f681c5190a37e42ac87f7055237d434382131fde01ea343c1e11bd205746f24573842e09a2153c0b9054e12c6700843f190a37e2153c1491bda07140f181e51bca37d49188de8845703ac6f44213838a07840ee81e51bca45c48ff8e0083cf03a47f84149829215cc6d741498292035c3e681e7029237a407381db1bce07846fa80c501ae01d434c86a10de61c2c7fe87ff03f608246f78deb244e095c8308df083cf035c01d8ae0829315cc6f48de51b5e039c0ae82a71c0a41741048deb007601d434c86b90292079c1094149838a0774115917102910a9e6d784b1054d15ce06280d71ffa00744ad8ff68427084c70144b19bfe37a40ab80d702ba379425886e31bd912c62b984b11c0605746f283c11bf2039c0e2806103c237d415681db1bce02143a490150d0e0f3461d83a48d0f15741e08df8896312c46ff45738ade37fa258c56f02ae035c2588ded085e1b8c6f2456f888237e41dd8dfc89630aac0e28de901ce1aaa217c15d1bd10a9e2dc80c501ae3ff43ff824d041237bc6f58087054e)) (q (ReplayFast.packedGroup 6 0x25923a8c605074f11bc3e886fd0ef60e9c252474d88da449a2d7c6130b5d1d2e62080148e8f18042fc92d309663e8a28dc5110a360e22399c67716f91cc6302878a8de3082c48746ef8c4249dc8f490871da914f629e8fa68dd318543c3436b87ca0dac1f146e38b16225a364cecf0c6e3b0a35ec5a70b951ad616f896c8d671d5c31346ad89924272355d1810c4d129e237880326a6129a109c609042513d630784f48a7b4a5c29e4687844a35521fac4c50b620fd41c884328a5314a41344681828205822a6c8fd0a9916f675c8e7b02ba371a188cedf06223b9a2b7c3e911aa164a26dc609225d12c630b862888e7190c16f87b0888f182c3da86470f2a1c5c5e3853e886f05746d84435839207da103c15f040d10be31184e30b7e19a2202c867080a048409389de880b280c08f8bcc87df10d4262840108590ec6311866c87533dec1ee844507f10e9e2029012872f03648ca4331837e014c0de431580b201540e042f784a2074a153c7af0bc214f2151c38513f5098e2ca91b90625098602992d88497014c0584161823e05844e38e48848f138446941f38bde07ca122c59f05ed090e3058f78847f0cec5b2422b870a485210fc5210b120e5a109c121225d08060ef8b7083f319f41ac41d5918e3b120e9c59d26e5062e2d9854e82cb1c5c2d48646829711b41c28480829319043049368822f16d449b40bd81d6052a014c1ab1299002e32681c28013105c8a4801f259d00060048ded0002002c6498c82801b0c0c182863702f10026005800101860a8a000c0010d5600a400580f9001237e449d8de5018e045c05e8e04801324ec6f286ab088210fc6fe81f91c09000649d8de50d5636bc217893b1bca002c06f86ab1b5e018466f8ce3005237c4004834700021a6434f86a10dc21c2c6f482c90392240c2d4873f010a3862000c00b01be1aac6d78075040200040a44009801224ec6f2800d196a052600580df0d5636bc030873f0d3201ea014cc8f00150036043808514bd002649d8de50016037c3558daf1bea07546f4815d00123afc6f640098d5636bc004803b1bd6082400580c71ff9002649d8de51bea07543558daf00c2002c06f800d001205240c58fe4801b24ec6f28df5076237b417c8854801737f4005800d1bf201bc0b281d31bda0a743558daf045601840a4844700520a9c11880dd057637bc04382130e921a7487783b31bed084e014800d1bf201bc2238149054e08c406e82c10fc500a6702800d1bf205941de89d6801737fc49d8de5001a37e403781650d5636bc0a4856f1c0a00a4700843b1bfa37ec804800b1bd100a62b78e051276379435580291bf900360068201948e37a2006c009029205546fe816503a637b414e86ab1b5e08ac6f2800d0aa608047028681087e07e2100c6ab1b5e05940e98ded053a08ac3a1400d9bca05940e98ded053a1aac6d7822b00c20804702855d0882003443f8f890fb21cfc002814122c108066f28dfd02ca074c6f686ab1b5e0a9c2ac887f08e61f540fcc0291c01074e6fe81d302ca0adc6f78087057a37d415f8e05053208ac3558daf0b8e380c1de83c91bf237dc220803d182a0c520e9c06d029237f48048dfb03f2074c6fc41f99bfa01b40a4844701ba08c41de8e0283a737f4036814903a6380422480dd04620a9a0e9cdfd00da0a9c0b286ab1b5e052411880dd089638142aa82a103a61f5a0b2c1651be107ce2da899883331ffc815829482cb05941538dfc82cb05942a987cd02ca08c40a485570ab238146fc82b516ad05966f981650332034c82741998d5636bc0368ded00d6084c6f28009029237d40ea818b1d7d05960b28e0504621aac6d7814903e637b4155819920ea03746f78b4905661b9c6fa8ff90d3201ec0ab8c531bca37fc0ea82f90ade20520f9c2310d5636bc0a4907303f237e48158deb042607ca0fcc2b1046232c20f9c6ab1b5e00ec21b8009029243dc03b8dfb0d32113c3a28e0118ba0e9a0ccc2ab04621aac6d7814901b610dc61d8681195637e20b2c23102c9062e6438de882cb052405c8dfc80a301447fb414b85421d2208bc3bd1c0608c40a487b7029502f601484b0817303dc37840299bd236bc0ae8117005237c4100806f1bf210e46fd80b9017a01b46f68df301a6030c21b8ce105f243346f582d10512403c27e841308d1045e0b28149022e0ad483f4165812208c46fd8e0308721a1a014c06d005237b208bcde91b5e37c40148ded0cce36bc005815d04c500a687a86671be9002e15f82c11bda43d46fa4009805e32146fc81171bce002421b843f087207cc7004009801637b40048e01190a37e40a48dff031608ac0148dfd1be2036c27d8cbd056a0abc2758e051bde15748ad875102c9062e49d8de5196a07e40058ded031637d46428df9001238040cc800b1bda045c6f3893b1bca018c3fb802d14ce3e246f781fd063e3eb48b58deb04c209ac1a387051be106662ae8c8c831732146fc893b1bca37fc0058ded00c61fdc17c8199043e38140c587490d3a407412285591c0608fc12142458fee002c3ec8dec84870f646d7421f801637b46428df90fee15743ec81f98012380408b8de7005e02246fd81d7889e075a0ccc0091c02045c6f3802f01b6066404481f39bf6075e25a84008333002c6f6893b1bca018c3fb8749203a066470282bb1fce) (ReplayFast.packedGroup 6 0x189c3dd87610bb205dc09880248bb30464647417d804e15f4444884d11e6214c33f80c385b6046479e406f8bb2178c5de4027911201bc001806b00d2126443b813111e63f343dd870f004a05dc5d98119004d00960018677004a0d4c33684d10f0d0096001802501862224426806f02fa214c24c861710d221dc098886f0cee3f343dd87870e1e1c8c26884d3066a19b4969887310320cac42c84c70d2e060c88d417d800604a633b835c80df01bc034885310d20f8430b837f1f9a1eec3b0880481870c2464987ea804b00941e9857d00d601a406181791112213408c885311e63bfa061c0d10006017e18487da804f21348138858804b213442988890e42185c7e687bb00be1c3c0378069004e005c012886910f208d497788470d760e6c43180c307bd017e44486171f9a1eec3b0806f00d221a440b83df0db621a43ef87611112185c302800300be21bc508846d1faa3e9c42c8129023a190c0be8472902f0dfc402cfa710dd1c8630b87208fb719f41ae47bf8b4223823a9c4ef0d7a13442dc929c8cff126473f41d580d601a40ea423d893608f2206c14105b61032245c4d11f6108ae2c1822a817702cc0dd40038006034405d848b092e2222245c48b0cfe21f405d858b11111b6e2c4887c8cff122c36d88790afa220c2d286070b7619fc93c46db8176122c2c688888b5f0b6c1334519865a2cec7a6422b8c2608aa247c5bb155508ae2ce85bb0d5505f62d78518820b0b6c4f54003800621a2061c57d110d000e061848f10a6000c42e806b00d204142be817d0c1a162c2c68635001a0464163884d10fa211c43c8e491882144438988630f2a08aa35dc0af0b6a0a5a082c10509173c4c0be41058006127418240d38b462e6a061c86f091e214c00180d3018601ac03482d5060a213424e82db020a2eb4295817910c604642d384df1f9e1904439410580de01ac2458104891f02ec03580690046005c444849d02710da633a92d4827304e40bc41d98b561d4a0bec305000502ee4c4800280db16ac2888bc8800721a4646800311ae01b400188be80db000c720806b00d23d6423687bb0ec2120c08c925680073904646885d00d601a44838119000605dc0684003823a04a4093811900da01ac27680030932205c40286151eb211b43e2873d02fa13441b4848f01762f1473d40bb80ea1a7c37087db00de01ac0ec80bb087e07dc74491f10699123e07380e92091076603a869f0d3a1b840ec834d039a07da1b4c06f00d601a46dc848d1ba105f67ac87c50e7a1ee43b586150fb613b40368069091e12440be834d0696072407581f70dbe1b6c34e86bb00ea1efc66a8dc71d3e0ffc1b4919082fb01b48f88bc509f63bba001c4ed02fa205c402806b00d218547ac8e8d1baa1f1439e8003039225d60738bd303ed000e036806b00d241241a682c30656000a483cc8d251a25d47ea87690e2e39244834c9380d601a40118017026e2cf2647cfd510d1323680f851b893a125c06845198a32146a02dc05b196d321e303927e91e7185430b88f2990b2d7c90b4c838c26185c55f4c238bfe17ec300857926fe308a0bec06900d605f2635d0652565317610e88748fb31f6417885e50bd649f224acc69092926564ca914f0435235646a8a7498a74a741a24c51810602247094c1586461c7a4bcc5a712f10f3e91983cf182a48ca5e6cbcd09d530560278c14987719d45bc481388f611e401943cf879e082402782350a42204a60ac2091ff52f3633a866a879f0f441e74bc7952a0b1c57443cf978e0f3c1e5820920563ff415f8a66978f0f3c1e58f449723169c9b685ce96fb015411a4b658b5624ba5abc077104e00e40004b518c162d260938fa895c311441fd4921811e24824a5c94b0c4d29c619d8322933b267488681d294cf3d1c2e38f1094bb29740dd4a5f8072039c0af807494bb477c0d04a4d810e0a6c3a44a478ca6192c2864a27a17600f45a54a118cee0cec1ad4a07870a4b5c1154a038bf617fc2bb49fb8b4e1f2a3d6c6070f5927de0ef819e92b704944ad49eb8c2e3cf24f1c6051df5277e2688b5a93af162476a41f18f0a1cd40f884f11fb1271e290818a89e31cbc278417b860a05ea4d4c08b051d269e2ce8aaa85a70ef416948a9830a22a481349898c4a0c124b2cb91149a049c5f8496383fe07f4770495ba3ea200a4a6c94d12c6048408f8bd0929b281c4d4812713c524ee321936a926f18243058a9e924f167463649038b4a16744814915a0522aaa3abd2590da507a63ab8c5f14e207a4508490394ea2aac66388d5a5c2326a463c5fb0bea18042b948af821e324244bc61508e2134c3138989091d221e2d5930c840f071c10340bf810e02fa433c0e900f5050e29681428fab035c3ea48558cfa45720f9c4c903e50fce26183f2819f038482d40cb8196033a413c037122914ee222853a8f9f13243e7442f8cea10ba410c083104d06860ed81a08f1f16b43c748158c8248fa3fbc59f18d5177e30585de8bdb19042f647e38c0a44623ecc60925991b0e2d186c28faf182c4f547d5867a4c8a3e9c0e921ed140e2648502828b167c0a2419789d2065a3e7c67d1f21080625a8200839f01647ed4103839e040a3e6c26f115d0aee15d91128eff0f5c1e88eca8b030af4126453d8a22160429e47578eae07ac0f88a5c8eaf269c4fb4753870a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6046484901a4aa2a1a2eec617156d086610c885285a712644804219843233542c18a2b16562afc16d863f18b5086661187370c4a0b4c09a830906ca17744e98a21145a08644cf49d385b6274c4db8b05023e1f8a4e9c1271a02315a169cc230e6e087c169860509320d942ee89d30c8e1c5c976821d148e275a4e9c6410c7e034458d45dd98461cdc1b286050afa286455a8ac10c7e45142ee49018cfa143240ec1270fc718fc1c0410188da0402281c67d0a05087e10f88528ad719dc19d83b0843f330c10f87371845087e6618c230b0615f41b2821f06ca2b0450c8ab50c7e2d2210fc6170a42183c118857d1d3e3be43aa8be91f9a1f8c10e86430f761f0c39e89d711d2087c48a86230ec21e24325837f071e274c2408db90c063254534874716b6313a169c56b05a517765a88b9910390b4e2ee8aab0c7e0b4c5b38ce08bbb1774169922916ce24045298a4f251629a2529c58316ce15f455a86170eaa3a7c5fe821d193a31b45b988e901320f1c67845dd971624042c182d316ce15f42ee86171f9a1eec3b08a5317d229e2529c57d0bbe2e6424045dd94a6295431f85dc9717049c69049018b0a0b4c5b38900969318143e887671716049c5a4837f1faa08744748c1a96ef2ddc1ad4a1388be119c441872109ca30ec42c49038892112c62949019b8a461c31f925d24e2326a429caab26de2fa2169c2d30ad715ac39b8cc28ad718942c28903194e18943028dc50f5e3eec6b7916285a715f46718a13168a16cc661860f0c4614841698575120247a4429856a9427466c2c28a1299c715f46668dc3168a16cc7fe8cc30c4614846714dc3a336370a509cdbb101a0df4509849901a137166078b9d25c229426e1c585194e36fe4068dbb8c2a185c60c4ca78c7e235455541818302041c0bf4c238b0a329c5144a038c0217ec8ea8a0292330f8c1f283ad073524062fa8c228353240448c81a91d4529d6321863f15a9284e7e6880d0f7618fc3b08a13193629d44228cac9b733f343dd8761101a12048cb4bfd8c0a3f345fe87ba9b6f0b6c62b4db38cfa188c19d88bd02224b4c335890f83be243a6d8c0f125bd36be30785b10d5917762ee85de973308745cc45dd843a17745ccc37f11d112062ee85e309012e2e8d18b8b08da049c5cc4d8384a2468c2f3919c9adf2c0419a8a289aab05cc1ac4d2581ae4ba2690d28d124e4972446c88d216e19a2601c3911805249e2d3892680ab015402c81c298ff160c63f4d1b89962662689c5b3133131fe2ce85a718fd338e16991e88a9b1be42a64ce1918a2a8266fc583155133562c18b029987160c6614ccd818e036c23444e1898613842844bfd8c7e1e2c5fe85a31509328e5308ca2998b0ee41e791e899872aa451592e1160532fe09384da96b72d6c3978fd28167006c0594c3d8c8630f265ec4c7031e257a65bce8b02ba374a5bec29116fa0a4a65ac1e501b932c60b783e49793126433a8bc910b2143226ec5a70eb90fde272885887e7137425c83f317620fdc9674cab88ae235a654c5c10b7e0372653d2e1160130f631f8c3c9947041c0d34c978b3a2c9a649c63f164d323e264850c991b02bc26681be990b19f41ad4bfb8c0e3a925e4c4e50a0d06be0d784aa939709444e5468183d61a02489c9130cd52f16001866a977b0a2c5084bada1ba0d625c9c0f911052e1e7168f27080e3c725c2c021110501ce0ae81c9007a01ca5afc4e50b8619ba59fc30906b91e4e27184e5067a1e4a45cc8b91d79103630e840c96771ac411c8670941f423c14849eb94c206f24cac98101ba03c4874498983ba06f2490c33b0cee4b4c988866a842711b4109490f9eae067417392e29217215440c84e510b9044626f81109033132c40c40b581de02d2001c0031241241e0018c84839f000c0e745278006149a479c003201102e600180b891c3000c5fd48d780062e4a45fc00322512226001890a84bf000c12f488780062e12441c00316bd21f60018b3e90f3000c5074465800611923c9c0030f25118e001846290ef000c9af48578006215a439c00320e921be001917290d3000c8c446f780061bda431c00321112176001907e81bb000c06e485980063d6a019c0030065214e0018f54909b4a9472448478b4e45d240cc6750a19205e7bf81428a5f137c3f2852f0979204e892817c900b169c80947eba1b612f23edc003176202e43ed47dfa6ea0fea3c3c5b51f350d2e1a5824f058621c22eed1a30bba2032390c0030c4610bc48546db8b6a04ea344c49b101119fe19586968c7b09a448782b90cd5009626880248c5716d405782948c271a4c2d286890b9917662dc8c428b2b0fa44ca451b8006485c19f8b8506b9086e1f4838508de483c3b2875f0f323f0c10d932b09490c4e4439280847b184c31441d5898a3dfa068c4c301a105f626f916e82632e1c3d34111a5a617e4261862a81a3137c79d406b8006447c89d825d102501a631183b10cd20cac2dc83130bd21652012c6411ee5008e07b9072802f04440a74003804a000c06883010fd604c4001802501a20c0403580690046005c09b89fc81a304c40ea802501a208f43f541318a360092068c003004a19ec06881310a3618f2068c02500060c04068402780762292012c027004a47ea013c0250fd63714184802580d601a4013857d111205f443b886f0c2a) (ReplayFast.packedGroup 6 0xcd45f48a2c98c72aac2ce82190c2e300c3144485824e121419a4c5d98ba2aaa474c58911d1317e27280dc98ab077c06e49c1938626ac4e082f71361157e2ce8cba86ef157c1bb83e0822f432c25b81168d6718543594c4f8b3a325a122c5b904892d6e84f8fa105251b7622584490cdd1aa65178af901322a521abcb790c460d5c2df84b316b62222259c4e909663edc06e43578cee19a433584e709663edc5c242ad9e12068c2fc86650cc21b7479b8f4906ae06d41568ed11c72038c354493b8f8a276449d47c595922b443e28ac6988b1ffc73e4c39a46e0d6a5eec2511cb225bc61147538f0a1e9c3a94a13a35619dc5d88a1308ce117c2ab44a7900e129c58d8aef17ba2c5a403cafb160a2bac4038afc8ab7145c2dd83e90ab5085e10b863c96f319dc19e8b788bbb18542ee47a98c0a1ea22b7c517030a15ba29ecb05164e2bdc5958b11070a16ac29e4c3595aa2b4c62d8ac680db0e140364a77998229dc0f68c6497270cfc0cd4b5f8cee2e4c1ad40d78cee035c06c833f16bd1a3e289868e971b16a49034b7788ca3e125b9c59d2479299e2ce85bb184510ce8e0843294773f0c99c427984f20daa4ffcb7b0b8524fe1f488149267390c6da493184c21432469c6430c7e30fa358c6b1047219aa45cd065105619b2451c19f03ba077c336484d89d2234a123c24701b9105627f84fb082a12e221bc437073e09cc45c46138afe184a3e2c58506251ec62d385a518f91d56320864318711d3e23687f686af3d041ab8f08835306a417c8e10886f382421b8e1e8e7b115494e455791062dda2aac5550aae156479245559dd6155477b46eda0663ffc1ad421f843e2a4c28b8a90843f2a545448a8114fe2a1c3028c83043e189a2e9c0e101ce386a2c8ced31c4209c476f43578b223d220c0c1810ba60d5a2f6c0e9053a0b24384869d203a2e321c5c27d0715174e82f90b88aa3299c7a2453195f20fa458e452f956a050457d4519898614ba258c3b5085912062bf8511140d0ffe26384f4870f00bc0cd412b8b4e301a061c0c319262b02061cc7f1556086430b82db1e7a030c17041019476049c5b940c3820204ac63f80c31556185c10c86270f761c3c3e2873d0e461464573412b98fe030c55586170432189c3dd870f002a04ac63f8a2c8707023c04591b4818731fc55582db0186185c10c8f3d05c328b40938b0483b3190c258412b866a2c12061cc7f0c2e086431387bb0e1e030c4268aaa8203185c10c86270f76325463f870f193a189465340c398fe030c30b82190c4e1eec3878c9d0ba6040409581d90c82190c3768c748257169c09541d98b66185c10c86270f761c3c64e87c50e7a1d843918aab114608744ff8cd503b230d48f98ca483b311b41ff8fa68257174c08085b30c2e086431387bb0ec231fc3128aab11461d54240821d06fe15441828d8107a635f2080c5d30c2e086431387bb0ec2068c63f8c9502ae18140ec894118f631c449f846d1f4e0e1c1c185ed0c8a14c4080812b05c21ec22f6c6170432189c3dd87611faa04645558c7b0eaa17b4321874f0ddb47cc61841d98ba6185c10c86270f761d8463f81d9195a3f5408c86ed23362312376cc3d23e60df22e9cc7f1609030e63f86170432174c06191668ba731fc62a85d318be1bb4307874d8b663132376cc7f188a185c10c8c6303b2313a2e9cc7f126624c40d18617192a055c10c86270f821f0c34987890ba63114057874d189d174e27b84ef0b4e1af40e685d309ae0a843764cd588de44cc1ffc3ff06fe143c2a746b7811e022c14a42e3806e07d2170c2e305c21ada095c7610c2e18142368fd50f620b8c09547a18f4219b2661c4710c3532f626f929e997316743c54ca7899612640bd916d0379215e42b818a993b4ca455540c381862aaa64dc63f0b3e12c264acc93192a27b45559309182132566498c95138514669768a930a322b5264acc93192a2aaa64bc5a5164d325610c86170c4e1eec38789f1160a324e10c8c5d8b3a317263fc59d18ef18fc8c34c6d852a4abc14b48799d9621e408b4c5d8c7e4daa3a7c21919720c4c63a46fb8e9e1bea62dc5bb0d79314605180dc8177054c8b6902d018a02ea4c2c46d13092f063058bc0970b0cec5c2406ba08601aa40bc4cd102d1f3607087cc84b319f412c468989961a22601c63f1555148e2918c02987702146284c238c7e4672153c607054d306e0308fe4854716ac15143ed8cf20fb22adc59d0ab51e3e31f878e8ddf161c377456f8b4215ba122c63f04891d0e0758c7685570aac3a1461b8c16186a478c64311e1097e9b2825e847718ac11d883697fb08645ccc8b726d52e2e2df890696b702949084905828224144b6486986860d044344b5186861c1c1d84b49830606549518b1894a719dc523c33b1225160e26590e9021206fa10fc46d08e61eea10cc21913a6160c10f8a47118a2ada4e9c63f1581087e10c85851579086610c8585192608642c2862522c6325c3aa421993a615f42c18a470432185c52986430c7e087c55585210bbe3f3410e87bb11d2152c3b0837f002a12046194a79818a32f2529c583148e461a4e9c583165618fc4e98cde948f1674595873706c9086610c8a470e6e461c26586410c7e29d458d8195085e14ba523c583165618fc3aa8cde93a7185c2be880d1d3e317463f418182fe)) (q (ReplayFast.packedGroup 6 0x46f493685f5004e19dc19d83a125a632ac3354027899a19dc2da91bd0f0e02bc312852d22ce06fc08487f302e229240138d850a360d3c2c7402786a62382010c2e103b20ab419e833f0676008429682330302189433b835d061213340968655043e49b41a381a322da18b43dd8791004e48440528b8512060112013c35d02e6009a022c52d12d2367c296817500e60dfc1e685431a72348c6838cdd008a2292039c0c90fb610ac03983f103ae061c693858e843f19dc1ae84cd034606f488d8bff004f0d740b78347004d04b631282e10cee06041ae8309055a0cec010833f067a0ae40ec84cd0b360ba490881bf025a05bc38f821f069e118c5af434f89ce16fc69342e9855a0b840ec80a5170a107421284290b3619dc0c0835d0676008415c84cd05d206d41a784e7043e0d5c3f4434f855a0cec2cd8b9885d3189418482e10a5a06f488d816f05d2154422a83e085d3163c1d783dc83030ab433b82e103b213341a982e90caa36141a780a51f6e03cc07b8fe1079a0604908810911f90d3e19e82d085d30ab419d833f0cee0ae417081d90b36193c86e80a51f6e03cc07b921102121c7c1a7813711fa007421682e9096a12dc312849f043e0ddc693434f85c207643e282ad0676193c86e8fb7067e029490881090e3e03dc07990710b360d4c1618021067a19dc15c8181043e18b431185270f821a4c4f385b91a4e12cc25a84b112a10ab633b82b905c20764266835b055a02941c6859b05a22de410fcc8305c200541a782e1002a189410f434f869e2e9c314438da4da0e32156c2e103b2189433b83590a5a0ae4184823306b60b0c2669211037e3554625812d002a09943bf859b20be1c7c31687c10d2617342dc866f0cd612d4311858f055a3b723bfd26d0cda19ac0ef82b510ba1c7c25a8430839f1ea40e742e3a55a23f495c417182ae459c057826b068e068c0b8877f05c607d43ee85b5099a4344470c8710d76201e10590f88fe72d0c09b801d18d91f766ea87c91c5d0b8e1e683d31d9507d666d87c919dd05c60ab82e31e623b2478c8e3102e2072c0fa80371bb10b8e0ab816f02e63b4479b8e391bc6072c17147db81ba118c4c640279a3e336c6a380271a691f160978a0c85730b840ec87db04ef02bc2da81f30f261f1427d82b904ed1f6e170862502861f6c26f84e309ca3df40528b8503f2140c18447dba35619f45d887cf0e4211742ab47c5a3562ec43e7845d11110ae626680af037e077c2da91ab11c212d44388c8505722dda3c9c79305960e1a3d4c03124dd1e4e8d58855190a0344508879289bb409c9a9869680e734e46c88cdd00e6348a059c4dd01661c7a3bac5110c350b862c282e10eea1ea464d859f0c7e278c55a47a985c2326c50c477585c2167c31f8c6485c32aac560861705c23bfa080cac1020204123aac60720d51d46017819c8d870e1458245dd83b2030a270c67d09c114f63048d82894f187448244518182235a1f9c3d119890e1e8d5890a847b0e1c96741d983b204ac10c833b23361f120ecc12b043219dc1ad81d90b720b0c2ee919b0d550766095919b03b2086460586770cd6184411e83f3116e18a21f9c12b0432302c0ec8677047a19bc268866b0c4618442fd83231f46093c31387bb0eea14f4403899d16922bd211ec6770cd617e433784c709d2139c5a988d683b304ac10c8c0b13b2076411e83f306762ff21f9c5b913b2086433b862506b60b0c8d382b520be02e416880ef242e0c2418980150f510c4e12c8d5521d108f60ec812b0432302c33b862514f2131c2db91f70be62f641f9833d0cce12e4228823d06250fce33b85b723ee17d410c87dd127508f628387db216226520ecc12b0432302c36185b70eaa0cec253823d09a207641f9423d8d8604ac10c8c0b0b6e1d5433b929d1a4e08f2253c12b0432302c36185b70eaa0cec19f84cb1efa1d445d884d10c5a1eec3c887610eea129a3aac67706b619ac82f90710bde31343f9473990820f6a11ec61102560cec4ec82190eaa1ce411e475593b21d54314475181e2452426e801b14911b0e0958219181619dc2db91f70bde05f4189c015127508f65d3823c83b31d444ec8c7503b21b0c1894751916e27645518aa5153a1d4454f4c77a5ca4a723e2d36b0c861f12223c5a5088d08f611e8aa883b32a040ec8a7e98eb0b6c16e8aae8e730d3c39c862887e7276456886431b7618a2123d1ab09960fcc123431395ee0c4c5824c638b0a2a3a619c46700fa03e2606cc0d238130c604680910979260633a866921c626025e0c6430c7e30ca4afc46d17811ea645b87a8816702cc7be44dd8996257a095c4dd18c6030c63a812b0cee0ffc99d8c3098eb2d9c26e89d3186308649b544dd89ba185c10c86050c4e1eec1b2878b163719043dec63f16351d362ce8c3089bb137463180c30c1e16cc2638f9a89bb318c26e80150c2e08645b38a750c511376631860f0e9a2d9c63b82190c2e189c63a87bd0c0a2bdc26e8b1a98eb318c50980c298e306ec13f835a9863169c6184a1389be284a4c1c127130649243134c638432302e631812b13a631c43148615181531c64e9812b143208644f18c65a6de18a24f1c12713c504ae2ce812a98c7086430b86270f76030c3028c63124e3aa4314863f186619dc19d88dda2122372631cc630432185c31387bb0e1e) (ReplayFast.packedGroup 6 0x371c01e8eed013e068c1b18e21019e038420390c486c7018c778810702d241547798eed1dde027c21181b51d5e12f425189ba80c73bbc03183d31de1018e73d8eed00c63bc203cced30a720d8a031c5d31dd23bbc04f83d50776371c7758439144e3bbc1dd8eeb00c6123403c8ef28393112401e8eeb0462018c04f803f01ce0724452800f04421a642aa86c70e7e199c14c8ee701ba0cbc0ef91791d5d01e677783bb1dd610e42e98ee907aa371c01e8ef5011201e434c874506ce154c2aa86671dce3ae43a190e51dc501e66e3809f00f1174e77785bd878e3bc22b9c03f088a11a204fc09f1d71073e8d981ce813f027c15dcdc71de208161ea8eee813f01c40af8e65208e16f204ec2071d5d00fe77780f101ea38846e3809f019e3bc404e8ef701ea371c75c80f11c4203dc771843d007e39941dd8204807f1a6c35281ab007e2eac3e68ed304d60aec76f443d839a072c77986671dcd0816775869f0dc2027c04e8ef701ea371c0308eb901e2388407b8ee301be031410284390fb63bb427d866704023b9c75783492191081634c80830e863b9c3338ef3002239ec086c1692001027e07a8dc71d72031404f409d81ea371c0788e21006e3ae406f810d1de6027403a81570b7a057c82b8e64813b06847758441021a3bcc07b8ee3054203d46e3806101e238840418eb901be1a6404e873f038e3aba0d0c3bb1de1043675c81cd01e2388407a8dc7088603dc77185731dd201848ec869d21dd027e0ab85d2813b1a6c35286990ae63ba407b8ee3054203d46e3806101e2388401b80831d72037c21e87430e7e3b9c0e48e7b021a02742038eed096a08140d081a30f9a0c7c76f409d813e027413781a3231a3b7a21ec0c5018e0304220843d1dd63bb48d784b508ca3e722b9c3b31dd6110407b8ee3054203d46e3806101e2388401b80831d72037c062883723b21a7460d8a5f02ae15cc2de48379d72071c0e48eaf0de345b473d45d38b7a057c2b9d0011cc9148e3039158883f341c32a44058c1a19cc3a5434b8cf616347d7432d865a0d2a1fac58d16890e6635d86f110e10a563108638822f16cc011860f1daa24ac08b840513c218fc32a8427052a093c2ce81d30f3224dc3da439194422a7c08f89b6822f152c2fb892b0b663b545a2860f0722195408b84270596291c5aa4391804604d449585b30c1e1954470841f1096397a1afc86f00062f32117c51714cd045e32a8427052d042643b88c68047459c6468109011a2e6405781a3080609ac296890b022e18ac438822f045a283445f8879206e24ec1af852307220fd401180b907ae20dc7cf857b0df2030c0ab858d060a2cb45ec8bbf0ba637843e48e2a822f242c8b38c8d02120234057860f022e28341c883f5106e470419092930225045e8b38c8d021202345cc86bb022e0e6445f818b072200cc12e8b74822f1aec1578c8d12162e643078195022e15ca485c5f712160e4c0c54b75a06e1c7a485c90b22ce3234084808d015e28341c883f5106e2dd4949871e96eb459c6468109011a08b4485825b031a2dd2485c5f7175e17ec8b38c8d021202345cc80af0c5621c41168a0d206e21e41fa90cb12161c7a5eccddb0f9238ca5d3c0c318ce30bc1968c3e9733183c266878696ef0cac336866b09a216e427983490b9d0d2e8b38119204e1c3438790110e6a0d2c85a47d98c121f625bac5b508c602ac43c4a5788e21f5a0d9c11f1caa07ac0d948f991f2295a5b1c4971e752d2e26f84c90cea17cc2f784bb02fa19b40ee82c10abb11945ae421f889232d2009c21f17d5001e220855d000e4774009800516960e92284c0b908ae14225afc23311c635325a9c2dd05be2a5a348c60f0cee1a42314c647261618a210ac215204d2d2619d866b0de60d6a0f8c12503e21c3c3b082f10bd64c62549c60b1d5129e63cb8ae2941b08bc116803293ff019c04484390e91279e0e181bf02121fea4f1c67b06b526a60a98151018a43021f9c3f3128926762c3854a8477167c30387ad27161ed41bf821d0f3208ea309c5bb0c25265e2d89262932b19f4470498d8b3a172a4a8c21d11e1238630788e091f3049c60946958c163ea227ec8f9051a13f2209c31d0225004635c8745091a10fc0089200841f1a541074275882609d21bac375111924ee06d906887f347041fc490b85660c8a1f8c60707e1241655d81411615143607a850c91c316c47af485d85663f1a3f9c44b0cfd1fa672f8dc102b639d23eec44b21fd1ede3db857a8fb73bac21f8ef28f8b182c4cb4797858e2a3a3c8ca611ce11dfe4d582c7136519fe4ff90fe8aef13444024551a17a05da056c5b3003a08bc0568b548a4b16cc292822d0a9d150e26286da8a4f182c258451b8b7642b226ec60d0ce6310225bc98b1acd12ce32084d3100912c628b8c22885335cc3cb441d8b52167454943f18c12182c5e541b39f7a06ca1d0ca7b024e327a1c6c1830cfd0dde0938b0686af2dd40938a3c869f468c2f38bfa85d32aac1128a92857326d41c289b683af075c4d54017802e3ee40a742ad8c960d72036c60700d9087e2bf8bec83af08944d64187811e022c1494181811e26a20b8c4cb210904b6387872309b902ae26680ab24c1029601080c280e7064419440458af60f042bb40218b0a0082013c4e716c5008617081d9099a19dc01085b50f0e))) (q (q (ReplayFast.packedGroup 6 0x1c9208fc11f03590956302862884a7182c3d787d91f760dfc4aa82f4840f11f41f641b185ca2df20cdc5170f7d063e5558c030c261ed204bc38f128902561f485a1030a2dbc392902703961c4c38687150f323f0c80886d71eba12a488a81b10bce11d423b825304aa025c04a859308863fca0bec5a90fa1044608885ad044a0b1c13d860b1f1a0bd40d589cc822308942d6870281a3183c6ac40cf939625bc5324079819e01e465e85c109be19d41d8889b01a21f940ee855c81a317cc0678079197a170426f86750762226c2618b5d08ca077413a84bc819f137c33a8079076232f42e0842f113614640ee885916b901e603c84df16ba05f433f407981a21264088830700f22d7406884c30186033c1ea8b3d138905f626f84c3088a112c409407996ba0344261817d08ba01e42fc85ef082905f60c78b5d033605f4225807883372d7426f84c30bf212e47c192ce80f301e42e1817c831f03445ae84df0986063c2fc85ef0972111420a83fb09324ab20c7c07909be2602070c0e122ee2d5a0c4c94d05c2268a088c189031e137c088867509862d74509819b18ee19bc19f8b850f9e081a0cdca1316ba062408884df0986066c06287cf040e14620cdc19b0312063c33a8b8506b5066e5ae818f056a435a0c4c18f09be044433a84c301b6032406c8b5d088a117436e844b03121faa0c7c4df022219d42618363031e0f2c25c819b088a2d720cdc18f1136105c0cd418f9136137c5d88363031e0c6c19e8858882f130c5a587868337130c26f867502220d8c1e584b907f600bc0cd80c509c21c842ab43cb8bf211ec5c9866c86c7137c33a84c30fca12f463b84791ec62b8218dc675190a1b744434311870230a215dd24519010ab6229873c8533333423480d912061b7214ac5870529098e33a861f092e45f2125c7ff1fc60a42123d06506b508f687f87f30a09081e11e90da840b049c3ec41f786460c9c173892c83cf0ce41ad41d7952e29fc1128abc82d305a441241c983ae26fa0e3ce590baa358c6ae85c704c506d681689ea834b1fbc8f041a18242047c5cb418998a602cc2fc82468267012c4f341038c1e344a07fc0ff12d216945ce8c0f1832499489e92a514a103fe91080ff0b3a169446a40ff92d2185c05792110232086477f922080eb41c403a401397be004a06ad06f076a1bba067ca6110564bcc25d40bf858e2a6a05bc0bf019e02dc357809e817f20fc05f82c7019e027c544861517d20ba2067ca79017f02dc04f82cf060a35b44b4936a817b13242ee40b7813e0c1463182cf0b0a29e46b68585157a16a48c3409f859e2f1c11988e3060a3b6203fc5e5063501e626f817d0582489203ac67705a2220c1bd406798ea0bc2031c6772471014e3258bad0559011e06382b5179d010618f89f4801f003c75c403f84322ca2007ceef001e07340298eed0082399404f85bd1dd2011c01f8ef107aa0eec6e38eeb01ce01d434e89fe807f0d8c05b80411cca16f4774804700a63bb4007843b013e01d434c81a11dd608840088ef11cf60f4c01f80631dea3b8c11880b90aa9018e0298eed03b6140403c403f807e0a7c14d82a11dce3b7c77b808f2135003e7788ef300fe014c77680631dd610e403380890082399404f803f1dd23bbc22483d507a6371c77a80e70442003c11885550d3210f439f829901ba077c0f18eaf1cf606940e4406387763bba029cef11dde0eec05e8e211d72010473281ab1dde018c77480471de2027c029840307aa092c6e340bd817a105c77740bd9dde3ae477883bb00a50276250840080c73bbc77883b500c501fe1e38eee80f3010473281db013a3ae2031c4111d72014e02983d51b8d014e0298eeb0082399404f80e700c61a6434f86e100f2068c0d58e2101aa12d477980110de101e6222803f08d2027c27684fb03ee0734779406381ce01047328039013e01d2029c0411cca027c1ea8dc70072039c5e98eeb07aa371c07380411cca00e475781c7034a0f9c04f81f7078e01d41038ee90d321a7483c87450d72014c08190bb1cf6078c3ed4053807e23cc22280411cca1b2c84a80531dc621cc159831080a7010473280ff038e1b2c0c484a1007e23cc0298ef700c63e7c7754063838e021403384410179014e04f82b505823b8c77380eb20f90106778804100a6126409a40539dde014c77480631c423ae40da8eaf038e01040d184ed013e01e46e3803d12e9014e0318e211d7206d475781c700a6068c0208eef076601fc1e58dc680ff13b404f8d5101ce07dc36f86e10d3a01fc76981e71dc63bc484884fe80ff261c2108d510ac20a0c27e8ee31dbe1f6c05f406385760104778807f1cf608140d184ed013e371c75c8063086901fe7788041034613b404f803f020e05a482a8ef300fe371c75c81cd03ee018e36f869d019d010604f8eef0ba63ba40318041034604cc20184171c42010c125836380f2371a15dc0e31d71092e06780e1218904ce777857300c501060318eef007e010420b824a8083010415d407987aa3bc2020ce211dde018c2228041013e3bbc0318445007e11a4201841904d61e8a020ce21013e033c34d86a5007e3b4c23484030832010413585911dc6417c43940638ba63ba4777803f1dda018c083807f1b8e3bc41e981691dea0d8c099805300b201e471043638ba63ba401f806300fe) (ReplayFast.packedGroup 6 0x38c18091c3047204fc6668469043e1f7209fc2390c1a16dc68d40e3a03e03d411c830113c6038c8388e9b01ee464c09f84cb213e42a40e1413f81c608e42db815881c7278c07a8e770346407c180811104d60b34071813f1cf20a1c55382891b7a0564073828b05023824740809b03fe1b92144c111215239140928b00850f278c16680bb01ea407c180811104a60a1c84f80512152382474a91df21d20e142038afd05762bfa143c0f5203e0c044f182cd01c609ac73b81a31b7a039c0ac828b1c12026c353869d104d056680f8301022227f407a82390cf6183409d91f7255a422c0dc8e951c12101c1d48e98827f0b3480f8301246a04fa071c0351fee36f401d80371cf20a1c70440bb81ea08e480f83010222094c54b8abd0176056415289e301c6089c2128e79051204ea152c0f5203e0c0411c80bb15660e7c55e40e381ea407c1808253152e056473b8239017609ac0d18111068e278c74981cb084a04ec14582811c123a04071809b054a1a8c3968336884b131c2658ab9156a2aec2698fd709a90566088906522da0f2c1928aaf17062ad205dc23303ae39e40a8801b017503d680f8301238608e408882530cf6050455e8ab301ea08cc0ac80c50192235c1cfc4250f262aea0acd01f01ea48d41808111027a04fe85186f913f903d6129901f0602044409f80f50f2610d207ac25904a6407c1808111028204f407b80f101ea10dc3c98a7e827f08e480f8253060204440a08ab3157a04f4482842513c604fc07982cd03ae0e7a09fd01f07e2094c180811102822af411c8ab3120a109409f867b068e056469b884682b32acc0d1811102b240e42408ddd0dba11a2240c051215239b41c28ab4886b050409e81d7073e3adc854815909bd10962d58a971e26187c19d857d155e2a4c3a9440d982e382211cc60d0cf6407c1a583011882103411984cd0276094c0da81110902137c25a823909c2050473c8e81150e39dc80f8301022209b41388e831c12430c212843489c308cc5608aaf14fe075c1288ed6847308e413289e2896b19ec30688171601120608c89f9213e4842206d01f06021334129846d0c1219ec3068c41083a0d2c0da81110902103453a84b509be049454b8aab154e2a6430e852316a61a3a26fc2331c8a398c0a081d6881b19ec306901f06020d2c12984cd036a044440b874b154e2af442a89f909a2103225ac11918911206266830108fb427c4f342538cf6094c23e84810dfe2c32240d01f0602044457d825308fa2c442ce8aa1156e0b6c33d860d102e144c565895b1612150c4848a8888fb094c24084c9203e11f45868301026a2a840888afb024a1b6c1198a89044a398a240d01f15420c040888afb144604d4240447da03e0c0409a8a231542044457d847d090312d4585447d84a6132423e4253a03e2a84180811115f619ec5768481161a094c58844b5824a12a60f58e6084a7049431f85a10b1a18e42fb82528903407c5768aa10602044457d81250cf62c442898481161e188431c857d140d1206092848088fb16c409d447b82a2091c00d8bee834326840d08a4f024a28fa23bc24f14e10d569b2835488eb48d437c44658dee0d6a12ac21904aa2aaa22ecdbd1cfa0ee42ac8e9688a32b9c51681ed1641111615a885c888721a4191417d8c8605f221ec58d1c3910ee54282c715b110d674d815d1bb9108e8128ace8723169c30491571ef21a4c5bb431b8c421502170c59d0a350ae631f8cb88477182c12188f10c8e0b0c10e872b166a0a420e4c3910242049450b41118392046418d89bf022226d42d58607136e0ae444886fd1376131c4e1863f26f5029618d80a5137d072618d89bf022226d42d589ad136e0ae43ec4111863626fc05282e1137a19e430689ad063626fc08881c9133d044617089bd099219e43068f7f05c226f403c89bb0c8208ec4d989ad063626fc08889aa85c318344d6831b137e19cc17081c9902e13744d889ab039210d2170c23b09da212c21d843d047626cc18d89bf0c0e14d211dc31b137e08ec4cf82e1138a110c4d58543135e26ec4db84230b3e270a211c6410845110e4d6831b137e08944d792ed0e2e16b43038647087b18fc4e144358b5a23c2170c23b06360b844df40a5814a271211dc9ad063626fc4e1859f047607240a188f1136108ee18d89bf1386144c31f823b043213744e24417899613d218dc9b90636271430a8be913850c6e18d8415892e4de21ffc64121590c6e4e183ff086a008c4d584170b6226f44db8609082a18fc00a89b10f6a1e644e0906f06fe27bc18d4435933e10ec4e1863f086910ee2ce89c2886b10d44db43ff936e26d42d383ff133e270c31f8435935e108e6db89ac87ff26dc4dc89b50b4e26f430483ff138618fc40243ff882a19cc4de8423136e182426884d30dd643fc4dd832b0b720ffc4d589c3002a26c41288e590bd2308a211d3790829105e2d385a9136a008c4d54415938a04ac4d689c5136e4b844cf80230d220c3424f82cf0efe3c2a209c8311c91102630b86cc87f7056c3684109811e04221f9c3f313ad0fb630a92bc84eb036413a41ad8cfa06b21e5c10f02a10e3e290899c804f1314013436383ba104a18dc63f0a790c4e48789f6860f19f418942e58b42102213dc5a9224509d606d8902835b03142284185824e11bc0c288a90e5e)) (q (ReplayFast.packedGroup 6 0xc5c44586730c1a0214044910503da1b5c39d834d06564acc32a84af095a3aaa020c079023e0454042808302c61c5436b804082c701e419a8afe823f01e447f8115000623944779105024e1b4c3b18fd511e90456004881a822720a49768835043a1d8c23687d71f4e143c299837f031620f2054d1050db21e34040c9df256501ae30391e28083448457f40099116000c11c800900820052004c085010e0204020806b015220840048eb2815319cc30f86b0810301ac10092b316f607741a2406b808219cc30f80850112021c03586b11d6101ae02081b70ce6187c0448083010e1ac471340418112020c043806b0102010405481131c4e30ec9598b7b149200b41344113a6ea02a4040806b0c1a044c410861f09ba4acc1b183f8822702a40208081252a43fa054c041010201ac0428083010e02a40ef81e51876383494a8fc681530204020806b16e2187c3068c3b0e3e044c08a802d0c0613ac0418089010e389c06d845708a614a4054887e8083101403580830112047c0438e2704ba30ec020818d0102282208fc08126ed02a671a82491c450206306867302c501ae306867302c601ac0578081010a021c08f80a91272246c5b288c8815302140448641015243f208fc085010e24d44888b65117502a6303877b01524cfc45a40a98efa1cac3bd8607127a4cfc486408180d602140448081123a25f4468893d0e521dec87e8956810301ac0db80af07ea19cc30f80850112021c9bb863d1d6101ae33981b7015e183404080850112021c03593771d6234a4695828301520e3c43f822f1282047c88840a9810218340db867300d602bc0428089010e466c123897d102a2642035c0a30152131c0cb91f700d60a14273832706820372123c0af0c0e0214044808723364ddc69587cb24a23f0c4ae90fd12fd06de33981b70c1a0c5c32a42418e0209ea001c0030452222a11cc31711ed08a624b800083674c5487e4003800606cc44581ff045208e440082390112252415d88ee847308e44d6808911820aec45342398112021487e877d0e561de43ac87770ec644c433d860d01061354093893d0ff21f9c3a5912b0ff908a64b381ff101623244a791e10ed21c5c4f888fa83ff127400041b9810a022487e8f4b129106ce001898f12f625ac2388085011212ac552877d0e5624f456788ff0c3e2ecc969830109a2223c407411f8eb646c2001c085010607fc08f88d90006247c49e87290dae06cc421912112c106ce46c8003123e24f439387990366264c887899a836719dc3078162800719dc19d874712ee06cc4218195040644ec42683270cd61ccc00141b391b202140418961024e4afc890411f909e187c042808903720c5c0d98229023e04d446f92d30276068425784ad1c9d047e0dc881b04520214041893d0e521b5c890811f100108a618b881b010a020c0ab8239045106ce40d8317010a020c0d982390fda08a6120893d1222049c8908fc90451090604280830e521b5c890886a8473187c042808917664b4c09d8301095e12b409a8801024e393a114c301176624447ea891683ff0214041898f154a06e441d8aff024e448495f896a8373183433b8163862e47da0accf4d0f562eda0a9c4c50f0d05461888aa4827f24cc3f4412d84be1d4419340f5a0a60a5a075c2f5134d00ce019887712b1038e7838bc71ef22ba205dcb7316b2008c783409999fe1952033c60d0c3e0dd201bc453216e162c3e340058c82330a000c005203e0c040888253026a07240008a19142e28840a08fc11c8a134463540018002094c80f8301022200140e48135006e010c2548aba80871a042d78afe806f04442548aa48003407c1808111000a072409a82530cf6038c0008a97142e05048e58e4509a2054405d8152800319ec80f830104a6001407181110392000426486db006e286442287690e2e0bd44ca81d6806f16bc08840018cf6407c1808253000a038c08881c9026a47845c1875f0e32000450c8a1b02820b6c4b68e45065600da000c2530cf6407c180800501c604448f087690e2e072409a8e4904ce019c55982d901d6010c000809914fe187c03c833b1f464b4c538823f03be06b41af40eba03e0c0433d815108f6328a071c111039204d4510852f1c8a05440a9882b0177328c283801b018a13240584043a13e27f201bd16d07960c92002d3790472407c180811104a6001454e803720ca45b41e58325158e2e0c57540378176407c11c800504a603d418083471cee466c01b826b153a0b6c43088650c3a0444575846d024a1f84360871b0eda1e9c0b1896d05fe124424980e703960aa421f87050e9220cc4d285cc806f2bcc54e8233150a089473c40058472407c18081110cf6001484b8153036a26a412380d90996464c7668ddd02be39ba002c0bb01ea068c80f83010222094c1a38e7701c60cac1a98e8301d604fc0028e7903fe427c4fe8dbd02b206e41428e810dea08a435a812d0e3500161a3901f060203d41a98e771d0603ac002826b03463f8c8518e7d1b7a056414e828d081900161358e830346031c0518e0903fe39e47e88e7d053a3e541648005008600dc3848e951b7a40741e8824108ba3a820ffce091d0608748068c45051d04fe07a901f01c60d4c74181a3068e08cc74d8e79027e03c47049005201a0a6c73e87ff1d0104fe07a901f1d36) (ReplayFast.packedGroup 6 0x8403780d10b66029c0959041052e109c10040a7821201bc010822d0b66061c08a808301a2009c4fa82930456220c05384ce845701bc01085b3022a020c084824b012a009c156822b116e086410e8c830c5a1eec387812d04323174976894b12c904b610c862d0f761c3c0964109804201bc116821d022a16cc1258187067e0cf404a8083004e1a444fa859901ba0ab411582190c5a320c12a894b02122a9212ac7c10d26086461a422b8b7e4a6208ac67706b619dc10c862d0f821a4c04a82c30cd616e42e84097885a0f9c08a4095804201bc0418097043218b43dd870f012904b6075936a812b17dc311809505860874137822b1556409456a41158c4e1eec387811307da2fa453640978cee0d6c013802100de17dc3118095043a020c10c862d0f761f043878693012e1a4408982190212409461a4109954209c4374409784323174010806f0bee025c33182190c5a1eec38780830c46025410e8113004e199419f833d02c616cc14985450c22034408a902508c640f420d888308b20e7444b826514b1025e010806f0bee188c04a8083004e1f547fa4083804201bc04185fb0bee188c538809504fa284204ac625025604b42a54083804201bc19d86770b66009c9698921010634940ef85ff12260c9c04a8097021101be01081d904aa265c010852103b21a44144806e84ab0874144821900420764348867704a90a2601081d90d220a2433b833b0cd64b4c3078027062622f2144c611054a20342fb802105122d9c10e8996854b009c58d4287991a31040ef85ef0cd906b633684570cd504061b7843281ff10bc5bc833b0ad64d940d68c5e810f221c166808680430084013837d04324dac07f919a810f139444440278bba0a1c0108087004e36ec08084e909ce19dc26285b5054a46f493688871f9a1eec38782bb043a410414b80a711062f1215dd0251d3e2fd2152cdbb174a190c07f880c851b220c3354027810e04042ee8677098a1e1c61885f30bde009c25d866d253a220c166903d07324932080c28712d200840438c3d1b7d021e19d8677010e19ac2dc8287004236ec0ec8a11058603fc10c86aa80df0864037936b1d5a269c970828d0202296c2d18a32851b2aac2d18a3082030b7408085a3145904060808a37146a261451c425584aa01be321863f17822454037425584aa0a264d38e9f0abd095640686050bb6184430a861726de09545f9819716990a1e09584c50c1e19dc84c42858c32257a138caa109a62a8a137caa9204a2b4a117c60b045d050630e81410e321dac4b68c69092109a626991e483e327b46008c2703e23042133cfcf0bd6136a132c98317d2322204acbaf0255000e001809484c7000c1c4425f8006306a129c0030d1509260018684848f000c3824241967a05dc4e2423994ba2cf211bc4e306bd081e335866f10b649b2100c52513e907760ff858e8373187c2728505060618dc10341b78ed61c6430e8141092a129a0d7c00113c901fe322807e832f168c16e8bdc82c7058c06181af154604ac3488196835f008458b416382c62c720cbca2525c22bf20b1caa302c6065c0ab83470ce6187c57e81f104c62c520cbc673032e3c4c9bc831b0afa2bf458b8ab91632169416d868715161ef40368c5715de1374512416382c62b7c0d2c001032f1274088416382c6125c0008ade82c7187c0b18c5915fe32845c18c21159e18740a092d309a206920b1cb0915fa47845c187610f0a2b7c566861f11d64b4a094c12904e209cc6af41299a7609bc69e40aba1b204d2028c2370df1013670e811102c604a416680511fee01348b180ab07aa39ac092819722ce0722055ce6902220494055819783b22c1a055c5b5015607220b1cf3107aa3cb2028c2cd1f4201448f641538c46160433b8623187104b64cb858e823f190430587d10ef640fc0c1832515ad02a65618aad165e28bc40e8b06810f17bc0548086822b252c3a685de8227108c55240a982a60762043c5ef0cee021c0ec81130c2208644b488dc810f187c783808715862ab4597860b0c7e451a043c6230c3e2cb404380a90b762cba054c5fb0646093c30f8623165a3c1c5568527165d021e33b835b0c3e234c2f7867711c6044c57c8623165a01e483886f30cde1344043848f0c1602a2043d0710de6099446980870c1612da089c4c5213102a64028b2281130ddc55640879646201457c4085932e04aa041d2d30e0e2482020c44918a900260cf819d003604b2001c0030012185c30a88f48013000c7e687bb110a18fc2ce873100070024001885e801300244248083010e010412086d480830454042808310d644844274009815201040048003010a02240418113119222c44118aa5117611bc0f681ae8227044c05480410006047c4a78aff124a06e43b99104823f0214041912125821b4c47d8fbb0669044e3058041001202140448839105e190487e87770ef63eec08987d08153021404480a90da61b3c7dd8fc3023e010400488391192253c0938e4911f502a60208009010a020c0548839119244844a740a98012206c04280890152047e87e84ab08e22522054c86b1f86190418b888b0c1a0214041860922421ab44fd88b4808301044458009000601e441188b1154a44140f686d70e7644740544041800602140418115023e01044929121024e1d5a020c1150082)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c2f78649110622243358d8903c6077c3d98d231a5a356c0e882a90d7d06a62f786490de60a32023c60f0be217bc306905f20e20b44075804711990676307860d018a032407b82cd02e205de4718d44813f055c307860d0c9e24ec08280f301ee03bc0bb844d06e6100c1f7837f076a027c0ce826b19ba1064679419d8c1a183c04f8b7322c62c1c135820503e905de328860f0c1a193c21887b10ca2193c218860d0c1e027c1358da322c62c1c0bb8cd91b3233ac20382050f9105de3068af8820b24ec81b85ef0c92041406e41718c1e46cc443823282a7055c307815f02ba33d423a8d0c81cb039468b412d9996057467b412b8ca21924327815f02ba02648008d16823f1834182860f046634fc01088e2822b183c306818919e902e62f885ef01721eda084c5ef0c920416159837a81d7183c3068b5e81cb334c0ae8d3081c7183446640d785722aaa069c3951ef103460db84890281030e60e926b171902f612785bb096102ce0778306815b145c142409781ca09cc164406f812a025c0378aab03fe278456080ad25f229b2056c3350e2a1d9c24180ad08da282a056c0431621025e0378aab14d2025c5028c890086304204bc02103fe327a037cb0500de02560108b2e80df28b45558127012a15f478986731556003c037849d0e2a07a409a81f10ece33e41c08537090d02562d28aab0042025c339860d0c0e025438987171f761e5432382a70c8217841c281630a7e0ba40ea8af6812b2aac0378085824e28b2037caab1c922b02009caa5216a2b3a007c6230c3e008404a88cd0c3e008404a86230b1e02140078079015a004c30f80210c462cb404a806f13b618442fd80b3138a030c0928cb3195e02f415181f318e502ce00786230026035c30f8021012a02b4596806f00f24d5c4ed80850bf6140c068846708be02cc538887314210346068800f0026140c24c862301ae187c01080ad010a19d416981710a1609e406986530cca198485b90e703ee081c0fc81531f0605ac5618a2f0352049c46140d1801e004c28184990c46035c30f8021012a02b4596806f00f24d5c4ed80850cea034405983db02e20dfc5178485158502ce2a28b2d0cea01e4233845f10b2220c561861b0e1a0cd405982cb06b502ce0598a2e81a7126433a86230a1609e433284e300fa21cc1ad40d1801e004c28184990c46035c010809500f217ec58f8fa314e22844157838710b21ce40ce40c380f200849ab89c523c22e0c3b2875f0f32186c5608bf908ee074a05ecc1f196632bc3c78b7e815b187c053c0211559004e0108095001e01e430f935713b6188c596867513e618442f780a717d62f845558bb9091e004c5c68b471ec227542ca8bc2814f00845b98b2d00de01e49ab80a7173e30b2053c02116e62cb403c9357014e0b6c8a840a78afe01e40109357158216ec3aa87a71319025604a8daf001d025604a800f00f2187c9ab80850cea2d640538ac115562e3c16d841718ae29ea053c61f001e01e44ed8623165a27cc3088aad0a2e01e49ab80ad00f230940538c08812b187c556800f00f2187c9ab8623165a27cc04a8ac1184a029c6d78c08814f16ec0cd878113f5025616d861f0c462cb4007807913b627cc0698b2e810b187c032cb0700430084061400f80ca003c061406f8a22145c66340658c3e2ab430f8b2300de187c3118b2d13e6021404a8065162638dc2368cbf145e029c56b87cb050a145c59740a78c3e38dc58985fb061e080c58e84d3014e0c145e382cf023e199478640a7861e187c71b8b130bf60cec08f406580ca16cc04a808500de187c3118b2d13e617dc589846d014d02b616d879f0f3a14c443d40a796b21ebc8d1878b1f760dfc3d3854f0a9208742be92ed185e316c604409580de190432185e50129025e6178cb307424be204ac61f16262c7456b8203145e049c2e24085810a187c31f8b2e810b01bc032861f0c462cb44f9808516263c1c2368cbf145e005434880e30f962e9c28b861b1585021603280230c3e020e597859d015101be30f8b0680cb019430f8b2880cb187c56182db0b4a187c3118b2d13e62c4c583846d17362cba013c5a709e50086010806f01a202f4007c09701060084037821d025602b420185b30d6e009c04a86770c1e14b41f9808510ea0e4c2fe88bf07b20f1417e821701f6258c82082cb12260d4c0078f211e3e01941b0804904c5025e4298219010618b43dd870f204a3a7c5574027814e045419e8105206a0d4c0418027012e046411c8a5d02ee044204bc0a7020a086431687bb0e1e087416180eb245d009e010806f01a2009c2678115014e19dc08282190106087404a88a3116e0cf481a8353067e1cdc1c981630a8a320c096846311da025a082c02100de020c0138109138e320c0b188b7043218b43dd876104020464401936b134e232c0828bf0840300840378219022a025404180a7067e16cc35b888704ea0ab4013812b021218941ee862d0f861e243dc87191256271c1a98c83093e058c1958551027a0804268822b154211c4359422b88122fa42778c2684030084312806f0b66020c053809502561a44084811506a60cfc35b888704ea0ab41ee849f1256154409e82190c5a1ee438c87c10d261eec38782c306564a742dc85cd134e16742048a5516da2fda084c021072604aa053c1150106) (ReplayFast.packedGroup 6 0xac024c5530032369c66d8d751b2a0f2401d80e91b1a01dc1b086990e8a3fe41d284411b5215946ab81fd23b500ae1de8da6802300640158d7919ba001c0748d89002200a430786490c1a34e41ad80770d421c2c805826b016d011e00c8d791b120d2414f85f5244e402c04b8d6504d633cc15b8f6b01e20104192402b8c1e18342c740298056335c0248cce80230ecc1e480071a9a36246cb8cdd007600646bc829f0ca2183c324864f1a72072c00884391b3a015c1b6841119e6422c014841e8023337400c8d7901d203ac12f400781060064307864f0192011c04f809902320044003857d0be217bc0478579077605e204cc0070c1e18344668007003202641dd8d75000e02641dd8cdb0022001c04c83bb013634142a981570c1e219c34c8ff90156201c6b040ab8dce355a04dc0190c1e15c44a38d090b8e33f204cc57d01710046003857d0be217bc00880ab011f00f400340518ab22cb201ec60f01c5004602380190c1e18341dd8cdb1aea363407490ef0d421c2c0088d05128e01446ab826b053a47f416440118c1e18340c480111a3e056c08840118ca206d2003c007077a0eec6d34007808e1944324864f0132023c1f08d911b2e00f41b08011083e001c691816d0135032610487ff16fa08ca04dc60d004234e40af89c4802300646bc80e90c1e251c0b98051026a356c37c826b034643b407d869b0d061a946b2809b050633ca003cd970172001c9198d5a800f056c00c8d7901d2273c34c80111b561ae407e8007028e36b43338d88817317c42f780aba606421c2bc408f808e183c30683d30b1e023c1848047015604f40bc40ab8c1e48d411991b3003219442f885ef0c921834327894721f2488c2bd80f5041621c422580f108d2459437b8bb4811f183430780470b1e154c119826b246a46cc00c86510be217bc324864f015611d44a390f92446023c0ab857b1a2203d410588711a2a342c22585ed01e211a48b283490dee3462055c60d0c1e011c91a83d300321924055830d1a3e05341ad40ab808e0f4c0bc809f8c1e48d400c86490c1a0c14648835a813333741e98cda811f183c0b384748107017400c860f0c9e08cc3d490f10736108407a4047843a011c6c283d31afd011e00c8d6b0b92183430791631992011a026cb29160e0e1457c40478c1a0864022cc99158500c66d183d51b4d00ae01e803b1a8100660188019011e00ac04591bb234d00c601880450afa0084307860d0c9e2c1c5568b2916262cbc041846d13921fdc54a8af9015e0662022c045009a011c018860f03b9011602680310be217bc022809901e60f145c5857a813302640228d7a81330134324804506b200c4023860f0be217bc30680f707a6493c84d817e808b01140238651179200c404c83bd013d0266018809920be09ac06c80c5009a0d4c2a9804702ae02ac05c80c908d20f4c2018cdb1b1a34d46ca841901ce088467784390a76366a064c64907ba35540b68d3319b2354c6c38d031a3a0be41fd40b9879a0f246cf40ab80620f5c1ec8d9e813300840558099036d02ae02280b90062027e1e08d9e8133013430785f10bde18342bd809911c60b3465440998be217bc2bd85b9006215f416185a502621732022c04d008e00c430785f10bde183415882b503ba01149278d9e809b0134158860d0c1e193c05b908d0331013602690cb0c1a0c146bd404d856a17bc2f89037008e00c4307860d0b1e15ec02283c5060a42e2023c651009a11f430683090222011c08a404d826a1944324860d0c9e01341848098809b183c3068188808f334c69886510c92193c072815f03b6026408380aa8063011c0e880310211011e01880c9206e18344e2809f0c92011c084804d06b2078407241098c1a0c22064c60d0062271404f860f0192238c08482d50612013408acd310256334a064c1090c1a00c44e2809f0ca2183c06e80c9206a48d485186f91686053c08a894d0259032601886510c1e19243068d4d1a8e233424f83af0a124c0a04fc60d0c1e031406480f3013e0b340b88021138a238c6978ccf02a6057c8008cfa81d71944324864f19ba34e46d3815f02ba107c0b48d22813f03cc06281110c1a0c34698886d02be039480088988063027c010803101de0674075410582ae1944324864f19ba34e46798d850f9205cc0d5841e81d7183c2f885ef0c1a193c31d811f0332021e2bc88cc80630414010809f0be217bc324808701d6365c1358185110e06a42a985790dda1ffc01881fb1aca220c33684e91b12077c2008d2d1b3a095c37d8366830b008407582cb013e061412685bf2605061601080eb0596027c2f885ef0c9215e40d68a4704ea368a043c09f0c1e183446693030b7e027c306860f119a17bc2f88579020a00840239163160e19442fa8649110e40ac3ff9033120e021c4418b510cda13a400e816315ae077c0c281c51252446c315816f232624620e8c2191b0906de306860f1651027e04f82191b4e0eec6d1409f813e194430785f50c9218345b9819d008e0b2c0e880dd036e0b4c24c8507077e078c38381790232369c8b191ad15ad07462f782ac836f027c0ce80470596194430785ef0bea192430680dd03520eb40db9163160e241c441888916a2077c2748ad702c606140e28287037a0cc488d9193073632c20e2c60d145d06de06e8157038a)) (q (ReplayFast.packedGroup 6 0x407c7898819191e0c6c04c888d011d0266789901f005e3e0c04f4067805a111424b800105a900b601680990c3e0a3c0338b6300f2139411b4067805a026433c84970a1a119c07c802d892e3c4c80f80010136194c1488181015606e401680b109c61412016c4970002407c0c0809b1e2602ac0dc865309920a4426590e70e8201e406380b700ce02e49478155005a043c44a40b98302026c26484cb21ce125c3a08001203e3c4c05580b70019019e789901f0002019c00640b78a0a000480f81b91e26439c7c190b7011d019e000901f03723c4c33c88af00ce023a058c0dd10de0d42055c4cb0992439c30f80f104c213e491290ff2136003204dc4970e8219e40c08f3b09c6139404d80c7015601e430f835f0c56105c2688f130afa024c1f8919b02c619040588471016e02e457a85bb15ed02e63208f7511021b0c59340b787fe058a058cb0f161a2bb40368afa8157060479d84e509c6026c06386790a5624c42728f13203e000487380b10036027e0aa800c8137037407888088133194c14b409783ca01e40cf834121c1023e2c6800107ba21040aa889f0019022603c8162800f001c0804087800e3032041c007041d005e003801680fb001c0e7407b800e47da03bc007189901860038a0280b3001c6d94057800e346a028c0070e950126003909c8083001c455403f800e310201ec007133100ee00390ae8073001c7cd4035800e1952018c953160100ae26281628053482c129401d80020c0a00cc3e307ca0dac1d5839a800f00a4003803d005200746d480191aea171c6d34029803a001c307860d005200c498183d5005500c61ec800680530f0c003401d800e183c327801d0076013c11990f104162d6c0ba803d005200c40034029800e193c00e803b0c1e08cc02790f104162d6c0ba83cf004215f401483bf007100a62be8007003a193c01d860f0466013c878820b16b605bc1e780210be217bc30688cd160e458c2bc8455077200d401f9167038a049c0144035806a0064327860f0076001c119804f21e203d4328842b0082439a01ac007003a193c01d860f0466013c878820b16b605bc01a40418076001c027801d21e2082c327860f04662d6c0b78651037a006407a80ed246a46cc2fa85f30972010406e82c118290106003801d0c9e00ec3078233009e43c41058b5b02de19442f78649131219b201fc00700760f3c2f785f1089a15e201dc021003a001c00c860f0c1a193c01d817507aa427c14b8176807700ec0038da7007b0f5c6cf403b80420064307860d0c9e15f401d8d4700720104471403b800e0efc6cf40399aae369c2f885ef0c1a36542bc80508053001c0ba8028806b001c03e801d02d605d400c86490c1a05ec5f28464805305bc682401d800e35fc1ea8d7a802311542b140078052001c00c803d0aa600fc0088cd11abe353c5ea86e71ff21a6400c860f0ada01dc03d8d3d006a00e40ab9235026e33f2008c03f007a154c01480070032183c327803b046648d41358b7d003a07ec0088bd51aa60a745a7901d1ff21c2434c82c9068e01dc03d803902ae04dc44c403f807e412c003820b21e2016401a860f046609ac66c860d19d6340c07080478042022201fc007003235c401dc00719b200a40038d53007a00fc01d855316d63fe434c90ec807f001c6a2403d800e183c306803c8053001c307860d005200f62c7802b919a368a014c00719b200a4024802b007a001c01f80470c1a183c05b83470466154c6d28d931a8a0a8401d90ed0d321a843a2870b06ce025c6cc805719d500fe02480290aa6001c6d18565007e364a024c029000e159c6d1402b800e33640038d930052001c01580478aca368a015c03d0aa6001c015803f80322f543068da51b1611041108157061235ea015c0190c9e00ac14b80571a8a366401d87d2807b006401e4029803200a401ec0071ae100a62be8553000e00442e38da50ae2364c1ef802900570174456402980322f54307860d0c9e351401d90f71b32015c675829704e6318c471401199b2001e00380291a8e00440158d8d0a72183c306803e805700a44168d9b0052336c00c8d75000e351c01d83b31b2a1f4c2a9802a8053001c00c864f077600a401e80418ffe0a4201ec3bb00521ffc020844b007a0eec0088231000e006430785ef0c921834010866d016e238c1a388831a7a333c6a18d2f1a76352c06f80f1053601840e6843f048e00640948ce919ca09b46734041877600442be860f0be217bc3068040807b0eec008857d0c1e17c42f7860d007a01062ba88cc807b0eec01480110462001c00c860f0bea1924306864f0cce0afc1ad80b7052e0a44078821100822252015c03d002100a6008857d0c1e17c42f7860d010d004601583d319ba001c1e38029003235e46a690ed0d321d1407483bb1b2e0044306804709f6199c24f80cb1b5a0aac6ad82bd043e03c4082827319e5011e1dd83d31b2e0f1c6c883610ca21924306864f1b5610fc1d1848d1a460784086841f008e0b0401088db10b2127c0b68d84808f17bc32486688057001c307860d1b4e351c1de80490b1d0046015801107a63372008c02b0022154c00c85f10bde020c1dd83c707a615e46cb8d911af20d84074856d0d321a843a2870b074a0d9c21f8d9d1b5602440238d38810700ac00383d31a9900ae0038d470022) (ReplayFast.packedGroup 6 0x19c426887af1eea03ec52b80f480b7008c09c80950b3e144c020824f0b72181c6114041804604e404a85130b3e0c9c191818302ce17ec020887100b6192c0d8405b8cda19ac26885b90f36052407e4041864617ec19381670306008c09c80950a26010432585b50cda19ac26885b90f3602da020c077064617ec300832702ce0634039802300b60c148468a0f23ae010400587a1026d016e06d82b50ad219c201cc3e90c1618fc3ae87d10f963eec3bd87810b263da42f385e9049e3d741778183043a0c9c81d8a0e804716cc011803902a6003c0a692d2808b16e430584b10129008e18280450b66029c04a802312760a44127805b045e04aa02dc5b313ad008e02285b30046017c14b40238b66016c0a680450182008c0ba808d00ee028c23480dd031a0604793405f8b66011402d814d0182283c12e802302ea023403b80a7012a017c1619193018e05141958325019a06442fb8856828b182c31f91a5028903362d9867113ae1bca063c25d008a016c0a6808d0bfe0b9c42b40c180ee031c19983410522110c15a85fb0ce1011610e80950c7e029c02f8044811b16cc04680c1019a061c96882d4829b05341bf80a70c160254011805f02aa1bf407e41558c7e21420a6c14d0cee0cec508800f26ca06b402988870de605544e3414d812a06141f4863f00be05fc049840b0eb205320bfc1850046015c2d98077060a2e1c1cb817e80b7029c04a802300be059c0a984f500b605a40b5865f0cb6195c9b28327064a093c12d860105b217fc06e816f01460f9c22687f5038225c40c581190256087417985171401016e0a9816702f201740b180910bfa0de402d4185804602da02dc5b30066283402d854e82f3059c0a9817082ab0ce40ef81e707160c9a052c3e9016d014e007866a8037006c02980a501df011c07440a589360002029c067003708a400d8855093202940328125014d006e0028119003613ec26582d30cfa0464874805301de2cfa029c0530095015e227817480a700b42718b84809700b433e835b05a2015c0078972803743a412c84cb000206f40ef802d08c2012c8a4801b02aa27f40bc80a4806b0d7401a80ef0516014a0c0cf2b09463ad20b0c1eb02c105fe224856882f702244758aa482ef1284267417589420ff20b1c4bb02c505c625e816282df12fc0b1416d8982058a0b5c4e902c505a6273816282cf06540b1415b88f2058a0a9c4c702c503fe261816280b303fc02c4151800a1012098c251038d009e0f68026804304c40108aa4829f0e0407d414d93e61ed2043c61f010e1f7a0a3c197013d05167bc80f280e70b9c039414395fe2b6c1b880828033246400c413d870a0192017c139005e0512010c021166d04e60108b28808b0084022413780420902054c021015104c60108150825b008447c412b80422cb2094c0210d510486010898a823f00841ab411580422f1a087c02111cd043601089e88217008445041098042322a083c021183d04160108c36820700845ed41018042318207ec02118dd03ee0108c0881f300845b440f780422f0a07ac02118e503ce0108c4681db008463c40eb8042250a074c021145d039e0108a6281cb008453940e3804228f2070c0211771037e0108ba081b300845e840cb8042304a064c021164503160108b88817700845b040b980422b5a05bc02115f102c60108b7e8157008458940a180422d1a04fc0211529026e0108a4a81330084574409780422b0a047c02114dd020e0108a6a80fb00840a186ff165101ee05082d680f32ef40df405f804202ea02ec19302c5013e18a820c809b04bc43c403d899a06440ca82e2807701ec0b140378972058a016c4cb020600b401b909f0b061fec8744037806e08a4016805e806f132c01e828b045209dc0168791006e43a42c188fd022200bc4594037805a08a4184402f83b20132016c4990f25007e19d8326803b04843628844802347cc0b1400d8c161f2a004cba9118a29dc4234005892e407c7898005035e002400083c903720f44344852b011d002600283b71e25001680f801d00123c4c80f80010c3e19e418d8005077a06e4344888d005e007c0aa8138800b19e418d800d00023c4c2c680090afa01e40b183dd08c200442dc8fc7065619041f8802d08b629f453f8a8f15222a145448511000a27ea016c83f15622b8c54d89d115c900464ec8f130afa058c1f883fe80133c4c1eb800d00020b3c80f8001060619e464788090996141403c801109c60034025901f000206e430f816f1866069c1af8097001100460068011082a4862008cedb001a1054119400d8cf200b424b8001203e3c4c008800d011602ac01d400d805a125c80f8f1300ba48d401b90ff1f8e079403c80112366013c0aa83f706823df400092230019017601b801121fe13e433c84f4806f004433c803709f213d401692350f5201e430f805d021601f202ec02d092e407c789803709ca48d40aa804f0002003201bc4971e260044225804f005a407c000861f0cf248945bd850721a6194c07a8383006e43e423390c7001900de24b8679052a08f2008c05d092e00b478984150f5200dc00890fe80cf072444840378cf200da02ec497009e0f74016805d092e3c4c2a3823500f2187c041404f805a01e430f804f0106105411a402d892e00b403380f701e60b34062861f0cf2))) (q (q (ReplayFast.packedGroup 6 0x21ec03b81388013001c05380410c8627cc3e587af0ec63eec0098adb204a087456e814b1f4e04e41bf80088027001c05382dd0082190c00980ef1f9d004e00180070082190c4f987d10f1223ac02080130006001c05382dd0c8627cc3e590110f6a1a4c3ac800f1f9e046400c81830d2e0cac33885b90b9e0d24423401982e20f9c00c400991d20254056812a8007000c0648095001204e45d48007016e02241f4864313f6310c7e185b900f5002633a80070082105c00480f700e646b2004c675082e022400380950082002409589f3014e14842d986430f6a25443ac854f001b0dfc172400981120fa40038643008216ec43d8799113a1ed404d85d70add000e00180c9000e0254020800d001203e444e91ad0eb2046404483e90c16043408f876f030600660dd80932255002600680890cea025400382510c16190c020889d152624bc3e286470e021e6439a832b0e2e00247b4859701d603cc1f5832f04f647bc111868c801b0384044809501ee0fa4003830f0242028433a864313e6450460e832b0011000e00180c8801316e42dd805b0cd5000e04a8003012a029c00382510036022481382150e260cac3cc82f702560da42dc8f69016d000e00d8089000e010405080f90216015c81383e90e261c3400187991f86038c2c984cb0bce129425584d1030600ca003c007017202dc0208009142241c400680b5014e04a404b80550c8202248c98cec801b2ecc184833b06aa284433b800b003e00b400c90e500a5002600480410042002c00f864b012a02241f4863f014e0264055860b001a3de42388f750f020cac268887b076204aa010c2cf001201041828d6d1ad2191c38b80a7009a025a00cc33b0c462de402c807521ae02ca004c2c314220452003c0b9012a0104053860b001228441658019000e04ac52985fb017a29c2003c0a7000e2ecc50882cd06760d5431f80410c46017c031914d0b7232a43cc81df02d60c9c1278f6900e5006604a80a70c1618fc02087d107021d9c0658fd5020d002600380a70c16010404a863f0032191c38b87d10ece011400483e7004200947ea8381020d008600380a70c1618fc3da8799008e04b4185887b010632641bf8385025608744748138801318fc00380890042029c30586470e2e1f443c48767001e009c023810f025a020c0258c99043a002401b803902d9002605382db000e020c31f860b0fa21d9c2358b9b011e04ac0a58fa700120dfc4e340398ca619341c8866d05860c7c1484027814e00947ea8e49020d009672480ca8033029c00380950c7e009400c83e90089006600380a70c16010431f87b50f3205dc00c813909ea011401385b90cba164c7b485e7049e4c1c3b740278c7e001c053860b004e13443da8799001e19c41958341028606cc0c180391ed2066c127812b06521624030403980720dfc37e40398b6625142dd812a804f18fc3e8877b219e008456d80270105009600380a70c16025431f8041007216cc09c804507d20092022c04100e6053a012c5d90cea003c334810d004900e604a8041009201141f480a70c1618fc3e8877b00f616e401c407b8cea003c334810d2705011602280fa80ef23a4095404589920112039c0fd024e039a02fc6770cd216fc4444057811216e402b801b00be04ac94f836909a20cac04a83e905ba085417882510e1a28ec05840578112100c2dc86750c160c3c04a83e90b7604ac311929f06d21ac402b832b059e04544bc8f0104a202ea02fc5bb0129016e311812a808b029c07f80410c82011402ac9f30c8e1c5c026c0ef1c91012e47580e4808b004c26680418b4e02da009c0650996054c02089f30026032432083a68083133405b40138996054c266801301da134c07a40138b4e1934268800f0cda0cac4f984cb02a61904329800b002601042698101159e08ec552404182a61904329800b0206041411d8adc8027190432387170f96404402084d30202004c08980c504da3de2020c10315ba02c41638242807b060c89c816680670cc426581bf22922ec2017c64b000e01f2016c67d06b60c1c03d804a804711c4134401f800e0052005c00700ee0052003c00b06760d0400f85b5015e133401f86590046059c18f831d10e2001c49d90cb013a224a011cc8d003f002c01683430682008c04a801f02ce054c0b481bf01163142016c0950046007c0b3815302c605e402e815b01220cc4019401f8272006605b83e90c7e181c09e830a8017002c5d983090cee00fc5d98a11059a02540169365004600f44438469031a007c0298c710b7242a40b9812f003215f4127802e807b003c0d6400b804604e404a859f0082093c12d825d00aa0a0413f800b008a00f4268804d0306059c0a4893f01f9013602080550502093c12d827f04ba002c0118139012a144c2cf8607009a0294997404d82a606fa022c041049e096c12e8055050209fc0058023027202542cf80a70bf6188c192812b02ce011402f403d80b619c2005c02302720254007800b048a19c2005c03f191a002c0c88863009a00f202ac04100e61aec26680af0b6a09749b28c8d00aa0c8443e800f000d01ce020825b049e4d9404a80a7004604e402d805f02ce054c192860105b217ec0b1816f0cd605a40b583e70c96037488080a30f3a0a5c0e08fbb05d9017e09c85130b3e18fc303800f021a) (ReplayFast.packedGroup 6 0x145468a7d001228540288a81083a23c202fc0190afa207c001403993a600e202ec027007e00aa01cca97126e00042be803900462afc1708ac08073111c55e40178c16005c0b292ec806b001c30586470d2a1c5c976805c805307f4014400d806a0032019c0330019006600c800d807200041e9800c80bb2f8c54b405b95220b1c00e404d805a2ad4564804d13b9016655987e315ed015e2d38af08007030c001405581a6000a000c00300023012029c07f000501360008900809700042284049800210ea023c5350005011600080be80870544001404189ba000a01ec21b000500ee000883e8073407c0014037a1fe000a01ac635000500ce318800280630004558402f80022b8a016c00115b500ae0008ad8804f000450e402580022b9a011c587000500862c58002803f0004167401d80022b9200dc58d0005006631b8002802f0004541401580022b12003c0071441003e0008a9a801b00340888003093a3ca2006c00f001a374a007cf2900060f6470e400d9d8601c40ab815f196e40b4734400980060b6c0f692ed0e221c5419587890101001e000800515fe2b6c0f684f7126e1e1415c8b048003000c0008009003a006433d8005000e00542d9801b0c66005a003c0071592000c0038bc1003a006433d86ff124e003c0028aff0c16227447886470eb21e6410e872b15d62c1440284d1001a2a1c17b825100d22c0a006c003000e00240008637003a006433d86ff15d613d48f6800d02a5007600f8007000a003c55a8a2100862bea00cc00715f6000c0048007060200640338119160216940018005000e2bfc004830102222ad4011800f05b6182c00e8a750f96034480940198006001c0048b010b4a2ad41808111000a2bfc00791ad159214bc57d816114420064011801c8033000c0048007001e2ad40028aff06020444297816114422bec58085a5235a2b2484b84750032008468786948033000c003800515fe19ec0288aeb007a2c149a6801902a601e2010c031001d001e00780070042049400f40218bca178c8e4800e803f0694001400780060024180800f000e0494088401d800619ec01d865302ce06f2003c01d0b52007c53f80030b36003c209800716cd007e001859b0276003c2ce85a70b4a007c209802b06c9007e0078c070056200c3b4871705ea0874615800300120c0400086370cf6045a00ec267001d006e00180d50001005e11f8b4880172a041128ad08013000c0ff867b1c3a1634000862f0dc60d6400581110012078400b400b800607fc33d8e1d06b2414408880030016000200cc0030cf600ea007c0030032003c30f8229154a07fc5ca867b15422eec2368609135a00048f284d109a61bac969832b17461ad4321871b0e3a1d844228a43170200ea005c57d07b20f4c005400f80062a7c3048aab0b4218fc5508229154a003c9a6801d003e15dc00d401f80062a840ff81a1189100760018229154a187c550846d0c122aac31f81ff135a00048f284d10dd64b4c195801b0572084c38d86b51481006e001801903fe187c96980870cf622e44d682290076054c02e85b7026600dc2c685fd0a9a070c09f80f10531003e0018a9f0c12006c555863f154208a4552934d001e2e742bb801c801f000c5508229154a0004555934d0c3e2a7c2368609003607fc4d6861d23ca134426c84d70dd64b4c195801d119e003c5d2815300ba0b7c35a90d902821c6c0c1875f0f061e9439184731faa13dc5c883190a3a147c091811b03de0924526401d8006187c969867b000207fc11486eb117200644d6858d168a13d42d9843d13ea054c1a9829112462d6c09a8db1027d006e54f8aab15420e1423685a10c7e468a00cc00300322aac00d834b003a2d042898aa1167211b433d822900a22ccc4b483f10c7e2cc430e82df1edd00760018229154200641a5801b12d20fc40ff89ad0cf60144555863f003a2f2c5d2846d04a205f432387cb0ee21cac3c081d317ce01a42458b9c803b000c114867b003201445558a99000618fc33d806b0a461cac3c0861f16a6033a00dc0030cf600fa007c00303fe26b41148aa517ae2f2c522800f1739006654f800303fe26b41148aa51542285c54b800f83d60072002c0050005002e00186c9196e18dc6ef815d1d390026001800107b22cf2003c02b0275000e05380090152182c0038003001e19dc348803f0272025428981470006002c05c40078032001c0744019814e01940048013824e099c09385e30bca4722005c02f0015001e009830f001600bc00340138132029c30580090172190c3e59011012a004c04b8fdd013d004e0538003065a025a004c59d0129000e0538041000e46b407780b7002600240038003008227cc055800f0cee019432187cb202211b426d84b3100a04640a984d1037a0e343364013801201044f98003000e190c18780130f161e14055800f0cee03dc06c80a101be12cc3a9846d09b60b7c0a9817b0afa04640e1866d1676025401a832b06a604c2009c095000602ac0048677002603dc06c934d007616cc09c91630e9d004e00180ab13e6003c00480070c86010454987af0ec602dc03280970ea611b47d3814b0fae15f41bf81390a1e2042004c0b70012000c4f9801309660422009c0070c8627cc02087af1f76029c812821d00121ed43cc8759012a0b941f4837f070a)) (q (ReplayFast.packedGroup 5 0x300c1708aaa800f2a7c49b85a5000e0e140108a9d155216d40c740078b4a2a7c2be8c03069d000e002800104d6007c022800f126e00642be8d77000500160038c4f000e0d940008937000a0054003841d00221674020808500962b0472487150f124be47a18a22800f005449b8009000215f40068017000e008400d81d7003a190c00580430026486200ec0030f960e045488a8f190e11fc3ba4007800e010c0264017926e005400680090002005c4a9801b1601005e000857d0042006c01280010036008400e83c9002d00960018a8f150a01b4548401d803e000400c8d771b1e01241c28796802f007c00080190afa10a4024805b0f2e3684036400d8002006c0064011804615f400b8b0305c22c12006c001001a0044003803f15d6005c3c587a7160a15f462d80211605005e31f8b048023000400680130022005c31f8a2d007e2bda00bc01100261ed40008017008216d45148a2d0c2600845154017800215f45598af300b22bdc16d87ad004211fc5cd8af48023000400480130afa005c11383850fb21eb408c82eb023a0074516801100da008459540118c82004200ec26b14ea0014000857d070a1eb4004800d00661e2c3e5805500da2fec38d87a720220b142ed8515003a1fc40ac8029159e2ddc17d401d80422afa00bc57d164e18fc170802116490056000800d005a00c400a8017006e0094017801d005a15f41c286bd22861e9a012c02d001a15f42e587a70e1e0cd4013804f00b90076009805c802f008400e85bb004900560048001003600ea004c039000200340048035004e011c00a863f0049005600788f1002a010c015802d0afa005c027802f007a0092027c00d0afa008c27a801d00a20092023c00f0c8a169c02e8016806b002401a80378b3a009201ac02d0026003a004c005007200040048037154a011c01a804b8b3a2c82023c005154a010402b804e806b00d431f8b20806f00240238041006e285c7a1893701ae1e1201bc009008e00e400082db25da1c4c38a86930f12014c4758041000a00042be80370b72172c2ce804a80a7003401984f10e21011e02980070002011c54e8a1f241a2bb2023c5a7008e285c01a863f1459011e2d38005126e07b4023863f00de006c5934053801200e40008053001200e40008a9d009e006c8cd4053926e15f42d3804f180646c485687890b7223ac01b40518ab6054a01ec385081e00f4049815302ce06fa027cc99001a006432085e10c7e014c0a984f5164d002600289370072000400c801f00be29f454692ed0e2e3eec0048a1500a22d9c3ae864711e2054c6a48a8102ce013a028c001001a00e449b801f00be) (ReplayFast.packedGroup 0 0x10afa00140018a7d000e2a9c0118aa9126e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28611 : (runProg 6 (evenMask 217) (s28611,get4 s28611 0) p28611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h94 h100 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28611 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4011 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4862 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),(R (R Z5439 u91 91) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z194,(R (R Z4172 u20 20) u84 84),Z194,Z194⟩,⟨Z1106,(R (R Z5059 u20 20) u84 84),Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u46 46),Z5745,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3318,(R Z7234 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z395 1),(R Z4350 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1439,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1439,Z1439⟩,⟨Z2497,(R Z6131 u28 28),Z2497,Z2497⟩,⟨Z3531,Z7637,Z3531,Z3531⟩⟩,⟨⟨(R Z598 u80 80),(R Z4636 u117 117),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1717,Z5285,Z1717,Z1717⟩,⟨Z2668,(R (R Z6555 u28 28) u44 44),Z2668,Z2668⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4058 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R (R (R Z4911 u20 20) u84 84) u106 106),Z873,Z873⟩,⟨Z1963,(R Z5481 u91 91),Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z284,Z4245,Z284,Z284⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R Z5789 u107 107),Z2295,Z2295⟩,⟨Z3357,(R Z7288 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z453,Z4427,Z453,Z453⟩,⟨Z1490,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1490,Z1490⟩,⟨(R u121 Z2535 121),(R Z6219 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R (R Z7750 u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨Z651,(R Z4736 u91 91),Z651,Z651⟩,⟨Z1782,(R (R Z5325 u90 90) u91 91),Z1782,Z1782⟩,⟨(R u62 Z2780 62),(R (R Z6675 u40 40) u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4108 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z4938 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5599 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4279 u90 90) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2347 u125 125),Z5841,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,(R (R Z7446 u28 28) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z503,(R Z4539 u117 117),Z503,Z503⟩,⟨(R u127 Z1594 127),(R Z5202 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2585,Z6370,Z2585,Z2585⟩,⟨Z3632,(R Z7838 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4763 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1852 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z2869 127),(R (R Z6788 u40 40) u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4145 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5008 u117 117),Z1070,Z1070⟩,⟨(R u100 Z2067 100),Z5636,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u127 Z3254 127),(R (R Z7078 u44 44) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4316 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R (R Z5120 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2431,Z6030,Z2431,Z2431⟩,⟨Z3472,(R Z7574 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4583 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z6478 u44 44),Z2644,Z2644⟩,Z3708⟩,⟨⟨(R u71 Z748 71),(R (R Z4795 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1868 100),(R Z5395 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2942 57),(R Z6878 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4018,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4870 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5462 u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6913 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1115,Z1115⟩,⟨Z2200,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2200,Z2200⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2504 u80 80),Z6166,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3547,(R Z7683 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z621,(R Z4660 u117 117),Z621,Z621⟩,⟨(R Z1735 u36 36),Z5296,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2695 100),Z6594,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4063 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R (R Z4915 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1969,(R Z5492 u91 91),Z1969,Z1969⟩,⟨(R (R Z3093 u28 28) u64 64),Z6986,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4256 u90 90) u91 91),Z290,Z290⟩,⟨(R u7 Z1146 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2319 u46 46),(R (R Z5798 u107 107) u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3378,(R Z7298 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z460,(R Z4434 u107 107),Z460,Z460⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5181 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6269,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R (R (R Z7759 u28 28) u40 40) u44 44),Z3595,Z3595⟩⟩,⟨⟨Z657,Z4749,Z657,Z657⟩,⟨Z1791,(R Z5338 u90 90),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6698 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4123 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z4948 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5608 u106 106) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),Z7056,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2388 126),(R Z5915 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R (R Z7451 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z515,(R (R Z4555 u106 106) u107 107),Z515,Z515⟩,⟨Z1614,(R Z5209 u91 91),Z1614,Z1614⟩,⟨Z2607,(R Z6387 u44 44),Z2607,Z2607⟩,⟨Z3645,(R Z7851 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z4773,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1856 100),(R (R Z5375 u90 90) u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2891 56),Z6811,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5017 u106 106) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2080 u120 120),(R (R Z5708 u106 106) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7132 u28 28) u40 40),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4325 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5125 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u127 Z2443 127),Z6058,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z576,(R Z4592 u107 107),Z576,Z576⟩,⟨(R u1 Z1675 1),Z5266,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,(R Z6493 u28 28),Z2651,Z2651⟩,Z3715⟩,⟨⟨Z770,(R (R Z4804 u91 91) u107 107),Z770,Z770⟩,⟨Z1879,(R (R Z5404 u90 90) u117 117),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6886 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4885 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1951,Z1951⟩,⟨Z3018,Z6923,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5068 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2212 u44 44),(R (R Z5764 u106 106) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R Z7256 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4383 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R (R Z7723 u40 40) u44 44),Z3566,Z3566⟩⟩,⟨⟨Z631,(R Z4679 u117 117),Z631,Z631⟩,⟨Z1744,(R (R Z5313 u90 90) u91 91),Z1744,Z1744⟩,⟨Z2735,Z6622,Z2735,Z2735⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4921 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1974,(R Z5538 u117 117),Z1974,Z1974⟩,⟨Z3106,(R Z6999 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z295,(R Z4263 u90 90),Z295,Z295⟩,⟨(R u71 Z1161 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2332,(R (R Z5807 u107 107) u117 117),Z2332,Z2332⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨(R Z487 u90 90),(R Z4453 u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1574,(R (R Z5193 u90 90) u91 91),Z1574,Z1574⟩,⟨Z2566,(R (R Z6310 u28 28) u80 80),Z2566,Z2566⟩,⟨Z3611,(R (R Z7764 u28 28) u44 44),Z3611,Z3611⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4754 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1817 u107 107),(R Z5344 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6727 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z4960 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5615 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R Z7064 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4291 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5109 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3452,(R (R Z7484 u44 44) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4561 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5215 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2612,(R Z6410 u28 28),Z2612,Z2612⟩,Z3663⟩,⟨⟨(R u7 Z719 7),Z4778,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1860 100),(R (R Z5380 u90 90) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6841 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,Z3876⟩⟩,⟨⟨⟨Z141,(R (R (R Z4156 u20 20) u84 84) u107 107),Z141,Z141⟩,⟨Z1082,(R Z5038 u117 117),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R (R Z5721 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7173 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4332 u91 91) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5141 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6087 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7593 u28 28) u44 44),Z3506,Z3506⟩⟩,⟨⟨Z587,(R Z4602 u107 107),Z587,Z587⟩,⟨(R u65 Z1695 65),(R Z5272 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z6514 u40 40),Z2658,Z2658⟩,Z3722⟩,⟨⟨Z777,(R Z4828 u106 106),Z777,Z777⟩,⟨Z1898,(R (R Z5421 u91 91) u106 106),Z1898,Z1898⟩,⟨(R u121 Z2951 121),Z6890,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4050 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R (R Z5475 u91 91) u107 107),Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z6934 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z267,(R Z4220 u107 107),Z267,Z267⟩,⟨Z1129,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨(R u100 Z2286 100),(R Z5774 u106 106),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3351,(R Z7279 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z440,Z4390,Z440,Z440⟩,⟨Z1473,(R (R Z5167 u20 20) u84 84),Z1473,Z1473⟩,⟨(R u57 Z2521 57),Z6198,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R Z7739 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨Z1757,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1757,Z1757⟩,⟨Z2744,(R Z6654 u40 40),Z2744,Z2744⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4932,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5560,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3118,(R Z7032 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4274 u90 90) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2342 u125 125),(R Z5824 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R (R Z7413 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4523,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1582,(R (R Z5198 u90 90) u106 106),Z1582,Z1582⟩,⟨Z2576,(R Z6342 u80 80),Z2576,Z2576⟩,⟨Z3617,(R Z7812 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z696,(R (R (R Z4759 u20 20) u84 84) u107 107),Z696,Z696⟩,⟨(R u100 Z1848 100),(R Z5350 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4134 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z4970 u107 107),Z1046,Z1046⟩,⟨Z2024,Z5625,Z2024,Z2024⟩,⟨(R u127 Z3244 127),(R Z7073 u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4307 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5116 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2408,(R Z6010 u40 40),Z2408,Z2408⟩,⟨Z3458,(R Z7512 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z547,(R Z4570 u106 106),Z547,Z547⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5237 u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2623,(R Z6435 u44 44),Z2623,Z2623⟩,Z3675⟩,⟨⟨(R u7 Z725 7),(R Z4788 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1864 100),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2938 57),(R Z6846 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4166 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1101 u30 30),(R Z5047 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7211 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4338 u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1358,(R (R Z5146 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2482,(R Z6111 u80 80),Z2482,Z2482⟩,⟨Z3524,(R Z7608 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z594 u80 80),Z4622,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5278 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,Z3738⟩,⟨⟨Z783,(R Z4849 u106 106),Z783,Z783⟩,⟨Z1919,(R Z5429 u91 91),Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4863 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z5441 u91 91),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),Z6899,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5060 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5748 u117 117),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3319,(R Z7244 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4352 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2501,(R Z6150 u40 40),Z2501,Z2501⟩,⟨Z3534,(R (R Z7647 u28 28) u40 40),Z3534,Z3534⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨Z1720,(R Z5288 u117 117),Z1720,Z1720⟩,⟨(R u56 Z2671 56),(R Z6559 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4059 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,(R (R (R Z4912 u20 20) u84 84) u107 107),Z881,Z881⟩,⟨Z1965,(R (R Z5484 u91 91) u117 117),Z1965,Z1965⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6965,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z287,Z4248,Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,(R Z5790 u107 107),Z2310,Z2310⟩,⟨Z3372,(R Z7294 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z455,(R Z4430 u106 106),Z455,Z455⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5176 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6226,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7751 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z652,Z4745,Z652,Z652⟩,⟨(R Z1787 u36 36),(R Z5329 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2781 62),(R Z6682 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4115,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z4941 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),Z5602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7048 u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4280 u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1182,Z1182⟩,⟨(R u126 Z2377 126),(R Z5843 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R (R (R Z7448 u28 28) u40 40) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z509,Z4545,Z509,Z509⟩,⟨(R u127 Z1595 127),(R Z5203 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2586,Z6374,Z2586,Z2586⟩,⟨Z3633,(R (R Z7843 u40 40) u44 44),Z3633,Z3633⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4764 u20 20) u84 84) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1853 100),(R Z5371 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6789 u44 44) u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4146 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),Z5010,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u100 Z2069 100),(R Z5639 u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u127 Z3255 127),(R Z7091 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4318 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R (R Z5121 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u127 Z2435 127),Z6031,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4584 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R Z5258 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6485,Z2645,Z2645⟩,Z3710⟩,⟨⟨(R u71 Z749 71),(R Z4797 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1869 100),(R (R Z5399 u90 90) u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2943 57),(R Z6879 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4019,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4872 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6919,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z5065 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2204,(R (R Z5759 u106 106) u107 107),Z2204,Z2204⟩,⟨Z3325,(R (R Z7252 u28 28) u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),Z4370,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2505 u80 80),(R Z6174 u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3550,(R (R Z7693 u28 28) u44 44),Z3550,Z3550⟩⟩,⟨⟨Z625,Z4665,Z625,Z625⟩,⟨(R Z1736 u36 36),(R Z5299 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2700 100),(R Z6610 u40 40),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R Z4916 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1971,(R (R Z5495 u91 91) u117 117),Z1971,Z1971⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6993 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z291,(R Z4258 u90 90),Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2320 u46 46),(R Z5800 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,(R Z7301 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z461,Z4438,Z461,Z461⟩,⟨Z1553,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6271,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R (R Z7760 u28 28) u40 40),Z3596,Z3596⟩⟩,⟨⟨Z663,(R (R Z4751 u20 20) u84 84),Z663,Z663⟩,⟨(R u100 Z1792 100),(R Z5341 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 Z2789 62),Z6702,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4124 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4950 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),(R Z5609 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3201 126),(R Z7058 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4284 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨(R u126 Z2390 126),Z5958,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R (R Z7470 u44 44) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z519,(R (R Z4556 u106 106) u107 107),Z519,Z519⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5211 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6390,Z2608,Z2608⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R Z4774 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1857 100),(R (R Z5376 u90 90) u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6814 u44 44),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5019 u106 106),Z1076,Z1076⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7133 u28 28) u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4327 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1296,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1296,Z1296⟩,⟨(R Z2449 u107 107),(R Z6082 u40 40),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z580,(R Z4595 u107 107),Z580,Z580⟩,⟨(R u65 Z1689 65),(R (R Z5268 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6494 u28 28),Z2652,Z2652⟩,Z3716⟩,⟨⟨Z771,(R Z4805 u91 91),Z771,Z771⟩,⟨Z1885,(R Z5406 u90 90),Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4030,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4890 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,(R (R Z5471 u91 91) u106 106),Z1952,Z1952⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R Z4196 u91 91),Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2213 u44 44),(R Z5766 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,(R Z7261 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4384 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),Z6183,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z7727 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z632,Z4687,Z632,Z632⟩,⟨(R u100 Z1750 100),(R (R Z5314 u90 90) u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2740,(R Z6634 u40 40),Z2740,Z2740⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4923,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1975,(R (R Z5547 u106 106) u117 117),Z1975,Z1975⟩,⟨Z3107,(R Z7000 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z296,(R Z4264 u90 90),Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2334,(R (R Z5812 u107 107) u117 117),Z2334,Z2334⟩,⟨Z3388,(R Z7338 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R Z488 u106 106),(R Z4455 u117 117),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1576 u63 63),(R Z5194 u90 90),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2567,(R (R Z6330 u40 40) u80 80),Z2567,Z2567⟩,⟨Z3613,(R Z7768 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4755 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1845 100),(R Z5345 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2816 126),(R Z6738 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z4961 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z5619 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R Z7069 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4300 u90 90) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R (R Z5110 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,(R Z5990 u28 28),Z2402,Z2402⟩,⟨Z3454,(R Z7491 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4562 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1637,(R (R Z5218 u91 91) u117 117),Z1637,Z1637⟩,⟨Z2613,(R Z6430 u40 40),Z2613,Z2613⟩,Z3670⟩,⟨⟨(R u7 Z720 7),Z4782,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1861 100),(R (R Z5382 u90 90) u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z6843 u28 28) u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4158 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R Z5723 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7192 u28 28) u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4334 u91 91) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R (R Z5142 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6094,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z588,(R (R Z4608 u107 107) u117 117),Z588,Z588⟩,⟨(R u65 Z1698 65),(R (R Z5273 u106 106) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6515 u40 40),Z2659,Z2659⟩,Z3733⟩,⟨⟨Z778,(R Z4829 u107 107),Z778,Z778⟩,⟨Z1899,(R (R Z5422 u91 91) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R Z6891 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4051 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z4907 u20 20) u84 84),Z859,Z859⟩,⟨Z1959,(R (R Z5476 u91 91) u107 107),Z1959,Z1959⟩,⟨(R u57 Z3033 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,Z4224,Z268,Z268⟩,⟨(R u7 Z1132 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2287,(R (R Z5775 u106 106) u117 117),Z2287,Z2287⟩,⟨Z3352,(R (R Z7283 u40 40) u44 44),Z3352,Z3352⟩⟩,⟨⟨Z444,Z4391,Z444,Z444⟩,⟨Z1484,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1484,Z1484⟩,⟨(R u57 Z2522 57),Z6199,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,(R Z7740 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z646,(R Z4715 u117 117),Z646,Z646⟩,⟨(R Z1763 u106 106),(R (R Z5319 u90 90) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2772,(R Z6658 u44 44),Z2772,Z2772⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z4933 u117 117),Z932,Z932⟩,⟨(R u7 Z1992 7),(R Z5562 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3119,Z7037,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4275 u90 90) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2344 u125 125),(R Z5828 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,(R Z7416 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4524,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u127 Z1583 127),(R (R Z5199 u90 90) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2579,Z6354,Z2579,Z2579⟩,⟨Z3618,(R (R Z7823 u40 40) u44 44),Z3618,Z3618⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4760 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1849 100),(R (R Z5363 u90 90) u106 106),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2826 56),(R Z6759 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4136 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R Z4975 u117 117),Z1051,Z1051⟩,⟨(R u100 Z2057 100),Z5626,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 Z3245 127),(R Z7075 u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4308 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2427 u63 63),(R Z6014 u44 44),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,(R (R Z7557 u40 40) u44 44),Z3469,Z3469⟩⟩,⟨⟨Z548,(R Z4572 u106 106),Z548,Z548⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5238 u107 107),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2629,Z6442,Z2629,Z2629⟩,Z3677⟩,⟨⟨(R u71 Z742 71),(R (R Z4789 u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1865 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2939 57),(R Z6847 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3895⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4168 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1102 u30 30),(R Z5052 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5739 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z7217 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,(R Z4339 u91 91),Z387,Z387⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2485,Z6114,Z2485,Z2485⟩,⟨Z3525,(R Z7614 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R Z595 u80 80),Z4623,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5279 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R (R Z6550 u28 28) u40 40),Z2665,Z2665⟩,Z3739⟩,⟨⟨Z811,Z4853,Z811,Z811⟩,⟨(R Z1920 u117 117),(R (R Z5433 u91 91) u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R Z4864 u106 106) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1930,(R (R Z5454 u91 91) u106 106),Z1930,Z1930⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6900,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5062 u20 20) u84 84),Z1112,Z1112⟩,⟨(R Z2161 u46 46),(R (R Z5754 u106 106) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4354 u91 91) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2502 u80 80),(R Z6154 u44 44),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3545,(R (R Z7678 u40 40) u44 44),Z3545,Z3545⟩⟩,⟨⟨Z609,Z4654,Z609,Z609⟩,⟨Z1729,Z5290,Z1729,Z1729⟩,⟨(R u56 Z2677 56),(R Z6562 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4060 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z4913 u20 20) u84 84),Z882,Z882⟩,⟨Z1966,(R Z5486 u91 91),Z1966,Z1966⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z288,(R (R Z4254 u90 90) u91 91),Z288,Z288⟩,⟨(R u7 Z1143 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2316 u46 46),(R (R Z5792 u107 107) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,(R Z7295 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z456,(R Z4431 u106 106),Z456,Z456⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5178 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6231,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7753 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z653,Z4746,Z653,Z653⟩,⟨(R Z1788 u36 36),(R Z5334 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6686 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R Z4946 u90 90),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z5604 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),(R Z7049 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4281 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1191 56),(R (R Z5102 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2382 126),(R Z5848 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R (R (R Z7449 u28 28) u44 44) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨(R Z1600 u91 91),(R (R Z5204 u90 90) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2590,(R Z6382 u40 40),Z2590,Z2590⟩,⟨Z3642,(R (R Z7844 u40 40) u44 44),Z3642,Z3642⟩⟩,⟨⟨Z705,(R (R Z4766 u20 20) u84 84),Z705,Z705⟩,⟨(R u100 Z1854 100),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2882 56),(R Z6802 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4147 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5015 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2071,Z5641,Z2071,Z2071⟩,⟨(R u127 Z3256 127),(R Z7097 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4319 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5122 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2437 127),Z6046,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3491,(R Z7584 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z574,(R Z4590 u107 107),Z574,Z574⟩,⟨(R u1 Z1669 1),Z5262,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,Z3712⟩,⟨⟨(R u71 Z751 71),(R Z4802 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1870 100),(R Z5401 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2944 57),Z6884,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4020,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4877,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),(R (R Z5466 u91 91) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z5066 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2207,(R Z5761 u106 106),Z2207,Z2207⟩,⟨Z3326,(R (R Z7253 u28 28) u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2506 u80 80),Z6178,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3563,(R Z7694 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z628,Z4666,Z628,Z628⟩,⟨(R u100 Z1739 100),(R Z5303 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u100 Z2706 100),(R Z6614 u44 44),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4082 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R (R Z4917 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨Z1972,(R Z5497 u91 91),Z1972,Z1972⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z6996 u28 28) u40 40),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z292,(R Z4260 u90 90),Z292,Z292⟩,⟨(R u7 Z1149 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2323,(R (R Z5803 u107 107) u117 117),Z2323,Z2323⟩,⟨Z3384,(R (R Z7303 u44 44) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z467,Z4446,Z467,Z467⟩,⟨Z1554,(R (R Z5185 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2560,Z6286,Z2560,Z2560⟩,⟨Z3606,(R (R Z7761 u28 28) u40 40),Z3606,Z3606⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1794 100),(R (R Z5342 u90 90) u106 106),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2790 62),Z6710,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4952 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R Z5611 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),Z7059,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4288 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5107 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u126 Z2394 126),Z5963,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R (R (R Z7479 u40 40) u44 44) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z540 u91 91),(R Z4558 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5213 u91 91) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R Z4775 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1858 100),(R (R Z5377 u90 90) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6835 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4152 u20 20) u84 84) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5025 u107 107) u117 117),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R Z5713 u106 106) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7148 u44 44),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4330 u91 91) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2454,(R Z6083 u40 40),Z2454,Z2454⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z582,(R Z4596 u107 107),Z582,Z582⟩,⟨(R u65 Z1692 65),(R Z5269 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,(R Z6495 u28 28),Z2656,Z2656⟩,Z3718⟩,⟨⟨Z774,(R (R Z4809 u91 91) u117 117),Z774,Z774⟩,⟨Z1893,(R Z5410 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2948 57),Z6888,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4036 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4904 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,(R (R Z5473 u91 91) u107 107),Z1953,Z1953⟩,⟨(R u57 Z3021 57),(R Z6928 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z262,Z4211,Z262,Z262⟩,⟨(R Z1127 u94 94),(R (R Z5071 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z5770 u106 106) u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,(R Z7268 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4386 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R (R Z5165 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2515 57),Z6190,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,(R Z7734 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z635,Z4688,Z635,Z635⟩,⟨(R u100 Z1751 100),(R (R Z5316 u90 90) u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2741,(R Z6638 u44 44),Z2741,Z2741⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R Z4087 u107 107),Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4927 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1976,(R (R Z5555 u107 107) u117 117),Z1976,Z1976⟩,⟨Z3115,Z7016,Z3115,Z3115⟩⟩,⟨⟨Z297,(R Z4271 u90 90),Z297,Z297⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,(R Z5819 u117 117),Z2336,Z2336⟩,⟨Z3390,(R (R Z7357 u28 28) u40 40),Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4515 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1577 u63 63),(R Z5195 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2570,(R (R Z6334 u44 44) u80 80),Z2570,Z2570⟩,⟨Z3615,(R (R Z7787 u40 40) u44 44),Z3615,Z3615⟩⟩,⟨⟨Z683,(R (R Z4757 u20 20) u84 84),Z683,Z683⟩,⟨(R u100 Z1846 100),(R Z5347 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2818 126),(R Z6743 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R (R Z4962 u91 91) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2022 71),(R (R Z5621 u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7070 u80 80),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4305 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2405,(R Z5991 u28 28),Z2405,Z2405⟩,⟨Z3455,(R Z7497 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4563 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1650,(R Z5220 u91 91),Z1650,Z1650⟩,⟨Z2619,(R Z6433 u44 44),Z2619,Z2619⟩,Z3672⟩,⟨⟨(R u7 Z722 7),(R (R Z4784 u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1862 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2935 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3878⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4160 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1098 u30 30),(R Z5043 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5728 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7197 u40 40) u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4335 u91 91) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5143 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6102,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3519,(R Z7595 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z592,(R Z4614 u107 107),Z592,Z592⟩,⟨(R u65 Z1700 65),(R Z5275 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R Z6518 u44 44),Z2660,Z2660⟩,Z3735⟩,⟨⟨Z779,Z4830,Z779,Z779⟩,⟨Z1902,(R Z5425 u91 91),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4052 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4908 u20 20) u84 84),Z864,Z864⟩,⟨Z1960,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1960,Z1960⟩,⟨(R u57 Z3034 57),(R Z6937 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z269,Z4231,Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2288 100),(R (R Z5779 u106 106) u117 117),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3353,(R Z7285 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z450,Z4399,Z450,Z450⟩,⟨Z1485,(R (R Z5170 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u57 Z2524 57),(R Z6214 u40 40),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,(R (R Z7743 u28 28) u40 40),Z3575,Z3575⟩⟩,⟨⟨Z647,(R Z4716 u117 117),Z647,Z647⟩,⟨Z1765,(R (R Z5321 u90 90) u91 91),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6666,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z4935,Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z5573 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3120,(R Z7038 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4276 u90 90) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2345 u125 125),Z5830,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,(R (R Z7440 u44 44) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z493,Z4531,Z493,Z493⟩,⟨(R u127 Z1588 127),(R Z5200 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2581,Z6358,Z2581,Z2581⟩,⟨Z3619,(R Z7827 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4761 u20 20) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1850 100),(R (R Z5364 u90 90) u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2851 u63 63),(R Z6760 u44 44),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4138 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R Z4987 u117 117),Z1054,Z1054⟩,⟨Z2058,(R Z5628 u117 117),Z2058,Z2058⟩,⟨(R u127 Z3246 127),(R Z7076 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4314 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,Z6022,Z2429,Z2429⟩,⟨Z3470,(R Z7562 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z551,(R (R Z4575 u106 106) u117 117),Z551,Z551⟩,⟨(R (R Z1658 u80 80) u94 94),Z5239,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2632,Z6449,Z2632,Z2632⟩,Z3679⟩,⟨⟨(R u71 Z745 71),(R Z4793 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1866 100),(R Z5391 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2940 57),(R (R Z6874 u40 40) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3899⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4170 u20 20) u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1103,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1103,Z1103⟩,⟨(R (R Z2131 u106 106) u107 107),Z5741,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),(R Z7223 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4342 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5149 u20 20) u84 84) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,Z6126,Z2488,Z2488⟩,⟨Z3528,(R (R Z7623 u40 40) u44 44),Z3528,Z3528⟩⟩,⟨⟨Z596,Z4627,Z596,Z596⟩,⟨Z1706,(R (R Z5281 u107 107) u117 117),Z1706,Z1706⟩,⟨Z2666,(R (R Z6551 u28 28) u40 40),Z2666,Z2666⟩,Z3741⟩,⟨⟨(R u1 Z814 1),(R (R Z4859 u106 106) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),(R Z5435 u91 91),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6896 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4016 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z4866 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,(R (R Z5460 u91 91) u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6901,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1114,Z1114⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5755 u106 106) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4362 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2503 u80 80),Z6162,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3546,(R Z7681 u40 40),Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z4658 u117 117),Z620,Z620⟩,⟨Z1732,(R Z5294 u117 117),Z1732,Z1732⟩,⟨Z2694,(R Z6582 u40 40),Z2694,Z2694⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4062 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R (R Z4914 u20 20) u84 84),Z884,Z884⟩,⟨Z1968,(R (R Z5490 u91 91) u117 117),Z1968,Z1968⟩,⟨(R (R Z3092 u44 44) u64 64),Z6976,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4255 u90 90) u91 91),Z289,Z289⟩,⟨(R u7 Z1145 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2318 u46 46),(R Z5794 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,(R (R Z7297 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4432 u106 106),Z459,Z459⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6245,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R (R Z7754 u28 28) u40 40),Z3594,Z3594⟩⟩,⟨⟨Z654,(R Z4747 u117 117),Z654,Z654⟩,⟨(R Z1790 u36 36),(R (R Z5336 u90 90) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6694 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4122 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4947 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),Z5606,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7055,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4282 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1197 56),(R (R Z5104 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2384 126),(R Z5858 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R (R Z7450 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z514,(R (R Z4554 u106 106) u107 107),Z514,Z514⟩,⟨Z1606,(R Z5206 u90 90),Z1606,Z1606⟩,⟨Z2602,(R Z6386 u44 44),Z2602,Z2602⟩,⟨Z3644,(R (R Z7845 u40 40) u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R Z4768 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1855 100),(R (R Z5374 u90 90) u106 106),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2885 56),(R Z6808 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4148 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5016 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u100 Z2074 100),(R Z5648 u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3257 127),Z7100,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4320 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2441 127),Z6054,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z575,(R Z4591 u107 107),Z575,Z575⟩,⟨(R u1 Z1672 1),(R Z5264 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z6489,Z2649,Z2649⟩,Z3713⟩,⟨⟨(R Z754 u80 80),(R (R Z4803 u91 91) u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,(R Z5403 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6885,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4879 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5467 u91 91) u106 106),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4190 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5067 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2210 u44 44),(R Z5762 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3327,(R Z7254 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R Z4382 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1447,Z1447⟩,⟨Z2507,Z6179,Z2507,Z2507⟩,⟨Z3564,(R Z7714 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z629,Z4667,Z629,Z629⟩,⟨(R u100 Z1741 100),(R Z5308 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6615 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4083 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z4919 u20 20) u84 84),Z909,Z909⟩,⟨Z1973,(R (R Z5504 u91 91) u117 117),Z1973,Z1973⟩,⟨Z3105,(R (R Z6997 u28 28) u44 44),Z3105,Z3105⟩⟩,⟨⟨Z293,(R Z4262 u90 90),Z293,Z293⟩,⟨(R u71 Z1158 71),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2325,(R Z5805 u107 107),Z2325,Z2325⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z477,Z4447,Z477,Z477⟩,⟨Z1555,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1555,Z1555⟩,⟨Z2563,(R Z6294 u80 80),Z2563,Z2563⟩,⟨Z3609,(R (R Z7763 u28 28) u44 44),Z3609,Z3609⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4753 u20 20) u84 84) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1797 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2792 62),Z6713,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4956 u91 91) u106 106),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5613 u106 106) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),Z7062,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4289 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5108 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2396 u106 106),Z5974,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3451,(R (R Z7481 u40 40) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z541 u107 107),(R Z4559 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5214 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,Z3651⟩,⟨⟨(R u7 Z716 7),Z4776,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1859 100),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6840 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5027 u107 107),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5715 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7163 u40 40) u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4331 u91 91) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5140 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z6086 u44 44),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3505,(R (R Z7592 u28 28) u40 40),Z3505,Z3505⟩⟩,⟨⟨Z586,(R Z4598 u107 107),Z586,Z586⟩,⟨(R u65 Z1694 65),(R Z5270 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R Z6513 u40 40),Z2657,Z2657⟩,Z3719⟩,⟨⟨Z776,Z4827,Z776,Z776⟩,⟨Z1897,(R (R Z5413 u90 90) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6889,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R (R Z5474 u91 91) u107 107),Z1954,Z1954⟩,⟨(R u57 Z3022 57),(R Z6933 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z265,(R Z4216 u106 106),Z265,Z265⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2285 100),(R Z5772 u106 106),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3339,(R Z7274 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z436,(R Z4387 u107 107),Z436,Z436⟩,⟨(R Z1472 u30 30),(R (R Z5166 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),(R Z6194 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R (R Z7737 u28 28) u44 44),Z3570,Z3570⟩⟩,⟨⟨Z641,Z4701,Z641,Z641⟩,⟨(R u100 Z1754 100),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2743,Z6646,Z2743,Z2743⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4088 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R Z4928 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,(R Z5557 u107 107),Z1977,Z1977⟩,⟨Z3117,Z7026,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z305 7),(R Z4272 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,Z5821,Z2339,Z2339⟩,⟨Z3417,(R (R Z7407 u44 44) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4516 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1578 u63 63),(R Z5197 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2572,(R (R Z6335 u44 44) u80 80),Z2572,Z2572⟩,⟨Z3616,(R Z7792 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z687,(R (R (R Z4758 u20 20) u84 84) u106 106),Z687,Z687⟩,⟨(R u100 Z1847 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6744 u44 44),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z4964 u91 91),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z5623 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3243 127),(R (R Z7072 u28 28) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4306 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5113 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2406,Z5998,Z2406,Z2406⟩,⟨Z3456,(R Z7508 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z546,(R Z4567 u106 106),Z546,Z546⟩,⟨(R (R Z1653 u80 80) u94 94),Z5236,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2620,(R Z6434 u44 44),Z2620,Z2620⟩,Z3674⟩,⟨⟨(R u7 Z723 7),(R Z4786 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1863 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2936 57),(R Z6845 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4162 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1100 u30 30),Z5045,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),Z5730,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7198 u44 44) u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4336 u91 91) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1353,Z1353⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6110 u80 80),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z7596 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z593 u80 80),(R Z4615 u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5277 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,(R Z6519 u44 44),Z2661,Z2661⟩,Z3737⟩,⟨⟨Z780,(R Z4834 u117 117),Z780,Z780⟩,⟨Z1908,(R (R Z5427 u91 91) u117 117),Z1908,Z1908⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R (R Z4910 u20 20) u84 84),Z869,Z869⟩,⟨Z1961,(R (R Z5479 u91 91) u107 107),Z1961,Z1961⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6942 u44 44) u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z270,(R Z4240 u117 117),Z270,Z270⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z5784 u106 106) u117 117),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3355,(R Z7287 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z452,Z4415,Z452,Z452⟩,⟨Z1487,(R (R Z5172 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u57 Z2525 57),(R Z6218 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3579,(R (R Z7744 u28 28) u44 44),Z3579,Z3579⟩⟩,⟨⟨Z649,(R (R Z4733 u20 20) u84 84),Z649,Z649⟩,⟨Z1779,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1779,Z1779⟩,⟨(R u62 Z2777 62),(R (R Z6674 u40 40) u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z4937 u90 90) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5582 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7041,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4278 u90 90) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2346 u125 125),(R Z5833 u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R (R Z7445 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z497,(R Z4537 u117 117),Z497,Z497⟩,⟨(R u127 Z1589 127),(R Z5201 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2582,(R Z6362 u28 28),Z2582,Z2582⟩,⟨Z3620,(R (R Z7833 u40 40) u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4762 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1851 100),(R Z5365 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2868 127),(R (R Z6783 u28 28) u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4139 u20 20) u84 84),Z88,Z88⟩,⟨Z1060,Z4989,Z1060,Z1060⟩,⟨(R u100 Z2061 100),(R Z5634 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3247 127),(R (R Z7077 u40 40) u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z334,(R Z4315 u91 91),Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z5119 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2430 127),Z6029,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z557,(R (R Z4576 u106 106) u117 117),Z557,Z557⟩,⟨Z1659,(R Z5243 u117 117),Z1659,Z1659⟩,⟨Z2640,Z6450,Z2640,Z2640⟩,Z3707⟩,⟨⟨(R u71 Z746 71),(R Z4794 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1867 100),(R (R Z5393 u90 90) u117 117),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2941 57),(R Z6876 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4171 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1105,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1105,Z1105⟩,⟨Z2145,(R Z5743 u117 117),Z2145,Z2145⟩,⟨Z3317,(R Z7228 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4343 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2491,(R Z6130 u28 28),Z2491,Z2491⟩,⟨Z3530,(R Z7627 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R Z597 u80 80),(R Z4635 u117 117),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1712,(R Z5283 u107 107),Z1712,Z1712⟩,⟨(R u56 Z2667 56),(R (R Z6554 u28 28) u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),(R Z4860 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u117 117),(R Z5437 u91 91),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6897 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4010 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28611 ok28611)
