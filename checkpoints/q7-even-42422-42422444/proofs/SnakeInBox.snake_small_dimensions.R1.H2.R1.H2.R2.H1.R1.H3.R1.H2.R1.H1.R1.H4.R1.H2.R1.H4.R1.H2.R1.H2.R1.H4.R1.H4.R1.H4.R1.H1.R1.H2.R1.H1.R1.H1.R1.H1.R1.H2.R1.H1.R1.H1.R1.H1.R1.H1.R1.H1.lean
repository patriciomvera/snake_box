import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105564391694400) (lf 8560262102494514708488) (lf 90117)) (node (lf 55528894341157) (lf 1116978477951549468) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132676) (lf 8486367065097252634678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 1035951068054077536) (lf 2007251) (lf 2007251))) (node (node (lf 92368171745412) (lf 100064887291958) (lf 972858889278455828) (lf 92368171745412)) (node (lf 95119165653132) (lf 116559507652692) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215151174) (lf 123152013983802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1130507969470382092) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 116557561495636) (lf 8560145022098342395936) (lf 12013723795)) (node (lf 8120623157) (lf 8486367059599694495788) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 1116998268758081600) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 1130496975964553252) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 8560199081786545356862) (lf 1286173)) (node (lf 13356277955) (lf 126455917625396) (lf 13356277955) (lf 13356277955)) (node (lf 1621361844068098150) (lf 1117004866230616140) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162479) (lf 1130534362313244752) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597573) (lf 810742500255236140) (lf 7969660049559096819724) (lf 1597573)) (node (lf 56628540137507) (lf 963869287578779700) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 9150503894947532996662) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 126452293779558) (lf 958517) (lf 958517))) (node (node (lf 81000834017446539126980612) (lf 9060565050) (lf 8781370837496880168982) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 1080987067146436704) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061472918) (lf 1117024657037197370) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 1130514567077117972) (lf 3293449) (lf 3293449))) (node (node (lf 810733704834072708) (lf 131950724382810) (lf 8191291207615796346916) (lf 810733704834072708)) (node (lf 94905178124558541550600218) (lf 9150503889449974857772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714698912) (lf 126458065109076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227975) (lf 1130525563401519142) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084564) (lf 100066027552796) (lf 8781623070961850581072) (lf 990879889489084564)) (node (lf 117111747289221) (lf 8486457135990288580660) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 9150621005030519259220) (lf 16175177901) (lf 16175177901)) (node (lf 3375481) (lf 5903624711100845686792) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 94566456066055) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 92919873962120) (lf 11275026490) (lf 92919873962120) (lf 92919873962120)) (node (lf 131956429430928) (lf 105559156588602) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130775) (lf 138002266234954) (lf 16712130775) (lf 16712130775))) (node (node (lf 647215) (lf 1116998270033264704) (lf 7305793441184017317910) (lf 647215)) (node (lf 1482805) (lf 810742496966901804) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 9150503900445091135552) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 1130514567211335702) (lf 3326231) (lf 3326231))) (node (node (lf 1543675913) (lf 9329164388) (lf 8191264187117543702566) (lf 1543675913)) (node (lf 69823216705591) (lf 1116987273641803820) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 16643981402) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 138001997414448) (lf 3490133) (lf 3490133))) (node (node (lf 4362346525) (lf 864776896402423836) (lf 4362346525) (lf 4362346525)) (node (lf 126457193447558) (lf 98964502954036) (lf 126457193447558) (lf 126457193447558)) (node (lf 16108085478) (lf 1035945568885309526) (lf 16108085478) (lf 16108085478)) (node (lf 3383707) (lf 6125039683181291503624) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 98965375369268) (lf 7010438369321756573716) (lf 7231862348606289805445)) (node (lf 11544125578) (lf 14228455508) (lf 11544125578) (lf 11544125578)) (node (lf 12544308436063486509076) (lf 112156226453562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007707) (lf 1130517864806744072) (lf 1007707) (lf 1007707))) (node (node (lf 9731940489) (lf 1106026) (lf 8191075029336124031002) (lf 9731940489)) (node (lf 34638307581975) (lf 954857684640153644) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 105561572720704) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 1130525562596212762) (lf 3309863) (lf 3309863))) (node (node (lf 729121) (lf 864783497901375516) (lf 8191327239711350259754) (lf 729121)) (node (lf 4362575921) (lf 98962086772788) (lf 4362575921) (lf 4362575921)) (node (lf 127008828350631) (lf 1032298) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 1130517868833275972) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 13691871370) (lf 1116991672091082804) (lf 13691871370) (lf 13691871370)) (node (lf 132507124990184) (lf 136347495727194) (lf 132507124990184) (lf 132507124990184)) (node (lf 85770967482396) (lf 7010528434717234380808) (lf 85770967482396) (lf 85770967482396))))) (node (node (node (node (lf 286727) (lf 117659019599958) (lf 5534689831825006821388) (lf 286727)) (node (lf 99517145063587) (lf 11544100908) (lf 99517145063587) (lf 99517145063587)) (node (lf 8707854107422429315212) (lf 864791192469504054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1117015861346893920) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 1138746) (lf 7674728321559367811092) (lf 106507)) (node (lf 129753983254668) (lf 117659019198550) (lf 129753983254668) (lf 129753983254668)) (node (lf 122610110881991) (lf 126450683117626) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 1130525561656688652) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 116557561708628) (lf 8560199065293870940192) (lf 1220629)) (node (lf 532533) (lf 864785694911365164) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 1116998269160849472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 1130514568150859812) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 7527082315773431414812) (lf 8781695118660283990078) (lf 15944730714125)) (node (lf 13624729795) (lf 12080627764) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803241) (lf 8855401042256591503444) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342703) (lf 1130534363252768862) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 864785695783780396) (lf 6051207673089068548108) (lf 1597575)) (node (lf 10847144912193109417990) (lf 1035926881616838708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12396716465226540220432) (lf 1080963973643976758) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 1117024657037197418) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 136348770959418) (lf 7305658333195195957270) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 136350717116516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 116561118134336) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 1130525562193559572) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248516) (lf 9329164378) (lf 8781415882289246978086) (lf 954862087519248516)) (node (lf 4094124077) (lf 9150548925446248644652) (lf 4094124077) (lf 4094124077)) (node (lf 7181475939) (lf 14228111444) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 855777395541000234) (lf 3244363) (lf 3244363))) (node (node (lf 2214846491) (lf 10469457948) (lf 8781650096957661364312) (lf 2214846491)) (node (lf 116561454579844) (lf 954862085505450036) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856929895) (lf 116556689129556) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 8559955857719852957704) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 98959939239943) (lf 7453250294686092181516) (lf 2483200005)) (node (lf 127554691563656) (lf 11275321402) (lf 127554691563656) (lf 127554691563656)) (node (lf 6107619411) (lf 105560230330426) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 1130484879457419272) (lf 16577650871) (lf 16577650871))) (node (node (lf 9664807046) (lf 14228217940) (lf 8191246163922941165590) (lf 9664807046)) (node (lf 3557072917) (lf 810742498040643628) (lf 3557072917) (lf 3557072917)) (node (lf 136354476007638) (lf 9150539929242110165056) (lf 136354476007638) (lf 136354476007638)) (node (lf 3391773) (lf 1130534358420930582) (lf 3391773) (lf 3391773))) (node (node (lf 270359) (lf 1080990363735162982) (lf 8191327237512327004198) (lf 270359)) (node (lf 96114251527134608856825886) (lf 1116987274044571692) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 65428391780391) (lf 15033417824) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490135) (lf 138003608223792) (lf 3490135) (lf 3490135))) (node (node (lf 6510092321) (lf 864776898818342940) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 9150593965840568942644) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 1035945570495938646) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 8191075019440519381000) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 1116991672695062580) (lf 6272586620770541846548) (lf 319495)) (node (lf 26941055131685) (lf 1376356) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 1117004865827602490) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413))) (node (node (lf 14026940553) (lf 16644104312) (lf 7674593216869081333786) (lf 14026940553)) (node (lf 105015642742935) (lf 94564711350316) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 8855446067257749012544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 1130494776672829472) (lf 3244331) (lf 3244331))) (node (node (lf 32437673631771) (lf 92369446535196) (lf 891820483057057840) (lf 32437673631771)) (node (lf 12953567392) (lf 1080962874132086836) (lf 12953567392) (lf 12953567392)) (node (lf 135805189808295) (lf 954875277900152908) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 1130517868967493702) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 100061598400566) (lf 44535388921925) (lf 44535388921925)) (node (lf 974965) (lf 1117019159478976602) (lf 974965) (lf 974965)) (node (lf 1116978478555529244) (lf 7969849198544423469064) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 286739) (lf 11275157511) (lf 6124985642184786214924) (lf 286739)) (node (lf 99517145063557) (lf 94569275146284) (lf 99517145063557) (lf 99517145063557)) (node (lf 6376005711) (lf 12214550582) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 126452293746788) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 6040272903) (lf 8781650059574266019860) (lf 1155211)) (node (lf 7449485359) (lf 1080981569588297814) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415255) (lf 8456536122) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 1130488178797658132) (lf 3416479) (lf 3416479))) (node (node (lf 46732801187861) (lf 1117010364392734806) (lf 7969759141945038684196) (lf 46732801187861)) (node (lf 1405189058732671028) (lf 11543461932) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123710025179345) (lf 126457528238156) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 1130496976098770982) (lf 3309887) (lf 3309887))) (node (node (lf 10478020867438799912972) (lf 810733701544968220) (lf 8781695121958818873412) (lf 10478020867438799912972)) (node (lf 15235375299) (lf 8486421107193269551156) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880488) (lf 1008922871877861460) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457393) (lf 6051162634893771505672) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 94564040146951) (lf 7453160222693544607756) (lf 1335443)) (node (lf 127005875298467) (lf 98967321821236) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353741) (lf 1116992771199942710) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147447) (lf 137998105485324) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 12886040640) (lf 7969759134248457289750) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 136350717116522) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 12885721152) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 1130491477466808342) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 1080987065200279648) (lf 7969849215037097885734) (lf 5838921751)) (node (lf 4362575901) (lf 94566456442924) (lf 4362575901) (lf 4362575901)) (node (lf 126459072495778) (lf 14362165334) (lf 126459072495778) (lf 126459072495778)) (node (lf 3178833) (lf 1130514568553513002) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 1008892084880883740) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 8486466143189543338036) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324327) (lf 117654455795798) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375485) (lf 7010438362724686807048) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 972854491231944716) (lf 11074084997)) (node (lf 58827831894059) (lf 963875884648546368) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 14362001466) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456473) (lf 1130493675550572552) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 1138778) (lf 8560262110191096102934) (lf 3288473613)) (node (lf 134152566751380) (lf 819749694074175532) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909840411) (lf 963875880487796800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 1130496975293464602) (lf 3178785) (lf 3178785))) (node (node (lf 729111) (lf 136348770959466) (lf 999892582073237546) (lf 729111)) (node (lf 12886466742) (lf 819754094939258932) (lf 12886466742) (lf 12886466742)) (node (lf 131407277777123) (lf 16643981412) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473755) (lf 1130512370872401982) (lf 3473755) (lf 3473755))) (node (node (lf 123708011454621) (lf 10469851164) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979639883) (lf 1116991671688265780) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454063665) (lf 123152013983834) (lf 62129454063665) (lf 62129454063665)) (node (lf 774704907143184412) (lf 8191093033839028895752) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1368199) (lf 864791193341919286) (lf 6272631656766815633428) (lf 1368199)) (node (lf 24741897609229) (lf 16644374648) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1117009263874179130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975227967) (lf 1130488178260787212) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812127763) (lf 112159514902604) (lf 8781388857392947822624) (lf 1812127763)) (node (lf 855784546461073558) (lf 1116987273641410604) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701855) (lf 105560230625344) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522861) (lf 1130512368859136032) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707987) (lf 774704901707366428) (lf 936859778536783920) (lf 50031738707987)) (node (lf 1581216) (lf 864790091213045812) (lf 1581216) (lf 1581216)) (node (lf 9076843046387410583718) (lf 9150593979034708475980) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408231) (lf 1130534361642156102) (lf 3408231) (lf 3408231))) (node (node (lf 11476983971) (lf 9150593952646429409308) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 1080963973643714614) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1007715) (lf 8456585306) (lf 1007715) (lf 1007715)) (node (lf 94569274638347) (lf 7674728314962298044424) (lf 94569274638347) (lf 94569274638347))))) (node (node (node (node (lf 1106053) (lf 131952670761072) (lf 7231790286609372577804) (lf 1106053)) (node (lf 810740302977712260) (lf 864790095776448564) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449731147) (lf 131953610063926) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 131949851967588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 9060515898) (lf 7674566193072293806102) (lf 1155085)) (node (lf 4228243495) (lf 131952670539866) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 126452293746746) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 1130496974890811412) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626117) (lf 9328951386) (lf 1044925280483147812) (lf 99516339626117)) (node (lf 34638576050203) (lf 131952938975276) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890896033) (lf 13691240524) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178821) (lf 1130512369261789222) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 9150395794262824747036) (lf 8781650087062056714310) (lf 88521223348365)) (node (lf 55531042086981) (lf 7896161325630509187124) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355992209000575549514) (lf 1117009263874310228) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3391859) (lf 7231754255613330292744) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 1035922481624170540) (lf 6272586616372495335436) (lf 1089541)) (node (lf 92919941079177) (lf 100066833285174) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430988) (lf 12885426234) (lf 131956429430988) (lf 131956429430988)) (node (lf 7986798679) (lf 137999850315814) (lf 7986798679) (lf 7986798679))) (node (node (lf 647179) (lf 105562445217856) (lf 7969849206241004863510) (lf 647179)) (node (lf 12148170915) (lf 98967589650476) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 136352327729216) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 137998776008726) (lf 3162391) (lf 3162391))) (node (node (lf 117657878806662) (lf 9329000548) (lf 7453376409769309945894) (lf 117657878806662)) (node (lf 1564735) (lf 8855473077860397006892) (lf 1564735) (lf 1564735)) (node (lf 13134604255219358924836) (lf 15033172058) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375445) (lf 1130531061228175402) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 1080949679992553500) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511622) (lf 98962758123572) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361578709332567638062) (lf 1008923970986836054) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3473789) (lf 7969669054559328321544) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 954862082686615559) (lf 8191327223218675843084) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 105564391424064) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 15435874362) (lf 1744981) (lf 1744981)) (node (lf 136905574121688) (lf 1130507969201946632) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 5435957257) (lf 1106020) (lf 8781695096670051434518) (lf 5435957257)) (node (lf 4228309031) (lf 819749698637578284) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 105559827890240) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1130512368456482842) (lf 3162407) (lf 3162407))) (node (node (lf 5972860937) (lf 136348771008632) (lf 7453367404769078444074) (lf 5972860937)) (node (lf 35738356260913) (lf 12080070708) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407277777063) (lf 136354877866086) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 1130525565012131902) (lf 3408225) (lf 3408225))) (node (node (lf 123158188531868) (lf 9150503880653881835548) (lf 123158188531868) (lf 123158188531868)) (node (lf 99740291233317385855918090) (lf 1035926878798266420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192107241) (lf 1117015860944044122) (lf 132507192107241) (lf 132507192107241)) (node (lf 10470121500) (lf 7305658325498614562824) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 92918464454789) (lf 1035927978913873974) (lf 8560036929110215540756) (lf 92918464454789)) (node (lf 11068316686594672508940) (lf 112161461190732) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1761367) (lf 7114276922) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 1130493675819008012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 1071944679626768416) (lf 10403094675)) (node (lf 1107989974220062870) (lf 7822284272944942678060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15034212566) (lf 1035933474525855808) (lf 15034212566) (lf 15034212566)) (node (lf 3309873) (lf 1130525562998865952) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 774704904525938716) (lf 1071975465952673840) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 117659824472116) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243941) (lf 112158642569292) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 1130531063375659082) (lf 3359083) (lf 3359083))) (node (node (lf 15235113123) (lf 8855473069064303984668) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7527136373262611120182) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1080987063388242016) (lf 679987) (lf 679987)) (node (lf 100066833522742) (lf 8781541966586139164680) (lf 100066833522742) (lf 100066833522742)))))) (node (node (node (node (node (lf 155653) (lf 1376391) (lf 8781623031379431981064) (lf 155653)) (node (lf 55528894275589) (lf 810742502201393196) (lf 55528894275589) (lf 55528894275589)) (node (lf 8117504253868195217548) (lf 864791191127326774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 1080987063388291168) (lf 2007219) (lf 2007219))) (node (node (lf 92368641532038) (lf 105557411708935) (lf 1044916484390125588) (lf 92368641532038)) (node (lf 129753983303844) (lf 116559507701844) (lf 129753983303844) (lf 129753983303844)) (node (lf 103367511432038939215151126) (lf 1035951066443415610) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 1130512367516958732) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 116557561544788) (lf 8781505950983259668512) (lf 14161207443)) (node (lf 532535) (lf 864785693569187884) (lf 532535) (lf 532535)) (node (lf 53332690018385) (lf 105561572851776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 137999715532836) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 774704906270769180) (lf 8781560010671462629438) (lf 18143888236565)) (node (lf 13624713411) (lf 12080463924) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803303) (lf 8265105231896812109908) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244399) (lf 1103509466550960216) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138823) (lf 94561892663303) (lf 8191020978444014092300) (lf 1138823)) (node (lf 56628540203047) (lf 98967321526324) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 918834387998048310) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 9150666050922397696102) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 9329000506) (lf 6272631657866327261206) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 123156577632352) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798001593970114710) (lf 131949851967546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 1103500665894404116) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 136348502523994) (lf 8781695104366632828964) (lf 954848892909928580)) (node (lf 94905178115550791936065562) (lf 954857685714108460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013430876934635680) (lf 14227947604) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293511) (lf 1130531060959739942) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084556) (lf 7527091322972686172188) (lf 8781650092559614853200) (lf 990879889489084556)) (node (lf 116561924366530) (lf 954862084163272756) (lf 116561924366530) (lf 116561924366530)) (node (lf 15906480301) (lf 1035944470984310868) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 6124985639985762959368) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 94567060717612) (lf 7969732107153134878732) (lf 1409392645)) (node (lf 127554691580068) (lf 126455112319034) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839167571) (lf 1008911876090232890) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 138003608412254) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 105562445430848) (lf 7453367393773962166294) (lf 81605370723245044590002182)) (node (lf 3557187621) (lf 8264952087519248678956) (lf 3557187621) (lf 3557187621)) (node (lf 123159866687700) (lf 954868680830386240) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490073) (lf 1130517865746268182) (lf 3490073) (lf 3490073))) (node (node (lf 188437) (lf 126450951569415) (lf 8781559997477323096102) (lf 188437)) (node (lf 69823216705583) (lf 94566456573996) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029808365639) (lf 1032282) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 138002265882672) (lf 3539285) (lf 3539285))) (node (node (lf 6509830173) (lf 864776897073512476) (lf 6509830173) (lf 6509830173)) (node (lf 126458200121478) (lf 1008905279289163828) (lf 126458200121478) (lf 126458200121478)) (node (lf 1966319) (lf 1117010363385938006) (lf 1966319) (lf 1966319)) (node (lf 3408255) (lf 7010483398720960593928) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 98965375451188) (lf 7969669061156398088212) (lf 1105927)) (node (lf 94569476931722) (lf 14362673238) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307530437) (lf 112156897542202) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 1130522262853320712) (lf 1007675) (lf 1007675))) (node (node (lf 10805715085) (lf 1138794) (lf 6272640667264605274138) (lf 10805715085)) (node (lf 105015642841255) (lf 963864884029112364) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 1008911876358930496) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 1130531060154433562) (lf 3326247) (lf 3326247))) (node (node (lf 729097) (lf 11275567132) (lf 8781695107665167712298) (lf 729097)) (node (lf 4362575905) (lf 1008905279020417076) (lf 4362575905) (lf 4362575905)) (node (lf 135805726941383) (lf 136355548954736) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 1130525565414785092) (lf 3375461) (lf 3375461))) (node (node (lf 2886000675) (lf 954848890023739420) (lf 2886000675) (lf 2886000675)) (node (lf 112163810721930) (lf 864791188308705334) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507124990160) (lf 8456536154) (lf 132507124990160) (lf 132507124990160)) (node (lf 85771235917852) (lf 7305676339897124077576) (lf 85771235917852) (lf 85771235917852))))) (node (node (node (node (lf 155659) (lf 11275427930) (lf 5682263784414951669772) (lf 155659)) (node (lf 99517413499043) (lf 918828893258481708) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898083468) (lf 112162400469046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 126450951569508) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 112155286781959) (lf 7969876226739257507860) (lf 221195)) (node (lf 3288719403) (lf 1008923975550238806) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 7114358842) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293443) (lf 1130534357749841932) (lf 3293443) (lf 3293443))) (node (node (lf 3557007381) (lf 117656804606038) (lf 8191327234213792120864) (lf 3557007381)) (node (lf 8120705077) (lf 112161729380396) (lf 8120705077) (lf 8120705077)) (node (lf 1585320401457315872) (lf 117661435084876) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473723) (lf 1130517866685792292) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 7822230220953321111580) (lf 7969930296323065118788) (lf 18143888187405)) (node (lf 14161600707) (lf 7896125296833490157620) (lf 14161600707) (lf 14161600707)) (node (lf 136355549880550) (lf 9150548947436481200212) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375473) (lf 1071984262515638376) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 11543085063) (lf 6272568601973985820684) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 98967321657396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298487312) (lf 100064014581814) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523817079) (lf 131949851967594) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552966797) (lf 9329164346) (lf 7969741119849947774998) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 11275321444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973401685) (lf 117660629778496) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 1103509461987557396) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 123154631262304) (lf 882796790993518630) (lf 1237015)) (node (lf 4094124061) (lf 1035922479141044268) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 14362034262) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 1130507971483648042) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 918820090991296540) (lf 8781695132953935151192) (lf 2214846487)) (node (lf 954875284410613892) (lf 963869282344288308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574827) (lf 9150666041026793046100) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 8781316786604770230280) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630814725) (lf 98959939239947) (lf 7969759128750899150860) (lf 4630814725)) (node (lf 1400875) (lf 12886278208) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 1080969471201902650) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 1130485978969063432) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 14362402902) (lf 7674755344256643710998) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 8855247897879028072492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136354476007636) (lf 954868682575216704) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440925) (lf 1130491477735243802) (lf 3440925) (lf 3440925))) (node (node (lf 5972959255) (lf 126453166358630) (lf 8560262118987189125158) (lf 5972959255)) (node (lf 96114251522628260181950494) (lf 7084369478396991160372) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 15435874404) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 138004279394352) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919820304) (lf 116558702215196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829174317131) (lf 1008905281033994292) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856913489) (lf 1080981565830152278) (lf 62129856913489) (lf 62129856913489)) (node (lf 1105931) (lf 8560009900915381501960) (lf 1105931) (lf 1105931)))) (node (node (node (lf 581639) (lf 1116991672963498036) (lf 7453178241490100633620) (lf 581639)) (node (lf 33538393350187) (lf 15436415078) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307415701) (lf 963886874261880890) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 1103463281961631756) (lf 2007277) (lf 2007277))) (node (node (lf 14027071633) (lf 16644137080) (lf 8781397861293667696666) (lf 14027071633)) (node (lf 135802505322663) (lf 1035922479140782124) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701911) (lf 9150593972437638709312) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 1130496975696117792) (lf 3309867) (lf 3309867))) (node (node (lf 50029859676187) (lf 92369446748188) (lf 936856480001851440) (lf 50029859676187)) (node (lf 1581246) (lf 1116991671687921716) (lf 1581246) (lf 1581246)) (node (lf 9076870068535266394310) (lf 9150539935839179931724) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 1130522267014070342) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 963856090620674076) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 100062269489206) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 126452293746778) (lf 1007735) (lf 1007735)) (node (lf 1116978478823964700) (lf 8191210127429340741640) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548883) (lf 11275395178) (lf 6272559594774731063308) (lf 548883)) (node (lf 99517413499013) (lf 1080958479844114476) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 123157516910646) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 136347495776356) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 9060433978) (lf 5903651740395191353366) (lf 1269899)) (node (lf 3154468903) (lf 117659019493462) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 126450951569466) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 1130491477332590612) (lf 3449251) (lf 3449251))) (node (node (lf 99516339626131) (lf 117656804900950) (lf 8560054952304818077732) (lf 99516339626131)) (node (lf 34638710399003) (lf 123156845821996) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 13691076684) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 137999849750566) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 8486313007608072929308) (lf 8781560015069509140550) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 8855355988668131672116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 9150593983432754987092) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 6124949611188743929864) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 94567060422700) (lf 7674521151578461880332) (lf 1597587)) (node (lf 819747502366670982) (lf 864791195288076342) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 123709085556881) (lf 100064014712886) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 137999045009434) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980976582794) (lf 918839886428602432) (lf 855766396733620246) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 11275321450) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 126456722931776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 1130493676490096662) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 1117015862219309152) (lf 8191210143922015158310) (lf 84023517546408279781031942)) (node (lf 4094074925) (lf 9150593961442522431532) (lf 4094074925) (lf 4094074925)) (node (lf 13134604255219359170628) (lf 131955757547606) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3211601) (lf 1130517867088445482) (lf 3211601) (lf 3211601))) (node (node (lf 4228112411) (lf 85768618328092) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 8855401024664405458996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076833871) (lf 1035945568885227606) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391869) (lf 7305586267904576503816) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221568645) (lf 12080021515) (lf 1044912086343614476) (lf 13221568645)) (node (lf 58827831861283) (lf 105564391292992) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 737338) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437736) (lf 1130494775062216712) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5435957261) (lf 15033491552) (lf 8781623039076013375510) (lf 5435957261)) (node (lf 1098977826827436180) (lf 7084369473998944649260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 50033349713947) (lf 8855401031261475225664) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 137999044444186) (lf 3277089) (lf 3277089))) (node (node (lf 2214764553) (lf 9329164394) (lf 1044928579018031146) (lf 2214764553)) (node (lf 1564854) (lf 819754095341912116) (lf 1564854) (lf 1564854)) (node (lf 128108608643239) (lf 1032292) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 1130514569895690302) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454609) (lf 131951865233436) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979607107) (lf 98964503035956) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792662138960) (lf 1035951066443415642) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 810733704162213916) (lf 6272640657369000624136) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1630343) (lf 12214255623) (lf 738671705970737172) (lf 1630343)) (node (lf 33538393350181) (lf 1376382) (lf 33538393350181) (lf 33538393350181)) (node (lf 9002984002601856041108) (lf 117656200593466) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975096895) (lf 720652914045222924) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3422773267) (lf 1008918476045942860) (lf 8781415878990712094752) (lf 3422773267)) (node (lf 1107989974220161190) (lf 94566456180780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451415) (lf 1080969471202197568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 1130514567882424352) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 7084324429206577840156) (lf 972891874627551280) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1035940071327170636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424615) (lf 1130517869235929162) (lf 3424615) (lf 3424615))) (node (node (lf 12013854883) (lf 1008892086894460956) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 1116992771199549494) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1007699) (lf 131949851967578) (lf 1007699) (lf 1007699)) (node (lf 94569275416620) (lf 7453376393276635529224) (lf 94569275416620) (lf 94569275416620))))) (node (node (node (node (lf 1138821) (lf 136350717239416) (lf 7305577262904345001996) (lf 1138821)) (node (lf 810742502000967812) (lf 12080971828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989319) (lf 136351656640566) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 136347898544228) (lf 991349) (lf 991349))) (node (node (lf 42334217805837) (lf 9328951354) (lf 7969714098252183502870) (lf 42334217805837)) (node (lf 7449468967) (lf 11275321434) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 131948912394298) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 137998641790996) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 126453166162010) (lf 8781505953182282924068) (lf 117108525670533)) (node (lf 32439015923739) (lf 136350985551916) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622460577) (lf 117661971955796) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 1130514568285077542) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682645) (lf 810733703289798684) (lf 8781695123058330501190) (lf 121506840682645)) (node (lf 11953868503918561476612) (lf 954862083089530932) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13355992209000575549482) (lf 116556689080404) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3424627) (lf 7453115184498247565320) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 7453178237092054122508) (lf 872488965)) (node (lf 128104447402149) (lf 1116992774421282870) (lf 128104447402149) (lf 128104447402149)) (node (lf 123159329734800) (lf 918839882200645690) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798647) (lf 138000118751274) (lf 7986798647) (lf 7986798647))) (node (node (lf 253959) (lf 105560230330375) (lf 8191210135125922136086) (lf 253959)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 12885934144) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 1130507970141470742) (lf 3211543) (lf 3211543))) (node (node (lf 963870385950048390) (lf 131950724382820) (lf 7674737338654227218470) (lf 963870385950048390)) (node (lf 35738356244535) (lf 9150620983040286703660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 819290) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 1071950177655177258) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 1116978477548388380) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1035926877187555380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361574202983892762670) (lf 8486511197877514797142) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506557) (lf 8191029983444245594120) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074183301) (lf 954862086377865268) (lf 8560262104693537964044) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1116998271979421760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623812) (lf 16107044922) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056315) (lf 1130511267736879112) (lf 2056315) (lf 2056315))) (node (node (lf 3288604689) (lf 1138788) (lf 6272613645666841002010) (lf 3288604689)) (node (lf 4228309015) (lf 864785690750566444) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 1035933474257322048) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 1130514567479771162) (lf 3211559) (lf 3211559))) (node (node (lf 729109) (lf 774711505353801756) (lf 7674737340853250474026) (lf 729109)) (node (lf 4362592305) (lf 918833285130829876) (lf 4362592305) (lf 4362592305)) (node (lf 128108608413863) (lf 15436071014) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 1130531062570352702) (lf 3440993) (lf 3440993))) (node (node (lf 123158188531856) (lf 7896161312436369653788) (lf 123158188531856) (lf 123158188531856)) (node (lf 99740291233317385788735498) (lf 98964503085108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192074449) (lf 126450683117658) (lf 132507192074449) (lf 132507192074449)) (node (lf 918820095219302428) (lf 7453232278088559411208) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 756683911430455428) (lf 1035927979182309430) (lf 765693303735009300) (lf 756683911430455428)) (node (lf 11068316684945203691532) (lf 112161461354572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48934106488855) (lf 131948912263226) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 1130494775330652172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 112159515197516) (lf 7674701306558673305632) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 864785692495446060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1835231) (lf 9150620994035402981440) (lf 1835231) (lf 1835231)) (node (lf 3326257) (lf 1130531060557086752) (lf 3326257) (lf 3326257))) (node (node (lf 10470252682) (lf 8486276978811053899804) (lf 1071984262045827120) (lf 10470252682)) (node (lf 5033746499) (lf 12080332852) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 8855473095452583051340) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 1130534361910591562) (lf 3391851) (lf 3391851))) (node (node (lf 8338730055520019054755) (lf 9150620974244193681436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 7896071254737473241142) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395718072385586) (lf 1117015860944076896) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 100066833555510) (lf 7674755336560062316552) (lf 100066833555510) (lf 100066833555510)))))) (node (node (node (node (node (lf 286725) (lf 1376395) (lf 8781650052977196253192) (lf 286725)) (node (lf 10773132750418740527108) (lf 94569274753068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707800064226900869260) (lf 8855301946572114755638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 1117015860944126048) (lf 2056439) (lf 2056439))) (node (node (lf 92368641532036) (lf 105562444922938) (lf 8781505944386189901844) (lf 92368641532036)) (node (lf 129753983303820) (lf 1080980470076670036) (lf 129753983303820) (lf 129753983303820)) (node (lf 122610110882003) (lf 1080987063388209210) (lf 122610110882003) (lf 122610110882003)) (node (lf 3219847) (lf 1130514566540247052) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 1080980468130512980) (lf 8560172043696106668064) (lf 12013756563)) (node (lf 8120705079) (lf 8855301941074556616748) (lf 8120705079) (lf 8120705079)) (node (lf 53332689952801) (lf 9150666030031676768320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178809) (lf 1130507971080994852) (lf 3178809) (lf 3178809))) (node (node (lf 18143888236557) (lf 810733698726395932) (lf 8781587032269226901566) (lf 18143888236557)) (node (lf 14161584323) (lf 131953475846196) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 963886875201421396) (lf 132506789404841) (lf 132506789404841)) (node (lf 3285391) (lf 1130531064315183192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 94567328596012) (lf 8559955859918876213260) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1008905283852566580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192781) (lf 963870382527004726) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007253) (lf 1080990362862747750) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 131950724382778) (lf 738672805482364950) (lf 112710479126669)) (node (lf 11216124835161333678124) (lf 126455112319076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1777753) (lf 136347898544186) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 972858891627593748) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 136348770959450) (lf 765703199339659302) (lf 954862087519248530)) (node (lf 4362575931) (lf 9150539918246993887276) (lf 4362575931) (lf 4362575931)) (node (lf 1859683) (lf 131955623329876) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 1130534359494672422) (lf 3342663) (lf 3342663))) (node (node (lf 990878240020267148) (lf 819740902544556060) (lf 8781695128555888640080) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 8855392017465150701620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957301805228) (lf 1080980466318524500) (lf 131957301805228) (lf 131957301805228)) (node (lf 3424633) (lf 7010429355525432049672) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 94567329153068) (lf 8560027917512914272268) (lf 2483134469)) (node (lf 1044928033423917192) (lf 11275157562) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107603027) (lf 105559827677242) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 138004682154094) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187979) (lf 13691347020) (lf 7674728322658879438870) (lf 1187979)) (node (lf 4094074917) (lf 810742497637990444) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867454570708) (lf 8486457142587358347328) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195163) (lf 1130522263792844822) (lf 3195163) (lf 3195163))) (node (node (lf 5972877333) (lf 126452897759334) (lf 7969930279830390702118) (lf 5972877333)) (node (lf 69823216705567) (lf 9150666019036560490540) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029808365607) (lf 15033204832) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408215) (lf 138002668585008) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293661) (lf 864776897476165660) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575395639430) (lf 8486511179185817124916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108085478) (lf 117656200708182) (lf 16108085478) (lf 16108085478)) (node (lf 3441023) (lf 7674566185375712411656) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 98965375500340) (lf 8559964871516177481748) (lf 73735)) (node (lf 11476942986) (lf 1376346) (lf 11476942986) (lf 11476942986)) (node (lf 119311307530389) (lf 1035940071326974010) (lf 119311307530389) (lf 119311307530389)) (node (lf 208915397509180) (lf 1130525561388253192) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 14026940557) (lf 16107233392) (lf 7231871359099246788634) (lf 14026940557)) (node (lf 105015642841239) (lf 94564040261676) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 8486511185782886891584) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 1130534358689366042) (lf 3162411) (lf 3162411))) (node (node (lf 10330573015638220111880) (lf 954855490448949276) (lf 972881979022753840) (lf 10330573015638220111880)) (node (lf 4362477601) (lf 98962757861428) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941351) (lf 16107159664) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 1130534361507938372) (lf 3391845) (lf 3391845))) (node (node (lf 3422904355) (lf 8855392004271011168284) (lf 3422904355) (lf 3422904355)) (node (lf 13624688778) (lf 12214288438) (lf 13624688778) (lf 13624688778)) (node (lf 132507124957392) (lf 126450951569498) (lf 132507124957392) (lf 132507124957392)) (node (lf 1035913685531148316) (lf 7305766411889671651336) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 286731) (lf 11275427940) (lf 5903624713299868942348) (lf 286731)) (node (lf 99517413531813) (lf 94569275015212) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465227) (lf 116560447045686) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1080990361923141732) (lf 2056419) (lf 2056419))) (node (node (lf 352267) (lf 112159514787898) (lf 7674755343157132083220) (lf 352267)) (node (lf 3288719399) (lf 117659019280470) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 131948912345146) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 675621316220600340) (lf 3318163) (lf 3318163))) (node (node (lf 5704491029) (lf 117657073172566) (lf 8560262115688654241824) (lf 5704491029)) (node (lf 991285) (lf 116559775957036) (lf 991285) (lf 991285)) (node (lf 1585320401457250336) (lf 13690945612) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244351) (lf 1130525563267301412) (lf 3244351) (lf 3244351))) (node (node (lf 33537319477269) (lf 7896017197248293535772) (lf 8191327254005001420868) (lf 33537319477269)) (node (lf 15235342531) (lf 8265060178308352278580) (lf 15235342531) (lf 15235342531)) (node (lf 131957033582760) (lf 963886876946251860) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408241) (lf 1130534363923857512) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 11543085067) (lf 675616913140924428) (lf 1335435)) (node (lf 100616656707747) (lf 1080962877890625588) (lf 100616656707747) (lf 100616656707747)) (node (lf 12396716473473078771728) (lf 8855446061760190873654) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 136347898544234) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 8191102048734865047574) (lf 6346382602072256233604)) (node (lf 1466419) (lf 1080990365681320038) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 12885639232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 1130534358286712852) (lf 3162383) (lf 3162383))) (node (node (lf 3691175955) (lf 1035951068926492768) (lf 909818389160394790) (lf 3691175955)) (node (lf 4362575925) (lf 94565114265644) (lf 4362575925) (lf 4362575925)) (node (lf 15504007363) (lf 123159664394326) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 1130511270018580522) (lf 3391821) (lf 3391821))) (node (node (lf 4228128799) (lf 954848888547131420) (lf 8781695136252470034526) (lf 4228128799)) (node (lf 116561924366468) (lf 8265105214304626065460) (lf 116561924366468) (lf 116561924366468)) (node (lf 69826572574823) (lf 1080980467258097748) (lf 69826572574823) (lf 69826572574823)) (node (lf 3187075) (lf 5903633718300100444168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 98965375107124) (lf 8191120057635816423436) (lf 9463472261)) (node (lf 58827831877675) (lf 918839888374759488) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 1116998268757737530) (lf 6107586579) (lf 6107586579)) (node (lf 8121032793) (lf 1130488177992351752) (lf 8121032793) (lf 8121032793))) (node (node (lf 1140957193) (lf 14362435670) (lf 8191291199919214952470) (lf 1140957193)) (node (lf 99517816152213) (lf 9150395803058917769260) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905995) (lf 963875880085143616) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490077) (lf 1130493676758532122) (lf 3490077) (lf 3490077))) (node (node (lf 188425) (lf 131948912394247) (lf 8781650069469870669862) (lf 188425)) (node (lf 12886466742) (lf 100067638165556) (lf 12886466742) (lf 12886466742)) (node (lf 108203214782563847118798918) (lf 868452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 138004682096688) (lf 3391835) (lf 3391835))) (node (node (lf 106113677893777) (lf 10469720092) (lf 106113677893777) (lf 106113677893777)) (node (lf 50032947060803) (lf 1035926877187637300) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 1080981566769725526) (lf 62129856913457) (lf 62129856913457)) (node (lf 136348770959367) (lf 6272631650169745866760) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1122439) (lf 98965375664180) (lf 7453205263087864905748) (lf 1122439)) (node (lf 26941055131661) (lf 1376362) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 116554944118842) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 1130484879725854732) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1106046) (lf 7674755346455666966554) (lf 1204243)) (node (lf 135802505322647) (lf 94565114003500) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 1008911878103760960) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375405) (lf 137999447097376) (lf 3375405) (lf 3375405))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 909835981346619440) (lf 50031738724379)) (node (lf 12953567392) (lf 98964502691892) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394278) (lf 1117004865827717196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 1130525565549002822) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 1008892085149630492) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 1035927976698921014) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 131948912394330) (lf 974947) (lf 974947)) (node (lf 85771236130844) (lf 8781505937789120135176) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 548899) (lf 11275157515) (lf 666609713886167052) (lf 548899)) (node (lf 810742502202319010) (lf 94569275310124) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5302214727) (lf 12214632502) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8456585316) (lf 1859763) (lf 1859763))) (node (node (lf 1400971) (lf 9328869434) (lf 7010456384819777716246) (lf 1400971)) (node (lf 4228243499) (lf 126455112319066) (lf 4228243499) (lf 4228243499)) (node (lf 118211661586583) (lf 1080990361923141690) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 1130493676355878932) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 123154631229530) (lf 882795691481890852) (lf 117108525670547)) (node (lf 33539064422427) (lf 11543543852) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025113761) (lf 131955086458956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 1130507971215212582) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397517) (lf 810733701947621404) (lf 8191291226307494019142) (lf 88521223397517)) (node (lf 1613893) (lf 9150503893848021368884) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 116555346903124) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506545) (lf 6272523563778688778248) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597603) (lf 94567328858156) (lf 7969669056758351577100) (lf 1597603)) (node (lf 1035920284480454790) (lf 12215189558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132505178579089) (lf 9150666024534118629430) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 137999447662624) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980775231620) (lf 954868683447631936) (lf 972859988790083606) (lf 7527046286980775231620)) (node (lf 3691405331) (lf 131952670654576) (lf 3691405331) (lf 3691405331)) (node (lf 6510288981) (lf 12885770304) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 1130494776001740822) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 123154363039840) (lf 7674728331454972461094) (lf 118209782145171)) (node (lf 4094074909) (lf 1116987273641754668) (lf 4094074909) (lf 4094074909)) (node (lf 13134604255219359170596) (lf 136353804124246) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244369) (lf 1130522265135022122) (lf 3244369) (lf 3244369))) (node (node (lf 6375596059) (lf 1035913683047759900) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 963869284760207412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324303) (lf 1080981565830021206) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 7453160220494521352200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 918833285130780683) (lf 1071933684510490636) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1008911880922333248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 15033172026) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437720) (lf 1130496974085505032) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 15033171979) (lf 8560289131788860375062) (lf 2214731785)) (node (lf 134152566636692) (lf 100067101294636) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765696389844703002698) (lf 9150548936441364922432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178789) (lf 1130507970409906202) (lf 3178789) (lf 3178789))) (node (node (lf 270357) (lf 1117024658312331376) (lf 8560145027595900534826) (lf 270357)) (node (lf 1581121) (lf 9150404814656219037748) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 15435907174) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 1130517868430622782) (lf 3318163) (lf 3318163))) (node (node (lf 105563922071696) (lf 136349911810076) (lf 105563922071696) (lf 105563922071696)) (node (lf 99739700883462732043010058) (lf 8855473082258443518004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138928) (lf 123152416637018) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 85771235573788) (lf 7010510420318724866056) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1122313) (lf 12214919222) (lf 8191093040436098662420) (lf 1122313)) (node (lf 26941055082509) (lf 963882481718313036) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 123151745499194) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 720652914447876108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570256915) (lf 1035940073810214988) (lf 855771894291759136) (lf 5570256915)) (node (lf 1107989974220161174) (lf 105564659515436) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364451407) (lf 1116998268758032448) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 1130517866417356832) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 94568469331996) (lf 999917870841004080) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 112162266251316) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1080976068271964236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 1130522267282505802) (lf 3457383) (lf 3457383))) (node (node (lf 15235080355) (lf 85770363502620) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 100064014319670) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 136347898544218) (lf 811091) (lf 811091)) (node (lf 98967321894964) (lf 7674737322161552801800) (lf 98967321894964) (lf 98967321894964))))) (node (node (node (node (lf 1204357) (lf 136350717272184) (lf 7453151215494289850380) (lf 1204357)) (node (lf 810742502202318980) (lf 918833291304992820) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7449731143) (lf 12214845494) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 1080990361923174502) (lf 958565) (lf 958565))) (node (node (lf 80999653353768227677749252) (lf 126453166161978) (lf 8191075027137100775446) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 123156577419360) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 136347495776314) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 1130507970007253012) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 7114276871) (lf 8191237164420267802660) (lf 117110136348821)) (node (lf 94905178124558541550665770) (lf 11543756844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714764496) (lf 123159530176596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 1130517866820010022) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682637) (lf 819740897981153308) (lf 8191327260602071187536) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 8265096207105371308084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13355992207350703931434) (lf 1035944469642133588) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3473779) (lf 7674476113383164837896) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1409359877) (lf 1080958477897957420) (lf 6272613637970259607564) (lf 1409359877)) (node (lf 128104447402121) (lf 1376314) (lf 128104447402121) (lf 128104447402121)) (node (lf 131955422757008) (lf 954868679756480570) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986667575) (lf 16845283376) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 105562445267008) (lf 8560145016600784257046) (lf 385055)) (node (lf 12282388643) (lf 7822230229749414133804) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 8265060184905422045248) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 891795197846405142) (lf 3227927) (lf 3227927))) (node (node (lf 117659959222406) (lf 136348502524004) (lf 8191246172719034187814) (lf 117659959222406)) (node (lf 69823350956091) (lf 1035922480751755308) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616135) (lf 868442) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 1130534359763107882) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 85770363158556) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 98963160776756) (lf 127008023044291) (lf 127008023044291)) (node (lf 16108085478) (lf 8855446079352376918102) (lf 16108085478) (lf 16108085478)) (node (lf 3539325) (lf 8781325793804024987656) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 963869285364187188) (lf 8781695091172493295628) (lf 13221666949)) (node (lf 11544125602) (lf 105564391587904) (lf 11544125602) (lf 11544125602)) (node (lf 12544308436063486623764) (lf 16643981370) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040507) (lf 1130512367248523272) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 15436144742) (lf 7010483408616565243930) (lf 5436088337)) (node (lf 3691307031) (lf 11543199788) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 105560230543424) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 1130517866014703642) (lf 3227943) (lf 3227943))) (node (node (lf 270345) (lf 810740302372831260) (lf 8191264189316566958122) (lf 270345)) (node (lf 4362592289) (lf 954862082686664756) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526599) (lf 16107044970) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473761) (lf 1130534361105285182) (lf 3473761) (lf 3473761))) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 13691871426) (lf 9150666023434607001652) (lf 13691871426) (lf 13691871426)) (node (lf 132507057856721) (lf 7114358874) (lf 132507057856721) (lf 132507057856721)) (node (lf 954848892238331932) (lf 8781397851398063046664) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 79174032212100) (lf 100064887128118) (lf 7969759133148945661972) (lf 79174032212100)) (node (lf 95119232770189) (lf 963886879764824148) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907527) (lf 136347495645242) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544365527102) (lf 1130496974353940492) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 116557561413716) (lf 7969849211738563002400) (lf 14161191059)) (node (lf 4362526773) (lf 8265006130714777223212) (lf 4362526773) (lf 4362526773)) (node (lf 15034212566) (lf 1035933475868033088) (lf 15034212566) (lf 15034212566)) (node (lf 3391797) (lf 1130534359092019232) (lf 3391797) (lf 3391797))) (node (node (lf 85772310036618) (lf 774704904928591900) (lf 8781532989073698357310) (lf 85772310036618)) (node (lf 5570617411) (lf 123157382692916) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642343) (lf 9150621000632472748108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 1130525566220091472) (lf 3441003) (lf 3441003))) (node (node (lf 1351717) (lf 1035913684658733084) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 864791190053584950) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 123153758847072) (lf 2023669) (lf 2023669)) (node (lf 11275395130) (lf 8191291192222633558024) (lf 11275395130) (lf 11275395130)))))) (node (node (node (node (node (lf 548869) (lf 112161461461068) (lf 8781695088973470040072) (lf 548869)) (node (lf 95119098552483) (lf 864785697729937452) (lf 95119098552483) (lf 95119098552483)) (node (lf 8707854109071898132620) (lf 9150449851752004452406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 1080987064327864416) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 1105978) (lf 7453367392674450538516) (lf 1138699)) (node (lf 1062944631225090188) (lf 116559507865684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748119) (lf 1117015860944044090) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 1130517865075179532) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 1117009265149542484) (lf 8560181050895361425440) (lf 7748434236364146507923)) (node (lf 991287) (lf 9150449846254446313516) (lf 991287) (lf 991287)) (node (lf 53332287299617) (lf 1080969472141819968) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 1130512369127571492) (lf 3359035) (lf 3359035))) (node (node (lf 33537319477275) (lf 98966515908636) (lf 8781623061066245931070) (lf 33537319477275)) (node (lf 15235326147) (lf 136351522422836) (lf 15235326147) (lf 15235326147)) (node (lf 136904835915945) (lf 8486466160781729382484) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309935) (lf 1130534362850115672) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 864785690750451719) (lf 8781316788803793485836) (lf 1335431)) (node (lf 10847144907794593103878) (lf 98967321608244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 8855401025763917086774) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 1117019159881777254) (lf 2007221) (lf 2007221))) (node (node (lf 112711552868493) (lf 136348502523962) (lf 7231871356900223533078) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 11275157604) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348821) (lf 112163071557696) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 1130522263658627092) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 9060728922) (lf 8191120071929467584550) (lf 954862087049461892)) (node (lf 4094124085) (lf 963864885371519020) (lf 4094124085) (lf 4094124085)) (node (lf 6913040483) (lf 136353669906516) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 138000118186026) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489035404) (lf 864776894657544220) (lf 8560289168072744091736) (lf 990879889489035404)) (node (lf 112163408068740) (lf 9150539922645040398388) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 1117009263874359380) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7969660047360073564168) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 819754097288069172) (lf 8781397853597086302220) (lf 4630618117)) (node (lf 127554691580040) (lf 131952670539834) (lf 127554691580040) (lf 127554691580040)) (node (lf 5704933395) (lf 1035933474257109050) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 1130480481410842632) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 14228185172) (lf 8781532967083465801750) (lf 1187975)) (node (lf 4094074901) (lf 8486313016404165951532) (lf 4094074901) (lf 4094074901)) (node (lf 136354006221012) (lf 954868681233039424) (lf 136354006221012) (lf 136354006221012)) (node (lf 3375389) (lf 1130525562327777302) (lf 3375389) (lf 3375389))) (node (node (lf 2214780937) (lf 126453166194790) (lf 8191291208715307974694) (lf 2214780937)) (node (lf 96111964126363120197550110) (lf 1080958477025542188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780423) (lf 136354475212896) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424599) (lf 138003205521456) (lf 3424599) (lf 3424599))) (node (node (lf 6509830161) (lf 9150449837458353291292) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 8855446060660679245876) (lf 1663051) (lf 1663051)) (node (lf 1958118) (lf 9150621006130030886998) (lf 1958118) (lf 1958118)) (node (lf 3473791) (lf 7969714090555602108424) (lf 3473791) (lf 3473791)))) (node (node (node (lf 188423) (lf 1080962875944468532) (lf 8781325800401094754324) (lf 188423)) (node (lf 1417261) (lf 15033761888) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 112157300195386) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 1130531058946473992) (lf 2056429) (lf 2056429))) (node (node (lf 10805715081) (lf 16107266160) (lf 7453232287984164061210) (lf 10805715081)) (node (lf 100617327796375) (lf 1008900880973905964) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 1008911876761583680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 1130493677161185312) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 92369446453276) (lf 1071961172301299760) (lf 1269787)) (node (lf 11806208975238779502624) (lf 98963160514612) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 131407143297191) (lf 16644030584) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 1130514570432561222) (lf 3424613) (lf 3424613))) (node (node (lf 6644129827) (lf 954848891365916700) (lf 6644129827) (lf 6644129827)) (node (lf 1679437) (lf 918834384642457654) (lf 1679437) (lf 1679437)) (node (lf 132506990739664) (lf 1080990361923141722) (lf 132506990739664) (lf 132506990739664)) (node (lf 85771235967004) (lf 7453340364479616499720) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548875) (lf 126455112318987) (lf 6051198665889813790732) (lf 548875)) (node (lf 95119098552453) (lf 1008900885806055468) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465223) (lf 117659958689846) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 1117019159478976612) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 116557561364538) (lf 8560262109091584475156) (lf 614411)) (node (lf 4228259887) (lf 1035945573314510934) (lf 4228259887) (lf 4228259887)) (node (lf 119311441649815) (lf 136347495727162) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 1130485979774369812) (lf 3350935) (lf 3350935))) (node (node (lf 5704687637) (lf 1080981567642140758) (lf 7231889378995314442276) (lf 5704687637)) (node (lf 991297) (lf 117659287601196) (lf 991297) (lf 991297)) (node (lf 1585320401054597152) (lf 123158993305676) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 1130534359360454692) (lf 3277119) (lf 3277119))) (node (node (lf 10478020867438799962132) (lf 8264952078723155656732) (lf 8560262135479863541828) (lf 10478020867438799962132)) (node (lf 14161633475) (lf 918833286741590068) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093864) (lf 1008922871475208276) (lf 136355080093864) (lf 136355080093864)) (node (lf 3441009) (lf 5460866824533992112136) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 7231799293808627335180) (lf 1597579)) (node (lf 127005875314855) (lf 1116991674909655092) (lf 127005875314855) (lf 127005875314855)) (node (lf 12396716473473078755344) (lf 1035927978309894198) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121147479) (lf 1117024657439916144) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 765694403246637078) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 131952670539882) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 123158187999296) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 1130488178931875862) (lf 3211535) (lf 3211535))) (node (node (lf 3691241495) (lf 123154631311456) (lf 1071947978161651750) (lf 3691241495)) (node (lf 4362575917) (lf 1116987273641672748) (lf 4362575917) (lf 4362575917)) (node (lf 15504007331) (lf 14362116182) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 1130512369530224682) (lf 3490125) (lf 3490125))) (node (node (lf 6375612447) (lf 85767947239452) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 963869283015376948) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 1117009264277127252) (lf 69826572574799) (lf 69826572574799)) (node (lf 3219847) (lf 6124994647185017716744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 864790093830291508) (lf 8560054939110678544396) (lf 10000343173)) (node (lf 32438747488291) (lf 954868685393788992) (lf 32438747488291) (lf 32438747488291)) (node (lf 14430150867) (lf 13690830906) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466164312) (lf 1130491476527284232) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 1106010) (lf 8191327228716233981974) (lf 2214731789)) (node (lf 134152566751396) (lf 810742499382820908) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909905947) (lf 8486466149786613104704) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522845) (lf 1130494776270176282) (lf 3522845) (lf 3522845))) (node (node (lf 5972877321) (lf 131950724382826) (lf 972870983906361386) (lf 5972877321)) (node (lf 1573055) (lf 7896026217641687826484) (lf 1573055) (lf 1573055)) (node (lf 108203214782563847118798886) (lf 16107044964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 1130511271360757822) (lf 3440987) (lf 3440987))) (node (node (lf 123705863938193) (lf 123155772080156) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979623499) (lf 1080962874132430900) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856716849) (lf 1117010363788755030) (lf 62129856716849) (lf 62129856716849)) (node (lf 92369446854684) (lf 738665108900970504) (lf 92369446854684) (lf 92369446854684)))) (node (node (node (lf 1237127) (lf 864791188308672523) (lf 7969714097152671875092) (lf 1237127)) (node (lf 33538124898341) (lf 16107503728) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 116555346772026) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 1130485979237498892) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1812111379) (lf 1138814) (lf 8781695098869074690074) (lf 1812111379)) (node (lf 135801968320663) (lf 1080958476085575724) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 1035933474257403968) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 1130507970812559392) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 6715389547731715719196) (lf 936857579513495600) (lf 50031738740763)) (node (lf 12953567392) (lf 105565196386356) (lf 12953567392) (lf 12953567392)) (node (lf 8781695141208057757862) (lf 112158642487372) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 1130531063107223622) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 1008892085552283676) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 100062672142390) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 136347495776346) (lf 974931) (lf 974931)) (node (lf 94569274638343) (lf 7453367386077380771848) (lf 94569274638343) (lf 94569274638343))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11275427946) (lf 7010429357724455305228) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 98967321264180) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6375989323) (lf 126456051843126) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1117024657037197412) (lf 1728691) (lf 1728691))) (node (node (lf 1663115) (lf 123154631229498) (lf 7010483406417541988374) (lf 1663115)) (node (lf 7449468971) (lf 11275157594) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 1117019159478976570) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 1130494775867523092) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283283) (lf 9060515930) (lf 972867685371478052) (lf 117110136283283)) (node (lf 34638576115739) (lf 126455380754476) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709890961569) (lf 136353133035596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 1130511269750145062) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8855247889082935050268) (lf 8191327255104513048646) (lf 86322065875085)) (node (lf 55531042021443) (lf 918833288486420532) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830516477995) (lf 1080980466318475348) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359091) (lf 630578717843881992) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 94567328940076) (lf 5903651734897633214476) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 963870387090407478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353681) (lf 1116992771602710582) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 137999716098084) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 105562445135936) (lf 7674701301061115166742) (lf 253969)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 8120901717) (lf 131954281152576) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 1130496975025029142) (lf 3326223) (lf 3326223))) (node (node (lf 100065692762246) (lf 126453166162020) (lf 8191237165519779430438) (lf 100065692762246)) (node (lf 4094009373) (lf 1035922479409578028) (lf 4094009373) (lf 4094009373)) (node (lf 13134604253569890156580) (lf 14362329174) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342673) (lf 1130525563669954602) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 85769020981276) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504384708614) (lf 1008905279020679220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110620845065368920025317422) (lf 1117010363385856086) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3441021) (lf 7674521149379438624776) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 918833289358835764) (lf 8781505939988143390732) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 105564391374912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 819258) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521933528) (lf 137997836484616) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473609) (lf 15033524320) (lf 8781650060673777647638) (lf 3288473609)) (node (lf 1499191) (lf 819749697295401004) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 1008911876090445888) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227941) (lf 1130511268944838682) (lf 3227941) (lf 3227941))) (node (node (lf 172041) (lf 131950724497520) (lf 8781505956480817807402) (lf 172041)) (node (lf 4362592317) (lf 864790088797077556) (lf 4362592317) (lf 4362592317)) (node (lf 131407277777095) (lf 131956831289446) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 1130522266477199422) (lf 3375457) (lf 3375457))) (node (node (lf 123156108116112) (lf 10470015004) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291179273090748661770) (lf 9150620987438333214772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792259289136) (lf 1080987063388209242) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 10470088732) (lf 7231871349203642138632) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1188959098322862084) (lf 12214255627) (lf 7969741118750436147220) (lf 1188959098322862084)) (node (lf 11068316686594672508964) (lf 1008918477992099916) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9003002018649834291348) (lf 126450683035706) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902529118) (lf 1130491476795719692) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 112159515033676) (lf 972865486348222496) (lf 10134659219)) (node (lf 1107986125593821334) (lf 7527136367765052981292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451359) (lf 105561572802624) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 1130522264463933472) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 7822194192156302082076) (lf 1044953867785797680) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 116560312827956) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 1117004865827799116) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 1130525565817438282) (lf 3309929) (lf 3309929))) (node (node (lf 12013887651) (lf 1035913683316555804) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 105565330604086) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1035951066443448416) (lf 811059) (lf 811059)) (node (lf 98967321927732) (lf 8191246156226359771144) (lf 98967321927732) (lf 98967321927732))))) (node (node (node (node (lf 1335429) (lf 11275427966) (lf 7674512144379207122956) (lf 1335429)) (node (lf 1368103) (lf 954862088324022324) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 918834385582129206) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 1117019159479009382) (lf 958549) (lf 958549))) (node (node (lf 81000833945388945089052676) (lf 7114014727) (lf 8560009908611962896406) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 123156577468512) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 8456585274) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 1130512368053829652) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 9329000538) (lf 8191264186018032074788) (lf 117110136283269)) (node (lf 94905178124558541550665754) (lf 918828889097732140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764448) (lf 14227898452) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 1130522264866586662) (lf 3211591) (lf 3211591))) (node (node (lf 720662262378037388) (lf 7084369465202851627036) (lf 8560262142076933308496) (lf 720662262378037388)) (node (lf 117111747289283) (lf 954862083760619572) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 8855473099850629562452) (lf 16175177933) (lf 16175177933)) (node (lf 3252619) (lf 5534689829625983565832) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 1116987274916986924) (lf 7453205258689818394636) (lf 2483101701)) (node (lf 128104447385737) (lf 116559507521594) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898653840) (lf 963875879145439290) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130791) (lf 138001997799494) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 1080969471201902599) (lf 8781505945485701529622) (lf 647199)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 918839883811356736) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 1130512368188047382) (lf 3277079) (lf 3277079))) (node (node (lf 2214780949) (lf 136348770959460) (lf 7674755353052736733222) (lf 2214780949)) (node (lf 69823350956087) (lf 1080958476085968940) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029942616103) (lf 16107044954) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 138001460478000) (lf 3473749) (lf 3473749))) (node (node (lf 6509830175) (lf 105563585773596) (lf 6509830175) (lf 6509830175)) (node (lf 117661100425350) (lf 1116991671688183860) (lf 117661100425350) (lf 117661100425350)) (node (lf 16108085478) (lf 9150593984532266614870) (lf 16108085478) (lf 16108085478)) (node (lf 3359103) (lf 7305604282303086018568) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 963869285632622644) (lf 5903633724897170210836) (lf 13221798021)) (node (lf 94569476931722) (lf 13691584588) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308434414017740820) (lf 1032250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007723) (lf 1130514566271811592) (lf 1007723) (lf 1007723))) (node (node (lf 5436219409) (lf 15436177510) (lf 7453205266386399789082) (lf 5436219409)) (node (lf 34638307680295) (lf 918828887084318764) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804045) (lf 1080969471202115648) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1130522264061280282) (lf 3260711) (lf 3260711))) (node (node (lf 5972959241) (lf 92369446191132) (lf 8781587021274110623786) (lf 5972959241)) (node (lf 35738356162593) (lf 963869282075623476) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 16643981418) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 1130512371275055172) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 954848889621086236) (lf 2617548835) (lf 2617548835)) (node (lf 112163810721930) (lf 1080962875072053300) (lf 112163810721930) (lf 112163810721930)) (node (lf 1085498367919587536) (lf 131948912345178) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 85771235835932) (lf 765686706665242632) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 756683911430455428) (lf 1116992772206690358) (lf 8560054943508725055508) (lf 756683911430455428)) (node (lf 130303739076749) (lf 116559507570772) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 8456454202) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 137998104920076) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1008922874092453972) (lf 8191210140623480274976) (lf 10403111059)) (node (lf 450613) (lf 864785693166534700) (lf 450613) (lf 450613)) (node (lf 1827030) (lf 1080969471202246720) (lf 1827030) (lf 1827030)) (node (lf 3424565) (lf 1130494776941264932) (lf 3424565) (lf 3424565))) (node (node (lf 10403070090) (lf 8855211860285916020764) (lf 8781541996272953114686) (lf 10403070090)) (node (lf 6644359235) (lf 12080414772) (lf 6644359235) (lf 6644359235)) (node (lf 66528037642341) (lf 9150666036628746534988) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457387) (lf 1130531063778312272) (lf 3457387) (lf 3457387))) (node (node (lf 55528894275619) (lf 1116978477548781596) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 9150621011627589025888) (lf 2056437) (lf 2056437)) (node (lf 11275427898) (lf 8191327221019652587528) (lf 11275427898) (lf 11275427898)))))))
set_option maxRecDepth 524288 in
private def p33536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x290a942c1f104c94a0e16b835524e94a068fb82a2a4ff126409c526b851a01a4061925f0d620d54344834d0dba496616b8224843b496492f8f8124aa087205dc0bb012249ac93ec831019149ee0ca8832a4f308e403f527786ca0a8a93ac2a323ee0892939c7ad0db149c6036807a817702ec937c66724db0a141449241812a4902935c0bb0cce03148ea828524cf0a24920c1eb04c947561a78b1f81c60dc205dc3cd1e7a02ec9268f4d04da3a2c07183cd1e7a49347a680bb04da3a2c04882691e1e015c41880ad03323ab402b815700fa39a2571c3e723fa0fe41fb8f711eca3e04035840f06ea210c7c484fb09fe140423c91d4958f1eb438e4843881e01ac0da80c30d5a1ac434086890e621c8421384e7076521063d786ae9067024c0bd48318c22181403780710fdf0bdc1a946bf81ee04da12ec6bf0f0a1b7a05dc34f06e20d541e68f3d04ba2b945968251106620d441880bb011a3d3492c86bb1f01097612e834e8e0b1f043cb425d879a3cf412e8355079a3cf45798b4304a2210404680bb1e9a49647c088451086484a35dc0eb01910f3604a826084bb0d3c12e835506a60b5c1748f2500d2078c14982250db21a043798f4d0546032c0378f4d01a2035c7458e690623013403e42c987ee0f8212ec34f05923e2476487ef01762c54308860506720d4c16b82f700e208bc116825d1e7a2b8c77280f10e0a0c441b983cd1ef61ae604b83e4879b0f4c41d83cc86231aec34286830d721a0435280f1011a019c1888039002e0784787805b00ae08e47568e8b1cd203340c4809c8e0b019c09984790292054427c92671df90c461aa80670cb61ae435d86810d0a1c143418b1f04360c445638f0f03fe005a58fc6111afe08e40a68e68958f196c10d831104063c3a1e6cee507a60f345768b1f02da25f490480c886230c4456381510af6492a571c09302fe03e40a18eac85933b2403380bb0c2217fc2798ae309a23b94049817f04c2007401880ed01f23cf4756835305ae04cc16886b904361a0478786d503c20b2402482049c8b1a343704b27864a1992571c4f309ca2c54722865b0c1e18147bd809723fa09842518f3d15c62c9c29485990ef21a643d892411dca49860bf803307c9490618a86648fdf1fbc1a747f18f861dee3da877a8fdf49043f88ec9142228143f982611e7a09443f781491df949063f98a05141a256c0bd92408fe31fcc9308ee50fe24932934c6e101861a3435a47f18fe6098479e8a0d140a05b44ad8a1104a20d3c3f7c7ef0fe2283450a80bb06aa07447a68a0f24b213a47c0821da3923e2205dc0bb1e99085610a801f04394996049926081770d3c1aa8353017a02dc15186f30d021b6438e80baa4c7078c11240bb85ae02fc05e80bb24c63b940d881b51d923e2417484ff1e4a11e424b82251ee200541d952638126499493184fb1f11499e2898f86a4cb05ec0bf81d101fe3bf40d58ec8a4c706e40da8ec91dca498607f817ea4bf0a8c92ec0c324b71bcc3d686aca4b3037c15186f30d021ab4061840d081e494a92bc0550159495620d841724a73dc48fe8f7aa4a301c40f48232a49f01b4040479180e207a411a46958d2a1e42926c371069d492e3158679237346e432752498c1a1814117856ca48f038403f524581ce01ea921c09302fd49060b68ee4a47f184430282f6a47b199c91dc5c70bc107d631284bd0ca907ce0f981f50c31482627192088d2f1a5c3d552398c4a19ba91bc1c30a15063e0b6818ea46b18ac8f852338c9e186c34887a28dfb1ed437e47b38c4e1eca918c1bd06e148be34c921b8f6219923d9c2b705a11436332850d24361eca916c643242d48ae0e492298a16489e3ac86918d221ecc3325225a43a142a911c1ed006d487e311844f097a487a910c6370cf5487e08e8470a43b1cec90dc7b50eb147c632e867a8dff19948f886fea433111422e52178c4619523cdc79b0bf5485621a85e28d971b2c39ec7a70e79484e06480eb06e11b0e34b86c2a423188c2c1863f0ca5483e3e0874aa41b1e9c37f520b806200cc2985209839a02940d146938262120a226c6650f621edc34c86930e961dbc3b384d50a6614d42f783790096153c0ef8445089a0e6c00b87190f5a19fa903c7bf0f821e2a902c5090f4a1e9c3ad425f812a07ac12f4493892e124c083520380da08fc040520189b6075a8ffc2cd01f604828fec09707120f926bfc627059d35f607b81209aeb35d46bdcd7b0af215fc6be4d7b9afe15ec6bd4d759aee35d42be8d72a3f704840188218a3f30a9c8fbc6d90f5a1bca8fac61d0a7247ce332876723e31e9c3db41ed83da07bc30c43bf80e60efa8f7c06d01d601f28f6c0e703a947ae26d8406a3d318fc32b442b881a10aa8f3c4e90a19479607381d6a3c7039c8f0c06d00f9477e8e491cea3bb03dc09151db89b6102a8ecc5a30cdd19663118658a3af01b411f807ea3ab0ecc21391d38e3a12863d6873089371284304849aa3a3146433751cf9cbe134473243df812e0e0c1ef51cd80e60e041e051cb80da03a403f51c98a2a13ea8e3c06d07eb03a403e43df87ea0f7a8e2c4e30cdd470e26a86650e9647063e087b0a37f1e8c3b2c7b50ec946f62d191bb89b619ba8dcc7a1236f1f043df51b588a2114c01b51b383e208da8d8c66109ce112426a51af853e09da327c61b0c9d) (ReplayFast.packedGroup 6 0x382c70f85b709a218743c092350d021efc3798699054a1ec459348459e36397c95e80d723f1094e93f8169011a0024302860d0aea499404280bb0cce2cac5758b37167a211412985950b6a178c07282c91e363b6c0b7816d24d625ec06d80d725d2477c779527f82d2023400492c70c0a18342ba926501760214148926f24fe4b0c970826d01a24b4a970c08d1cf639c473b92bd01b606a493452c38826107c20e92df1d063da47b6809707c209b427d8431108949fe04280bb24fe4b0c209841f083a3da48e48f6ca4ff4994037860f0c0a032c06f80d701a23a1c72391c925d201f48f2801d0a3649fa961d26f02d20024302860d0aea499404280bb25c24b0a422cb37167a16ac42252e1a58e499414891c925b609b458b52db811a39ec7388e8925b64af2969c29116562bac59b8b3d0b564b120b4c009258e02ec042829102d24b547888f2f1caa107406b92d325c239f2976c1a9030a030c04f86ad0f5a1a92969c16925a54b5604a826125aa49ba0b4c06f02d20254130826524de007c971c0e100f905a600492c70c0a18342ba926501760214148866725423c447688f2f083a4b8c07492e902d227e42f0823f05063c040ef82270db21a0437989fd1cfa034413a82a693fb024402680ac82d30a4433385cd1e7208fc1418f0103be089c36e86890d624bac0b489f70b5627f20b4c16902da030c1508b2aa5d732642d58c9293f3379c64a816d13f14ba603792e780fa4b96334804d009e0692971c0bb001218143068575010a199c2f18f330b9e355a970c03b0d1a01dc113869b002a1a0438e83b4a5bf106420e8f66a54b1c94061868f0d6d1a3636c86e10d021a3434d872325494b4e00492d501224b1c302860d0aea499405d808525a6039496ec06f01914b6e36e81b525b31a2496bc6b101854b4e33385e325a54b56048826104fa0902969d29f05224a847688f2f1e66395420e85cf1bce32540b792d181861ab435886810d121a6c39092a5a54a01da967c79f0e414b16932834f06a60d5416b82ab0de61a0435686d9018608a496252cd84fa0982964c6e10eaa1c8a961c08d258e181430685750522199c2f192c325924af436c86dd0d021a2437986b12596173c7b48edd1efa10740da80c2a597387464a824d054d4b2604682911e3a3b3c79084130b9e06d470e8c950186093435a92ab054d4b1e034806b1e314b0e04682912586104c2e78e1d1bce325412682a70de61a0435686d901864af4962c16f1d9d4b0e78e8f69257a1074370868d0e460ee4960c47909fd4afe0ee8264a57b078c11352bb86f60ed295bc54b256b0dec1dd529d89a234f2164c091059148fe308860505ee0dc41a64085810a0244418929aa39700c41324b4784ca3c9a41cd27b1dd90aa624b84fe810b0d4c00480bb010a3d14789926f079a3c9c0f1829b00d20b5c11286dd0d121ac473f80891672184430282a90186033c776883905ed2ce620c841d14273d0c8fe8f40907301bc73f8089239203ac7a4841f0186033472b80c9003647ba154d23f24ca3b4c0da81a91e92472477640859e2649bc1e68f2703c60a6c03482d7044a1b7434486b11cfe02240698413018648fc9328ed3036a3d24370868d0e46104c03484ff08f2125c7a0854b0771002605d929d24de02148e58009069e0d4c174822f06e20aa475c92b5252d0aa61b88355052e023403882a904da20e435d86670bc621142e785cd1d863dfc0d8823b1dba3c2c4198181256d211659c8b47167d0aa61b88a131cdd002605d91cb010a4a7493783cd00e249341a7835306aa0ba411792bb001239bc15482691cf208e40a68e46855339bc0338297011a20e415486bb1d0d00261aa826d0012104c20f8839019203ac0e984fb1ef920e6422883b0b6220e25a3c5b1168d4aee75c814d1cae4a4c944c04f23c50026046826d01a20022909d1fd1ed9472e042929d24de0f3405d8f271cfa484c8e580d101124aec1a7835306aa0ba475b8009029a09d472a82391e01484e94e926f079a0d4c17491cb1d6e4a5441981932511021694e926f079a01c404291cb06a60ba475b814d1caa039c90952bb8826107c79991c91e6d4ae607680f124863b42909c14300f6013c74c51cb86e23bac1a682e902923ada042c0852499284676c91fd1db5021604280bb253a49bc0388667069e0d4c1748a111cde484c1348e792396178c74385cf155e093452351cb829a391c02891caa427019c1aa8297011a284c1548e8701d61fcc06451d780a2475a154c0df08260aa2509c1b11ce220cc0c981431cd9284613680710cce1fcc5088a150b56284c90985e2a56f0344022809d05464a3635387af0de90216946835305d2021475c52b59066064c94840858286053474d8e57009e039c04252b3812e0322946c3711dda0d34174928ca563036c1b2925ea55f01c403f46bd8d7a4ab63cf86b08553030c2e786b505524aae34686f8a5534a9c77081b91d5d4a9e0d881b51d8d4a9600383b4a547165454b400985220a8c92f86f30012019c03586811d6e3afc37291fd04ae165476052a181160234768529f81be035c730529d812201c494dd1d501914a669448eb6a52f3b4c0d88eb8a52b3b440d88eb6a5273ae4948c1431d35495e048819924ad4a3e39383d6a51b052475c528b88fe04ca944c1431d314a1e1268a490b62)) (q (ReplayFast.packedGroup 6 0x49940b4831b0d1e094c9508085052201a429f82a523fa0aa41508f791eee09a420f81b51e1208fc72f80d701861ac42d9c6890dba2cac93142a58176152c0f18069010a0a447b387050b66095c37286e70d021a1437986db24c60b5c1a68355054a0a8c2e780d11ed20b2474145b38176152c04285b30b5216c44a182c924de3a0c5988af301a21caa4a1c0850cce178c7b48df31946037c395c16f24d51c1605d854b0a7e3dbc04282910cce09a41368f071d0608fc16485e31ed24a7c20985cf0e0a16c41268ca28e0b078c0348ded19364a3c0b7868101861bcc35882ab0d120d5436e834d05ae498a347cecf1db6152c8fe8ed88637094c93292a102d214ec0428009017619a433384190b2a0c6c76780690a7e152c7718ed905523b84382826704d209b47668e71047e015c72680d712861a3c2f18ded1c5613cc2748dcb1c06123c28e468f812201bc07291cd078202c476b837307ce01041eb872b00ee1a3c35149438122099c2e485cf0b5a0a7c76e8d0301ca250c2204705a4ca078c034829104ae1b9437386810d0a1bcc36d926305ae0d341aa82a5054616b406b8b4313f2393218dc0bb04a605a4042800906721c1493292a10b2a4a7479082a91e32151c2a1853d258e3c8c71c859508320a443338ddd09a60c6c1358315177a2bb464f8681050608342d686f316ce0cb41524ddd8cce37740fe826905062cb25dec6ad0dca095c12c81e102de3bfc061823f01ae394a382c0bb04a6165493292a102d2021419c85490a8a14fc2a58bbd0e0a09a41358ddd09a6470418dc65b24fe1e5c18d8c9ea38338fc1548e428f2f17ec33291c10f2d4a3e35686e5018605bc12d527f9ec619ea7bfc61b246a3d8e33291c10f7d37763338df10b5a37b42f085891bde377430d8535246a38768db87629c2b3da41548f7c97b73a0c1548e888e0b14fc2a2854903c601a42ca82910cce196c12b86e50dce1a0434286f30db6498c16b834d06aa0a942d68b431be2327c141820d09a60c6c0fe8bdb1c2a188429a85fb0e0a1d8a5dec169017614fc2a2825303c601a42ca926525420214148866709a237c463c85ad062a37b42f085891bde377430d8e1d165a095c141820d0dce2ef434283010db6089270ec65b04d21ede8f9853486231edc3324253a4ca4a840b480bb010a0a440048f111da201a42a58f2f23fa0aa41888f311e6e10640da84d101861ab435786b10d021a1434486f30d8a1c9c36e82531c3a089416b834d06aa0aac710c5ad0b5237c270ec2670a963cbc8fe8f310832199c008801503be05d41ed83d51e0206042d485b1013637cc4948e7d0bc6375607280570159094e03484190522030c35786850e4e1ab434086f324d60a9c00a85a907b505a693280bb010a0a44004816923fa0aa41298b271e223cdc7688f31083e3166047831100d20aa479b81b518b2030c92f86b106aa1a241a686dd05ae08a2188c06f0196035c0688e55062239f262cc2a91e6e06d4047806924ca099c59b80c30196035c0688e551cfa2cf697489fc966f01a435886890dba08a4595c2d706a52c9e04a826125aa27e6937806f0f030134971425382d20aa493280bb010a0a440048253054216544fc8ecf0f023c824fcc08d00d2078c95e82570db624763d786e68f0302ec004808502d2094c15085950832092c04682910cce183430281b509a224746f28b2d0ada161c141820d1bde2ef43c0830b24bd1e0648f806f07fb032c06442a1811a0aa48fe926500de3b6c78d8f77036a078c20f926b0196035c0688e5f06223a12129c08d055247f4932829104ce09a413682530b92173c14f82a107fa3b6c78d8f77036a01a495e841f24d116ee95686dc87fb10642ca83fd0b7601a43c0891c8b7710642ca83fd011a4b6c04885bb0d121b7495e8f1d1d9e3bfc07284d100ae110466e8943815a1e0e0e883708b7702443588783018616ec0da84f1035e13dc7668edd1baa3b2c66e805701ca074405643fd811a3a247868f211efa024402b806901ca02c495e83e707fa1b6c7b1868506ee4a3a129c2a924ca0a4412984190b2a16dc3c186890dba250c790894d80d24af24a1c667129a17842c2894313f237924a6c94d1bda27e695e878189a23b3a129c26d04d2099c04682a923fa49941488e851db63c6c7848f7700d24af402b841f036a1b6c36e86850d121b143588783018616dc06f824d1ee602448fe92651db60a4407280ad055206047bb841f036a030c0b980db01de3bcc92b8ea082d3002430686050aea05a41298d55049a316234cd1c906e1094e93f8169011a002496386050c1a15d493280bb010a0a4433382531d9e078c95e86d90db61a0434286f30dce095c2ca8edb0592178c76e80df0b9e4b2a129c66702d2092c129828324fe023400492c70c0a18342ba80bb010a0a4434c85e30f02173c2e692eb1e3a3da47bf81e3257a107411f86db253e1a1493586e702de095c4bdc5ab1bd51e06932829113f238746f38c951c4a028c97485b5253e4b1234cc66702d2092c129828324fe023400492c70c0a18342ba926501760214148833901ca0b2496f86990f023c6c0f192bd0db61a14373825704aa25ec4fc92e9108925ee2e685ab1ef237ac11f816f1cbe035c93547818b2a355234cc66704960a0c148865b0b9217842c4823f108a16546498e211bca) (ReplayFast.packedGroup 6 0x478c725419785821bd40ca8a97156617fc302865b24ca0c241868ad714b22ac439c86550f82065c3a58a83021e111474884d701ee049427481d1153d2b5e3108195152e17fc302830d1562195425281971506043c90c4197832a2a5c55984c1097a2a7c27c81968deb06545228ab30dea0ce419e8ad68deb065440b86690dea3b2c932928d248605ec7588e93003a069c40992470282393a37ac1490dea0654409815502ba3a7493292bf9d22393402792d49d3b3abc9468e8e99e31d243b087c88e771ed439d46f58dea3bba56bc36d14b11bd676a92650de920c617a8a388deb052475d4195832a20c4678926525e23aec37a8eef0356019c79f92bf0cd205fc0bd8031004a00cc07c81a704ca3cac5648f5d15ae10641f28f5295af0a2c04692b09593199c06485c30b8e03942c285e68deb4afc97886f524ca05fc93d803101f209942ff86110c0a199c1428b0305ea0b4456b82fd15911bd679f835506de05fc0bd927b006203e40c08e811d3a02240688043013a1a9c3d786f505460a2c1328f2aa5e3499497b92f10c22181417a52f78c22181417a832186aa300c1908c9ea5e30dac977523d8b9e326a5a1caed16860cf45814cf190620654678923d1d9d33c676a92bf250a4bc41178cf115da2d0c19e836b160533c67698ed50bfe1814333828304760dac3298ee306b633c49848cf8a5e33b4c76a836b06b64bbe6018c48a47b20c410f836b24794afe333809501220a1441d523d9da620c476a923d10623b54308860505e6300a681c06924c6089495f8ed09807300c19d83411a05300e619833d18054a4e2e1856c86430cfc5f74195832a0c8494982672532499464f86110c0a0dac17a8c4917de0cfc79f8f2b06ca09b49818eeea52706541908ed51da60dac91ec35b189139c633384310bc51ec615587078b9216f2190c267079a0c847688ed304d209b47668e7100ae0d3c38383708643099c1e69292832b099c308860506420f340ca926506a64bdc17b834f045e02149788f270b7e09c491e823b1e051c1e92b8e9102ae478c7264195832a1c1c3e087b106524bba986c63509d619ea977ce3325dd0c861908ed524860c8476a92651d7603e40a18e9ca60f3d4c20c8f5ca533024c94c5303a4f63a0294cc2630062490a190c32104ce4c0c049926502fe098407c9298a60b077413141958652196c0ca833906420c8c15982b126062d4e93280930bfe184430282f516a60b4407c817ea607099c1e68ed086430ce41909303260a0cf4983530b808201da983d3070bfe1844302836b18060bcc678822f047633e43298ee3261315ec68053079d9a09a4769530586723b4c1b5835b1a054c0e1a0833b1a064c0619c836a86430ce4190834106760dac6814321a4ca0ce4190833d24ca184430282f506d6300a190c6110c0a0bd461941958652196c0ca8320a5f3495c1b8419584964be40ca92931c9a4bf4738826d1da54bfe1348ecca5fb013407091e0832f13a4770419584ce3b5472c92651d764bf474080e113fa065c0ca8e9d027e3bba97ec26d1e7d4be697c92fb9daa024c9328ebb02fe03e40a08e9c832f024c07c819702f94be61259293069e099c769826d1ce20dc492b81571d214a4e946926525ee4a4a978d2f11cfd4bde93286110c0a02141a9834f05ee08bc1b885bf24f648f411d82a0a5eb0acc1a0831ea4af038c92b52f3828e0504749927b1cd94bc693d8370a45f48bc38352ef8cb61992970c5db0b851efe3e087bf24694b6e76885951db54b5603f92d381ce4932927c051249d473e8e78e4c89ef05bc27b8ee0a59720c4504529f8cce47242f385c290634a7c0428831069e0dc496285c70aae091c12180e7258f014403e52c58c1a18142e385c30b0a15c2961c28b051a3c4295cc00500ed4ab62e485c2a53f02141a9822f0b8d4a2e0338f371e5e4ae40dc928aa53b013c9274b2d8836105c596528f81c227f2946c0f924854a1e943928d1cda060c738528d8316061474852879d263b2c0c48e769d2b3a5409f8eb2a3f30a3403485c70b8614ec2e491f925790a961528eaf03523ac2901c0c310821b9a6e5c7ad0dc90a866e582a11cf9470602892029ef3051c75f46899e6247f4797468180d20a4406186b10d121b7435686810de6078c95e926324d614ec16b9287069a2acc1aa85ad05553dbe04a826104ca099c0ee926a9e47078c2a5822a9e0301a493182290a963cba73cc0c30b76498a71cc79f0db9377606b80d11c8d372e13a826d1e012ef63cf869e9663165478d4b2d9e3647f478c46bd80ce030c35e8132964f037c06149f98f821c1a382c1431d410fde04b91fd07c23a0c1fb8f688637036c06b8e4e854b06ac0d88eca854309a473c4085810a0024129c6110c0a1fba042c009164e02120b4cf1b0a963d9a042c16924ca02ec04282910012199c950825306361a3c1508f1b012e47f49638f19083a1c1415285a90b621cac2f182c907be39ec1f08f1704da011c1f382a7251a02824a1c7af0d4d1cae6f98ca3049a05bc342d25d054d0a9600480850e0a02ec8fe8f190a7a3c8c15286848e0b037c0688f1d059239ea342c0bb001247f478c841d258e021414886670d0a0a9c3798681177a2cb46f6926f0592178a342c66704da39ec16485e31ab90a962e785ad1e3a0b249378e7b04da2d0a150c0bb0012))) (q (q (ReplayFast.packedGroup 6 0x5c41278f5906a60d3c16b82e906aa3c842e185c70b9214ec73c8f48849f022c33383191e6e02549428261270209947908f7703ba07ac14c824f270a3df2127c06501b210349bd417180de0194268937702e24d441a9834f05ae0ba41aa824f271a170c2e391fd0b9214ec78d8f431cf3035c146931a849f01bc9bb817126a213440b7808b0cd2199c1278687012e0f8494d83e48d0f3dcc2088e78849f05c4037937709a205bc935934f08224e047b9417180de4ddc268817102da05bc0458065075e106c9c4938b08424e3499b8f53019a00ec04b83e107ca0f9c1b9809f0d521a9c3cf87af0d0e1abc00b824f01854e36306860525c20d4c2e382e90ae14e2e0b784d100de4ddc1d7841b2712199c045816f09a2106c73c809707c219a41f2838308160dcc1f3806f0192029412891d51ea909460b6884304a2274273cc0651ea63dcc06c835305ae0ba478d82931cf14e26037926b26e23cc49c3c09707c2170c9bec435019149ae03786690cce49ac04b83e127020f94795929b87064a6c205526b81163cc47a98f73012a4a1413080d904ca3c6c13381dd24d63d0a9bbc4d102de022c333831926ee4d3c04a928504c209940ee81eb27024df49c2c0c9270703941445381812a4dfe132803507c94df60328f731e360364208829926f7171c9bcc53b24d14dde18c84d102de0ebc5a3937501d64dc49598f30a6eb106c268808b0cd2199c976809707c20f941c1840b26df038c06452ed80ca3cc47b98095250a03649b74b4788360ebc268808b00ca2d1c21093711e623bac9b0809707c2035401d83e725da4dce1478f26a6e318343028095250a170c2e385db0ae12d1e20d84d1011619a43339371012e0f841f283e7006a0dcc1c1840b01322d1c421826526c1210e04580d910852d1e1478b46a6e301947798f3101aa0254942936f84ca3c6c0f582991e124db6061803f26d71ac45de8076a6d34c0c7a053679f1211fc76453659d120b247be53639d160b247c053379eb23d5474084d1266d4d8679b8e7d1e6613441648f30a6bf3b247ae80f1063205e29aecf711de24b7c209818507ed4d6e75d8ec1267a0f6a9acc6b701854d1e18c865b0b2a13442698c9f04b2096c7218671066e4d1a9abcec709a23b029aacec908323b029a9c68908323cf29a6d2f726993de67bc8ef0a6a33d447ac91fd09a23d4a9a7c68909a23cda9a6cf2b052e3d7299dd33b1dd54d2e1f383e0a6930f9c213447d88fa1e5a9a3c1e703ca1e5a96dc07b25b63b921edc59507b54bde14a92f6a68b1ab43d6869b00ca4c2a9a1c3e51e614d060c289a8a67f0cdc3cb533d852a0c64009801502f20f4c12d52d180ca4b4299dc1471d6d4b7e96f8f71082a3dea99cc6ad01854cde1648f52a66b0d7c18c8adaa6674c241478f2aa663030c34286ad0f5a1bcc9788f2b04d23c1292dd25b01854cbe06186ad0f5a1bcc1b282aaa65b4a84768932b83c649a2508c4170836284292dd25b05554ca67a585571e814c9e20b841b1ea647f47a85325a64a0a6c14e8f14a64b3c9414c8f5ca427484c7bb532386be338278bc08b1e2e39ec0208185013d4c8616f8796a63f165463c5269a4d2089a77bc419083a3bda98dd31b04514c762ca8f2aa63747dc15553198f6a1e663cc85fa985730ac98bc33b067e31fa98acbfd19c20d04620531386320d1a988cbbd0ded4c3e29d85c6a6130a541458f3ea607159c2e352f7853a3cf2979c74b0cce17242f085671e5e3d047788f51052a035c978c35f05554b5616d8f52a57f051c77e52938a760ed292ac5050859486620f92548b7716ec1144c2b98560cf45f44ef79de647f47784e918f0a1c3a747c417018535ce1908c489083005c06188410d051bae35a82550eaa1baa5a9cb531dc92e8e037848b02712d4e18c8f3c95af1c4c3924a9f818610b425086ac94733c9c18c8f3e8e97025494246f58e961bd2515c60d0c0a4a4a3a6cddb079e35ca384c74d018505660ac814f1d1d05ee3da870882a749940498669251a05ec0d3809925e63a3c0a98eb093c71c841da48318c22181417946ab8e6e1c4c3554815902a2e8c0868994902b042c08789e2902706f41b648118eaa1a2a3d2c01d009a069c0be474d8f0a1aca3a5c74b1d62057c725474b829e052c72746f59d8a3bdc0a38e628d7f01bc35f46978e4219ee1bd83b2832f1a5c3a041458f6a1d3203dc5ff0c22065440b807b14b205140bf80f9032e28e417e82d11455065e0cb812b0c22181417a834f00f701ec0a2c74b1daa065c0ca8813029a050c95f407b8e96065c37a81bd032a2a5c5598813102e196c0bf817b003a03e40e881cd153e01ec274867b0a16053c0a28e488cf713a43ac875f0f6a1d843a687c909ae17bc33d474b832e04ac0ca8a45156618443028339068220c227ac7a70f49065e37a8195148a2a5c55988130bfe1844302819714560b44167805b0e9613d432a834114722d4c17a80f7248a04e472681631dbe122c77084e9153e074425d91dc89eb06540cb8a2b0c2217fc16882cf00b6042437a8a45152e2acc40a88131022205c74e928d01ee491476981370272393416b82e902c6035c7678edf051a340c24586e11dc213dc3aa84f515631ad4061474b832a29145598a59067a0d3c32aced524ca3aea0cbc6f5032a205c0cb8eaf02fe007407c8e8f02ae) (ReplayFast.packedGroup 6 0x152c78b8ee88e57486404581b50a8e0a5c03280c30d621e7c36e872b1c57152c95e472b8cce10842f18547052e022c0328f130b9e1cac7154e038dba1c8404b84e90a8627dc73c83e107ca00a41b980c9108610cc2d885ad1c053cb62a38f511e323d04042868093ef0a5c0328f1d1eaa078c2a5835305ae08aa1fcc0a5254e0dfc0da808b06320fe433a8c9f0c0a47f43068575193216a465186671cf2178a1fcc3f9019a03649b143f99e4a078c14a80972432019406186ad0d5e1eb43d7869b0dce09547a6847d04da0e0c74583f907c5094612883e48a87019404b84f309d20ecc213837307ce0f8a1bfc0a506fe150c3a580091e55150e2a19381254d1e76148829b1e2517ee2d585ad25d605b44fb454781763d722a1c37f254e47f40529219036a022c0328f3d1e223cac14d933b25b21b7414d835305ae3c02267c9e305923d1223ec06526163d921bfd2a7014a48640da808b00ca4cec23e874b269e4bdc061837f07be4d14796437f899e13443a58f3d0cea317c3a58f332432022c0da806525ee030c358879f0e423cf433a8e3b0cb6199c18b831306fe150c2a385fb0f3a1e4c3bf85e31e4e173c2ce8e2aa677025c06580cd01b24d841328027019111f60528339264a4a9c04b9219036a022c03280c30d5a1eb4352933b26fe11f29b5c03b014111f633a80a52432022c0da8339264a019406186b10f3e1c8430292a723fa18342ba84cf0cb64d3c71d8f110a96326418b831306ff01947bc83b906fe11f299dc09701163cf4130826504ce00d40f583e31e1e0f9c571803f01423a2a1a4c35b06914a9e05284d11ef64cec7988297243206d40458065254e4dac06152a7814a13447bd933b1e620a5c358879f0dba4db47a9835305ae4a9c0048f1aa6db1acc3c2870f1ef60a5c0da83190cea0d241ad8f42a67702942688f7b243206d4045933b26d7035c7a153438a9215143cb533b80ca025494282651e36009c01a81dd053649a429d83c102d14a9e032926282e30b6478d40a582e2029404b91fd07c20f947b683e706e605ac7be86e9812e0f94014938682d7103c06c85c30b8e172429d842923a63de2052c16b02e23ddc052808b00ea170c2ed8f4915923cdc37481b3254e06a47ac806f1df20d4c07582e90192091c3ff46e98516035c2e3853b00ca3a147b693031e42078c95e92690dba0f443cf86e904b53a1606b841525a105ae0b88f771efa103406c80650b8617240b58f371d0a02f40d992a71eb20d4c1a782d705d20d547a48f2125770aac8fb92629d0b171c29d81711eee103406c808b00ca3a1494d8f6d26063c84149932aa537103403292ba9ef301941da416b8b8617242e381711efa0364052808b00ca199c04a928504c209947908267004e07ac0648f490bce0a2414686850b0a028c0b5895e9d0b3ddc20680d901160194390879f0d62030c1458f4898ab019494282651e4207ac14c936d1e19278e06b80cd1cfd210e03289e28df34dac061468781861ab43d68731085105c626881b5011601940b886870b86171c2e4853b159239e47a98f311e860d3c06b828b06aa0aac37b86f90f3e1d5436e86b5257a030c78d841b26063d9a343c0a50cd2199c343809707c20f9401483830192102c071852118be13a462a46878b8e170c0b8884309a206d40458f530d0e199c2f3855904a52d1e0a38ef2908713440da808b0cce170c2e38b47012e0f849c083e507ce3ccc34483731086179c793855925852d1e7a98f731e6203642088095250a3c6c7b78f4282e3134405281710842170c2e3853b15922d1c73c87fd95924e0c74280c900e201cc96287fc9d0b3d0c3338e84968f13440da808b0d124d84793841b019a0a3c9684ac9812a0994013937482e34cec19c86690cce05c41258295168e025c8fe83e107ca170c1f38035005200841b983830b92032420580cb01c6029c564821726863de25a3c171052a4cec26881b5011601949ab8f7301b2104406186ad0d621eb43cf87310e421b742e185c70b9214ec94d8f6726063c6c17081e3045505c626881b5011605c45a3809700520f9299dc4d1014a199c037933b0b864dd49bb8f311e864e0c0648e8581223a14142826d10494e0e7a18f310672199c07580e51de60dbc9bece85050a4dee1369334a6ef025c9be83e0a6eb199c04a826104ca03240f59382a67701bc19c81b5011601943348667168e092c14a933b012e47f41f083e50192170c1f3803500420dcc1c180cb0b92102c07180a71592085c9a18f691de23d042089330a68706d404580650836210c77a93311e894cee26881b5011601947b980d90822030c35686b10f5a1e7c39887210dba170c2e385c90a764a6c7b39303257a3c6a94dc41101b2019421684e7077149ae1d98f0b88f204e25a3c4d1036a022c0b893810d124dd45a341719ee6104497640a582e202940a68ec6849f172415540a5814a170c1278e79812e0f841f2843504a300a4064424f8b8e14ec12784d102e205bc0458f531e86035c129874b26063cc47b3828b08364b42052c6671cf2025c1f0866907ca0e0c2058373004200a401a83e7270247f412781710192038c05380a51592085c99d929b04a23c2c7aa926b1e894a6e9a88f071e8249ae13492ca9cf305c40a69356849f134418c9377004e008c0148265268505c60b7806500de)) (q (ReplayFast.packedGroup 6 0x3d7c0208f41084e0fdc13680a083cf02940f384ff08560f247b382a9091238c476043c9814a0abc0f3842b09f60c6420c840d07920f446338e3706913cb619c8f691e824724778836f1c830d7c6244e378cce170c2e384311ed2155c2f3442b89f610542078f7323921444779815f1ee9079e157829503660294045806501861abc3d786c50dce1c9c0f3842b03ca3d9c1548ec109fe1224718c14f1ee910ae0f382af052a022c0d9806501861ab43d686f30672029427f8479069238c4783842b04b23d9c1548ec09c63170c2e38559253e4bca1a4c4ff1ee20d24244814f1f0d10ae05284fb0a0213fc23c82af052a022c0d9806501861abc3d786e70d5a1eb4398831909ca3c1c0f1825b079e09641a4837d0b7a1724215867b0862313a33dce151d850df6032937886933dc41548ec884b306cc045834883cf0abc14a808b0366019406186b10f3e1c8435787af0e4e1b9c3628319014a139432d867b03ca390427f847907661b9c362808b002600541be817304aa0cdc8e141e586320a540d9808b0cb6134c99e859507ae096c4518259193e0f9c00881e103ce0794133867102e6060419b809b0f2e38c471b8057016919ee15783190cce3cb433d8f7b0b861ff479ac5c70ab2179a796c2af052a022c0d9806501861ac43cf86dd0cf63c6c78fc2d924c53c5e280842c8cf70abc14a808b0366019406186b10f3e1c8435787af0dce1b14052933d13ed0abe0d980a501160abc04b83e5006a19ec1328ca3878e1a2420e840f1e7a1ba4799467b812e0f9401a82650cf52d1e03283b28cf713ec280809707ca0dcc1f083e7078e019434489f70e3a1c843d6879f0e621ac421380c31e661ba497b42af814a0d6433d82af25be104c20c82a91ee64d548e48b46855f19ec14e81b3014a022c03280c30d621e7c39082af0e963cc46518e799e5e0aa475b84ff0912053c79a4ca386f627de0328e78855f19ec14e808b036602945598ca31e0e0abc7b382a913ee3b02157c0a50366022c78384d3055d3c1e78c82a91d6a13fc244814f1e3d0abe14e8065055e030a36acf47029e3ae2157c0950cd2199c130826504ce009c0ee81eb05120abc27f84fb01922b2424480e30a450abe358879f0dba1ab43d686f30daa0a74032865b1c7e3d04783803f040a089c1518225055e0cb49a14ca3853a06cc04580650186328c7014e7989fe11e41d94e03812a1ab43d6869b00ca09940f58eff007e01da651c09500ca152c1328c5583ba49a2559c29d011606cc03280c30d621e7c3908f311e222acc79782a913ee3ada559c06506f6152c521d2c1077519ee05283591ef619ec96f840d05523e0476491c9257d19ee79e8095250a0ce499281b30116019406186ad0f5a1a6c33d49f789fe03c417084790d7919ee04a806500ee00ec01f8e8b259a3c3a1acc1b30116019433d874b26063cbc3c383590e421e7c3589373018519ee27f86b50cf61e1c15484890a863cd40a78eb68f0f1cac7b38f2f081a4dc47b4472b875e10542078f3126e23dca35ac28f05323c4a33dc1b30116019406186b10f3e1c8436e83590a920fe698783f88a9313fc23c81b301160aa42a18f1106923ada2a1c6670b86171c2ab8ac90bcd0fe60328f191e5e025413281dd044d0d6627f847900ca19ec1d78f3126e24bb21a4c0f105c21af2052c60d0c0a02941a48f8906b247f47b683f90a9215147ac854302de00240428f210aea16e62a58a428a873e242a18297083a022c03281e30a9649a22a2c549011606cc18c85448a93033406c93648a8b3e2414b91fd1eda107404b806501861ab43d686a51e924b4427b8f7d0592133c74444f78cce10842e785e3194616c464d43f9814a0d247c4835923fa3db420e808b1e6e15141fc8f59036613da2a2d33b06b113de04b8c5486b30d241ac80d71e910d6605283491f123ddc20c83591eb20fe479b859509ee150e0048f2089ef02941a48f8907f23cdc04581671e920214559868109ee29121fcc065012a4a141e68f2104ca0d4c1a782670536077416b8355044a1b643d686f305463d221acc0a506923e2420c808b00ca06cc14e80c30d5e1ebc36286e706b21d2c79b859506324d1c12d801102e50d6605283491f12106404581b300ca0a7406186af0f5e1b9c79083591e6e165418c81e304b50d661a48f21014a3e2420c808b036601942698f4906b2173c5648f7c86ff164c3cb4359812a0a7406186b10f3e1b7435687ad0de6390c32d82ab0d0a0d64133826303ba49a411285490a8a4c821a4c0a5254e0dfc1fc83490a86033406c8009266d150e1bf80a5254e0fe41a48547052e025c90c81b50116019406186ad0d621ad43d6879f0eaa1a9439887210f0e002479f93510a86133c99b45438a86173c2dc809700ca1cac2d489f68e57025c032872a93ef10b421484e707ce0ecc1b983e2908716a46b04349836a022c18c8349019a0364421936286930d24421c67518bd1cae7bc83b906e6139c9a483e28693486414a806501861acc3c2870f0d621e7c39086ad0f5a1cc435291fd1ee23d34395854306911cae04b9363099f09b49a5936a87f34a9c1fc80d701b2133a1fcc37f014a0fe42a38297254e47f404b9219036a022c03280c30d5a1ac43d6879f0d4a1cc436e8f2d1c061cac4fb82c907be0f841f283e700520dcc064884301d6) (q (ReplayFast.packedGroup 6 0x3e1c23c85010d3d3dd67b581690e964d3405284210cce178c7ae808b00ca030c35686af0f5a1ebc39887271eea151c79585cf1c6e2484214934b1ea53dd67b581690e964d34045806501861abc3d786c50d5a1eb4398869b014a108433385e31eba3dd418c8f5e9eeb3cf42e78df3085a19d428084fb1e6d05a621086671ed6178c1d780a5011601943068605264a15d40b480c30366151c7c38f3e82d30ebc302860d0aea4c9421086670bc61ab435887ad0f3e1a6c39086dd02d211e427f8f6d1f0e4d9c0378f749f0f173c79a4f7588f20194792936700ee001411282d702793db61d786050c1a15d479f8f131e9a3d2433a854b1bd53dae1d78421014a1b949628a649ecb02946294f0b8116019498480c30d621e7c39086af0f5e1b1412580a51472224c0bc80ed002603c41d98f0b1d713d86045806501861ac43cf86dd0d5e1ebc36286ad0f5a1bcc34d80a51e223cac1ce80770a76000c00285bd02f208942e4833b055537b67a985951bd93d7e052808b00ca05e400180769ebb28e47a68c7918fe3d1e2d58c7a8d830ebc79b8f311d6e0dec945847f0d822b5c1d94f359be637b42d88de69533173c54c4f2d9e7e3c5c7a6479da64a1e7405d4f1f85263c4a78bc3190cea31fa71fcf6d1e6e3e248fe8319263e3dda2a2c0a501163e2479b85451eee38de1bd83da9c6306cc0da8f588b7716ec0614c958526498a633c095263a247a571c0a502ce19a496f8f69059247240d1935d13992abe0f18c7918fe05dc0bc82550b2e19cc07a80f3267d2a7e3d787268e4b02540644681812e0f820b4c06502d116e6208840d2425113616c822a873b019406186ad0f5a1a6c03b800524d10a5e33a8d4284a3025c12841e78632314a0b4c3af07660ee41b9837b0d7205a47bd40a5814a0e7405281e7089a00241a785c70ab24a7c1b841e78b720a5c05284fb09ca079c22686812392144439282a9247d1a062d3808501163c747a28f690cf647f40d88f7308321a047b78f328e4b3bc40af8f6a83cf16e414b80a503ce151c22686991e3a3d1414684f68d331a641a745b98b721c94004844c8e4b1084372c66718cd16e62108297014a13ec28084ff08f2079c33385b90a8e104c22685e30f3a02142fd82a90dca173c392816f148d1c962e784130116019454f46e58116059c78992971d7203c416e86bc8bf7108433385e30c1a18142fd8f408b73108414b86670b72170c2e385e70aee155c994828d1e3116e62108297089a13de0328667069e0d4c2e185c706aa0b5c2e485e70a7615dc2ab932926363c62226c297014a13fc0f38f510552122475d814f1ead0a5e05284fb03ce0a5c22684f7001210bc0af83dc89ef0ebc05284fb09fe079c04586050cce183c2e185c713ee14ec2ac85e7253e1ba42888aaf093e4e3479f93091d0a3d4a226c297075e079c052808b00ca1834302844d0a8e15d420e871b0f3a1c843cf86b1018606a40b783dd010a13dc8e485b91dd113de30283af0c1a15d43338f1d0bc6152c1e4444d852e029427f847903ce0ebc35b80650c1a18142e185c70b9214ec2b885db1eaa3d14226834f076e0d5427b46b78c1a18142e185c70ae2176c78e828d1e8913de39282ab0e261bea226c37306f61ae47b9442f9eaa14447ab43dd9eaa47247774297814a13ec28084ff08f2079c0458065081e0f743a589710a8e00247958f3f052e173c21687350e6e1e7c38987210d6e0ee4061816f09ed0f7620780a509f6140427f847903ce022c0328ae30a8e1e74217816f018611341ee442f8c0a0ebc3068575085e1b92571c06512e12abe0b381a9054a3bbc1748352955b12ec1d249f78e9613ec27f86050c1e3ccc795851106a60ba424f4971881e170c2e385c90d3f14ec34f471b883a0ebc27f847900ca1c6c1b9837b0d7205a41dc471b883a27da372c41d25d61a7e1dc91d308590f7620e83af0d5a1ac43d6879f0e621c8421383b307720f9c1b983dd02d11a762e48c9f0b5a0f222fdc5cf0aea2ab455785b115691136358879f0e421ab43d6873100ca0dec94d83b30a9611e478984f90b9e3c5a217c54b09ee3c4a1e4d2eb1929079e05281e7073b035406b80d9055f3bb48e48f4483cb1b14373872703c9079e0528667055e092c14a831903ce0f1c04b91fd07c213ec1e48ae3073a3d041f283f71c6e3cb404c826d24a616d41428af287cb199c210841318ce494a1cec097014a0f941c191fd1ebe38fc27d850106e60f841f383c70496139404581670cd2196c3338f190bf6169c7a0839d07ee3da404c826d23920a1477881a3030a25c21cec1e30082019403b869b0d3a1a7c3d687af0f3e1b64372871b0e6a089c12d8255073a10bc295826b0af211322fdc09707c247f41e381670cd2183430292530aea104c1fb8f6901324724218935d034626e42fd89bc95c70f2405281e7055e0c6414a8667083a103c5718b470dd2319e79a85c2968f025c1f2838309f60f8418c824b0672199c5a382c9239210c4142836f18ce316c56e829f1871319e3348167034639fc9a08eec968f0a540328f1d1ec2010403b869b0f5a1b6478f4ae3812e02941f0808b02ce19a457193631f02472477e81a326810f2605281e709f6140427f8479012e0f941c1837307c20f9c8fe82af052a06cc045806501861ab435887ad0f3e1a943988721168e) (ReplayFast.packedGroup 6 0xd247a88f150a8e47f47a992bd07b614ec1bb91cd1e9d0d260528003264a0f94045831918f205e4008825504da0fdc1a48b311e490d2600183e50116029418c817901da224c63f806524c64af416b8349026e4d7a0b4c00302d23d545648f2a82d3000c0b48f1115923c720b4c00307ca022c032824f264a03cc05283f902d211f21a4c5b10b5a0d2463c447d852e093c07980a51e7a1a2479783c700e62acc71f867512520324075836f26463baa1fcc6671e66178c7c083f90a76388479a43f9812a030c35687ad0de616ec93482d703ba30ac1318267054505a604a816901e50a5e00183e501160194127932501861ac43cf86dd0d5e1ebc37386c50d5a1eb434d80f3014a0ebc14b83f908fa0c6478a8e2b0a8d11f6302860d0aea02940458c7918fe22540bc817718ee004407781810b620954756847d04ce09b402e8e8b0bf7039405643f98c0a093c30683af0aea4c9400183e501e60294045806507f23c547958547012a152c6f292691bd607742d584f784c6099c34243f98006093c1f2808b00ca4c9406183f91c063c421fcc0a50006093c14b86050c1a0ebc2ba83e50116019499280c30d621e7c36e8ac9075e3cf4780854b18ee0d046f5416984ca05a413042978c0a18341d785750cce3c742f18f810a961a7c6f3424f80060f940458065052e0fe498480c30d5a1eb434d824f09ee3d4478a81e306fa47349858f4e89ef022c03280c30d5e1ebc37386c501e6029418c8c7f112a05e40bb801103020954133826d04d213dc2dcc06501861ac43cf86dd0d5a1eb4379926306fa0cfc3d8424f80060f94045806507f24c2406186b10f3e1b7435687ad0de603cc0528f1d1eaa078c931837d05ae16f4615824e87f3000c1f2829707f23d442a18f2a87f3000c1f280f3014a022c03286110c0a0a3c06186ad0f5a1bcc2e185c905560bcc61543e5836606a41ee8e30852f0a5c1f2930901e60294045806501861abc3d786c50dce0fe478a8319112a05e40bb801103020954133826d04d213de73d8dd51dfd0fe6358879f0dba1ab43d686f300ca498c95e82d70a7615042de85c90bb60aac6158f5a87cb000c05286110c0a3d5418c82f306d630ac6204297875e03cc001829726e21adc79581b31ec10a5e07980031e3a3ccc7aa8299012a099413081b302d307741338f1881e7000c0528f4501e605a47a68085052e284c56492a31e4d0a5e0048f13010a3d343068605075e152c2ba8a9482d303cc0018f450116019456483530b8e3c9c16b853b02d24da4789869905263d240da85ba82d30ebc9c6814d1d7103ce0018f4502d203cc7a080a50daa3d2479681e795923c9a079cf3f0366022c03281691e9a0a7406186b10f3e1c8405281e70e9603ca0f3cf4d0e363db20b4cf3f036605a43a580f326d105a679f81b31c7a029404580650cb61ad478980c30d5e1ebc36286e702d23d0450985430daa3c9c51c8aaf1e9105a679f81b300063d141d7937101e73c2c7934003814a18443028421000603042078413081a16e492983e509ee05a48fe82a91ea63c6c079835882d3103c20680a51ea23d9c9c081e7194503ce17d8ec106320b845f440038842029433380f30bc6000c05d8085153205a40798003001202ec04285fb0f3a022c0b380651e260a5c06181b5252e0aa47a4429780ca1ac43cf86dd052e3c9c04a826506a6077492c4297a3fa3d0c05285951a79000e210866701e6178c0b480a5052e000c3a58ded07f2173c3cc8c7b1c7e0c6473c43f981e6000c3a5934d0116019405281690842199c2f182971bda06cc06186af0f5e1b1435687ad0d36059c7ae4003852e108433380f30bc605a40528771000606cc0d883f91c61000e0799325052e108433385e302d2029404580650006151c78a8ded0b9e3e1c04a853b0d0a49a41eac2672609000e07993250116019406186ad0f5a1bcc14b84210cce178c05280030b9e37cc63d8349867a0aaa001c349012a03cc992808b00ca030c35687ad0d3605a414b92531e4a01dc045806501861abc3d787270d8a029401c80070006001401d83d502ea3c6474583e70302099c05a434981e64c94045806501861abc3d787270dce1b1405281690842199c2f182970ee247f44bd84ff1e0e0d24559849708f209649ad4ded8a8e3d4479585cf23fa37b27aecb531ebd3c7e1308f2a9e33022c03280c30d621e7c36e80a524be4c5c112497b8842199c07985e302d202940b38e3f0f322d4c7b247998b9e19d46f947718c1a18147b885751f0d0a5e07981691e7e3d047a686d5052e3d2236ac4ff092e122436a4297814a0a5a079c169084203cc372877109ee4b0c14685431e311dc67a08543260613dc78f8f2681e71084372816901e606cc0d88e311ea20fe61548eba81e705a421080f301160fe47a88f150a860a3479581e306fa171a1fcc3f906323d921fcc421011601940b480f3051e030c358879f0dba3d842a183f881e7169c052808b00ca196c3338f3f1e8238f40d991fd0a863d0c9818f2714723c4c35a81e318f231fc1be80c30b2e16f463b86af0bce18cc3d785770a9a1b143b881790f6a03d4079879882d31084052860d0c0a199c1d78f6b0bc605a400480bb0aea3e1c79a8f130a961a7e4bd8de482d310843338f6b0bc6029403281690e963d747ba81b31c62151c27f84fb0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e334869e82d71ad40018edb1db23b3c0b584ff092e1224757814f1dbd05ae0018ed90a863b440f1807b0b2e023c76980d71c66019432d80a51dc2284493480c306fa16e435885bd0f3e172436e868524c609ac126863b05be31fc2668796802719a40b58093106605fc01280f900261b94064869f81d603940d3401382d64994308860505f6004a344c0030c0a183c0db81ad014a3ac427f84fb039f144c24f40d581aa035c41c89e282a73ad40a08e968027024c0bf8025006220cc93283af0c1a18142e385c3258a0324132853b0ae2032c2ed801309f6073c0a940138d6a0ebc00186050c1e029425180131e363b047bb847f05c228da009c065011e10540098f3326563c720b5c0031da63b6c147808f02d61b942e3853b1d0a06b405291c91d9505ae1bd83af000601ec30686050b8e170c96285710bb63b740b583cf14c919ee98493331e4d17ee049817f01f249942fd81e706b3024c0bf80f924ca000c03d859506b117ee049817f01f249941e5454580064b6a267d26502fe00c407c8265099d0b261648ebe899f000c03d8359079616540f3447d8b2a3ada1e5cec906ef050475641e783ce3b021acc1691d6d0d2676c926502fe3afc07c82c982823a7a0f3c1411d4105a60a08e9881e70ecc060cac70d3502960db81bb1d8e4994770401380ca023c952929a8007000c065801313c6024493e40138006036406b80f31e7e0c6405280cb13c6024444980c88007029400980c103ce000c05d8009010a0a5c1ac841d15920d249a9400383ce004c00180a5069e0d4c2e385c306aa0b5c2e4816905921ba41bb80c10d320f2c2158b2d1e4110ae03292ba87973d0c20b8f488593000c00981e702d2170c2e380a50cce3d1437285e71e3a16148fc8a41049a2a5a0b4c0f302ea05a43748f31082e1a6479b41e7802602940f382c924320a5c1ac83cb063231e463f85b51f1247241b78efd07ef0d7c62043cb80260b2490c8003260e151c7ac91fd083a2b8a164c1e7002611f4164807126061ba41e58f51082a3d4a1e5c5c30dd2029418c87fd18f222541e580c9086a3182164c47d002601d416483f7264e3d647a884ff2392125c24486f487ef02941eec83106d60fe2164c47d07ee079c0098003014a059c3348415083610ac7ac8f5307ba472416481a31d0206144e6442b8026106c20a8003014a0c642678b470855133e12586671eee0b241428e8904da2b9223ec1e70026000c05286110c0a3d5437283191e3a11f47b491fd1ee6105c33d8e1505c20bec5f4447d80261b94001841508363dcc5a38f7c87ef004c0018f4507ee4da437484151e850fde79f80031e8a079c00980a50c2218141fb8f411426105c7a491c905520dbc17d83f998564c521fbc0130006105420d8f43168e3d220f3c01300060294308860503ce486414b835907b6107420c9353012a4a1490991c915c60dbc77b91fd05520bec7a983e586be4c521edc6110c0a151c79e8f89012a4a148e4836f1dfa0d7c179931486b3004c90c80031f023df420e841915c647f47b9429796723d320f3c01302ea3cac0f38689078e105c1ac8f3683cf328c3954175a702150c3c340f383ce3d12009c0a501e6004c0ba80bb001202143ce82970693019403a860d0c0a290454d8a970b6209342ca85ab152a21148fe8574852f004c0ba80090f3a021405d80f300060294045816700ca1834302816915923c4454d8a970b622a542ba83af0d12316494a8b37018505d60098003014a0d3c1a982970692171c0ba837780e208bc1b8880b0d7505d6009800301e605d414582970692170c2e4834f06aa022c03286991e4206d492d43498dca3c7214bc0f302ea0a2c009824f86a60b5c1a7835500ca498c36c81798f5a1bcc95682aa82eb004c1a982d7067203cc001806502d21ba4564817526060ba44fb86c11e5d05d60798003002605a456492e10b8e14ec3748f3106a60b5c045816700ca18343028f110d3215c496185bb18b24aa20b4c35305ae0d3c1aa80651e66025494283cd04ca3c7413381dd051a49d2009c0f300060294045806507ca05a43a5933301861abc3d786c50dce1c9c127829707f205e47aa85471ea247f47a98c670b2a0f6c1ec8013002a0f9c0ba82570302099c1368e8101ca02ca0bcd33307ca022c18c8c79112a05e40bb8349002203bc078818104aa099c136826907ee0ddc9ad8f170b2a38fc1548f6687f30a5c127800307ca022c03280f302d21d2c99980c30d5e1ebc39386ad0f5a1a9405283f91eaa151c71b8f53012e0b242678e8087f30a5c127800307ca022c03280f302d21d2c99980c30d621e7c39086af0f5e1c9c37386c5014a0c6463c8c7f112a05e40bb8013002203bc0c0825504ce09b4134834906ee3c5c2d88a430a890dde7568e8b1e1e016c2fd434998fe31e433385e31e8e3e0214bc24f00060f94045806501e605a43a5933301861ab43d686f3014a3cf4795933306d60d6c66e8ce10b560aaa127c00307ca022c03280f302d21d2c99980c30d5e1ebc37386c5049e0a5c2e393030a764b447a8429780e202940458319112a05e4008825504da1b9437485c701921ff429d80e526063a14741424f8e96171c981853b25a23cba0b4c00307ca03cc052808b00ca093c99280c30d5a1abc35887ad0f5e1e7c37986c50dce1c9c36e829702d2) (ReplayFast.packedGroup 6 0xdfe2068b26854b13fc23c84e500d21ad43348667050a101c152831906fe3d14743826d15da2b941e78ade86ff01a40d9808b081a0dfc73f80df018609643588e6f0f3e1a5c5ed437f8632039c03683eb15be09b413892c71e050a9627f84790d6a06cc0458f271cfa3ccc068840d018615243588f2f0f3e1a5a0b9c0690d6a06cc15283590632078c1bb8f7d081a039c0458f4901be030c35787af0d8a1b9c12a826713fa495c0c08ea901df03bc0b9435986ee3cda152c6690cce0a1420382a506320df41ac8f451efa09b42688ae486fb3a241bbc4d107b90d661f58adf18c209b42688f48854b18443028e7d1e6e3ccc26883eb18c235bc1a082f3183d05de127806d0f020712078c0e100d206cc045827d0632078c1ac86af0f5e1b14373825504ce27f4152818102ee05cc078935686b30d247a28ef51efa036c7474349881a030c06f80dd1dd90a960708b3c84fb19a42908f271dd63cdc799835f09a2141466b41c586de19a430886050cce101c0d181c509f613fc291848b05f609f20e2c667050a19a4290834906320a9426889af18c231d46208ae50136071473b43498cd214847938e7d1dd63cdc79983eb06be141465e424f8d6a06cc04580031ca6398472a8e5700d2037c206831903c6030c35786b30f5e1e1436286e70e1e0954133826d04d2391c728809100ae093c92b80e31c9202b4077818102e5093e18c81b3000619a4727824f06be13ec27f93130a460b842458e4a8627199c2ef8f811d163e341f58d74859316546b940bd89a23c5c05e427d8cd2199c20381a305920c640f3831305c23c74774827d1cf50c4e7588ec304fa39ba164cf331dd63c4473e8eb707d6061417089a2854b3a2477c8f7d04fb06141f589aa849f19a42908003239e39947308e4f0a0a31d20f3cbef17d20f3c5f341dd862e0c4c338879682d726944ce833d133d05a618b831309a60566338837e817b3e2433480bc82a700ac06440bd8a4202f47c040d585b23c9205ec3191e2e31d42828efc81774ba48f640b7809a478a009ca2b0b7d000e05b800302b2004a05bc003002602dc049807110660d3c1b881cd019102de009800306a60ba43a580d5054a4aa40b485448007004c0b58153012e000c05b937f1da102de0018ed31d9e054c8fe8ed9078e035405f80b7017a004c03281dd01761a3c34692bc83bb035405b80bd049e004a0a9c1e702a505ae932825282a7035405b80bd0026000c0328ecf1da6054c04a83cd04ca099c1a7835303ba4a0a0a9c00301aa02dc05e80130a8a093c76840d5802605ac06a815302b3056400440d581aa09f20a9c1e702d647f4009800300ca18343028ecf1db23b4c1468153017602142ba841d0a964cb44078f6e82d705ac0a6801306a60ba400181571d3905ae00986110c0a05ac13e92650fdd09f606b80031da505ae00986110c0a05ac1a9827d24ca0bda13ec0031d9e0a34769416b82d6079e9328253002505ae00980031da63b6c767816b082e103477086991db905ae0018edb011e004c03280c31ede1ac42d98ed08027000c00992fa82d3472437240f3882a4c0c7a8401380060194009809723fa03cc038874b0cf605640b480b7017e06b405284ff09f61ae41f0868908f20dcc1f392651da63b647728ecb0a2a0ecc76e871d0942079a0b4d1fd012e000c0b492611db105a604b816924c205aa0f3c5cf085105ae00180651da63abc9508ee501ae107406186b10f3e1c8435c8373076611e423f84ff1dc105a6001806524ca3b4c9508ee501ae107406186b10f3e1c8435c803306e649aa0acc071270e1b92079c01323fa000c0328159016e02fc05284ff0d721a2423c83730706499476b8ed9008203cc03b4159802647f404b80030692004c04b92610d6a054c1e3800300ca3b947698ecf0d1e107406b839d0d1a00341134153a3fa000c03293810d7200cc1c192431dae3b4c76c8ecf25423b4402080d700ee1a6c3d686ad0db2030c95e840f0a76150476e85bd0bb63b8a009c01302a61d2c2a2809302fe03e493281e70026054c3a58545012605fc07c9265000601ec3a5816882a705ac0098003264a0ddc049926502fe03e40a981b7014a056475f4153802605ac9928377012605fc07c926503ce004c992816b06ee4994308860505f6000c03d83590496054c14b841708320f4420683db1f01054e94c809302fe03e406a926507960b240a9808f00ca030c358879f0dba1ab43d686f30d4a099c001807b054e497c2d48c2b24d208a41e7800503be0b840508eb304fa39ba1acc09302fe03e4932835907950dde0018ee50a8a3b4c76d8ed91d9e023c20c8377036e02941548eae86ef035c04a800300f6019406186ad0d621eb43cf869b0dba0ddc75782e10b7608942d481dd09ed0dde06b8095239601cc032813705ae4ae4112416b802605ac3a585fb0a8905a61a281690b2a0dda1a2c47d1d910b7e7a18f270b2a3d320b5c013264a05ac04984ce82d70ebc302860d0aea4b7c00186671dca3b4c76d8ecf0a9605ac0d680a51d9647242f18edd0792173c1a28e2482d7152c04780031da6035c03282d90b75004e001801302d601c437293031db2024c419817f019203e416f415989fe12240ac8ec485933ae40a08e9a82d7004c0b5809324ca20cc0bf802501f2199c2e385c301920b7c2f385570591)) (q (ReplayFast.packedGroup 6 0x1ab43d686f324be4bc413385a918aa098a0bcced51d9e01ec308860502f210541e88ed907b60f920bcc08f255a036c0d6806902e7030c35687ad0de64bc20b5c0bd1da63b2c06d8ed506be06b41b78ecf00d23b6c04786b50c2218147708a1101861ac43cf86dd05e6035616c88711a0502f605e80d506d6000c0b58e5882e3014c8e340d5817a3c5479f828d00d23d4c0458eef0352036c06a8547260e030c35687ad0de605c41b282ab0b9e13ec0b0842e82e33bbc0d4808b1e7e036c78a8069051a4c1c06186ad0f5a1bcc2a3836f1ea6000c72c8f5909a205c4074817323ae3c140ef836524d20aac2d48cdc82e7151c79f860d0c0a199c2f0856d1eb6173479a41719eb2151c7778f3f0cd2199c2f18f550a4214142e78dd681ab3cfc77780db03520dbc78a828d00d2022c1b281731eb203540bc80c3082a05c47a8417981b60a340bc86ac81ab3cfc77780db06921ab435887ad0f3e1bcc39080d5055505ce045841709a2497c45b8c4119ba099c1268f1e82e313ec21782a902963aea06ac40d0b9217442de8f5b0a76155c27f8f5108f24ad205ec003017a035472f836b02d7039c03692e703a903560b98667017a05c48e485e30c2218141b580d503ca05ac17981cb86b607742e781cb1e3907766258d07068230120e5d2ef0b560b64604416b84960dac33391c90bc619a430886050cb63c4c71e82f307ba0b640e5832106ae0f3c33287b90f261bbc0f38407013209e40b5833d03b905ae5fa816b15b1079e0f3833d184507960b980bd02e247241b580d50c2218140f282f3049e0874788424f86320b2210ece3b049d03be7998e87063209b41ad8ada81ab1ad40d9808b1e9a3c947c08069081a037c06186af0d621ebc3cf86c50dce1b74077809501aa0d6c10e83d5044903be0018e6901ce06cc0458f3d16a6078c12a826704da3a2c4fe9257030203bc75642598006395473083190b2a48f20b8c1730c2218141b582591e863dec7bb867505e605c41ad8c0884b30dac0b986110c0a0a5c1f083771e42390c179824f86b60b640e541eb800639548e78f171cc907762d58bf082d70fe40b6833d02d602ac61141cb87f2134c32d81dd25dd071616f8a391ae502f600180bd1cbe071477980031cbe0dbc078c1cb009a03841ac40bd86de05cc05e81eb049e03c412c835b1dfa38d477486110c0a196c13e82a905f63ac41fc92ef05c2134c0eec59317c60774604427d9dfa38d4774860d0c0a196c2ba8ef10a96336c6238cfd02d233e212cc6b50006096497e8e5284b309f497e81b30116036c034841901861ac43cf8721000613fc23c82591c960aa495b8e5c84fb000c97e8e68849f0dbc0b9824f25fa09f214bc3771f1109f60018e691c9e473c732835f0cea3382127c36f0cd2068c12783771df1093e32d835f049e0ddc7218e8904c306144e089a7139205a44e2424f9f123a2c2688185138107ae0018e57038b4bf4078417780d21132078c0950cce499c13040bd86de05cc0f280f100da1e0405e41598ba23e3205ec17306de07943348667050a068c0ac83c9017a0dbc35a81c509f614041e541598cce0a1432d8f3d1c763bac73e835f030a27044b989a7139227142698329062e0562078c0031cd2395472785950632390205ec17306de09f4152824f02ee1ad407880bd1e41079635a86110c0a0b7c7898f2714720a5c7a6889f193e31e46248675067e07941908f490f5e0bec36d82a91e463d020b9c66702e602541308265004e07ac144936f02e6199c04a826104ca07ac144802704ce092c0ba86b50366022c23e83f70006394c727831b00d20d7c92f447d8006395c1fbc0e101910f26774937b1cf50a961e482a484fb0dbc78883c904f905ce308860502e63d0c798831905e60dac0b8835b17c50df606f841101850d6600191e11cbd072e7988f430cce4df20b9c173039647241ac83f706fa11f402691ee88fb472400191cf07b90df618c86b50366022c333828506fa09b40688ae510462bb426883d11e42030c0f186ea87ef47241f04359a3920d620e5c1730d6a06cc045800306de0fdc7298f111e263ba403680e906320d7c06d8883189231041e884d101863c8435684fb0f5a140436881cb0306061474b8e7b00aa01f21fbc36f02e601a41e483f7063211f41ad8c3888ff0d7c61c447d82e601a41e4836f07ee0c64776835d18710fde27d850106de1ad47938eeb06be036c1ee8c390366022c308860502da072c36987850d66030c1e8878718060f6e15482fa879701a40d9808b0cd2199c14281a307960c640f183f707b611f473b826d01a22bb412a83d1240511f623e9335054201448e3447d8006393c9bd8e4687ef0c647768e7f030a0d744d343cb8366022c7938e7d1dd60614068835f039627144e086d307a21c221e4c06906de1ad40d9808b049e0f2c18c83e107ba134477c835f01b631241e880c30d661e1438783c887c30ddc7a443cb813210849b083dc849f19a433382850346093c18c83cb07b6134477c937b1d110f6e6208ae506be09b473b43cb9dda39fc7a4818509a226ba127cf271cfa3bac79b818506be13444e041778006395472b8e4f239e0c641fb4173849e05cc788831902ee02dc7898f111e3a19a43338285080e39ec1f5826d15bd0a961bb8f2082e7093c0bb8173016e0a921e4c2d92625) (q (ReplayFast.packedGroup 6 0x30245f1886f036e019c147816700f6036c0248f312532099c95885b502ea3dea024d263049a4a02021c07d0126000c024817f004a010c72c80e7019101fe5698ad1067a2b62021c07d0092010c073809302fe00940644049811e01f40b386110c0a499417a807b06d602dc03f80490caa3bbc79f80670356020478a874b047219ec7958f050b2a09a42a380f3256102061b281670caa06ac033808f00f60b741468bfd17c60f449588267049a4a64795404980fe01f405b808f02ce1844302926505ea01ec1b583f907a201243a582390cf60204921867b02ce1844302926505ea01ec1b580f9252202f40db806705b60292040c08f24ca3ac475c809d06be02ea024c07d0c22181493282f506d601fc05b8081009102f60a18e92814b036c1af925f17c6093409f8e98810349940b3807b0102029404986690bfe1844419817f006203e40d382d10156086a03fc07d016e01f4052806d012619a4419817f01f2491c0d3404986de4994308860505f6023c0b3819507f20f441e9926500fe1ad404e809302fe03b407c80bd1dd23b9c74982e103be0124112801710221b8205ec09302fe03e40db86b524ca01fc05e80db06be497c1339299027e3a541348e98817b04fc74d409da4ca3ac475c8eb3035a036c1af925f04ce09a494c8eb68087023c4198193030249ec93280031cae392c6ee8e471c920a3c03381b7008602f404e86a70f5e1abc1bf80c31cc2105c8e48e64817b000c133826d2532395205dc74b00d622ec75f9303068902de93280031c96393c946813f1c91020604083f8814b013c04986690f4902061e7808105b6079c5fc40819d6a3ac41ae82d917f101fe03380691d6901f600185ff0c22181432d8667014a1d2c03e807b1c663b5476d8e4d1da24b6c2cb93031db21054769807f010208f411c929f0ca60dac7668283059e3b841ad8269161202ec55b8673099a2b6c15883270f2d020600180811c9901fe76993031db201ac76a874b1da20a540018e4d25423b2c0d680db06be01fc11c92ff24bd01fe76a8ecb1da60d7c1b780031c9a493c769874b1da2199c766828304d2281a03ec0a50e96000c2ff86110c0a199c03e807f1cb23d4c7958f3f016e08f411c865306d63c1414182cf04d202ec2688f59253e151c2ca80bc81772b04597830b15f502de03f80a500fa000c72c808180e202ea03fc07d037a02943a585ff0c22181433380810632033c05b823d0472194c1b58283059e03bc03f91c90bce4a7c07885ff0c0a194c1ad8c4d061a2d5a078cf4b05be3d3415785cb193503be7a180f11e1101fe30885ff059e0c64077807f1e1a03c61ad826915b503be7a4807f89a201fa067c07d014a01c405b80bb86d647b49729244816f020418c807d014a1d2c0018e57016e0dac05d835b188102ee00191df0dc902de0018e571cbe199c73481eb2392178c12c4081814a1d2c33d81b300fa4a8400186671caa3c9c798808104720dac141835b016e39f415080d116862bec41383d124bd0206052874b00fa0dac0018e5501024b948f6408180061d2c72a80e7255d01fe6208c7d06162d8203ec0a50e964a8403880030cce01f472c8f531e7e3cac04085470b2a02ec07480bd00fe013c028804d25ca0a0c150928712f902f62a3874b1e563cfc0018e590cce08f411c85e11eb63c1414185cd04d22cfa05dc07d1ea602943a58f2b254202042a385951dde3cfc1b786670bc63d542e7836519fd020679f8eef01b606a43a5867b260603cc7a8806b06f6030c358879f0e424a4c2e3407d86de02943a5800300fa397c0788ef280fb02941b780bb017a0204067831902d603a4038807c81ab07a410b40cf81d206cc1b7874b0cf64a8403886671e4e3cf4775841901b60d7c067804d00fe08f411c85e11e72173445f9330819f3bac71d86690cb6068c1308e7c810302f4052836f01761d2c03880d5063205ac06792e30101033e20684191f010206052874b06de02f406a83190cd2199c20380811122227c1e7888a8103199c052874b06de02ec0408239050617fc302823d0ca602f406a8319036619ec9508169019e08bc0e2824f02b203ba0b4c6670cd2101c18980cf0b2a1a72040c0a506de02ec3a580bd01aa0c640b580710101035633385e30cb63c9c79e8e3b1dd63ccc1af85cf1a0e33fc66f8169189502f6052836f017606cc3a5867b254201c498180bd0b86172406a831902d60fd2067c173019e3bb40688e76819f036c0678e7e82e7030c35687ad0d4a05cc7768f031cfe06140228271013905ce150868482d719a4333804f009a4b940299287081226bc4db83cf135503567938eeb0f0e3cbc06d806b02e502f637280a481771d2c0018e551cae393c18c847e814b18443028667017a3b5476d8ed302d602948e480bb1dca178c179836b039502ee76991c91dba037c7678069011e3b5435a84fb09fe140423c836b01760dfc0db8eaf055225c476c40bb8d621e7c36e80d4814b05ac05e8edb011e3b840018e4d01ce3b4c7678ed50c22181430780a506d60bcc1ee835b05b2302427984e917f62ffc28d80bb093902967708ed5014a3b3c03486b51da63b741be86b10f3e1b741b580d59d9e3b54308860505e60d6c06a416b817a3b3c0348edb011e3b5435a8ed300f60dbc76581ad06be036c0b5817925b63b9404a84190186) (ReplayFast.packedGroup 6 0x3d8c1fb41f98cc60ca40fc479f8afe20623cec66303f11e6e10682868f331104203479389d210ba3c4c8fd096624523c3c02b01491e160cb845a8d8f1b1c18847818dd20fe23bfc61b0c9e1e8c3bec7650d2217c41ee477989d222523bbc1f10469196e32e85b10d221f0c3b841f9849a196a0fbc1f703f218623acc1450eb2142a3bac1e9047608d23b9c06903be0aa23b8c63307ed1dbe0198741236a048a3b4c57f1aad1d9e2be857b1a9d1d863df87a08ebf14a4230475587d60fa480c414fa042053c804475381d6038c80f4749852244a23a3c05f006d1d0629686470c311cde2d180a70509095e14581e104d2095a397c41d0a7a0ed2396c5cf05550dbe1b787c90ea20c842d584710bda1132395cb6d06662bca393c33910251c8616d90aa8e3f149c1ee471d8886129c22d471b8a4e16b41ee854f05f61d8a386c4430e191c5e22184a709d6489422d47138eca0f72388c50b0e1f0ddc3e4470d894e09f422d873d0f891c2630581ca8e0b1364337412989b20792092c129003a0492381c5ab07ed1bfe1e487588deb0e2410e46f183ca1bbe30492168dd70f443be43ad83fa35fa1d1c3a300420eb2374c359059d1b9e32092168dc313a428546dd8e761d941f085f507f11b6632484a28daf192417a46d5889e079a369c2c9064211d2368c44f049d1b3e15b82608d9b189c33746c983a20db2363c73d08b50df61be82d08d8b083433f46c18236077235bc31324351ad608e82608d6727e436343f1811e02241f846b1823a07121f8c42507e11abe0348723259e391496b800d044d1ab6048936e86970c641a546a78d021ae41c191da8d4b250c38f469f876a03060608076868f2ac403d8346809b013405741938b461022082c10502f903e607c819302f916e610a82170572072a2b1c05d0b7115762ae85630c311a7629886188d33137c91c469789c219ba347c49702711a361c6838b0c311a2e56b83b28d13136c2004683824e13840d1467f856e35fa33ec6ff059506760ce866e8cf7006c8f0467989be19ba33bc5a1050d19d6091812901f635fa339c375076519c623c81388ccb09fc1d4465ba45e0c7232bc227002a0ed232ac381077d0bb617682e50c31194e158831c8c1b137c12745ff8bba19ba2fdc035074d16f61e193590d362b5c2de45df83da085a2dec077000e0eca2ddc6230cdd16e623583a88b6707b410d459d806204040e5821a8b3703ac0eb427f870e0e1430c40b180ae09fc1ff80b08b333d8c226459786ee14222c9c0eb0875152602891e0816f015405b42f98272192417942f185e2182c17c454784524b241da4545977a01da2a1c06924d114e603485ba8a6f197493f4535809e4782215c28d085514ce035868c89ef104492a44d7851e4bc226ac65d1efd134e2719200899f016c8fd44cd881e3de2250c66325e911fe93292e888fb197492544778cba488203bc06500ed11d632f859c88e7197c2cd44718cbe1662237c66109a9118630e8536844b01a411240a18112028212bc08d04ad0ede03583b6876b01ac1da43d7811e0f5a1d9c06b07650eee03583ba877301ac1dc422b80d208aa113c069044d08a603482288267019c09943d9811e0f6204fc089013d0b2e31082ca88bf187c230445d8c3e117a22dc61f08b9096e046825a889b197433b431d8cc60c72217c66109ad0c8e3318322863f198c18f43f98c3e116a1fbc65d0cf10fd632e867c87cb0cbc8d743e38c3a14e21f0c61d0a650f7630e853487b71e9c3cd43d58f4e1dca1e9c7a70e8d0f463d3876687971ed439643c98f6a1b221e2c79f0dad0f0e3d6933885531eb415443c18e2e1c0a1bfc7170de10df638b86ce86ef1d843af436f8ec21d4a1afc7610e910d663b0874086931d8439743458ec21b32190c7930efd0c6e3c98774862f1e4c3b443138f821de217dc7c10edd0b7e389878885ab1c4c39b42d38eaa1dda157c7af055d0b463de8664859f1eec33242c98f72199200bc68b002d0abe3418016855319fc00b42a5863206cc14a8346854301a464a429781c20134938427d8cba4c3213cc4e1243d07d632081f484cb188c8f4426380b647fa05ac091016902c604880b084c3189c169423380e208ca12cc09707c508de0388236846b01c411a4255812a098a127c62508e1087603983c0827b01bc09e408380da020a057c091015d02b604880ac81670244059413b80de04ea09cc06f027107ae312847683cf189423941e58c4a11ba0eec62508e9072e31382d0838b189c16a41958c46194a0c2c6230cad05f6049817c830701cc1e1417f812a09920bcc389077d05d607491d682e701c48d9416b800639920b4c0031cc5059e0018e6082b3000c72f41378006396a079c0031cad03c60018e5481df000c72940ed80063942067c0031c9d030e0018e46817b000c72640bb8006399a05bc19901c6024405780ad237a075a052c06f026d02762d18282810302040c281832039020681f818920d901fe02891e280fb01cc1e2407b8eaa1c42024c29900d206cc98992630dba1e7c386404380061844302866700fa059c932836b05ea01ec0218e5f1ea63d0c76092d500da0d6c5f180490e963cc4126807f050a0a0c02680e124f1012603e926500863b040248ef31066064c382404980863d0c78d836b0c22181403e926505ea3b0496a8f5306b6)))) (q (q (ReplayFast.packedGroup 6 0x1c7a66bc08b011e3b6c04693811da132f603780290d7201c4129804297b712f45ed49158cc62452651c05f074d327e01a8254992b152c1104c7f884a142213dc20104f525ce0e8897298f7043c3de46f18cda1bc263cc4c1242d31de4cf86be98eb161c4484c738062007410c4c678786003c1d945338c2e0bda110c2210a6527f60f189fc98c327ac1958c7298b30e643af4c5589b2093a615c6390c5e18d47134c2382b63e7a421cc1f1086356a60fc5ad0b563552604c30f061a2dba3b3c39914bd0a662bc857f1ab1077e6a887671a9503860ef829904490136070804c9807013c8ee4bff8a5e00da5fec62b237211325fdc55704392fe60f8825497eb039c04146a589ba1a925f8c1e9046d07ce0f9823497cf01640564be39f4e05348314b47895612bc59cc4b11b25290e2a58a429663137c0ee43f9888a0fe257dd2270a1d2ace27086d0929b137c22781dc91c3077c11248798b5a15320cbc1970c9d21060f1854285270a4c4a647cb818e0fec15a843c8d4b1684337469f9ff60fb47ce463b8c26181c24f45738c4e47122b7c645168d111e2b986070add108e80681ab20110f6e315844c872f168c055840a856b00a400c859f074d0aa610083e284430054002869e825b149c1f0406380c62d4c0968220844701bc0368b388443009400c812700de01b446988c710a2221c30f810f0cc60c9c110825d166e2cc2110cab3094a06fe0de9228825b01bc559807100c60bc419c8b53097a232c428888711da188419386350a6d018e0df8ab300c612f457d8875119604c443a80c700de055c0ae880305fe04b42c4885111ba23942e088e10b524284833811d03ad06fe5598063097a21d44658131156612f4037806d09fa3eea031cafb0d4a018c0968875100623742c4807300de01b416e8fb30b8a152c7de412d8b0e200a031cab3098621e406c8afb0d4a2acc25284790f96234c43a88c711b2200c2c3858911ba239431d82230442149c2118be30c3e01cc037806300820e5c03b812d0d362b1c1e182a9076606fc15a84471d7a0f6c285412d825e04b44204be3805200641d4814d00e601bc86088030b0e162446e85c50a96431a352c87900e201bc5f184790d4a2fc40a68be7214d2fc602080d900e601c4037814d215201dc207837517d31a6c56383b28d4b01c4036807300de009400c8fd91f5e103c0a181491f463f04091819903023e4c0698be71fae0dd402383ef07661a9404f4be7805200641d44be389862aca57dcae500e601c4037887517c6065431f8afb11ba42b4864854121a92f8e09888cb0c82065259fc44307f12ace4018b3f242e01bc039849b0c7e19642c485c511962acc47288dd0b5a23b25a9c64315912d0e5a1864116a52f6e3208b4696af4c441534b4396a62d1c5a14b53919612bc4694b4780e601bc227849e9687231c25a88d295f7190427e4ac183ae41ba23dc07300de01b47ff8fbb08f63fda43ccac110f2485a559c07300de46a48cc847b21ad21e65608b3f018e18fc3218659100616242208afb156621e259fc6e709f92cf60a88fac958313ec5604b3984ba2cc40aa8b3782923e7a598c06f04ba01b4593cfad02863e8212ec15d02ae053482f4133845609740994ac1958201b40b58623018e2c9c21d8679165b031c220859f08752c9e037806d164d2b06036816b0c4601bc2618641032a2b0459380c7088210ec26985fe9583130c3208195018e2b04220858910052c9e866814d1ff92bee29d80c700e601c422085c5228e46542a591a2956701c40378ab28b2f47c42cb87c895cb190c0ca4ae38032009c2d1821a95af1fe417f87f4959301c403782b705ed0f6e1ed875a958301bc0368ac11f6e05247e24ac182ba053484c4ab786122142559d14705ba4332557c28d0a8514ce29982269533123c09c4a9583be290e14d82269473109c2a2c5450e6928de1c18258945707cc1194a1388aa28461c8861893fb0a4c11549f7861228ba4f1c62723b1277e164832108e11d46190875093832704085810f13bd27064c8810d173d054e0378153027126be316864e9357113c4d3c6490c31269629483e092e71374290436f89d20dbc2fa85ef08e21fc4226436f89d20dbc4b949a38c56193a4cfc649093125ee15d811704c125ce274846e92e3168c05582848f1f0f443c7494381220254494c20d0501245632e88aa9107025c048802f0036220a47cc24d123d230e08687bc83f3187c159834103f122fe06288bb83ae0dc23cbc5270c3a1e5a44fc35306d5224e449903307d240ba449c3eb07da4312448c63f0329222e85d82dd2265220e1d4840291031ba43ee4871897e1b9a409c4db102521be8db83f6908b0e641f0483986b20fe2418c4e3080d204e2cf881290470ea42044701862e1c023d8c091012a1ec23fec09101261ff240cc4d909761b423fbc7f704022032409c097012210c420348118a520f72407c09706a6010a3fec4dd03a2068a3eec4b50f83111422d47bf8f7e0434085885a8f7f1f4c08787dc8f7b110c255845a8f730ca43dc44758a5209341e784748d070244015801b01261a0c0cf47bb8aa218623dcc66305a11ed616486950ba510fe47c843f079e109487647b18b420a12385c3210e151ebe164831707c11eb619084728f4f1e9c440833d10e11e9e19d834111851ade35b84728f4b) (ReplayFast.packedGroup 6 0x31042798c3e9ecf190c7b14f6589ba16ea07dc0fb01fa18627b1c2bf05e53d8627181929ebf0cf46f240a38146068a7aec62d1b91335666a8cc89eb712dc6544b299652348a7accd27095634d2353c6a723d533562558cd49eab12dc5864f53896e348a7a8cb0d09522c3a73ece7d1a453d3e322856c9e9b13fc28f4b29895634c231ecb2509562ca21e9c63d08920f3c279869307a611ba7a5c4dd0cdd3d263198dc69e8f2cec1008bd69e8b182c90b4f4384022e527a0c2470a92090a79fc57f14dd1a4e27986929e7b110c5444f399e3a35fa79bc30f198d1a4e22486929e6b0e6468b4f338b4a19ba5eecb4504022f72772cee524353cc631a848308993cbe19f8f631bc93cb62bc85a904d53cae21980c89b7312c46dc4f27860e0c345a841bf837e0db2792c6450c322ffe2968bfe9e473adc01b4f21873e077278fc05f074e00d410b448399e2120a217c5f9085d2d2e1878b4a96ab3b2c5aa4f1d8412084401b4f1b85a20f0408782ca98b30e6422f8c5898ef11543a0426b8c3a09ac348921b18ee1e3418985d504d23bfa135c26b0f1a1d943bd881104de3bfa342c0df0b9e0a443424f198c9e46fc4084d158732345278bc3991a1d21be437878a8693197c1a44f1599d20c245e34f13897a0612788c0a5093d1c4638891f09e1f38744084f0d89c63aea3f8ceff0fe20fd2785c61f1a3d3c2627381c90eb13c1e5b8832f15890d261e783488eb312bc3ac91b09e0b08ec0ca4d7586122e7a135c5290baa09ac1398d751dfd36d627484eb1b693c0e30e8ef69e0316ac77f4de79bce3bfe29484729dfb04e417b4cd98612336277cc32d06662bfa67bc30919ed3bde32f91f313493bd617f8c148f5b0b2429487ac8ea31d442384ef399620c245bf4ef184fe0e9a727c61d18ed0fe61cc83f91c9e0f8a777c109094a116a776c4fb09393bae2578d1a9dd312ac696413f827e142a773c4550c311cf639e8ee308b53b96907842e9dc704240e54ee189d6390a3cac3770f2906962128d2480b301640d24edf853e175276ec10f0fb937c613882ca9b17197c6f84793888a1e4a6c1c4b51a8d33fe5be84b516ed2d1e6048b87061232e23ccc091012e03143cc4b39967233fc25c8b471b152ce659c8edd1a8d2ce659c8d829dbb12a46964edb82720bc276cc06d00e2091a5b9c42516e92d565aa830316e52f0676c8bc109ce2ed276cc4eb09d22eaa76bc14909053b5626481e49da703140ed86829da312c46964ecf812602440d24ecd83b6068a765c309061a0bfc6034ec98cc2197c6f74ec78d72102243fc2ff10fd3b161e7836e9d8715dc4484ec18b5a15f42e94df18cba19846f842658b0e099275fc201066647d2728c4eb246d1d3e2278e5087a70f4c3a74ebd9aba15fc6a64ebb8b3e16ea6d8c4e91b61283e1008a0e9ca312f47284eb9a41a17de2fb82ca9d6f191c29786189b7f13cc2748dbe89ab13a426a4eb58c8a13226eec30d1bb93ace19a833312f13ac68df864e941b08045064eaf89e636e25a5c30716953ab61ca810903b90f162d883c50fe21dc2754c5a10bc53a861008b249d3f48144d1483990721daa74ec445088636da689c3991a253a6e1cc86dc8323026c0c84e9981c602b274bc33715710fce26d83f288bf117c3b54499894a126274ac4eb0899364625c8d909d27191c17b47818c3e1e02745c61f1d160b3a747c3390a6d3a2e1ac8c7a99f3190c74343f3886214721a4c3990c3e0b3c1888cf906920f441f9827118b128461c78a109d130b2419083c49d0f16240ca43c58a5616c42384205878a0812742c057015d3a0e07280ae88bf0d6422f4e81872214c273fc4cb133d32fe1848cbe9cfb12a469846e98dd2117a73dc4430d8d2cfe1cc8b3e9cf313ac91449e9895227a263bc65f0a521eda4efc65f0a52277a24dcc77093539de31f85749cdf19142ba4e698656261a733c57f170939961848cf49cc7070c4e14e618972351272fc0330d7136c62758db09cbb15fc6af4e5b9cb62d641928b6e8d83137c1d086c09cb70cb41938c389cb3008410c4e57a486069272ac455006d394e0198021024d37761878b70932b37744ca44998c8a1262728c6410931393e1ac876a9c9b184c30384989c9716b42be847c9c9303ac2204e4786fa0642721c6330b5a113271fc4e92451369671f8da49c8318fc2b54e3f8b5a36726abc5ab0b62355a71ec1950cb219042614d9f8b5616c46cf4bd58b5616c45ea4e3b88ae18626ddc4f31b7538de07b82f69c6b38d4702430b8616354271ac4e91bdd38ce279888a9b4716a46d14e31867a323a715c9a30c9e18bc5da4e2186b21eac4d14c1f983e357270ac3bf0ae9380e25292169bdb16ac23e4de786421f1c1fb4de58b5a1dc24d8c327066a26c2369c65f0da537761938335136d375632e86910f46268a5b4c99706562da26bac6eb07b935ce2598d509adf1e8c3274d038c3a33e267fc4b3094e34d24d6c327066a26b267cc65f0a521b4a5b3cb65065626424c2c331064a26124cacb670656265251cc0d91471167607b859c8e3715e438d48798c6621e2670c667016d1cb606f872c99bb036c93b434b852a0d2a29ac0e90a6910ae06b842a831f0cac0c7436f8b560dba441c4db110527de18789f6935718944d547698af61da227bc0dd09ed135e06d84d6872f138c1cb4cdb8af2)) (q (ReplayFast.packedGroup 6 0x21ec4a5834111393f4e7e985951fb93f6e7f085951fd93ed60168237012e3f9c7da8fdb22720b8443d4fd9805e006c1d44fcd889e12ec24f4fbf9d8623aa7cac22f0ae21854179453f9f2a3f3413a8fde89a314fc76180931f7e3f64268892511520d3c0b687fd0fd53f660498fbf012a3f8c7f28319115114fe46f853f11d5134627d80931f7e025c26889248a7f15dc0ca802d0c86171c11b8ff90a7e3f62933c5a10b753ac675889a4a4c70cdc3484b95972a2e9a930c22f0b1546fe8df8cda972b0e645ca4a9d8aea163a507ca0f1539497614b82848a3f074428f525b958e1c6292cc23704811ebe29387aea4ab349c5c3811113a935ce6a28d731a3d494e6d585791b4118062fe860100de01cc24f4f0f943604444b1472d81be1cb2191c2b1049a0c8a381cf0f0e051a5e3128696a49715d451582e30c31491e2448178a48b189417b8f89135604e213bc32904ed48fe36e8d6e8bf7007c2fd523d80aa02d27b5cf6b006d3ece032806700d63eca91cc4e907b5120e31a848323e1489e3368284a44b3ef41c18042a443206426c84bb243b01740f251e78fba48748f3521f89c20772344c4310d11371e6e384ab1b4133f62a089f2980333f462383411801325620e8c94a433093462783cf18a503360668076a32708bc12151438b12196289cd193227214f48a151938a8214fc8c95213927e20fc100886aa40b032401682329f7305240ae81611f71480e31287049fef00bc1d34ff381f604820fbc1f704a913467fb84d11fe548062ac8234a3ff09b414582a2a12b06b484a51fd906602f28f6c01d23d947ee159831e966f05540de825d166d47e61748368a3df023404590388e5b0a4492e872ca3db00cc1d351e981d2020a8efc9d7139e13a44e651d781fe04e28e9c04f1af9473e1c4807ca39b085406a91cb856e016c0e549f38d5e0ed42a1c00f002a150a4e4c9f319da070c4e449f3839207044f951c9883e104c28451c7a5fa09022d7c5a1050513be2d784ef0899470e07b813a96af035c5ab8076a37b139c28542af88960aba214c40d085146e602f821aa36715dc57251b18a5a0ef42b84e21888612a4710845aa35f18743bf85ed0bd61eda3adc11d0f6513d627a92310a1513d6315875b0eae13d48db89a3089a15dc2d3862b0bca108498085969ea307f433f463d9ea218f2828c62720a1468e9808e1ca3334c043815195845e0bc28b2c65d0f49458619c821f05e5453e18d87c69c3b379470e8cdaa26731d45728173048544a606f841124bd43362948317064243341ee47ad8c3a1eb288bc66303860cac57d46f980ca1be2888c2dd0541433e20a837b07652446038806d0032009c10d82408cf3167c33c490b81ae01da42ec90b00c511ee485847b00c6132223dc90b00c6217448584fd11a601bc23d84af029a433a42ec85d061a2442450c6630cbe2282489c2b1064e0c7a485c8d3122613ac274890aa15b0b6c16c90ac90ff009400c812690d321fc4344ac98c922b2287bc4e50ec10eb62928615075a0f72876c6150c0e0bda86ac66324651e163c2864ea19b3bfc0fe824b050543260578288a18f191c56450c583ee05fa38dc6330e3533863358ce08e5b0a44396434b83660d2a25fc641097d3d860558f608edf03dc09c4405806a1dba201c4050cda100a070c2d901c1430630e8690a1570834124477d8c3a1df2854c10d0d8d12fe25f8184a14f08346bf50a18576072a1b3c32f053e0d9a84cc66306561a42365c445021a116c365818e9b2312dc6c847618ec2268a50fc30d143d11de27484769d9b024c0488ecca0db024404b8408a0c74784124505f826a087424f4f7f826a0bda7b5cf771efd3b2e460830910d52d567b5916506ca43f25a5cb551d962d2a825c4b911ad3eb625888cc9e9318ac7a445658aca18626ecc6470ae136fe0e683709b0736fc6c18dd8986f30dc6844f5d818e10ea773c455072530ae3248ee694b730ac7ae49f794b627dc7d64a33860e28ca0d3c6110cdd068e0d381a30226412a828c2b70e8109de1268276878b0f3c1e24ffd81e63ff40614e3b8c8a38ea825c093006d3b360628ecc9ff7025c7fd5043a086453c8288271222d410e821826904ea412a821d04304da4442819c33f067a2b42817c30717ed3ff61e692cb04da03c25f1cbe302ae050c7dc499f89f6267a7fdc383006d3f5e1868a309f8b0ccc1938ae69f830ca41938ace8ca70c9c3294fbd8d72010a7dbc1dd1f5f185c0e54f4998563d227d6c30d14313e067c08b489f4f188432d4c37994a0cec61b4fa3856e0be24d3c2b7134d3e867ff916122ea10ac8a442f985f20bc27cfca610e1a299a6dbc6471eee18625f9cbf31b6d3e7619e8be49f270c4c2394ed189723b42664ccc9067a31c27c4c2f71f0f040c30c4f819c5a09346524f7f8c9238ea7bec113006d3dee15c82bb006d3dde15e8f768923124424386189ef313a45974f77857e00da7bac5c70bc93dce25b84b91a3936de6268341180d360e2758db6926b360c6934927993a16c464b4913926a249c273891299ab3d6c66a4f718c92115c15f86189edf13848da8037022a093a6ffc3f50ee237a42748dfe906302ac4184f6d995212cc6574f6b86b60d7487b4f69861228c2775c4b51dd5310627584e91511296e4fb8a5a9477296c1818a3a97e70cfc19e8bf2987f) (q (ReplayFast.packedGroup 6 0x9a45fc90128f730aac1b2900c8f3f00cc052479d8a960dd420e83ba839f073c25145558aaa1eea3cdcf7312691e4e6bf87b30f13016c091478199de0c245e643f787ee18ac6ff47519c6233d23a1cc0119320cec617433f98020cfc19e8bec8e7b1cf45698adb06822c2239ed03315b20cec57947338e663f1c0a6909a8e67058c59e46d397e630da33ec67d04e209a4816467da05209b4852449d8c92127233dc67b12ee043c4b6467b8216043455e45458eaa42221f6c545211a0fb480f454587de0fa480e442981b21514214464d87d210a42ca8733153e0f5a214c3e908511436856888a89eb2784087899288eb043c086899a887f0cfc7ce43ab86620c944d44349865e0cc44ba425d84ba2cdc593434391de0cf44444321823a067a137c50d109a0ca4410419f89c23b3a0c5c4250a1d01d622184a908b5008e011807511b615fc4734081888a043422d402384de247c21f832100ea020400d843f012200b4011802f0316068c26e826f125e2454049819f023a042430d8371117a0cbc16783590fba240a137c081003610fc048802d004600bc0c581a309c6024c0cf811d021201d4137834306520dc418788b7116622d41a488b8868710fc190c075061e1ec433d426f803600bc1d58915012e02544478895111a226c25b8445073231641e791590f0207f413784f51049062e21f8683010310fc0c580810c9a1ec433d83210fbe1f543f187db0fce093419483cf1a050c861a1891500ea186c16483210cf60dc445e88b7116622e423a88848cf70dc4414464d887e062c04080750c36025c049873d0e861b4c3268b0b107620d433e88248c9b19ec04a809311e22234326816d0382436a33dc0910126026c33d8751114607040b690368cf7024404a867b038240f23a8c09b012e02441e781c1207d1b4e3ef87d50fc61f6c3f387d1064a14a41e7824d0da51d0e04880950b421e6a39ec8070f9e10fc04b80931016205c3ff867d82da07041e790de89ab093426a4677812202543cd4081831619dc21f802b00360484040464d911a093447b44d5812e024404a80930136412481c83cf02da228a040c8610fa6215c43283cf0101062e2cf80970122062c203840309be3f621a1c33706560d0c412418b80ea204c46b904b0842186c3ec91171111020604b80910126020426a90df031640ea26ac0970122024c040906a887f135421f80750c9a19de18680748c9b219c2bf88628a1b0c9c199882489eb024404a867689ab006c016843f0f62086c2bb8805018a006c83144bf861e0c34427443f887e22c41878074887f227c15b889f0cfe07f43d9810900ea031433e81d7023a10fc25f859f09aa143432684f51212254c47d84b918b119363c488fd123e3164478450d91fe24bc47984b718b113d603a84e90c9a13d226ac9191256250425c84e909e912fe44f834306d60ce43d980c50cfa075c08e810900ea14343a1862b097e13542bf85cb123224ac48083f70972111439e87c489ab229449089310652135225fc1bd00ea1d442bf89211262479c482443f913e1ecc1a1843f097e1b323a8c9191256479c48044bf818a025c048801b097e010a33ec89f068619fc00d802d042e074403a861b018a15dc1b583391e8208bc33e8751106e250449c8937066e196a3a8c0750af6237a1bec37d031d1d0e03a89570afe250233ec0750fca15ec3f1450d80ea20f42bf8836897f47847fe443f818a00ac00d819b03ae136409143438f62250c406879f00e9021e09c82f480eb01d44928075097e1d443f58087068622a2043c08700ea1d443f584bf1266031404b8095012614343d8895512e210fc4a8450d80ea20fc25f89330ea21fac043850d10d60ccc31088a9056219f448384e11d9e04243a182cb07821ee23a1c075097e24cc3a887eb010e1434909467d86660244015801b012a024c22c810f0fba049c805874320d20f046f8450d913e1ecc084811d120e1f7439c920f0f262562043c0750ea21fac25f89331152021c1a1850d107e227c19487b302120474483861f0fba0d6433082ce8a1b01d44a1881c868724cc33080c50122024c46081db1d9a0c940cf84e10212241c30f8880810f01d43a887eb0d0601d43a887eb115221ac19382b10c4219840488095010e489c1408ecf03fa042433e4087913a01d425f81bd10d613ec03a84bf115220fc1268327056218840b789330cc21f3404b8091010e02544ac84e90f3a14348ae904d22a20d0c06983eb081a1744343489d80ea25423a8c075097e24cc06280930302070c0eb895909f613a4870816d115111be1e7875108dd01d603a802f1d860872404c27104da41ca25fc075005e15dc47584bf077d200630e89de8ff7168c8e246ed867a1e9213bc277049a3e4c37644d1845e091a03ac7fb09a223ac2bb88910aee46cc03a802d046e091a3fdc81d236622742bb81950c8213fc015813b06a2008c062920510021fec40f87ff1016202419d8e32913b15dc572889e90fb024400d8095005a0864140467b91f2225229fc53f0cf63e441348f968cf709b41388fce890b121427e44d18cf61342384c709032919ee062867a90f7252449689471296246c76288f489a313442bb8ae511d513467df84d1005a08dc1a9887b10fa251c4a988a30a820d047ea487b8f0e00b411b80950b8e3ed47ed8fd30a82) (ReplayFast.packedGroup 6 0x1cd49678e390cad002e146884f001e4094383900d0356002c80d840f19f9002e383900d03560a34034800f204a1744427800b02064084997840d08222092005c08f203a02e4383900d03560a3442781790dea11e429d800b001a0b5c1a99016801f201c2bb80dd08f2003c80f81750022403c81381f12042123c8f48171203608f480c879d202107c63838834801f1c1c806807b001e06a40bb400f801e405206ec07b0271003e383800f2036014e806807b0272123c0b09020801f1c1c806837b203a0ff480c8383081e01ac1ce81f101ba014c00783c30e62109c1f38258873b1c1c806807b0a0a141c1ce40538e0e40341bd901d00f60ff480c80530706103c03581f108324b3c33883b28833037403d873525ae109c46a816107ce04e4556902087fb103c03581f10e0e403406e807b06ea470409c80a5201e11e416b83b30e464b3c72292d706ca238445791f920210eee0dc81bb0fc90e768108ba320450d2e146807b177a38e4002814f05df0b5c05242578702213c29e842d204a173c5fd902680ef00fc148884f192a01dc808869b00e2372c12b86bc8023409421080110ea603a44068f8e802340542ed80110696032404a901305de202c808434b80da01bc3f342efa042176c1a582ef06ca2204806434b90ca0a4a177c28d109e38e437b82a304d2403c0ba88408023176c22090150a22146c811900d10c606bc405901110ca213c3ff815d202600447c742a5887a136c2204177a486402a0a5c54b027b1abc2a183ba80f704f47c78707201a01ec3ea413d80f61a1a081c70702950016485800504490406119821c81ff0e7437c853b008204ca03dc07b1cbe407203dc13d202e01ec09a835280f7040c80d8101204e106401580250192032c09e901700f6404407f900b0aca00cc03e853b02ee2212081c101204e01ec808854b054904060818101006639b473585c70a76157480d82ef054b00ac01280c9019601ec80880ff2016159420a89f30352403438382211f1d05de04581b5165614e209ec177027a03fc805807b2022040c08080311cda39ac152853b0aba406c44581b30aca00cc3e8841505df1ae480e42a58b8e05de012802b07fa409c07f900b036601ec808806901161594177834b15624b5c72292cf054a11e4249901b0a960eec00a8176892700cc10e42a581fe402c0458565036601ec808806906962ac47228033054a152c03e901a854b01ec808803102fe404c4fe82d705490d2e08080ff083e107420c90232036407424991ce854b03fc805807b20221594018817f20260b6415242ef8a76409c07f900b036601ec8088565006205fc80987d1020203fc019841f083a408c80d8493077d0a960d9806901160c644fe8bef0dbe38e474892d70b6a0d2a09ec02500560ff203dc02500560ff4177901b00d603fc805813d05d2405c0d982d7011615942b4901f081e2ac403d82a506b64052152c031054a222a2b4c02500561aec80680c901d205747c742ef827a04040818e6d1cd60bbc30c81350066158403e413d820604040188e6d1cd608dc09e901b046715842b48618827b39ac7368103020200c411b855f046603fc805856510423e3c09e80d72029222e0bf9012827b39ac736855f104204f47c74821a04e1074035808b0e0e08f48069015204a06a41b280db15624aac41048178476403a09ece6b1cda157c813841d0a76022c09e92d1036a408c24587da828f40340a38f8e8acb00c40bf88168abf157c2b2488589fe408a440c7071083058c7c7414b8296403206ec0d901ba2102432c53b0b89218e20d901b083e105c42bd027203a0e245fd484f81b6035c420d00d0e0e3e3a410c2911041019e804880700cd20d60b0900c9053107420f8419203620968119247203920862e682aa8cab195480c481d80e608aa40bd01305164052403c807201120360ae900c901715642e048078e0e052480646bd8e4a404a170d0250457008c0644133843a0e0480c4067829a3e3a008c06d0e4900360db806705c2002c96b86bd1c720044115400b8016003409947ff811a078c55747e7829e3e3a3f2d00905d2405a3f1c1011f0d1f7e05290088fb7058c81047d5829240223a3c27f0e8d1bce0b186f28e0f039c03691e3003603221dacc7509910dee06e81bd00d61034047901503e20dec1da92d68de72e8c810437b837a0dec1dac1ad249a405a1bdc1f100d6023c20680dd07861bcc1bd92cf076a14ec1b2872d05561c1c81341f185160a3414890132022409c0f8823d24011dde80a80df05220b4c2e78777054e09a480943b9877210b23cec79d0a961c8c7228a948b03036403b453d81be174421644ed80da03221dcc41d099a4a6c1dc853d203a13b42c090228fa3023442047cf8a9610749678e39076a005452147cda3ee08a23ddc0df0e5f0a6c64a45678a7601cc2b385572022409414680230d76032480f80e71f1e1eec397901c8f77023c206839c8e5f01cc2ab9025004603240738f8f02f2125c343c14d201116062e780df081e16041da92cf0e6a10b428084fa8b030dcc35c453d86f640741ba9019001e0a442e780df081e01ac34383e7146d0b4e80a82910b9e037c3dd90250a7a4aac16982aa8a7b1c8c350872f000e01da169c53d05a60c3c2c047bb8522037c64a90110b9e08ec807803f00ee1a8495582a704ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142a214c30315a9108e32e8f2e883308043b286fd0bee0f7220bc621096a043c20b86211e35105e2fc86c6882b12b478c43fd88ba0e6468c43df8afe359a1eccd151a490f5e0a785312416007c09043c3a46a05163e1817b028a10bc18f43bf866e0cac57843bb8c3e1ba21dccff107d63fba1dbc89321850ece02e8e530751026604c867d214609d4857439d8d1a0efa1bec01f0062048a191c32314d10dee08c811317fd0d2e13a826d221d0c8e3b38a60863b161c57242ef89ea04340858ba08167038c05942e786760d0465d42e18b02103c5f440c18182433a16fc0fd1ca90b56239870b06390b4e15b90511e450a9e195837c85330154741429381c60154057428f851e359c14984bd1a6d0a4e26f8d1909b235844eb8d43079e352427381c30eb10a3e186846917120c1c3d98c1c84f7360c70442778bfa18148ec425b896648ca12bc031003a085a115c4250ba5089e1c88258844b137c75d42218b3e46ea0f8c5a10bcd078e1d08b3083bf472c33f4189856e35fc36b8213026a00da0bbc5ef0bd61b1a0bac52d077a15aa0b8c5a3051105be1c186b882bf1364291414f80660084090414b829604340878996829727940858ba4828f2d1459984251641002e0059053208a09a4827414189ce373209ecdb309d6374a099cdd71b6a37ca097c12f213a05347e4412f82ba05247dd4103a1ae40140a09090820339cc73a8e4681ff16842d1843c81cb3ee439940dd85620cd41008323049a09ec0c482ca817f12a459f409389c23b52046c32916c501ee109811f04c101de01b91b5073e487a033c0e5015900fe2d188308073360c22640158c2a181c17940118b5214ac13b400d97c605440b18c228017002c8a982712231002e13a826d2225001e0ef87690532358a000c06701ba000480d84972046123c810800b1f1e40540089011001a032c1a58735000e407c2088503084e10b412b853d0eaa173c42b9024800f0374000901b091e40840058f8f001a03ac0af900c800340540089011051a037423c80010d362b1c93980070072089c00a83b6800f037423c80010d362b1c80a801120220a34939807b203e103c1d9801505de0892000c07b014a4054008901101ba11e416b80012046122c05f4001851a002c7c7800d083600040d7900d0ea6160400280070d161b8a000c00d0196002c7c78065027a00e4000901e8023405406e8479001a032c0058f8f00ca01ec05282e9202e0a3c008901b007e1a6c379815d2046403420d83bb0ea600062de80010b0100fe008901b00163e3c80a807b014a0ba480b828f01ba11e400680cb00ca2b1c0b190211746408c20d83bb18cd004603d80a505ce03743248e6d1cd61254007c68d02010036007901b001a404401f900900e61c9480980110d3649cc888403f807e003c80d8073001a404403d813b05ae004434d927305421af2008c03f0022407c007901b00163e3c03b8654807f003c80d800b1f1e00fc24787da807f003c80d8073007e40240d8900b0126032201fc03f20260254007901b00e6032201fc011203e00fc007901b202a0034808828d00163e3c4278065011a1f4496b853b177a04cc03bc0410b010046007901b00e601dc115801080ef003c80d8073001a404407f8725202601dc3948e3902060a8203bc00f2036051c29d821d06e6060c03b901d204e01cc07f8725202616540979025007e39b473583d707ce10f421d85dd0296408c0d791d12019052e24b85150845051e03b901d204e003c80d807301fe1c948098595001a40440f1803f202a0a3403d82930db61b8c48e8a9f05be096c2db85c9087a0f9c1ec816f02ed03fe80a800d20220a344278077203a023c0058f8f007e003c07f901a825f003c40e901a817f4084005884080ef003c80d807300163e3c80a800d20221c9480986f50a760f7c149901924e6010434d890a807f002c7c78077029e003c80d8073007e20a48138077201202fc007901b202a213c0058489028e159c0c14077801e406c039807b0272125c01fd023082e01da007c07b001e02fc01f410385ae01ec09787de801f003c80f800b1f1e4054427800d20220a3401c8220807f019c338803e8073152c01c403f80ce01bc01f841500ef4acc80e403f801e407c80a800d20220a34427813d029600e62a08011204d003e006901100163e3c80a828d081e213c110853b0f76171c813400d80e24acc80e800f001a406a007c071019200bc01190250ab60872006c00d203e01c439280c92026008c00890270b2a008c0089027204a40540058f8f00ee205c402400d80e20b8480a800b1f1e003c80d800d0a76156481382d30522173c081884f00163e3c2c08039000e00fc266900f0e4607a4955821704ce0a9a081c5cf081e002c7c7884f0d361a8c56382d507710036007901b202a1dd4807800b1f1e00fc2c086a125561ddc813884f10161724006810320250036145800c820701c4392400f8ab6003a05cc0410851014e21e82a523b1003e03980c9005e0872006c269054d002e80a800b203e03a40079025004613b2005c707201a1f54383900d0016404400790250ba201ec1ce80a505d2405c26b80530df6406c16a840f0a79002e00790250ba21c1c806807b051a002c804839d001a406c05c86fb05aa13dc34790228173213c38387b8801b0a3420785410a7a) (ReplayFast.packedGroup 6 0x1b40128019032e07f428f89730a42048413181bd048e12a42bb807100de0bdc86386290c9e1e8c40e83c91132245c0c787e08a3f2114038806d09ca091c2bb836b06721d84476419780e201b4120402780e601c4036819711d218c422788630fea09041118cbd018e00a400c802703ae487c8dc851f074d1fd618687f490c71ecc2544631832e01bc03684c90019065e474819711a601c40368803048e12e42bb886309530c1c43a419780e62114063847b023a22ea039c8e900e60424318872311a612a4038806d1006231c46582470c5e065c38e4723908a009400c87228c6301cc4228025003218c4391c783024518c64748073021201c403688d310fe200c4638247159212cc2bb88750c62193c3d1873b0e46233a431c07100de0bc4431833921ee23b2039c07300de01b4265800c80e723a4037806d001a01cc186885080e72114039806f03960dc430b860b039e131a437c86f04c11ad608e86b50c2e093a449c3711089223e1a9836c8a7b0cac29e488d8b3e1b32445c6350e0522160cd837090cb01c403688649103185c62a486f8c2e07723f3c11d0fcd05c6055817090cb0834120486380e601c403785330db1215e08e8faf243d213e30f8e7a908b2114456830f11d112a646584a9118d065e2bb8196908b22b44228b53156d211643a8303115921062608bdb08f520d62d086cc9063136428e482d89920392415c5270af20f82051c1cd0145016602e805890533acc5628337132120963b1876d13f20dfc1e080dc904325fc19a8aca903b193c3d187651e321c7c4a24817862a0c64281880d892e4622405c6150c16184430b8a2b0ae1201e627842518b51ffe19b91f48fcf13840f5447188e2174a2cad189230216548aa45d1941e28922e5c5cb0ba245e23bbcebd1c263974714472d97821ddc5db441388261cb23f2c0e706e11f7e5388f3f14d11f6e04d80008d57337c67484e719a508e611c924e81130224047903a8c77052487c44278c92127c31d860f0c2e1f421f5c61d0c3e3662050c40d07d6109c35580a08fab46d40ee47d198563daa21bcdfb1c36385c709836f1bc10d961ae8365216510563178414871f0e3c82843b791260edc81883ef219506de5e4817b190d06ce1958327133106c621b85e283572f3c1848cf2835306a40d881ab036e43720d4c7d1035206cc84b47d1a12a424a0dcc1b922511eee0a681431f491ee683081571f611e7610681c48eef2f2c2798bac8eeb3abc6fe477189d2139c69b447187d211c23b4c2e9046d1d9e000907d04da42023accb35168a2d2470e8b3a8eab202400045cda34217348b947539c4e38bc2bc8e1a899b11e476884af1a8d125e266849688bf0e6422f88448e6b3b4469a4733880e2f9c20047318c6613a48f844b5838612d436546f98df21e8a2ebc4250bad1ca621f8c5e8e4712cc3e0470b83da0862383c01b1fed0f0e27483c28e03024414046ff88ea279c0858ba8878705b41e146fd840e083c01b46fb889e04a237cc73b0f811bd67338b868de746dc3b846bd8d7a295a374c4310bcd1b8e1878cee8dbf1d2c14045658aca339c0e089ee8d8f26fc0e489ce8d7b0c24513430b99620c2c5bf46a98c16180c35446b396d20c9c19a89b88d5f0cd41958b5e8d53184430b90c48d4726c44c789b106562d8a33cc6250cf11a6e6c18df4892718cc24943b38af20eca147c4e1051d17862c485e08d2718d474a468f81a247fa345c3211da509de26d82768ce7103c33941758c8a05d2344c4df1e411a1e9378ffc8d0b167c34440cd8076033233ec645236116de32585b68ce31684144429383320a4a32bc08923dd19562279220880b00bc2024653857e3e22135c65f04d517f620986848bf318fc70a45f78c6a1a4a2edc65f1e59167600e859c8b7b189c4d344bf897e3b2a2dbc62b14b50c7e18f8f588b6b0af475b45979a56350c2758d388b03016c911441d80b6086a14dc29b083914ce30485328ad31364260851c8acf046c08a8bfe8acb070c0e489c48a970e64259923e8a8f13ac2cb45438b421a5a118c23103f5150630f86c68a7b05b4772451f8b461a5a28ac61f215114460a783a68a0f137428f4205840a1aa2282c3a32115140e30d8dd489ef18fc90b44f58c8e3e52276c4b12465135e1ee870102f513362668e230b6238a2266c5ab0b5a387a24bce271c5e16a4716441d883a152c2a344938a5616c42a741ad835e06b43b0442d8c3a3c2a214c4b71b190ece2938e43229e21e21bcc86f0ba50c7e25884b71a350b2e7758ee91a390ac626f81e4837f11ac1d940f58a36164a04cc0990cfa40aa00bc01715aa10a417f8ab8802f10a458e8ae501ea2bd400b8b1919f228220bdc2b1064e0b2a00bd22d094a2ae400b84bd09822c4c56e8327161e13ac31a865d085a3a3c21681be802f2ae40848017064e2b7200bc65d161a48b42528577085a1b1c2fa8add141231d458b801706d503d621483091571005e19382b10cc62c5416b842d105620b419c8b1d0c6616b46f28e1d0f861f143e3820303fe1d940bd931907aa1a541f08653063e0de42a785d5051603d400b8e4511c107ce0f982f6885310a457a867f1afe0ae45048c7506e24a2492c44298cfe10a2244c16d0656070419d818f0d6647ea239c18f0dfe46f2226cf451afd10be2608658885b187458a418d831a)) (q (ReplayFast.packedGroup 6 0x192c003864b0fbe0ebc32488870c96008c2bb822f0cfa231c18686f4875f192c003864b0fbe221c2bf8d33045e221c2bf864b0aee0f7c2588d3f0892191c24184f30c2a0eba29ec44909e614f245ac65d1cf112061a78fbc87b7198c45a43af8c56191c6ec856d075e169c2408cf107b5221e3258007110e192432580230aee1f7c117867d118e0efa46ac79306fa04d421348cf822e00da443c887119d14562218514910f34bc32587df0c8e192c11783df110e0c345bf82b71a76120e279844905e60bdc19c812b0905234e32f8c8a918f0adc3d98e37118d233e32580068ca7194c77e48cb867a13ac38848c78fea19fa182ca33060a28d23ebc7d7137e0cd45b7484588aa211245ec1d306e111de3f48070828b0cac1a0847709d205b40a248bb9abe07e458d46e98b3e1ba245cc4bb0df50f0e19583c2916f227c03648b586524302450c59709d213cc69648958b3e15ca434c24d1bcd1ca68e382888ad321a405588a0894316ac866443f82da48bc25043df9aa60f7c6b2433b89b6278a173c33b17ee0cec1738c3886771ca419d843f1839040644a856916b1026e04d81009167292c1848a1a844717cc1118bf69163017c3f448af89623142456c3071469229e227884490df39846a84107820e078c01b472383ba21bc22984510426082c01b43ab87561c8c61c48a5829a050c7d448a189c2093c2298e56913b14fc0a680988d3f0bfc51a43b7876e0534012c0250d3e0fa41f78f9a90eb21d450d486989c2093c0f5845308a2490c4344899a00205348684895864e0ccc56e4893970e12c45bc48879aa221fe2588d2e8be70c242f9487584022822434c059074d21964328b8687730ee461c832f15b921961008b1a90c74984124485d86fa0982428c57b14d51f5619a8e96803300643ea44278032109a3e8c0190fa1160600c85808dfb006437e45678032159a0c4c01903110b7e00c82de908f00645ff484580323c921bdc01906f50b4e00c82d28e8f00643a34077803201da420c0191b6d20e600c8ffa834700640d1481d80323dba40dc0191ef5200e00c8f2a8ff300647bb47f580323c72202c01908091c9600c87248d5b006435646bb80321aea064c019019100de00c80368fd300648da47e385fe2fda3f0c30314691f5e19689848f9712dc31847958f36132c21c83a30d87358c68b82b50d86351a1a4c349137e0cdc57a4735898648b2391c325065626fa367c20109ad1b266c5923287c315fc1cc83e10c61152e1cc854b07c317b42f7883907c11b0e212918a8c633a6c6b7460182121b3a2f9c303169915be19c89128ad30ca41938ab88a3f0c9c7344519996e0c245c24507a45a3bbc3d944cd85fe306a143c5a301560a1a254cf511c9d11ee658830f1aa10f269448370877f0c345bf43b986520c9457a42b59a4e3cd46a842b1996a0c245c142ad80323ce2111c2ff16dd065e2668734818f1e5411540738b3e476a038c39f056101be00c81191ef901b6036902f197101b618783031835018e1868a26804f1f8c09c402587723e6200cc019108a009c0378063004a2d4c0e2844d098219d41a986c8804b018c013887100c6009c012801900da01c42608513024e088a038c063077e2112036c06300e60064012884500da141c090819680db009c321806f00e201b4328824515ad01ce013921700c6009c26082ad119501be013806f00e6018e013806311a6233c27488ec80e721c4465406f997a11ec0138073018e01bc03684a901ca003408e81d709b21b3490b8609025218fc0fe82b5108a23b446c83c911c912a603980270982234c03184e7119d11ee0398479108a009c012801908f6210490b88930c1207440908c5480e701cc01382ad16a612a44638875088604c444988c7108a01bc012801903a2048c3eb810d110e3a341958514895311e425442ad80320094093847908f62114013807100de231c42882230886074417f88030fae21d463a83350c860bdc46e88d911da362c15686330f2d12a642e802680e701cc2528b43004d01ce65e88450952009c25280251126074400c92170c16072c09184d90d9a19643048129072a18fc31485770f960dac2b4833909ca23b48f887c30eca01cc46c44a9908a12941dfc89303a20efa1e4d1a311b90e6e1868b8282cb1b0c0b2418f86ea0e6a014c5eb0be61e12013c029108a009c1e48783031e132a1e4c029004e224c063851b03ad009e01383c90fea206a1e4c3c9004e00a44228cbd0f0611ec7ae86010ff624421e4c027077f01bc036802500320484006419780de01b4006402780522114037806d004e0dc428d81970e4600320cbc029004e211440183710a3632f431391d11db214642ff81bd0f061f2c2c581eb218e042445084a9127a1fa449188a70c3a0a9a0c7ccbd165a1a647ae4073934a04b44a24029908a01c40368073004e13640c7819710361e0c12382410fd215dc0fe802910ca072c49e88a7077e185c33181dd04c70e548fa402989b21894038806f10d200a429981dc832f01b426c862500e201bc0cb8863060e090401481dd0a660c344234029997a00a400c83a715c619ba0cbc7f5060e1ecc3fc418f900623a4039802709b2211465e807100da009400c818f094a148c0e881210d9a091c0cb84b11195065e2b786fb056a162a0c7c10900e6009c26c884500e2) (ReplayFast.packedGroup 6 0x1bd40e08e6319c520de30b8a0c8d6f167c90a454b8966152a35ac85114e11066199841880e710c403945e189c21ad2045c5a10bc10226045808887d7186c1f5468988a21a22326c65f0d6d0a9e33182a6881b103432641778bd205da169c62705a51e4e15b87928fdb010406047ad8cbe1eb2002c28d00091bee48f8dc68deb270c0e489ec8bdf24ac25984ad13b50ff624183fd1282191c15b822f0f660bdc07b85ef0f261e0c7b945ef92821d6c24189410f6617bc2c289348bdf250415b8647045e0bdc37d87b301ee04e44b6898f14b628aa1fec941090608bc37a86fb0f66044c084867f03fa077c557896d0fda250c325896f005e024404b80c50ffa228c1d48f410b0a110420183fd106e0ca444d43fd90223c643b585ef0c560d641fe890892df26dc3c184ca914720ec19488a28fdb1bd4241875b113d1bd64b687ed12de191c15b822f0dea19fa463c05d0ce91fb637d896d1252250c4be89410cfe1ecc4bc81fd1e3218ac3f68645045e045c51488c7152e0ef496247ed8fda0cac45549b79452295c2c28f84933b470c850813a92fb25bc32382b7045e1ecc17b8117027125be37d896d12dd24a64948337065226da4b7c96f066e0ca44ce496f860e2b44195896e92532bb4195897c813b02744944ab3823a2aca562cf55065e3d6a55bcab715f20ca461e4ab7865e0c94570499d860e2672558cce7198e1c746684aaf8c8e0adc11787b305ee044c09c4aad955a2c0c1948c48955b0cbc1928aec953f12dc2588c6a938b2a7c624832b13892a7e1988325136d2a5602a804f14671b7c12049298f3a0834358811f12521b7c58f80ae9037191430a8a9510350a1e0bf8286813b083404e874b1253429c106824125fa1aa449446fb8df625b636289409277189c03d8ef08df71bec2c2894109061ecc49ac37125121342229c61708a611443fa82608abf16140eb80e701d6157c12348f78a5e25b237dca331282191c15b822f05ee120c33f859d0df61e4c3c189348df70adc323822f05ee23dc4a1861b126a12ec52b86fb129e24ec1ca8ef6926b24d433f81fd1286186c1648317153e48cc28185ed07ba386254fc2b70c8e08bc17b88f72096295a241c483128128ce4a082b70c8e08bc17b8a330cfe167452d4a9783be08bc32388c7108e2a561de857494b719fc0fe82b70c8e08bc17982f711ee18ac19c894314ae238c38188da94af077c323822f118e291e4238a45877a170c7374a43845e0f7a519c2b70c8e08bc17b88f7145719fc12f822f0c8e35844778b1d18be231c514824d0cfa08fc0784a29856e191c11782f70c4e04d463b87f494470c844d4839f10ad283e46787f50389269e1de89a6941b0ae446781e31035280e3e1919893fb185c22989f388a20ab22cac33d0b2917365168327148d172e2e585cc9017202c0e549ef9df23c1a4f4c199050125e64bc89b3066e2ba24bcc329065625e248ec91d188a0c9c5b849e7897236e24f2c5ab0d2515ee70c857b1c49277e25884b71b1110fe195843e93bb36c43ba49d78e96091a491c01f040e43223a1c5a1124616ba19fc33f0e85202e301880a922f245c197832515d5254e331865f148924664a98918827b04f42748dba93a716c454b495b896e33124aac95512c20cbc4ad49bf937e0cd4199895a937f257419b8a02937309245f8824693630ca4621472b9f821caa4d4c999042208244cb49a78c2e0aec78849999afe071408c881a927b24f45b283291589265e40d806f03951e266bf81cb04ae1e2242ec2b910b926464918282931f2c6419b89d2930b192c036497f9032053c472452189fe1482453c625114d25d66f184e71b8925ce40d896d919e072a4abc957064a0cbc5774957960a0ca462549358cc6197c64d47d58faa25d419989869043208449a8337132d255619b8331140d254e192832f15d1252e19b8e78928b4bf41244943875e250632588b6927b0c9c1998ae88adb211c2b6493981f6048a49bc7e903c924d61608333104124ce1868a2c92630c3450e492f876e297a495c9e913b92496324905e92473a1414246bb86e2008c2bb81f18d7607c221ac4350191248625884b71b09247e25b84b11b0d0f3e1e78e88923b0c941968b6492332bfc1948c44922f2c041948c468e9b1d347054913856e1e4c2aed20b1ee10ebe187855d075e32c2488c30f19c90d761ae850a8abb15742bd83af061e32ca485c0350042085a47fc37103a6032247ec30d17b10ebe2ae85c7075d234e33188d291b30c3451443af875e15dc46c85e491e7113c25147758eea3742428c85114d11576479855d11b3008c35d83708abb15dc1d788ff11b207c494e890b11fa191c01185770c4e0adc33f81df04ae473442382f905ee15b46ec88dd0aba03248ea8686921723641d785770c8e07c447e8905856e19fc8e688f892070c343964901941a288a47fc8d90f6623f61868a1a91f718943f488408abf157c2f246e5865e2b9a2afc6e50abe19ac2f344058042101247cc2f711ef0adc09c80f70395233e08f88ce91eb1364309852d11da0e9c09448f391b20c3c52548f180de1eca472c65511c923b690e824e91d3195425d88e5874e1bea46ec613092a376246cc8d91812120e1178647090510a6258842891b315dc8c984d1110f01fc1b846f585ee16743c94483856e0f7e1a782f2875f))) (q (q (ReplayFast.packedGroup 6 0x11942dc4905a42200241b8836b0272164c3c882530449222e44589051296001c2c5855492972b74482c94b12092746802814d21ad252e264809d1591241644588f583fa2742445c09d111613dc0cb88f507fa252c26889049297027447a83fd111613dc0cb823b11f224164ce8d8b1aa2275469a8b1b1a8e359c7dc861d129523d644584f70fbe16442aa488b813a132463a863f120a0daa1cec05f08d616e204ec09d038a35fc1ce85a30d530dc414986a9050110fe30e843e873b35fc30586110c2e189c8628282813b002404e839d11ea222c2d08371240607c43028c790b1d222e00488f5073a07f404e858d085e1ad41b58339111523d61ce81fd0012027447a89d194d229cc53591a314dd23d62d0837103ae03ac57b480b832e16fc391d1ab0d0b295c4e8456b8cb21ad42aac19701f613e48d3439d873a025c47f839d0012082c109809712e60e0c4ed83710cce19b4391439d8426082c0048627073a1ec42d083710fd207c42aa920303a618440bf8991039615ac34245558b42075c35680eb050a49bc2f186a90aa90e76109820b001202741ce8a0b0cce168c38391ed074e1fa4169838124a223d440584f70b222b8a405c4c108d6164440548f5801202741b5833903fa23d427b87df1117222c53648f5873a282c2d18009013a199c10991ed04161c1c3f482d324a20e9c1c088f70992170c73b456b873e233a236c46d073e1e64467439d8426002404e86271416199c33685a306e21c8c7db82cd155e1bc409488f50b2218241ce85c30ad52abe004866d1f6e199c260811708ca22dc40282d28e47084c105862703ae031447b87230fd20b340f286190c7e1322505c20b13b70dc435689c382fe0a12450cfaf03cd223e1db885d98161434128cd191a1a13cc685400984a22abc0044551a5120712004c25110ba19fc00485510492161492c455184a215442eec44d15d115462a8825110ba09542ee867f0012131c261851b133a270c0e288c719c2167c33a802104b2005c450853e80bb01741d445dd84a219fc447455184a200242d786a91afd094644382510aa2177432c831f02d2189c4ed836b0422091c45b87b30f261344175920b1271276e12885510bba19643c482b7116d1776263819511222b9430589b90f111546128837103e20022128cacb001215444ed831f02d215dc1b881fd0b92189c573836b04be1774505858504762be4336859f01660e8c19c831f06aa22dc16b8aff117a14742728251076e23343b08d1695ff13f407d8fa095f3002457bc5c70bc5282e565855115ce1e24166800c8bbb17742cd49dba286276a2a8cacb06e20024313820d0b422bdc18f858f02d21b3457c8ea90aa2282c45b4af9a3a203ac269843a95ef2b2c56e459ba3a2166a565c009098e16242c1836b15960d4a4edcaf9242d270e26384c30a2e1e2430885ba83e31ec40f84929a1ce439487590e3081a43a2417c05b0bbd1c865318a6114e6388453844d591c62314444882f0fb2135446842dd8e420b7416c90b88e431c84898400995ee362c4ed80091252270a57ec44d116d270e5948d311386348a57cc60b0f112bde0048a6c94f30edc53c4af388161a02577d10d02924342576c0330042048a575c6750389297e325858b07fa1642004c00914be2ba633f88b694bf221c0048ae7063e131c52f88990fbe001c268889e95cf267415b8a0495c7170c2234571873a15c252fca5f0cfe002445b4a5f94be002411d858b15bf22dc47cc2b70c8e23e2557c3c90389297e00485909417189c5574277898e0c7c0b4400995be00244488ae50cb2129471e827707a522861db814d0132282a3b8c51b06e1002600485978cfe227a1e9ca3514e6298c53283d314bd03ee45085970ee23522004cadf0c4e2b8c31f836b15ce084c00485510ab21fbc3b7812304a603ea573c63f1209002656f8ae306d600243f7c7b306a5002631f836b00120b343b787ee8013189c928855300121ecc07d8792919b34a46a98d1907f2350a386c8c911ae233438688ee911729bc5398a63111629a2571cadf0b192b865398f9f14c5295e4218a5695bf276c564cac9113d2b76916889e95b71a1c1b54ad980ba017c0e24ad78a92478408f81c495a311ac41cc39f107120de41b82ac8b974a7492781c48283172c8d591770b9e467a099c141026524164828352959719fc15b86430f2223e2564c67f041227b2563c615072523de30a852d11ed2abe3d987930c8e03ea54bcc170af2305254acc6d049a2c8a52dce090386280252bcd571ac928ae1268b24826736f470384f3026505066da8141026528366b28d251832316c0fc8b18940b35fc0e5805b23b915862b082f68ac701742b18033024527b65728643056e077c33f8217047623e2463c8c70389276e3ce820d152a19d24e8cc1f1ac109de2c681950c1609dc3c449c38a2a27424dbc57908bf149c22f49b18d721a121f9c4ff07e51a9e21886a68e831d044238840931f18b43178cce82ef05dc919435b86b61752219d257015a10cc291497d81220a12259c4b30a1d25be0fe87028dcb2adc259896f064a1b924b7c9b115f920e641b81ca872f0c941978a04807f0e5c41c803e926b0c941978ade92572bdc1948c3a923f16b461949098b4205ca451c10d021e261a44dc6271e9521460fe817385060a240b991c68deb) (ReplayFast.packedGroup 6 0x16002889f01f204ac47a867e8257002444f81df0f66001409582b7135623dc46888e311ce23bc4628ec511ad03e644f81df0f66002407c812b824600ac06640f9913e1ecc004844f000a1b14313899f08d23cca06cc6c50cfe002426a8a28800b002431380050c8207d49088e87113e0adc3c98a0508ae07ca044c2b701121e22066c2b70c4e132c46a40898c92189c227882e80cb19144238574800b0dc40de85c9001211e41aa862703ae1ab42c980c5019607a425284cb089e22dc16b867f0f660adc32489ab03da042423580f908d223dc1138531071a20d42e38f75079a13ec0448373121615dc11d86d902560594032800501b224a40da825f055603342099046855744bc8969125081a44aa12fd135227e1fb489d400584be0b4c14682ab0dee2ef471c800485a70b4c8b480b922d90b4e39782e10076415212fc25f051a0aac21586f722be1f3c8ad425fa2e245ac3f6916e82cb009412f83ad02ca1daa12fc9791aee140c6bc40cd819a1a8495582ab0d1e1d220f4c36b06e2075c06280090c4e22dc33f87b303be0adc324800f23ba04d4174844f248a16041c6899e801f192417b81e9084e0b7c00742258d7e428405241a195661e6c0b440b59c76211401b40b1883610447fa407d87da1514843404780fe1542004c0470012221c0e2404787920026004804700fa02d41908ad110ad01f600487830012011c26184e1023a215c35881cb23da18443668371039a02c472b4047801201f43c192170c16072c08e82cb245a267427b8047044901f600481a104be0a2c3c1819702d22ba402f807d008e0ea40178033070a22dc3d982d3000e0a6e3b7889885170c8408e883884bf0684004817907461c1c2fd811d0bc222c412742258b7e1a14801814d21a507ee1e681fa83e340040ae910c834300243c1807d008e2ba40d088b70186001c40541a180fa00240d087e7063e05a427189e3008e1f7c45b880b239a23e20d0c0090f0600243f3831f008e01f40d08941075e15520d0c4390d8501f602385910b16030c45b40579ac6345c2128d46808f01f40048047034202d40bc8321023a015c3588ad10396162478f861124cd068600484c7099206841908ad08343047427081d1034247b4921404780fa002402392170c0a182c78681cb023a0e8a023c07d001207c4112811d0bc2011c127422580fa0c7c1d18169111905e627084e3074501f603e800910ae02d63c184c280fb01f400481f10cb2215c18f81690d9a04dc05a88b702f208940618f74844b1ecc0848659239a23e435a872082f3167c3c18371039a10ea05ac07d0cb22ba203ec36b00fa48b41a9407d86d61fbc05a817903e2002442b8783059605a4366836b06720dc4313859f0bfe15dc670876f00f902d60f8800910ae1e0c16581690d9a0dac19c85d9106a177405a9143242e182c7718ae0816b002442b878306720b2c45b82d70f66077c0848113016a1c343fa823b06e60a6a0f8c00909c2137426181f10f66267400641f1910a0022023c60f08a2017c33c83a68013002402387e515ad06e656c8097070625ca0acc9d50ffe2c6a09bc1f106e102d606a88f90b1d015e0ca86590c1611ac0e54047808e19fc0e28009016a015a050c5d9153902766c58e2d1c2627fc64e843f1bdd015e0048057008e35fc30b812909822ba2023c89f008e015c04e87b325f2028409b870711fd04de2cf86a680fb0edc03e40a180ae011c04e87b325f222f403984d5019101f668b8d1904a21d82023c89f0012011c04e805700fa48b426c82250142030c00380bb0d9a16941fd84ff1061030e11788f88143002404e804700fa48b411287b3239a1f7c47c85bf0ede1a1486c814d200d01f623587b3113d011e0048057013a011c0948609242e22dc0948609242e184c30784d91f6e0b3408f81fd0c4e194c10f81e90fd2089410b84d111b6239c477871b11bd011e004804700ae130445b4047873a002402b84d91f6e027497c83d3098213647db81170a0201f40dc817908061694366825f017604dc0b380c301e205643bb804701a6486405041b98a0206e447c80070b7e1a148d2919b2322417480383ef081d06e61aa8bf9045e0dc400385bf0d0a144c09c80f9234a41748b1917b235a3ecc86c8657051609b40dc407d8a02242c3ef91cd017623e4366807d0b7e16941f38685234a466c8c8905d200e103e207804714710f4e3b88056873b002402b84c1116e08962c8858b047623e205ac46b15f9015e2cb80091116015c264819702d219e405a83710b26075c06289fd044a17942f3866d049e171c166855e844b015c45b80b50476222c02b84c9032e027412f85c906aa0b5c57f40b59116002402b84c9032e05a433c809d1e3e089400480570992027445080b50ad50dd609c80e4853713e407d919723520a6c8a442259116002402b84c9032e05a433c809d1216328c02b858f013a002426488a1016b047c06a8ade80af222c90880570b1233e44dc4057911602740048057242e48b4302860b133a242c11281cb023e0e9c05a86f104b224bc313859b06e1015e44592110012015c0ca8605044a3dd42c9837080af222c04e8257120a00241ce8651094a189c27c80fb02d616e4485816b044a096410b89ed00ae26741e98a7881b344f489b914722824534893837501b210322dcc01f03da)) (q (ReplayFast.packedGroup 6 0x6a42e182370486162c25e84fd03060e4c1e38133069a076439e833f06e6026416d814904d216a448f42698c7643cc13490f086cb05d41da413386ca04cc11ed0bb029243fa0bac81b047a05d21a9c1c5000a0d4c206c34d03b210321a9c3532385039635f80e4828b00140ec8145081f0d34206c2e707870f0c0ae81491f610f0e84b814d1f85051600280cd8986122c1a682e7019a07641e140cd819a0c0c61c8caf1976051465640cd982603345f24401841a24242c290aa87fb189c97e800887f3130c26586411d0d0fbe2c48e3c87db18743db43d3847e38f21e4c59d01490f0e8ef86c721fd050e0e5860b0c2e189c12e823916aa0b740fb814315a50eb6002806c873b00cc09d882c87231e7c4b9438d8e9e01b21c2c0a509f623ca1b2c3850292026485990bf216e0d9441385fc870b43d488185cf21f50dce099850d180a30b46148f09184d0da685e814922010d4e25e806c85c3162c11b824285a7204466d8e1e84f73a742a0426d8d020e4a113ce291c9e385a01ccf49007107e62bd857d0afe384209ec13d026507c60ef804283df0edc63489d91ad61b2c6b641438ece050c81a90b504da42c20efc5bf0109073e30e861f1b2d066e0cd8b48839b365c3e08dde8337280452d8d81066e026a09ec19b027a15e46d88974827b04f46f584e71b91066e0cd85790ee9066e09e8e0082b3360c13d869b09ce373a04ec09d100210da050cb451c52328461a8dab03f238ba007c54923c2013c0e24009a18a0a02002c005008e0dc2002c0050f06227c00287b305a6001444f87b3039a0284084867f03fa0024324875b03be003c01682171d0e0dc43cd819b111a0b82050c8851069003e0e6889f0f66002432482b703be19fc313800f0dce3a1c06a882f090e0bda007c89f001219240e6836b03be0adc002875b0c4e19943d9867f0f36132c050800f01aa20bc17b88dd0d6a07c48c7819b111a0c8a007c89f00120adc0ef87b30cfe189c12f8209048e1da400740a18012227c32481cd06d60ce400287b3056e077c33f862702b2085c06a882f03de0bdc24a80a1110a1b320acc577000a227c3ad84cb0f360adc00486490c4e073433f81fd0f6626a41b8825f08aa1a340de819b093622342728159119a1d8438886331ab1073644f87b3021219fc0fe80090c9200143ad82b703be189c0e68665044e025c7b081cf0dce1294170c8c511b6232462c88e2844f227c0ef82b7001200143ad8627039a1b143d98113044e31dc2c68ae505c1073644f87b30212002432480050eb60adc0ef867f0c4e19940e6802d0122025c06282170882100c1a986e718ea129447388c511be236c4db88c886a7024404b86490cca03142208403039f1e6c47588e7118a236c1f088c8839b227c0ef82b700121924002875b0c4e1ecc089867f039a20bc06a861305ee124424a922d039e376417041cd913e077c15b80090c9200143ad87b3022619fc51482e115ca08ec1b882f7039a4b7219dcd4d1aaa357470e8d6085c316fc3cd84cb039e001c39142d386e2066456d42ab89960682152c09701220edc46242279332082c109899683d30ca45f241cf8c4e16442c588451351056669c8d1d1a8a0fe4687412b9e2e347206cca0d1ab9001600280d906e21ab493740d981b20016002800903d21ecc0ef83710256056431382210c920adc0f98793140a1e24019845705ee073c117821c83e712ec45c827f11c904ae32482b70c4e0cec36282270f26281422b81cf025607ca113c93b117105660f4867f0012192415b800502b20bdc31391cd045e244c31388b91f9a09fc10e415986d600246c5837103a619fc0fe8649056e077c4388627026a2814174844f117207b41ca87470046085c7a08a5f02b107a6002800910e222da002c00501b20dc493780e303ad036630880d90395059633486670086489457940d9a5f22b6a002c0090c4e001432081f5032a227c33f87b303be0adc06c40f9950e29245518a9b096a25aa066cc0d096a3042044c02f07520592002c005001222dc3d981df01121b1407c87b1026e19e4066858e81f322dc33f8089041600142d186c50012192415b81df0f66189c07c866502ca0b7c0668a0503e5059604882a50f310336324812b019903e645b867f01121b1410580050b46002432482b70f66189c22784df022e11b483680f91c920da419c8a3d14e2258c5338a65078629ca044c009116e0adc0ef87b30cfe0014313808903d20dac33c84cb23ba0ce40b2800e83d3089c45b80090c4e07a448942a5812e0314152840283d3089c45b867f0412002415b87b3000a137c4d58e810a620e7c0f48e4906e1089e45b8005044e19e412f82b70f11097e2c284d0844f22dc00282b703be19fc0048627044e035410b85911d2623742da42278cfe07f40048a290122025c06280230882100c1ca891507fa05660ac893e813b027461840658b8601920f4c4010806168c97c40f983da20bc3a386190b02168c1c88400800b0024313889f0cfe1ecc0ef82b70c9200140fa8ae501b324e450282f70476154c3c840058012227c32482b70c4e0014346821d0012227c33f87b303be001406c80f90c9204aa0b2c8eb11121f6446b88d1078623ba095c2b70c4e24e4502856081f30adc32486270d1a113c08b88050b01036615b80090c92189c34680d90439) (q (ReplayFast.packedGroup 6 0x4bc006803502be06a42c58577193e0ee400b81fd0285005e002834d001a057c0e2801725fa49620bcc1831b3e36920b1c91902c5057e1068286825f06a40bc8381047a003442b8005069a08dc021838b006a07bc128815f214e0834097415f84aa057a136c74d1c163844706836f1bed08f6002800d02f20e2c1c0885703de08dc136858b047a0d34021820d214e182c1fe844d05ce0d34261848f05b71a1415dcfed029a42fa134d14f1bc908f600681ef02f20e0442b826d000a0aea0bcc00d000a0d343408043047a189c0bc423d8d0200d40f7800d000a215c16d90a704aa09a4296823d075905e60bc83a3023a1e7479942db8c2e2b1a15dc03505730954134c2e702bf0d3409984390d0a09a41dc918522fa455c0af81631a260fa490c8b0a84db161c1d6412f8c160ff4097426985ce10b41a683b90d0a057c0b188011a2645f2128c00505cd08f62c38e40846f025c1c489a883df00141a6800d03de08dc02188950b8508de0f7800d0b8608dc78686051d0d08de006800503de025c4d489850706215c36985c30b3e0d34265879b1eae15ca0f7c00d075a07bc112d1431d0e182c0e5811d07f107e685d814d1fd507be1d6800d03de07e41d1811d0e1107e642b8e3c83df0eb42c385be835331d41d6418592322adc5568c59030904ce30e8132830b24d449541839b5a368c6d441778cba16620b2c3311301058e6a58d4f1aa630542118cb082bf10b46908d251a5232a42118c0c8293162c003880c8287393c19d4141991e385c67a8e1b1ebe383a09ece4f23ea344c69141338c3e3ca454a8d94802f16fc34280172236455c1389056825f08dc12240e99836359c69388bb18b903362ce813a814b07e43a940a1866e0cbc4e34099838607046754079805205da006c005001a003c03c80a101322bac11f813c813302640068047001e03a40af80a1801a003c03c80cd15d60834006800f000a01e40668aeb047e03a41a88047079201b463a8f750b8a0b9c3429103029242fa04ec3b704a1003604c8005001a006c01580c503aa028409184d9075a13044388f4c801b04bc0e5809d001a0aec052412f800a02741a686bf05ce050c1a68162813b0274002834d0132129409990a7041a1e7430882b90cea231c0108055025e06f428d85130a2e08944f186b9130a07bc4388c75046e223a097c12f0f3904ce00281330396182c112806d18ea3a1c2e281cb0c163a1c63a8005069a0b9c34287bb217d04ce099809d075a158c1be8005013231d411b851b069a495c0b286270282100c740824113720844328893882830df4002809918ea08dc438851b069a495c35f851310ba1a041db4133813204bc0e582bb075a21c409d825c825f02641d6887123860014207409d800a04cc106809d089a01b204ec1330f3a04248538611000a026426c84bb098211ac8e1812f0a36278c14989850d020edc04e89d8825f0014260879d097604ba099c099019a04cc44081ca8267033404c84d9000a0d3408b811f0282079409983a70706010c35f81830b76450c2d24183930a0d3436981758286058e85c814d1fd10516438806c828705440b18fb08283185c4f94133873e20da097c985069a470c36983c281cb060c13640cd813213041d64099800a0264062834f001e1e1c0ec84fb078604bc3d388970ef222aa050c78704b9026600289850132429c10686170c22182c1fe80a1019a485c09940cd8132083405090a70c22185c30583fd0289028604c90a70c22083430b860b07fa100415c879d000a076446780a1242e0ae4170839d0c16269a050c099214e184410686170c160ff400282bb075a12f409d840c8133026400281d9069a033405081c50396184430582bb01ca4bf411f8185014a1e6c0a140e58c16001490b898502650286002834d130a0764072804f180614d433a823f047202848a1879b16aa0b7460340a1930a170c71e879b02820282099c79b069a07643698fe902ba43f2072c00503b20392066c099099604cc0e283d3000a0764066825c826702642658133009e0f4c33a4133800a1afc2064099800a0264099914300d904ce002809903b205d4104821112e600cc09981a9014a0974074800e835300140e5860b1d0e13240d4823f0472179433e85c68353076412e84c900662e8c247838c826705d4104821112e600cc0028133251e0294206413382ea08241088973000a04cc29a879f081904ce0ba82cd041208444b98005069a026431381a9047e08e42f281650b8e23dc099867d0ae106a60198005081a04ec0fa806c82eb001404c8d7f0c163a1c036409d98d230846b6848919810266002809902ea08fc04e813d8cb201b204ec175001e0264104821112e603a411c823f25fa001404e870900d9027601980a50b860d244c281d90c4e0b3423581a90266027427e834d0279027630384bd091a3b9c24b83c7013906a601980a5069a05940ec868d0ada13ec1c2813d85ce0da409e823c82eb001404c820904220e4420641338c7e3ad2082c52707d90266002834d130a076431381c51afe25ec08f86170c22182c15c8a0f03ee026407285c3020a08dc12192170b15041697e800504ca05d40cb904316aa2c1a04ccd7f057225ec50781c5023e11ac1a9800f014a4bf430886270c2e182c0fb8105000a170c07482b90c2a0d9432b834d03b2) (ReplayFast.packedGroup 6 0x47cc230875f0a4e387a033c1d90142019a072c2930532148a04dcd0519ea03fc67d409996823c0c59a4067960e271c66080990135011e4b680050906011a02ec64f0f461d9478c871f1aa9011e0a283af056e03940028163008e0174033802d005e14c424089aa80cf1d6c26f86490b3e0adc31387b3023e045c066853500ce05241cf84090cfe284c05d823b0d0e0bca0a4c0370fea08b412040cd8c920adc002867f1eea08ec1ef405d800a03940a283af02c6011c02e80cd0dca192c6b984a91b2104767a883ec80bb19242cf82b7000a01743d98d7f1136046408e91e1069e02ec11d82f280bb136c2cf805d0f66036457689b0819b051402380e502c6167c1d782b70c9603346bf83f90ae60aac11f8f84819b011c07281630b3e05141fc805d0c4e19a4489405d8f662bb402e816f1d8e015409140738036057a023c0e502c605140a4875b09be167c00281a3086204740668047023e03640568072808f137c0a2875b01ca10c42cf80d3008d068e0b1814502921d6c325800503b213240d1801b005603148f0837483470adc3d9811702ca08b477e8607041207ea0b2c11f08ee233a0a4c0e502c6192c0028149167210c426d81ca829303940b1859f028a0adc3258005098e052421884db0bce0d3c08e80cd0f66044c6bf823b1f4505260a280050f66042415b8d7f03fa0ebc2db864f0f46059448c814882cb16dc32787a30e761d94408830f156102b608e80ac82c7051415b80050c4e068c3ad83491b16058c32481d502ca1ecc08b904b0cfe0ab40e08383038a09fa0eac649117228dc0f981c5869e010a0b2cd8b075e140c919862d1ab5058e0b1814503461294002875b038a3eb443f8d8b06920ebc0b2820904221fa409483950c361ebc7818d54838b3b440b1c14503461d6c6c5800506920ebc0b141a3828a00140b281fd0f6604240e28ac5000a05140b281fd0f6604240e28d8b0c9611ec1d78005034507166c583af030a07120e5c64b094a335431e86fb153e39f421489210a3a0cf42d8824d09ca1fc20e2d2330bda18b41f686e283630c7c263829a82bf00bc1d4906c81cb00142418145056e03940d8815f0cfe08240e5875b000a0d246c581c4839700bc04b853103e226aa0e2c7b30412045c32482b70c4e07040dc81f10e8d07060fe844f094a0ebc15b864b1172079433489ab0a4a0fb443741b182be3eb40b28211041207f40af8005028a03943ad8349075e1fa46c581b1072a47d443f41b1894a04a44f383ed0a4e12e448841758962243a060c117023e189c01b827f018103960028483028a00141d7815f01ca192415b8d7f03fa07040ba81b112ae06a448b41c18c96001423d41b1800a051415b815f075e35fc0fe8d8b034506a670e91610e3505d6187817483470fb4293830f12b506061a786d682eb12dc665416f81fa2492072c64b08522a7c66a863d13be1bec7af85ad01c9058e0b1923282cb19fc0a2415f800a120c0a282b71afe07f41d7800502be246446992330c5a1b8a0afc15f0bda17ac316891707d9057e327877f0f461d940af4163861e263a0afc9571232336c48b41518a4e153a0a4c3af0c361d9434885f10cc6197c46983dd18de07f43008028828b00144c2413b839207044f841339c2635dc7078e1b078a378208ec5c703610286050811d160d04be6af85b11ab104760508164813302644e340ff9a02176c58340e5a40e3b7a06cc46b00b9034e0b7873323d6038c290409f81a6027a023d06d008d0176576805c819b075429140c1823e24da04ec52507d901b626086ef0251011e22981dc802f323c1268b34801f4a3c29a800f080e0e7c35c400fa51e14d4205400d801a005c313800f0182011c11086050c223a1c0e5811d098e0fca023c005002e003426e800f01b2083406080cd035201b42c4842f1d0e182c0e582e70746181c3049143069a011c0728259013903961d180e481d3369c55b8daf0cb6368206cc00f1afe182c74383ac80672bbc0a88161213d003e006801709ba00cc4d4802d003602440d1880f0f0e0c840628005130a0d340d4800f01b23d941d482e701d2057c07f82a481d31694441851b02e903663c385bf069a1b4c24b82ba8067005c06c8871006600141a6800d09ba04ec0748e5725fa0b9c3dd87b881d3005c06c8871000a06a400684dd008e0b9c019813b069a16fc16d40d9835216fc0028985069a1b4c0a44047808e14d4290409d87860664289851b013a07e2069c329065e3132060c017000a051200bc00d000a005c4d4801b03de3b3433689850cee138c345802d074a03a41f78c750571027e5788325160d005e002800d002e08940364045924e329200bc03503de0014006812f0352057c64f8017013e0a2c1738685069a04cc8c4804502c5027e0f7812f001a005c0d48251000a0d3401a815f10ae327c09981630d0a00141a68857006a057c8c4804581b215e454b803d860632ca00bc1ef025e003400b81a905160944002834d0d0a00f426182cb230d00f60108627000a0d341c180430b1619043328479070200d40af8c9f22ae460c8bf8045047e0b348b38fed210a00f406b80c0808b0e0c02183e703020b0488d81e10ae60ffc1fd9057230a034c022809f04e208120c1cda7145631c200bc00d10ae0944097803502be327c0d48005069a04cc0b1800504a2))))) (q (q (q (ReplayFast.packedGroup 6 0x250433f87d5128219fc0a083af02ba2ed431784b10d9105764a0867f075e050432e861b059e140c1a284b102c2056c5c5898d03222afa0a0c941075e19fc136814110520c345cf8bd3028b12dc2814141928219fc136801f03aa20840a2815d07c205020eac9410cfe09b41d7830d03aa140c37f80791751007e4a0801f0cfe09643ea827904fe3f5a143c4b1144109fe18683af0c96224c2814141861a050213cc3af04da09e212cc941003e0ebc33f82590faa0c34325889304f7140c5c4401f8b5e19c41b881d3003e02ba13cca1f1fae18ac031827902ba18c44984279943e12dc0cd4259928219fc12c827904da1f541df83af061a075428186ff17522e5c22f8bd8809b22f402688630481013602691e10502007e00f817e84f316148c9426d897625fa12cc5a10b5e22f4491817e84ab07e45b34251824a140c91986ff1d49093e3ea8502847b093c476851103c902367e2808c846f00342e541cd8a5e0732038c45100e1041e3448106846312ac28a40cd819a16ca113c23b0dbd089631a854683df07bc5c94221931242645ad4211866a0c9c4af420d889211ba104c3950031081619a8327137907ee1b880e30e4907e619a8327136507ce3e58b9c83e31d945c189a50a521dec0f68b8483df2f1c2a58ba483db16ac23841e197220e645d041d5896e2dda0e7c4e1003a046c72b41cd857a08c205ac0b5006e185c1de84a2835f113c36888ed035d072e2c98af68383206432a844f097606be0a789250241068e4d189af11f906865d48ba517323b845ce419b8a063f5a0c2c4b7143d02360468ac283031abc4c6416f931642645ae41638a3e2d6206dc29101b606bc92f415f94360c0451a415d896e05160a28335066625da0a2cabd066e262a0a0c1411311050e3158a0282830cdc19a8aba826712dc692412f801a0c3c52e411f895e3942037c113056e189c105806f0e8e0e3c7b0411d84fe030a074c0950e01034e016802f0a61033600686270bbd031e1828a3a818707b434e40ad8e3e324a050c4451e79027e224879680f701ec6bf820b12e5019e25c84b11515011e063818a801f364c1cc8d70801b0034023800f056e00143228a42808f003c061800c801f003c0068ae50c4e003c0238641013e09e4002806709c621c476689a9001a0adc33f8e870d8a07f422a857704760bdc179833903be0bb4292842d0d0a0ee419d81430c9a315c1268b14813f0514006809f001e011c3208162813f003c0fa8046813713049164047801e057c00682b70f6619fc089816e8023200c8f5400f80ce0014313800f09c602b4050800d056e1ecc33f86490232082400880471d9a23c4265819b03421f4434684fb1c99011e033867f056e001408e83de8023001402380ad001a19fc0fe86c507d6027c764809b000e0c4411383d105a60042050c0ad00ce003c0238005001a1b143d9867f02120fac0fe80a101a62ce404f80cd01d236ba069c59f0f66044c33f82b7113604743028efc8143125c0508e2f1a0a32845a28e171c523d2419e8868814302845838cf51a1233ec6268d0119b609343758f008143125c00880a101a6047c7138e1f1e920cf46f3411f99b61d8c3b691b706fe3d7c1f28b4881a7125c00880a11f020cf43ac8e1d049a387a050cc9715e202842bc878f1dbd00466478e0f166a384c14f8010819b3b2413d40ad80ce288c007c00f025e003415b8005002f28140c0400f802e00343628047000a003c1e6867f015a08ec066809700460d3c4ac88a9118225442e38594819b00340338435019902b60068649056e00141ef400f823e0514108800d0d8a005c03384df0b3e003c21880ad01a6102a007c4df001a1b14023800503b2065c264800f09f20564885815d1ffd047611d86e8802f001400686c50692011c76485bf092e0f3400b8133028a07f4188921b07a246dc0a080070309005e00686c5056e068c1e68047092e16fc00283491d92001c2c58f8d22c626ac00b8525023906960fe83ec834705140fe8047092e16fc002800d0d8a0d24003858b1f16125c764809b0622486c1e891b7014205040c280a51e921bb20c2c2d3044d05e61a782f48143325c6478cdb1941019e033800d056e1ecc33f8113014205bc3738005001a0adc033867f0f66028432186c50eb6044c0b7887119f207f408484a5030a362c0bc8ae4833708e41ef417983fa15dc11d813d05e60ce40cd81a30c3e17a40e78d8f1ad206940bc83791b35068e34882cf0f860d646a98de50399066e1368dda8143003436280670cfe07f43ad8047000a0282074ccc901d1028615a809f014105be321819504763bf209dc6350c663702033c00d0d8a047c91e806702be192415b8627027619fc3c98a050472157434386d68277003415b8a0505ed04ce30f81831e75019e0af81f5001a057c6c580050d8a0d2415b80470c4e1ecc084923d026618740ea81d900ce066c09d816f192e27ec1538de882df357c68b83cf1a81057e006812f02be05bc33f415f801a04bc321811f056e045c77e8f05028904be0028047001a1b141a48d671e9204bc0af40a19b1604cc30e80a082670524099416f8c86058e15b8a051e0a0bda0afcd511ace34d46a0861d09e605da0a4c7511c35051633f800c823f1ecc00640ff859e0b241ac831708c217d4293845d1b41005e00b8e128143) (ReplayFast.packedGroup 6 0x10d421d41998b4e155c27d849908f906367eb864b13ee0dac19c806702bb240c3b0412b896629da079c64b0076163a077c03b0c961642032c18513461e8c39d8765143e18ac318865d00ca48cc1628a1c81b70adc3138647140a1e4c74980fd0aa608e40b4861880cb287c53b825b07ba17d422d82c714390136016801b043100ee032803b0f6223fc0d0403b80ca00ec006864b0b1608bc0d088bd0f060dac02685a30e52083c06d818d0191036e31288190e0a35f4129404d8f0622f4006864b04da01341d181251d0a032404b87bf087a01f446240b1826a3a4a032c065016216843d884350bc616142e340b59b7e0322058c1a100ca0dc42c280898b42072a032c1a106aa00ec0068267075e192c2c5822f00ca1e6c26580690b460224394823f02d202c409a86fd08aa0ef427d8e7e8163081c2c5822f0c923a4c8768603025501a632584cb0f3610e418681ef02ba18ac4d181f30f461ea43d087ab16e61a548db83771d3e45cc8a280db0ba613bc28784f1052201a442a92b080cb00ec325858b045e189422780bd040e083c05885a309be1e6405a82ab0332123c09a8064816b168c26f87990b16189422780bd041e081c00680b5026a1bf409086888163192c2c5803b0c4a113c05e81fd001a0ebc058904b01be18ac78c88e281bf0c3443640bd845e1ca4120866725fa16d40bf8280816310e401d81a1089e192c2c5822f0a760b5c103820f047e066409a88470dfa0ef427d82cb0006059c07980ef248602f466b816b02fe02c406f92c3036a14e2165c62505da0daa0ccc2070c4a162c11786491d2643b4308812b857e04aa05ac6250b1608bc3248e9321da184415f80b48257162c10780b589f602d2049c7f91efd00ee01d80930156168c1448971040e05fa049c03b01261e0c0d04093801a0ebc0d0809303320dc427e81bd0b0a00341d1864b09923b441d781a30f560ddc481918d0a1604aa0ccced1061a07bc5ba83e116ed024e0d0864b099200ec04983710ad2150c08ac19924dd024e01d81a10c961324768800d075e162c323822f0ad204543b78efd0a66024c1ca82cb0f461d941f181fd0d510b2e1868e2a81af00345a3403b801a0ebc32581a10076168c06b820d045e1ca40fe82cb031a23fc0f0c64b063e168c0f042cd845e191c8ca8f6302710b2e2d1820d0c4a09fc38282c186d6170c042427f89be168c1178729041a13243cc80710c8e00c4117820f0fd21fe4306876f1d25035e325858b0f6210d42d18af68077068400683af0c960b5c00f81fd047608fc01d853b041a035c18f836b067209fa014c01f03fa0ebc01440d7801a007c107820706aa099c06b84d906d60ce415c84a51f5a0aee3f4823c8573007c0fe827fa35e1acc4ca8ded04fe3c6206bc64b1da2132448184f9229245d47ff828d01ae1f34151403b803e08fc11d81a10c96162c1b8801f040e0034133803b117a05fc3a1403b8b92192c76884c909fa240c356914922ea3ffc82c828d00762d5a156d1e506e109fe3178c6084a308ec3a585ae805300a48d741e1a35e1a8c4ca841504fe1abc4f541a1801a3022044c01b0111063604a801b005e024404b9227104502fe00680bf03461e8c18681ef02ba063436e80e103c102fe006830d19fd018e006864b1672068c3d583770f4246dc3d486950f461cec186815d03de02fc06d8063172106365d28ba101c22ea20c0c5b7075e192c59c864f0f560ddc3d091b70f461cec2628251055a06340d0818102961ef45d94181875e0604351807500c611d2156c2c5055906365e28bd917622e844c984eb031a1c72156c73b0eca1c7c1ee877d0bea0cd4163845b13c1018e77080e0805300341d786b3055a018c4d682c700520812156c6a30bde12b4357403180620af41168efc855701c440e40298c5600a44d192330f0a1e8c16285f50e2504b61888eb907d903864d187a90d2a0c6c3d187650c56149c38f812d1d82392c2d6854f0a9a03849648672853f160414dc0351cb1036e1e58e9b18fe0fc42eb822b0316216420f80da817f2eb45ce80bf171907ce0f98b8c853346fc4d7429392ce0cac520428b93461e848db862b233109fe315865d134648cc3d484a10d6509e638f86f30ec509664128810844317ec8dc420d8b0a04da0fcc4f3041907c61878a4c83ab1be44d14141861e258200fc01f0cfe050200fc01f1811050600f8305003e192c0068b4a803f075400f8141042219fc4ae832b142d007e00f814103aa19fc0f88fd7075e12e428141f1861a28920eac8ad028307541d78141001a3c9a0eac14103aa00341868bd283ab07540a081f9001a2dfa0eac01f02823984281416f82de0cd4199898282df266c19b8ace82830c340a084b9003e00345be414192860c340c8801f03aa050419a89cf13461eac1bb816f139905064d187a3001a186c110814113461ea434a87a3001a07c20a0c14103aa00343ea41d592860c340ea41fb840246ba0eac503032300345c4416fa4621b820aecbcb1752152c5cb4063801a018c5d483e1172d018e1d7862b00c505062d781fb0ce1018e30d864f0f4605bc74d8220803f0c344a0867f0282007c03183af02ba3f5c3158287145a287471587a30f522e0c3bd86950a5207b4758415d928219fc0a08063003e09b450f84b7145a0f8450e4141803e2504325804d061a)) (q (ReplayFast.packedGroup 6 0x541d780190066048c5028aed01fa01040c483390f36132c3b084e5093901060ec864b1672131478c8565221900ce1f381d90c9619fc10581fd0f66016c15b8627075e11644b98165073e129478c85651df6441411b84c91f9611e432480410d1a28448839109219e496c0c74019801204bc315867f03fa00341d781f1003200a67b9818680330024006812f0cba19fc0fe82b7002a0ebc00b8067046e02ec4d5852507560fb200bc62b075e3c644e291ae801330240048783002e006450f8015181204dc49983af1fae0e6c25b828a803300546048137002e24cc00483af073600642d1801f03fa20447eb876502850066312870501760dc40e98082802f30240048015026e0d541d788bd00860dac3c183390032168c00f8e8502fe07f400b81250052052c37f862b0e062052014c2d7210641fc000868f0dee38e4150907904720ba44529064802f002460487830032168c00f81fd06d60ce400a8137075e09b415c8029002e037a014c3af181200241b583390032005409b85a30f0609b415c84a5003e083c3368043057500666048371002a0064268807f232500660048c090f060ebc00a8019024a0dac19c8043117a04dc0bf85bf0506264404281fd09b619bc75586ff0296387417740198c4a1c1405d92fd24dd00266048015026e0ebc01989331fae00240c2828b073500260198c091fae18ac00a8137126600a400c8647075e1894270804d0cce0dac1b8839b06720a2c38184a500ce07f4368844f016e0022026c0290c4a00cc43e801500320ebc026844f0152113c312864718e6493c05d85b5053e086402f921e809b00cc00a805c806730240148019002a04dc1aa8267075e08bc019804d0b4601a2026c033232613440288267018601bc117853b06aa0ebc32582d7167213147c28f8322ee452c14682291c721bdc1518cdd01a244340ce905a8067464c2688033018a1522019c4e123261344028822f075e192c7a0806f00fe132405191d7006500a660483af009a22fc0148fd7030a140c10881628053005400c919309a201440378015003230248c981fd026e01341d7864b16720784014404d8032302400a8137075e01344998fd70c56018c2d1836b003e0e6c19c896e80c700546048019009a3f5c31283af00c6113c03280a985060a2414b80bb0b6a05fa032c62b0c8e0ebc0fe84cf017e129478c839a80c700546048019009a01761d780670c96240c27c84c9234d013615684d08033013400c8c09002a04dc1d7817100ba24cc46c8fd70c5a01942d684e106d60dc41cd83391bda379c2528067049627a4368405d80320054021824902fe4bf4140404d9812005409b83af009a24cc46c805d030a3f5c077847901c1017600a8c09026e01344998019003e23641d784df1fae017423c80db01c101767eb85ad00ce03845fe84eb14cd013600c801f0b460a2400a89448033302400a8137003201740fe83af12660a6c02688d90532129403381850c92113c27088ed01523f5a02ec019040e01740bf897080bb00546048137003207f41aa8267075e018c31284e1015e199c1b580b10c92113c02e81e51dda0b9408e405d894a068c02e87a30bda1c4a058c1fd0b6e02c2057c019075e099c6048015026e0d5403184e10c4a04dc057836a80330054604813701ca00641b8820703ae05fc39b40ef802a302409b8180818702544be40af83be19ba00cc015181204dc072820f040e0d5413383af015e018c333866b0cda0dac1b881d7018a039c3f4824705d60b8c30c80c307ae0e1c00c40e583fa0ebc49984cf11b20a6425280670c92061405fc6250da21b54227866900be1c2a031c06308f202fa057cc09015e0dc206dc4a5035d00ee312820f03fa0f7401d85251fe502be10780af040e270a057c0e3015d02c6768805c81531fe40d4406f845e19f412187f901621bf2021c22d040e090a01fc0a9039d00ee0fe8207041e08241f1401580de001400a40178c5605d438184b11219005603782b7002a036c07785a1002e00bc04b834f10261b5c02188e91136281200bc64b0076005403780db0b1e03bc33f820b04261ecc07280170226265c1bd83bd01e610c401f40f387461a047734017856e005a072c5a10cfe082c45c92030372071206dc06f0c96189c00a80ef0b4208dc06d875b04ee3d2a06dc0f300de192c33f87b301ca131c18f80da81cb03cc037864701de00542d0812f0c56197433f820b0f660adc1d79203022e3bf40bf85591ce213642d08087094a03941424087875648ca03ac2b700560d3c04340738c8e0adc502817880df00ec32589f7002a03bc3d888fe802b04ac00280750c9204ac15b8d7f03fa1ecc32580ef0b4200ec1d7812f0c560054079879b099608dc0c380db02d207c4271807300dd061e78c86311e6d005632582b71afe07f41d7875b0282163c11b818713560d3c2a98014830f07648fe80cf0aca061c727407582560014325803b01de04ac3d8818d16720adc6bf81fd0f6604241d7812f0c56268c78c87a30e7601d4691418d82560adc6bf87b300b6082c4b9875b0c4e00ec325806701e61014264823702d101d63e08075151104ae077803b075e192c3d889f706e20dac0de83391fae18ac0c68199143e061431889a308fa1eac2d383771d52108421a812a83330ce41d7864b089e163c0cc8ea901d6) (q (ReplayFast.packedGroup 6 0xb5c188869107a20f543e1803f00ee125c2df80390c92113c36080070b163e342ae92430b16001c2df849706aa482487791e10092275c4b84049892e16fc7c6800d00b207dc06683f722c6448c18c80491e8e124c64e4039892e00e47168be11b9e37d471380a510220b0c04f407780ee191c2708031099202fa01fc009007e017a02ccb491c5a38bc2ed8e26807f0024764861d00d61894070844f00ae016401f80bd00de07f411f85771c9e0134702815b02aa2bea02cc439045e191c27086250b4a03cc02c81a705ed0166227862524ca04d417280590e82059c6df847e81e71694117864705e6184434b40ef97922ccc10081b681cb001c2c584c9032e469a00bc395002d0166270811b00b2487a070c4f902b210e402b81970992467206fcf671db5024e5a48e2d14022f8405b8ca480ef0b04117844f0d8218942da80770ace29144204077889e1b043248689012601da06bc0070b16423a061c20104f1023e5df8de918fa2cbc29386ce80eb162c00384c9032e10e402b919e80d7035c18e8cf9001a187428c80e51b16037c34280c305620c44348863300fe20043d681770f4a09ac29383d50f1a1f0c0478295037621e42ea807500d644a206dc78d0f8601d2068ccf90c86003470180d1195e18746c580d10d221f0c06d80df1956279465a40db8d221d1406d80e10d56337c31a84491dae39e2068cd8b0c3a0c245c1872d2456034478a8bad0b5618d40bb40e58af2030a070cbb30612334a06fcb89061232ea06dcbdf0612341a068cbcb061233b2060c0c116e9030e5c08309196503061848ca6817f01c440e83a1023607aa05dc60d074e079a028c2bf01ee014200ec01d11da185c77e409f8c72027a05bc20104b102c61628327066a081470e89b4815f06cc5b58335137502a60548acd06522daa054c333064e2bc2051c61d05a20f045c38c5d16362754100811102f502665238036812b08048d1408d963a08045c4408784020fb2041c4eb076501fe32e85ad0f6901e6275835d04f901d62d6835b1bc901a67508ba680cf051c2128f4280cb34441cc8d20802f001c00b404d845e0034268804d0481018e2cf843515ed017e2df8439000e162c24b805723490176764861d1a6a359c4ea8d410a7a3172026c57703fa393c0208b8280233c0c00880988087187416483170e3e01045eb40339ab21874164831710ca1c7a00bc61d002e1ebc59d402984022e1a00fc3f50f5a38b200bc61d1d7e1ebc5eb40119d920132004c64b001200440168095003600ac048801f042e1fcc014867f13ee1fdc09380170ffa1efc000880920e100a60048011003e006c01682170cfe017c008801b003e00ac325861d13ee1ff409088190065007e00f80090022003413783af01be140c18684b710b5007e00f8011001a192c25f87fd0c3a00a4019c91501be0c343e9884d10c214f442f401f80220034004826f075e037c8258502802300cc002801f0022017c01987830c3a0c340b0815b096e262c5cd82a716b9007e0088009003e0c341d7805c803f00cc3c1805e802300cc02f80090c4a136402184a50f06018c10a801f00e20194324844f0caa20640d784330ff2048407b86b9093e0bdc008866704650196186828680c7017c01980430f061874014830d02c2056c258898d17560a9c5af404380be00cc00483af00861e0c4df819a80870c3402f803300120ebc3c180290faa140c5da804316d9017e0198005002d017612786ff175205bc03c4017802e0c3425c8b7c802f002400b830d1571005e00b830d075e268c3d583770f4246dc3d1803306aa002416b850307b602345b08849109648e437091c909d2071c0d68761053a0d1a00bc0090e56005a028c22f1d25013675f8b82802f0ebc00b827a808718bc86a40418c3a04b2019c009075e3024006812f00820c3c4aa8033028a293a019c009181200340208955061e00cc1d7804311720e547818a58808700241878c09001a01044aa812f0c5619741d784ed14a10106604812f001a0ebc3ad87b302120c3c5278a53096e0752019cc09025e19740068009075e00cc0a0830f00821e8c4d184b914a9010630e9263140d00ce604812f001a0ebc3ad87b302120c3c7b689a30f461cec52787c114a500a632486551032048415f813505ee08bc0e040198eca106475682a8802f0ccc0fd401597aa2e0a004c009000a005c04a80290012005c33f800d00560ebc00a87b300b6031493880bb103e18ac00c81fd0c4e07c40198123030e1a940998f531eb60d0c38140338012003400c80170cfe0adc015834f05f21e443238075005e23a2014c5a312f9005e0048005002e002433f820b03fa1ecc02d82b70c4e00541d7812f046e02ec01487d10a4a0f7418b87a913460c3c7ad40298c9606c200bc0090cfe1ecc02d820b0fd20adc1d78015003208dc05d8005025e19743ad800d028213640fe8017094a04a406083950c9247d419588ae803300240028009025e197431580190cda00a40158ecd00661e4a014c009001a00642d1866d0cce04bc33f820b03fa1ecc15b80290eb6005c25280670c92030200cc0c3003100ce1d7875b2096021a00cc0090cfe082c0068015075e00643ad80290ae602ec0bf925c80530024097862b0cfe07f400683af005207c200cc009025e18ac325867f041607f43d9805b056e) (ReplayFast.packedGroup 6 0x362c30e92290ba1001e0068009000e003c43588a9064e198c01189510a52006c0d280e8803714a44358023242620fc26b80b70212043c3f5819f120d003e00380c5005e006c006862319f2190c007826f005621c490b8195063a47840a984c100720ea406f85c1003a021401b402b800e003c006826f19f200c476987d6801f001c062801b001e4784006802f0056190c90b84c10752049c438815304ba146c44182a4801f003c016834f006500b60078cf9000e00ac006801b018a076c3418121012e0244017821d088200ec1d487bf080600b201dc00f01a213ec3a74039847603a2016c07d0181003e67c8007018a00ac00d800d18ea48b48f0800f0ffa21c4260812102a61efc01640378086014c152402d8b821a14833814d1f55003e0038c7519f2008c48a85c1001e010c074887b03fa0412007c00711de001c67c8c750b82034c006800f000e006c006802d043603148f0922d18ea190c67c8623004602441b58adb04820ce410f82e905c61864242803710ce252441e85b1018500de01185ab13a200dc49684e9123500de1348492801f253c4a3883b012a2e0a003c00d0012001c0078cf9168e33e4006837106d602a40578339041a04dc35d85a103a2094439481fd006e20443b191b700722f841938ca4807300dc1fb80450b620c9c5eb403797060c9c64e4033845e09942c382f11ece2a6427a400f801a001c0078e5a803b003472d400f800e0034004800f003a001c007800d18ea1e0c359836b067202c40b1401d8f0602ba007c007001a00240078031170e001c0078327003a00c60068c7515ca48b41b585bf06e215dc2528339008606f40188b8516fa2dcc287875d0d2a2e2400a85d280630b1419380310ed60ddc0198c85100e143a019c0310ed60ddc0198c8303163192019ce1d18bd00c640880ac803b002462e400f800e00340804007800e23fc035400780d602d4035800f000e0dc42d086ad24d9001e007806b000e0ab412f4007800e0034004800f19f24954092801d0b3e33e400680310aee10d42f34031a4aa3b24018400f800e0024019803700d600240038033001e1e5457283710aee362c06486ad01ce00ec519400f801e00de63a8794801f003401b92551d92003a01bc00d15ca48b42bb84a51b1600dc0a5867b05de04f42ed8201170500de6c58037007200fc68983d9073202346ab826b161500ce003800d024a01ac004804124aa012413385a30066132c3cd822f0a760d5416b8ea31d4e41dc840828d045238e437b82a319ba032c837804d89a619ba024c00700d60024006804109963b2492a81250f36028c0c183cd20f901060068c7515ca48b42bb85bf008601040a5867b05de176c40a4041894a0102021c36b010a168c2dd837124da029c26940419b161874167831124360b441ac920d13f20dfc01f87c118a62dec69e8b1101ba273201fcb770082080458640378c3a0eec78187af1b3900763cd84cb003900c6021803100d1003e30e831107a200dc7a38bdd0af220ac0078b9500ce080403f8b48807707f401cd1f507da149c03240378c3a010c07f9253073235ea019c00d24aa049401440318c3a0c4490680ef059e0d643ee808e80531e6c26580d6803b0ad4282400780d602d40358371003a001c0fa8cf9005231d42df8d8b0c8600c40bf8ae50aee48b4312800d0c3a075c356808501ce004c0199227050247cc01d40338b7e021427c86250b4a19bc23480fb0d0a040a014c06b016a01ac003801d18ea33e4916864303ea007e018883306e2003400b85bf0c4a392435680850d72100c00983a108c606fc3fc8106803b0dac03540138272482c0134011a0ea055c7e8400780d60024003801106d6004c0314017829e1a22008c0b500ba113c006836b002600742bb8011002d0076006923b0cda0dc411e85c701ea179200bcec90065004e117858504be4b4c7a0401181120dc2003c06b001200fc0088013001a004400f84df035e12942c580070c923b2431283550c3a0b5c24b85bf059e3e341bb855d02fa43bc00e8f031002393c1ca83c703fa25341eb8121135601540278193048a0b8c00b401d9c0a38b471a923713fd005e764861d0d221f0c18883d5092e001c2c585bf1f1a113c312800d00b207dc00b804922c6253402a805b102e4174891827115e1004e00680091d921874188869107a21f0c01c4011803e0074227822f1d921894014836b00223a4c15e82bf0132078c084804f00990046764801d001a04d41728011129a04248e9804c802308bc00683950742004445385770026492200ec647006208bc26f84c900e200743f4803700a202ea00fc05f1d921894070844f003e00a600680bd03fa083c0378577047e393c0268b83021627fa00fc0e100ae10e42278ec90c3a486c18986910f8608bc323800d00ee027c334836b0672024c77690ed051e029401485771a8e1ddc62e8f4f0b4e007a052c5ed0a5238d48f840938672189422785b5045e01dc764861d24360c4c34887c3001a0bb429280290aee351c3bb8c5d003e169c223848f0daa1074121401f803e3bfc7c0824d1ef100a6764861d24360c4c348878d012600441f6802917ba2d040f68b20813f16942278625001a07740288121009e059c3374077801a0e5411080110aee090a00fc3f51f02007a01fc0091d921894035800d0c3a)))) (q (q (ReplayFast.packedGroup 6 0x7e6fd8dc300ae089200ec3bf00e9001e004800712e249040b840118002004400f801d035600842128001003a009425781ab004613ac017831d0f01007e000922d18ea0dac1b884a5067206f46a28d2f1aa613ac01440118012001c27180ab0b4649bc2dd4007800e000400e80250dea12bc0008025004618d400e84eb03563774388850b0eae46dc7708781063a0522003c01f00020efc0038c7501c1001e0008075245a0dac1b884a5067206f412a88d3000e00a40088dfc805304ec3888d44803f007c00482670e6a2ce409284c506aa000416b89c10052420429d822f20ee0a341148e390dee0a8c66e80cb1581007e00083bf0012007c63a827e803f13e400f922d02b2039200fc4c90c86007c1b540098012003e00083be801300240078001005a21c4554402d801200b40008aa9001e000404d893d11a61e0c5408a8d046225a2004c031001e0004004887117a221c40194009800200c401c800900662f42004c0010012190c67c8195063a009402185771aa600040d589ef0cba1a4401f8b7101b62f32015c4430a82000401540439aea330a018c00f006201064388036807733e401b4031801e00040188783105100c60008b7f0072000401d8dc30062366401fc65d1d1500ee0078001245a129446987831382347c4278d2e8073003c000809b1aa1003e00083bf001e00de0008d50806b00c45e9403380023992018c30d1c3500be284870f1c8500b600086bc80571984013ccd9177100965d783091999008e67b8bd2804332fc5c7401d97860c2467140138c422dfa007c0011de600040078c7514d1003e0098001127a33e41b58339001d004e9168013097a0004469893d06d60ce400bc009243646dc00b8d531a761cc46a540179bfa37e46f28df6802748b4252836b06e206f419c800111a624f407d8d45002348a42f486210e222f4a007caab144e2a9c7d38aa48013187c3108b9e800f277439689f5021627d46488dfd1bc637140e1847280070804199841680030004003800914e100060008007100900063218001032a485c2608871000e004c2c18011056e003c3d98003041619fa009c0010c86485c0ca80070aee13044388011000a19fc0fe801700262a1200bc0a10a0e1cfc18b881114d9004e0038a4f15062044727876506c21e342ea85ab150d00460008007002e001c45980010c86485c26084a510e2001c6c5861d0022004c54d896b1462292404086cb02da1ce40de89f90ade0db2009c0a10c3a004c10882931442257429e8a16802f1e0c45940139e1e1502008c95314fe259453e8a3f0a7a2a1a000c00714ce001c009867f000a07f40008ae50aee160c4a98a4b14d629cc293871f07da1d8c1ab91b704f21cc44e940018002004c0038011000a292c00b8643032a1ecc33f821304160b7c11b858d00e60dec2de81c9022a033a00bc7b3021229cc0e48a610e2e298a009c011000e299c50d8a73003a197430e82cf06b2298476e8a64802300040038011056e1ecc03d803500260adc3218ae503ea160c001401380221d6c00281d9000208dc31182b700f6190c3d9867f03fa00d40038013080a47f4067817f032a07d44e4856501e215dc27c8e4f062a05ac1b18c3e8027190c2c68f1300050046008800703ea190c0ca8583004a008c0108013242e129400b8a191442285c0e488ca802f001c00b40258c8606542c19217094a001c53981f506e206f41b583390042299c6208710804318cc31a8a8e8023001c008802100473da452e40218022001c00986431c06001c0fa861d0042286c1968a4a80431974167921b002e0ddc8db8a1900f22882008c007245a12940fa861d00222ad45508a910b9a006a008ca7303ea286c30e8011003b0c9c51e401b89d618d432e8e790e4e14da008c65d0d22298c53686351405003e15b8011001e098412b87911df9004615b867f0f66046408980d51df90006008800100362b942c18577000e292c1cb8d8b020a29aa00dc001000e299c52581c91b1629bc5398a09065e430438a8367067a28f200bc3091495004e512830914a900460fe867f000e21d2007c37d000708d471b8efc8003001405a8371001e484435685c7000e48b4007801114120f345fa82150c4614fc00180010026167c01685e280270e8c191911506964102000c125003600043aa827520f5004657292110b920f34916800717ea06f43ea84a50aee190c31181f50b8e13f40eb86ad15b603ac35b80130d02362c10a861d003a004413180fb004a448488e80b9223d004610a802b113a2852007c00f15ca001c91681bd094a15dc6c587d501f200ac7278a6c801f2b94003858d1c9248b45fa81bd0faa12942bb86230c3a07d400885c312a61ab456d800f0042169400b809d0bf100860de84a50cde1a642338469003a1a040114011800e08541e68ae50b1a07349168bf50c86188c2ac855b0aa6004433385a506d6005c92588fb0d5a119423180608023392432181f515ca001c2c68553004248b45fa81bd042a1294311800f002203b401340219d3202cc071802109a61ae43994011842a129400780ed0d321f54252861d003a1a0400880d9076d003e2e887d51202003c27384e9152500b607a80eb009900ae30e85d11c7e2402011c07d02ae009200eca7714f622d453a401b8cf6055c29f401189f2085407d8011001f) (ReplayFast.packedGroup 5 0x4dc4dc86e915724bf43ed8b74804b00740068021800228d200ec0010445005600087830049004e00087e1149500260048b46801f14ac2d8824d05660082004c00d0011001e0038987021a2dda003c8a30216272a001c003000e002e18680010999001e001802d000a00044a08b86800700b40028003000e31d450d4007805a000c00580230b1a00142bb8b7f002600145c48b8100022d34014878b0ec620ac1ca8cdb0e72003c00a8131000e2df43c18987118601b45bb4007809600145c085ad0a4e214c257822b000e13ac7708083031e3cc43e283b10e32112c1ea87730039003e5c48b810b5a00045a680290f1617543b18cdb03fa174c6c5887116fa2dcc01582731572168c0b94003805a0004011800f002a21c437381f5094a006463a82ff1b16305c60a8c1d182630340878003136e2b5460585a310a2468a00cc0010d3d003e005802d004615dc0008d8b05fe21cc43b8a3518ea305c60a8c1d005e16b429386390c421f0c3e287c70eca0f5434a8cdb10f2153c2ea82c303fe080c1d8800f26320abc36d400b8002008c32c8891032a129430486050c82005400580310f861f2439d837705fe00642178c7b1819006600082ff183a188c71e8c1309d6047c63f89a118161fec2708ad5152e006460a4031801600b4011889100020bfc60e8c17005f4c046f2400b805a00140118b7f000a00045a68a1b171222445c0857900521d8c66d81fd049244cc97e800b05022ae2016c001004b009411140298b5a18dc8db82fb00523792015c63706221e941ea802985b20542013c0010be500960008025001a28d2012c303001a292a011c023001a29ba011cb8500020bfc60c4015803e00545bc402186820b5200fc00105fe303a00bc589026d00560068a6280271874009401180022d32007c28d11c1002600080c6800f129c27584430d263cc43e187c90e760ddc09f87bc8003001c00088da800f001c0068008800f001c004c00114d1001e007803b001e001c020800f001200047794009801200dc003800115ca48b463a836b11a615dc25284bd06720dc40de801700222f0c1938c80802300445e98327192100460088327179e2e3c00a80468023318c64680111911002600485a3003e02ac936401f86e2168c0eb80a724d9001e007803b000d007631c88430a9d001e000801d06160c740038d5300021e040d580211a9a14ac2d4802503f2009a003c001003a0c2c3218195063a188c004800701561fec11381df01bd001e00e8001000e0c2c48e80250136010c3219217094a2704015401d91fe001a008c5ad008d001e0008011032e00d4003801d059a0ce400f83af02b9)) (q (ReplayFast.packedGroup 4 0xc9088013003a005c74386411706003c0038b88801f2ec45da8abf001e2d7a003c0070016007418380090006004c743862909d6004400a87c9260247c200ac01300160bfc18380090006162400f921106be17dc5dd4011800e13ac005813105fe0c1c004800300262e0c2c4801f0b623cc42248b7a800f004c003800b060e0044004400b8016005401080118b12000a005c011061a002a012c333004900a62bc8022804b149c043401f894a005418386590011003e194800e8033172400140138026006450d4013800a004a00dc01f00362dfa00fc00d14d1006e0008ef48013002400d80050051006e006800a800f005417f801b000e2df200dc00d002a001c181800514a900560038001182600940028015032a1904000801b003e2d3a00dc0150cb200ac017861d094a00040188ad503d2006a018c137000500be32c84a5032a19040008c25000a2d44310801b064e2faa00ac015005b00044a0402b80023072005c00b170d00a6000815f14e1001e0008941000d00560008c1a800f001c0008c1b000e00b417f8307002a00145174015800e0c1c17f800d170d001e00a800100522684014842f005a224400a8005024a00040018007026e28d456a89b90dd24bf43ed8c0a80530054217802d000a0494448800105fe000c0038a1b130e) (q (ReplayFast.packedGroup 2 0xc60b80050079000e00180051976000460e801305fa0642001c003000e006c30e86330016004c0068017011633e42d382e71cb64592005c01300160034013400b800a001c6c58af50036002c5b78025002600a467c87e2801700340094009800e00649088022800f00b40044005800a002c17f83070012) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33536 : (runProg 6 (evenMask 217) (s33536,get4 s33536 0) p33536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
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
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h36 h46 h54 h64 h76 h79 h87 h88 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4140 u20 20),Z6879,(R u1 Z4 1)⟩,⟨Z882,(R Z5056 u127 127),Z882,Z882⟩,⟨Z1971,Z5438,Z1971,Z1971⟩,⟨(R u121 Z2952 121),(R Z5846 u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4368 u127 127),(R Z7124 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5151 u20 20) u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2210,(R (R Z5566 u93 93) u114 114),Z2210,Z2210⟩,⟨Z3318,Z6068,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4568 u114 114),Z7459,(R u65 Z427 65)⟩,⟨(R u28 Z1398 28),Z5242,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2454,(R Z5648 u117 117),Z2454,Z2454⟩,⟨Z3568,Z6356,Z3568,Z3568⟩⟩,⟨⟨Z652,Z4935,Z7785,Z652⟩,⟨(R u65 Z1689 65),(R (R Z5358 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z5752 u127 127),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3818,Z6688,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4192,Z6897,(R u65 Z23 65)⟩,⟨Z932,(R Z5079 u20 20),Z932,Z932⟩,⟨Z2030,Z5462,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z5865 u117 117) u127 127),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4406 u93 93) u117 117),Z7201,Z270⟩,⟨Z1198,(R Z5175 u20 20),Z1198,Z1198⟩,⟨Z2240,(R Z5584 u93 93),Z2240,Z2240⟩,⟨Z3357,Z6148,Z3357,Z3357⟩⟩,⟨⟨(R Z487 u76 76),(R Z4640 u109 109),Z7558,(R Z487 u76 76)⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨(R Z2504 u128 128),(R (R Z5667 u36 36) u100 100),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3645,Z6440,Z3645,Z3645⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4954 u36 36) u100 100),Z7845,(R Z701 u94 94)⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z5781,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3858,Z6733,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4249 u127 127),Z6951,(R u1 Z39 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R (R Z5107 u20 20) u93 93) u109 109),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5513 u93 93) u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3047 121),Z5930,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4464,Z7265,(R u7 Z316 7)⟩,⟨Z1288,(R Z5200 u109 109),Z1288,Z1288⟩,⟨Z2280,Z5606,Z2280,Z2280⟩,⟨Z3430,Z6212,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4692 u114 114) u127 127),Z7620,(R u12 Z548 12)⟩,⟨Z1566,(R Z5308 u117 117),Z1566,Z1566⟩,⟨Z2623,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2623,Z2623⟩,⟨Z3713,(R Z6508 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u12 Z770 12),(R Z4983 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5396 u109 109) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z5802 u114 114),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3881,Z6780,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z87,(R Z4284 u109 109),Z7044,Z87⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5128 u20 20) u36 36) u100 100),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2162 u46 46),(R (R Z5534 u93 93) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6012,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4498 u36 36) u100 100) u117 117),Z7304,(R u71 Z361 71)⟩,⟨Z1358,(R Z5225 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R (R Z5631 u109 109) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z6284,Z3505,Z3505⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4908 u20 20),Z7682,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1617 28),(R (R Z5332 u93 93) u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2655,(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),Z2655,Z2655⟩,⟨Z3763,Z6612,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5417 u127 127),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2926 u88 88) u128 128),(R (R Z5826 u109 109) u114 114),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨(R Z4098 u114 114),Z6820,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4156 u20 20),Z6884,(R u1 Z10 1)⟩,⟨Z892,(R (R (R Z5061 u20 20) u36 36) u100 100),Z892,Z892⟩,⟨Z1975,(R Z5442 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z5852 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4376 u36 36) u93 93) u100 100),Z7147,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5157 u20 20) u109 109),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2220,(R (R Z5572 u93 93) u114 114),Z2220,Z2220⟩,⟨Z3322,Z6092,Z3322,Z3322⟩⟩,⟨⟨Z440,(R Z4588 u127 127),Z7477,Z440⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5246 u127 127),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5652 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3591,Z6380,Z3591,Z3591⟩⟩,⟨⟨Z657,Z4941,Z7796,Z657⟩,⟨(R u65 Z1698 65),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2710,Z5758,Z2710,Z2710⟩,⟨Z3825,Z6708,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4204,Z6903,(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5083 u20 20),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2053 u36 36),(R Z5485 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,(R Z5869 u117 117),Z3018,Z3018⟩⟩,⟨⟨Z290,(R Z4416 u93 93),Z7220,Z290⟩,⟨Z1206,(R (R Z5181 u20 20) u114 114),Z1206,Z1206⟩,⟨Z2245,(R (R Z5588 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3375,Z6160,Z3375,Z3375⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4648 u109 109) u127 127),Z7577,(R Z492 u76 76)⟩,⟨(R u62 Z1509 62),Z5283,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2512 57),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z6457,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4967 u36 36) u93 93) u100 100),Z7850,(R u7 Z707 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5381 u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2826,(R (R Z5785 u117 117) u127 127),Z2826,Z2826⟩,⟨Z3862,Z6746,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4257 u93 93),Z6976,(R u1 Z43 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R (R Z5114 u20 20) u93 93) u127 127),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u57 Z2095 57),(R (R Z5517 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z5960,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R Z4476 u36 36) u100 100),Z7275,(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,⟨(R u28 Z1302 28),(R Z5204 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5615,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3452,Z6232,Z3452,Z3452⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4700,Z7627,(R u28 (R u12 Z552 12) 28)⟩,⟨Z1577,(R Z5312 u127 127),Z1577,Z1577⟩,⟨Z2631,(R (R (R Z5692 u36 36) u100 100) u127 127),Z2631,Z2631⟩,⟨Z3722,(R Z6524 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u12 Z777 12),(R Z4990 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1873,Z5401,Z1873,Z1873⟩,⟨Z2878,(R Z5810 u127 127),Z2878,Z2878⟩,⟨Z3885,Z6790,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4306,Z7056,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R (R (R Z5132 u20 20) u36 36) u100 100) u114 114),Z1077,Z1077⟩,⟨Z2175,(R Z5540 u93 93),Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z6028,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4506 u36 36) u100 100),Z7327,(R u71 Z367 71)⟩,⟨Z1384,(R (R Z5229 u93 93) u114 114),Z1384,Z1384⟩,⟨Z2404,Z5635,Z2404,Z2404⟩,⟨Z3521,Z6300,Z3521,Z3521⟩⟩,⟨⟨Z602,(R (R Z4915 u20 20) u114 114),(R Z7705 u88 88),Z602⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5337 u93 93),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2659,(R Z5711 u114 114),Z2659,Z2659⟩,⟨Z3780,Z6636,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R (R Z5423 u93 93) u109 109),Z1925,Z1925⟩,⟨(R u57 Z2933 57),(R Z5830 u109 109),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4114,Z6852,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4173 u20 20) u117 117),Z6888,(R u1 Z15 1)⟩,⟨Z904,(R (R Z5069 u20 20) u117 117),Z904,Z904⟩,⟨(R u7 Z1986 7),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R (R Z5856 u114 114) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4389 u93 93) u109 109),Z7171,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5162 u20 20),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2225,(R (R (R Z5576 u93 93) u114 114) u127 127),Z2225,Z2225⟩,⟨Z3331,Z6108,Z3331,Z3331⟩⟩,⟨⟨Z459,Z4614,Z7508,Z459⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2485,(R (R Z5658 u36 36) u100 100),Z2485,Z2485⟩,⟨Z3611,Z6404,Z3611,Z3611⟩⟩,⟨⟨(R Z678 u46 46),(R Z4946 u114 114),Z7817,(R Z678 u46 46)⟩,⟨(R u65 Z1704 65),Z5368,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z5770 u117 117),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3829,Z6717,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4221 u109 109),Z6911,(R u65 Z31 65)⟩,⟨Z958,(R (R Z5087 u20 20) u127 127),Z958,Z958⟩,⟨Z2070,(R Z5504 u117 117),Z2070,Z2070⟩,⟨(R u57 Z3022 57),Z5878,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R (R Z4424 u36 36) u100 100),Z7234,Z296⟩,⟨(R u57 Z1242 57),(R (R Z5188 u20 20) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2252 12),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,Z6176,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z503 12),Z4664,Z7601,(R u12 Z503 12)⟩,⟨(R u62 Z1516 62),(R (R Z5291 u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R (R Z5676 u36 36) u100 100) u117 117),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3689,Z6472,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),(R Z4972 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,Z5385,Z1779,Z1779⟩,⟨Z2836,(R (R Z5790 u109 109) u114 114),Z2836,Z2836⟩,⟨Z3873,Z6755,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4266 u36 36) u100 100),(R Z6988 u88 88),(R u65 Z64 65)⟩,⟨Z1038,(R Z5118 u20 20),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3105,Z5976,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4484 u36 36) u100 100) u109 109),Z7288,(R u7 Z337 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5208 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2310,(R Z5621 u117 117),Z2310,Z2310⟩,⟨Z3469,Z6248,Z3469,Z3469⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4716 u117 117),(R Z7640 u88 88),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5321 u114 114),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2640,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2640,Z2640⟩,⟨Z3738,Z6576,Z3738,Z3738⟩⟩,⟨⟨Z800,(R (R (R Z4998 u36 36) u100 100) u117 117),Z800,Z800⟩,⟨Z1885,(R Z5406 u114 114),Z1885,Z1885⟩,⟨Z2897,(R (R Z5817 u109 109) u114 114),Z2897,Z2897⟩,⟨Z4056,Z6803,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4320,Z7083,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R (R Z5136 u20 20) u36 36) u100 100),Z1082,Z1082⟩,⟨Z2185,(R Z5549 u93 93),Z2185,Z2185⟩,⟨Z3229,Z6040,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z398 1),(R Z4524 u109 109),Z7410,(R u1 Z398 1)⟩,⟨(R Z1388 u92 92),(R Z5233 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2411,(R (R Z5639 u114 114) u117 117),Z2411,Z2411⟩,⟨Z3534,Z6324,Z3534,Z3534⟩⟩,⟨⟨Z618,(R Z4923 u93 93),(R Z7718 u88 88),Z618⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5346 u114 114),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2663,Z5736,Z2663,Z2663⟩,⟨Z3786,Z6652,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z849 65),Z5040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5428 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2942 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4123 u20 20),Z6858,(R Z4123 u20 20),(R Z4123 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4180 u20 20),Z6893,(R u65 Z19 65)⟩,⟨(R Z914 u114 114),(R Z5075 u20 20),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u7 Z1993 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R (R Z5861 u114 114) u127 127),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z247,(R (R Z4398 u93 93) u114 114),Z7197,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5169 u20 20) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,(R (R Z5580 u93 93) u127 127),Z2236,Z2236⟩,⟨Z3341,Z6124,Z3341,Z3341⟩⟩,⟨⟨Z483,(R (R Z4628 u109 109) u114 114),(R Z7520 u88 88),Z483⟩,⟨Z1461,(R (R Z5255 u36 36) u100 100),Z1461,Z1461⟩,⟨Z2495,(R (R (R Z5662 u36 36) u100 100) u127 127),Z2495,Z2495⟩,⟨Z3632,Z6424,Z3632,Z3632⟩⟩,⟨⟨Z689,Z4950,Z7831,Z689⟩,⟨Z1729,Z5373,Z1729,Z1729⟩,⟨(R Z2740 u54 54),(R Z5777 u114 114),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3835,Z6723,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,Z4236,Z6920,Z35⟩,⟨Z999,(R (R Z5098 u20 20) u117 117),Z999,Z999⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R (R Z5509 u36 36) u93 93) u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3032 57),Z5902,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4448 u114 114),Z7261,(R u7 Z310 7)⟩,⟨(R u121 Z1270 121),(R (R Z5196 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2261 12),(R (R Z5596 u36 36) u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3422,(R Z6192 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4680 u114 114) u117 117),Z7612,(R (R Z541 u76 76) u79 79)⟩,⟨Z1553,Z5304,Z1553,Z1553⟩,⟨(R Z2586 u54 54),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3707,Z6488,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),(R Z4976 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u36 36),(R (R Z5391 u109 109) u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2849,(R Z5796 u114 114),Z2849,Z2849⟩,⟨Z3877,Z6760,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4273,Z7031,(R u65 Z68 65)⟩,⟨Z1047,(R (R Z5123 u20 20) u117 117),Z1047,Z1047⟩,⟨Z2136,(R (R (R Z5527 u36 36) u93 93) u100 100),Z2136,Z2136⟩,⟨(R (R Z3123 u92 92) u128 128),Z5996,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4490 u36 36) u100 100) u114 114),Z7292,(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),(R Z5221 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),(R (R Z5626 u109 109) u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z6268,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z561 12),(R Z4732 u127 127),Z7661,(R u12 Z561 12)⟩,⟨Z1608,(R (R (R Z5328 u36 36) u93 93) u100 100),Z1608,Z1608⟩,⟨Z2646,(R (R Z5700 u36 36) u100 100),Z2646,Z2646⟩,⟨Z3759,Z6592,Z3759,Z3759⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5010,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1895,(R Z5411 u127 127),Z1895,Z1895⟩,⟨Z2905,(R Z5821 u109 109),Z2905,Z2905⟩,⟨(R (R Z4076 u36 36) u100 100),Z6811,(R (R Z4076 u36 36) u100 100),(R (R Z4076 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨Z179,Z4350,Z7105,Z179⟩,⟨(R Z1100 u54 54),(R (R Z5144 u20 20) u117 117),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2189,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z6048,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R Z7443 u88 88),(R u65 Z418 65)⟩,⟨(R Z1392 u92 92),Z5237,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5643 u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3550,Z6340,Z3550,Z3550⟩⟩,⟨⟨Z625,(R Z4931 u114 114),(R Z7729 u88 88),Z625⟩,⟨(R u1 Z1668 1),(R (R Z5354 u36 36) u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2667,(R (R Z5742 u114 114) u127 127),Z2667,Z2667⟩,⟨Z3801,Z6668,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z856 65),Z5048,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5432,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z5840 u114 114),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4130 u20 20),Z6868,(R Z4130 u20 20),(R Z4130 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4142 u20 20) u36 36) u100 100),Z6880,(R u1 Z5 1)⟩,⟨Z884,(R Z5057 u20 20),Z884,Z884⟩,⟨Z1972,(R Z5439 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2953 121),(R Z5847 u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4369 u93 93),(R Z7126 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5153 u20 20) u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2212,(R Z5567 u93 93),Z2212,Z2212⟩,⟨Z3319,Z6076,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u117 117),Z7460,(R u65 Z428 65)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5243 u117 117),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2459,(R (R Z5649 u117 117) u127 127),Z2459,Z2459⟩,⟨Z3570,(R Z6360 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4936 u127 127),Z7786,Z653⟩,⟨(R u65 Z1692 65),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2697,Z5754,Z2697,Z2697⟩,⟨Z3821,Z6694,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4197 u93 93),Z6898,(R u65 Z24 65)⟩,⟨Z935,(R (R Z5080 u20 20) u109 109),Z935,Z935⟩,⟨Z2038,(R Z5463 u127 127),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5866,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4408 u93 93) u117 117),Z7203,Z287⟩,⟨(R Z1203 u20 20),(R (R Z5177 u20 20) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2241,(R (R Z5585 u93 93) u127 127),Z2241,Z2241⟩,⟨Z3359,Z6154,Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R Z4642 u109 109),Z7566,(R Z488 u76 76)⟩,⟨Z1472,(R Z5271 u114 114),Z1472,Z1472⟩,⟨(R Z2506 u128 128),(R (R (R Z5668 u36 36) u100 100) u117 117),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3649,Z6444,Z3649,Z3649⟩⟩,⟨⟨(R Z702 u94 94),Z4955,Z7847,(R Z702 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5378 u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),(R Z5782 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,Z6735,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4250 u127 127),Z6955,(R u1 Z40 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5110 u20 20) u93 93),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u57 Z2086 57),(R Z5514 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z5942,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4468 u127 127),Z7266,(R u7 Z317 7)⟩,⟨(R u28 Z1290 28),Z5201,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5611 u114 114),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3437,Z6216,Z3437,Z3437⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4693 u117 117),Z7622,(R u28 (R u12 Z549 12) 28)⟩,⟨Z1568,(R (R Z5309 u117 117) u127 127),Z1568,Z1568⟩,⟨Z2625,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z2625,Z2625⟩,⟨Z3715,(R Z6512 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R u12 Z771 12),(R Z4985 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5397 u114 114),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z5805 u114 114),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3882,Z6784,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,(R Z4292 u114 114),Z7049,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5129 u20 20) u36 36) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2164,(R (R Z5536 u93 93) u114 114),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6016,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4500 u36 36) u100 100) u117 117),Z7320,(R u71 Z362 71)⟩,⟨Z1378,(R Z5226 u93 93),Z1378,Z1378⟩,⟨(R u126 Z2394 126),(R Z5632 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,Z6288,Z3506,Z3506⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R (R Z4909 u20 20) u36 36) u100 100),Z7687,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1618 28),(R Z5333 u93 93),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2656,(R (R Z5705 u36 36) u100 100),Z2656,Z2656⟩,⟨Z3775,Z6620,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z823 1),(R Z5017 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5418 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2928 u88 88) u128 128),(R (R (R Z5827 u109 109) u114 114) u127 127),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨(R Z4100 u114 114),Z6822,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4160 u20 20) u109 109),Z6885,(R u1 Z12 1)⟩,⟨Z895,(R Z5062 u20 20),Z895,Z895⟩,⟨Z1976,(R (R Z5443 u36 36) u100 100),Z1976,Z1976⟩,⟨(R u121 Z2957 121),(R (R Z5853 u114 114) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4377 u93 93),Z7148,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5158 u20 20),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,(R (R (R Z5573 u93 93) u114 114) u117 117),Z2222,Z2222⟩,⟨Z3325,Z6100,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z452 12),(R Z4590 u109 109),Z7483,(R u12 Z452 12)⟩,⟨(R u28 Z1407 28),(R (R Z5247 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5654 u36 36) u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3594,Z6384,Z3594,Z3594⟩⟩,⟨⟨Z663,Z4942,Z7808,Z663⟩,⟨(R u65 Z1700 65),Z5364,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z5759,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3826,Z6709,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4205 u36 36) u100 100),Z6905,(R u65 Z28 65)⟩,⟨Z943,(R (R Z5084 u20 20) u117 117),Z943,Z943⟩,⟨Z2054,(R (R Z5487 u109 109) u127 127),Z2054,Z2054⟩,⟨(R u57 Z3019 57),(R (R Z5870 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z293,(R (R Z4420 u93 93) u127 127),Z7223,Z293⟩,⟨(R Z1207 u20 20),(R (R (R Z5182 u20 20) u114 114) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u12 Z2246 12),(R (R Z5589 u36 36) u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3380,Z6162,Z3380,Z3380⟩⟩,⟨⟨Z493,(R Z4652 u114 114),(R Z7580 u88 88),Z493⟩,⟨(R u62 Z1510 62),(R Z5287 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z6460,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R Z4968 u93 93),Z7851,(R u7 Z710 7)⟩,⟨(R Z1763 u114 114),(R Z5382 u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2827,Z5786,Z2827,Z2827⟩,⟨Z3863,Z6747,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4259 u93 93),Z6978,(R u1 Z45 1)⟩,⟨Z1023,(R (R (R Z5115 u20 20) u36 36) u100 100),Z1023,Z1023⟩,⟨(R u57 Z2099 57),(R Z5518 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z5964,Z3071,Z3071⟩⟩,⟨⟨Z334,(R (R Z4478 u36 36) u100 100),Z7278,Z334⟩,⟨Z1313,Z5205,Z1313,Z1313⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5616 u127 127),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3454,Z6236,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z553 12),(R Z4708 u127 127),Z7628,(R u12 Z553 12)⟩,⟨Z1579,Z5314,Z1579,Z1579⟩,⟨Z2632,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2632,Z2632⟩,⟨Z3733,(R Z6528 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z782,(R (R Z4992 u36 36) u100 100),Z782,Z782⟩,⟨Z1874,(R Z5402 u127 127),Z1874,Z1874⟩,⟨Z2884,(R Z5811 u117 117),Z2884,Z2884⟩,⟨(R (R Z3927 u36 36) u100 100),Z6791,(R (R Z3927 u36 36) u100 100),(R (R Z3927 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4308,Z7062,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,(R (R (R Z5133 u20 20) u36 36) u100 100),Z1078,Z1078⟩,⟨Z2177,(R Z5542 u93 93),Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z6030,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4508 u36 36) u100 100),Z7331,(R u71 Z369 71)⟩,⟨Z1385,(R Z5230 u93 93),Z1385,Z1385⟩,⟨Z2407,Z5636,Z2407,Z2407⟩,⟨Z3524,Z6304,Z3524,Z3524⟩⟩,⟨⟨Z603,(R (R Z4920 u20 20) u127 127),(R Z7707 u88 88),Z603⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5338 u93 93),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2660,Z5715,Z2660,Z2660⟩,⟨Z3782,Z6640,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),(R Z5028 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R (R Z5425 u93 93) u114 114),Z1928,Z1928⟩,⟨(R u57 Z2938 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4116,Z6853,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4174 u20 20) u117 117),Z6889,(R u1 Z16 1)⟩,⟨Z907,(R Z5070 u20 20),Z907,Z907⟩,⟨(R u7 Z1987 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R (R Z5858 u114 114) u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4390 u93 93) u109 109),Z7173,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5164 u20 20) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,(R (R Z5577 u93 93) u117 117),Z2226,Z2226⟩,⟨Z3333,Z6112,Z3333,Z3333⟩⟩,⟨⟨Z472,(R Z4618 u127 127),Z7510,Z472⟩,⟨Z1450,(R (R Z5251 u36 36) u100 100),Z1450,Z1450⟩,⟨Z2487,(R (R (R Z5659 u36 36) u100 100) u117 117),Z2487,Z2487⟩,⟨Z3613,(R Z6408 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z679,Z4947,Z7822,Z679⟩,⟨Z1706,Z5370,Z1706,Z1706⟩,⟨Z2731,Z5772,Z2731,Z2731⟩,⟨Z3830,Z6718,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4222 u109 109),Z6912,(R u65 Z32 65)⟩,⟨(R Z964 u87 87),(R Z5089 u20 20),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2071,(R (R Z5505 u117 117) u127 127),Z2071,Z2071⟩,⟨(R u57 Z3029 57),Z5890,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z297,Z4428,(R Z7239 u88 88),Z297⟩,⟨(R u57 Z1248 57),(R (R (R Z5189 u20 20) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R (R Z5593 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3386,Z6180,Z3386,Z3386⟩⟩,⟨⟨Z519,Z4668,Z7602,Z519⟩,⟨(R u62 Z1518 62),Z5296,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2581 u54 54),(R (R Z5677 u36 36) u100 100),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3690,Z6476,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4973 u93 93) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u36 36),Z5387,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2837,(R Z5791 u109 109),Z2837,Z2837⟩,⟨Z3874,Z6757,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4267 u36 36) u100 100),(R Z6990 u88 88),(R u65 Z65 65)⟩,⟨Z1041,(R (R Z5119 u20 20) u109 109),Z1041,Z1041⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u92 92) u128 128),Z5980,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4486 u36 36) u100 100),Z7289,(R u7 Z338 7)⟩,⟨(R Z1339 u94 94),Z5209,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2313,Z5622,Z2313,Z2313⟩,⟨Z3472,(R Z6252 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4720 u117 117) u127 127),(R Z7641 u88 88),(R u12 Z557 12)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5323 u117 117),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2643,(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),Z2643,Z2643⟩,⟨Z3739,Z6580,Z3739,Z3739⟩⟩,⟨⟨Z804,(R (R Z4999 u36 36) u100 100),Z804,Z804⟩,⟨Z1888,(R (R Z5407 u114 114) u127 127),Z1888,Z1888⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5818 u109 109),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4060,Z6806,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4321 u36 36) u100 100),(R Z7084 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1087,(R (R (R (R Z5137 u20 20) u36 36) u100 100) u127 127),Z1087,Z1087⟩,⟨Z2186,(R (R Z5558 u93 93) u127 127),Z2186,Z2186⟩,⟨Z3230,Z6041,Z3230,Z3230⟩⟩,⟨⟨(R u1 Z404 1),Z4528,Z7433,(R u1 Z404 1)⟩,⟨(R Z1389 u92 92),(R (R Z5234 u93 93) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2413,(R Z5640 u114 114),Z2413,Z2413⟩,⟨Z3545,Z6328,Z3545,Z3545⟩⟩,⟨⟨Z620,Z4924,(R Z7723 u88 88),Z620⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨Z2664,(R Z5738 u114 114),Z2664,Z2664⟩,⟨Z3787,Z6656,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z851 65),(R Z5041 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5429 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2943 57),(R (R Z5836 u109 109) u127 127),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4124 u20 20),Z6863,(R Z4124 u20 20),(R Z4124 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u20 20),Z6894,(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R (R (R Z5076 u20 20) u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1995 7),(R (R Z5452 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5862 u114 114) u127 127),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z267,(R (R Z4400 u93 93) u114 114),Z7198,Z267⟩,⟨(R u7 Z1148 7),(R (R (R Z5171 u20 20) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,(R (R Z5581 u93 93) u117 117),Z2237,Z2237⟩,⟨Z3351,(R Z6128 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z484,(R Z4632 u109 109),Z7538,Z484⟩,⟨Z1464,(R (R Z5256 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2498,(R (R Z5663 u36 36) u100 100),Z2498,Z2498⟩,⟨Z3633,Z6428,Z3633,Z3633⟩⟩,⟨⟨Z691,(R Z4951 u127 127),Z7832,Z691⟩,⟨(R Z1734 u36 36),(R Z5374 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2741 u54 54),(R (R Z5778 u114 114) u127 127),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3837,Z6725,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),Z6926,(R u1 Z36 1)⟩,⟨Z1000,(R Z5100 u20 20),Z1000,Z1000⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5510 u93 93),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3033 57),Z5906,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4453 u117 117),Z7262,(R u7 Z311 7)⟩,⟨(R u121 Z1271 121),Z5197,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,(R (R (R Z5597 u36 36) u100 100) u127 127),Z2269,Z2269⟩,⟨Z3424,Z6200,Z3424,Z3424⟩⟩,⟨⟨(R Z543 u76 76),(R Z4684 u114 114),Z7613,(R Z543 u76 76)⟩,⟨Z1554,Z5305,Z1554,Z1554⟩,⟨Z2613,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2613,Z2613⟩,⟨Z3708,Z6489,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R Z4977 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5392 u109 109),Z1791,Z1791⟩,⟨Z2851,Z5797,Z2851,Z2851⟩,⟨Z3878,Z6761,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4276,Z7032,(R u65 Z69 65)⟩,⟨Z1049,(R Z5125 u20 20),Z1049,Z1049⟩,⟨(R Z2157 u46 46),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3124,Z6000,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4492 u36 36) u100 100) u114 114),Z7295,(R u7 Z342 7)⟩,⟨(R u28 Z1347 28),(R Z5222 u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),(R Z5627 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z6272,Z3500,Z3500⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4904 u20 20),Z7668,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1611 28),(R Z5329 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2649,(R (R (R Z5701 u36 36) u100 100) u127 127),Z2649,Z2649⟩,⟨Z3760,Z6596,Z3760,Z3760⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5012,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1897,(R (R Z5414 u117 117) u127 127),Z1897,Z1897⟩,⟨Z2910,(R (R Z5823 u109 109) u114 114),Z2910,Z2910⟩,⟨Z4080,Z6812,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4352,(R Z7107 u88 88),(R Z188 u76 76)⟩,⟨(R Z1101 u54 54),(R (R Z5147 u20 20) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2198,(R (R Z5563 u93 93) u109 109),Z2198,Z2198⟩,⟨(R Z3234 u64 64),Z6052,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4552 u127 127),Z7456,(R u65 Z421 65)⟩,⟨Z1393,(R Z5239 u109 109),Z1393,Z1393⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z5645,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3551,Z6344,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4932,(R Z7732 u88 88),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z5744,Z2668,Z2668⟩,⟨Z3803,Z6672,Z3803,Z3803⟩⟩,⟨⟨Z859,Z5049,Z859,Z859⟩,⟨Z1962,Z5434,Z1962,Z1962⟩,⟨(R u57 Z2948 57),(R Z5841 u114 114),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4132 u20 20),Z6869,(R Z4132 u20 20),(R Z4132 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4144 u20 20) u36 36) u100 100),Z6882,(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R (R Z5059 u20 20) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1973,Z5440,Z1973,Z1973⟩,⟨(R u121 Z2954 121),(R Z5848 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4372 u93 93),Z7144,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5154 u20 20),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2216,(R Z5569 u93 93),Z2216,Z2216⟩,⟨Z3320,Z6080,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),Z4580,Z7466,(R u65 Z430 65)⟩,⟨(R u28 Z1401 28),Z5244,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2463,Z5650,Z2463,Z2463⟩,⟨Z3581,Z6368,Z3581,Z3581⟩⟩,⟨⟨Z654,(R Z4938 u93 93),Z7790,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5360 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,(R Z5755 u114 114),Z2699,Z2699⟩,⟨Z3823,Z6696,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4200 u93 93),Z6899,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5081 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2044,(R Z5475 u114 114),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5867 u127 127),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,(R Z4412 u93 93),(R Z7204 u88 88),Z288⟩,⟨(R Z1204 u20 20),(R (R Z5178 u20 20) u114 114),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2242,(R (R Z5586 u93 93) u127 127),Z2242,Z2242⟩,⟨Z3372,Z6155,Z3372,Z3372⟩⟩,⟨⟨(R Z489 u76 76),(R Z4644 u109 109),(R Z7567 u88 88),(R Z489 u76 76)⟩,⟨(R u62 Z1504 62),Z5275,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2507,(R (R Z5669 u36 36) u100 100),Z2507,Z2507⟩,⟨Z3651,Z6448,Z3651,Z3651⟩⟩,⟨⟨(R Z703 u94 94),(R Z4965 u127 127),Z7848,(R Z703 u94 94)⟩,⟨(R Z1760 u100 100),Z5379,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z5783 u117 117),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3860,Z6739,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4252 u127 127),Z6957,(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),(R (R (R Z5111 u20 20) u93 93) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2089 57),(R (R Z5515 u93 93) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z5950,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4472 u36 36) u100 100),Z7267,(R u71 Z318 71)⟩,⟨(R u28 Z1299 28),(R Z5202 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2291 u76 76),Z5612,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3443,Z6220,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z550 12),(R Z4694 u117 117),Z7623,(R u12 Z550 12)⟩,⟨Z1569,Z5310,Z1569,Z1569⟩,⟨Z2626,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2626,Z2626⟩,⟨Z3718,(R Z6516 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z774,(R Z4987 u117 117),Z774,Z774⟩,⟨(R Z1817 u103 103),Z5398,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z5806 u114 114) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3883,Z6788,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4300 u117 117),Z7051,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R (R Z5130 u20 20) u36 36) u100 100) u109 109),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2166,(R Z5537 u93 93),Z2166,Z2166⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6020,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4502 u36 36) u100 100),Z7324,(R u71 Z364 71)⟩,⟨Z1379,(R (R Z5227 u93 93) u109 109),Z1379,Z1379⟩,⟨Z2401,Z5633,Z2401,Z2401⟩,⟨Z3517,Z6292,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z568 12),(R Z4911 u20 20),(R Z7701 u88 88),(R u12 Z568 12)⟩,⟨(R u28 Z1623 28),(R (R Z5334 u93 93) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2657,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2657,Z2657⟩,⟨Z3776,Z6628,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z828 1),Z5018,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z5419 u36 36) u93 93) u100 100),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2929 u88 88) u128 128),(R (R Z5828 u109 109) u117 117),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,⟨Z4104,Z6849,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4168 u20 20) u114 114),Z6886,(R u1 Z13 1)⟩,⟨Z901,(R (R Z5065 u20 20) u109 109),Z901,Z901⟩,⟨(R u7 Z1981 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z5854 u114 114),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4380 u93 93),Z7158,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5159 u20 20) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,(R (R Z5574 u93 93) u114 114),Z2223,Z2223⟩,⟨Z3326,Z6103,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z453 12),(R Z4608 u117 117),Z7484,(R u12 Z453 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5248 u36 36) u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5655 u36 36) u100 100) u109 109),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3609,Z6392,Z3609,Z3609⟩⟩,⟨⟨Z664,Z4943,Z7812,Z664⟩,⟨(R u65 Z1701 65),Z5366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5760 u127 127),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3827,Z6712,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4207 u36 36) u100 100),(R Z6906 u88 88),(R u65 Z29 65)⟩,⟨Z945,(R Z5085 u20 20),Z945,Z945⟩,⟨(R Z2055 u36 36),Z5491,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3020 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R (R Z4422 u36 36) u100 100),Z7224,Z294⟩,⟨Z1235,(R Z5184 u20 20),Z1235,Z1235⟩,⟨Z2248,(R (R (R Z5590 u36 36) u100 100) u109 109),Z2248,Z2248⟩,⟨Z3382,Z6168,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z496 12),Z4656,(R Z7582 u88 88),(R u12 Z496 12)⟩,⟨(R u62 Z1513 62),(R (R Z5288 u109 109) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 Z2547 121),(R (R Z5673 u36 36) u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z6464,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z713 7),(R Z4969 u93 93),Z7852,(R u7 Z713 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5383,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2830,(R Z5787 u127 127),Z2830,Z2830⟩,⟨Z3866,Z6749,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4260 u93 93),Z6979,(R u65 Z62 65)⟩,⟨Z1032,(R Z5116 u20 20),Z1032,Z1032⟩,⟨(R u57 Z2102 57),(R Z5519 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u28 Z3091 28),Z5968,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4480 u36 36) u100 100),Z7284,(R u7 Z335 7)⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨Z2306,(R Z5619 u114 114),Z2306,Z2306⟩,⟨Z3456,Z6240,Z3456,Z3456⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4709 u117 117),Z7631,(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5315 u36 36) u100 100),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2634,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),Z2634,Z2634⟩,⟨Z3735,(R Z6532 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z798,(R (R (R Z4994 u36 36) u100 100) u109 109),Z798,Z798⟩,⟨Z1876,(R Z5403 u114 114),Z1876,Z1876⟩,⟨Z2885,(R Z5815 u127 127),Z2885,Z2885⟩,⟨Z3966,Z6794,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4312 u127 127),Z7076,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R (R (R Z5134 u20 20) u36 36) u100 100) u117 117),Z1079,Z1079⟩,⟨Z2180,(R (R Z5545 u93 93) u114 114),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6032,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R (R (R Z4510 u36 36) u100 100) u127 127),Z7383,Z387⟩,⟨Z1386,(R (R Z5231 u93 93) u117 117),Z1386,Z1386⟩,⟨Z2408,(R Z5637 u127 127),Z2408,Z2408⟩,⟨Z3527,(R Z6308 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z609,Z4921,(R Z7712 u88 88),Z609⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5339 u93 93) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2661,(R Z5730 u109 109),Z2661,Z2661⟩,⟨Z3783,Z6644,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R Z5036 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z5426 u93 93),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4120 u127 127),Z6855,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4175 u20 20) u117 117),(R Z6890 u88 88),(R u1 Z17 1)⟩,⟨(R Z912 u114 114),(R (R Z5072 u20 20) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u7 Z1990 7),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),Z7179,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5167 u20 20) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2230,(R Z5578 u93 93),Z2230,Z2230⟩,⟨Z3335,Z6116,Z3335,Z3335⟩⟩,⟨⟨Z473,(R Z4624 u109 109),(R Z7514 u88 88),Z473⟩,⟨Z1455,(R (R (R Z5252 u36 36) u100 100) u114 114),Z1455,Z1455⟩,⟨Z2489,(R (R Z5660 u36 36) u100 100),Z2489,Z2489⟩,⟨Z3615,Z6416,Z3615,Z3615⟩⟩,⟨⟨Z680,(R Z4948 u117 117),Z7824,Z680⟩,⟨Z1712,Z5371,Z1712,Z1712⟩,⟨Z2735,(R (R Z5775 u114 114) u117 117),Z2735,Z2735⟩,⟨Z3831,Z6719,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4224 u109 109),Z6913,(R u65 Z33 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5090 u20 20) u36 36) u100 100),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2072,Z5506,Z2072,Z2072⟩,⟨(R u57 Z3030 57),Z5894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z298,Z4432,(R Z7244 u88 88),Z298⟩,⟨(R u57 Z1251 57),(R (R Z5191 u20 20) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u12 Z2255 12),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3388,Z6184,Z3388,Z3388⟩⟩,⟨⟨Z535,(R Z4670 u127 127),Z7607,Z535⟩,⟨(R u62 Z1519 62),(R Z5301 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2582 u54 54),(R (R Z5678 u36 36) u100 100),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3691,Z6480,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z720 7),(R Z4974 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u36 36),(R Z5389 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2839,(R Z5793 u109 109),Z2839,Z2839⟩,⟨Z3875,Z6758,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4271,(R Z6991 u88 88),(R u65 Z66 65)⟩,⟨Z1044,(R Z5120 u20 20),Z1044,Z1044⟩,⟨(R u121 Z2123 121),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z5984,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4487 u36 36) u100 100),Z7290,(R u7 Z339 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5210 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2316 u46 46),Z5623,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3488,Z6260,Z3488,Z3488⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4724,Z7658,(R u28 (R u12 Z558 12) 28)⟩,⟨Z1606,Z5325,Z1606,Z1606⟩,⟨Z2644,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2644,Z2644⟩,⟨Z3756,Z6584,Z3756,Z3756⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5000 u36 36) u100 100),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1893,Z5409,Z1893,Z1893⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5819 u109 109) u117 117),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4068 u93 93),Z6809,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4322 u36 36) u100 100),Z7092,Z141⟩,⟨Z1088,(R Z5139 u20 20),Z1088,Z1088⟩,⟨Z2187,(R (R Z5559 u93 93) u109 109),Z2187,Z2187⟩,⟨Z3231,Z6043,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z405 1),Z4536,(R Z7435 u88 88),(R u1 Z405 1)⟩,⟨(R Z1390 u92 92),(R (R Z5235 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2415,(R Z5641 u114 114),Z2415,Z2415⟩,⟨Z3546,Z6332,Z3546,Z3546⟩⟩,⟨⟨Z621,(R (R Z4925 u36 36) u100 100),(R Z7727 u88 88),Z621⟩,⟨(R u1 Z1663 1),(R (R Z5352 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z5740 u114 114),Z2665,Z2665⟩,⟨Z3789,Z6660,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5046 u114 114) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R (R Z5430 u93 93) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R (R Z5837 u109 109) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4126 u20 20),Z6864,(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u20 20),Z6895,(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R Z5077 u20 20),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u7 Z1996 7),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5863 u117 117),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z268,(R Z4404 u93 93),Z7199,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5172 u20 20) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,(R (R Z5582 u93 93) u117 117),Z2238,Z2238⟩,⟨Z3352,Z6136,Z3352,Z3352⟩⟩,⟨⟨Z485,(R (R Z4633 u109 109) u117 117),Z7543,Z485⟩,⟨Z1469,(R (R (R Z5257 u36 36) u100 100) u127 127),Z1469,Z1469⟩,⟨(R Z2501 u128 128),(R (R Z5665 u36 36) u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3642,Z6432,Z3642,Z3642⟩⟩,⟨⟨Z693,(R Z4952 u93 93),Z7843,Z693⟩,⟨(R Z1735 u36 36),Z5375,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2744 u54 54),(R Z5779 u117 117),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3839,Z6726,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4244,Z6934,(R u1 Z37 1)⟩,⟨Z1006,(R (R (R (R Z5103 u20 20) u36 36) u93 93) u100 100),Z1006,Z1006⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5511 u93 93),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3034 57),(R Z5910 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4456 u117 117),Z7263,(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5198,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z5601,Z2271,Z2271⟩,⟨Z3425,Z6207,Z3425,Z3425⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4686 u114 114),Z7615,(R (R Z544 u76 76) u79 79)⟩,⟨Z1557,(R Z5306 u127 127),Z1557,Z1557⟩,⟨Z2619,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z2619,Z2619⟩,⟨Z3710,Z6492,Z3710,Z3710⟩⟩,⟨⟨Z758,(R (R Z4978 u93 93) u127 127),Z758,Z758⟩,⟨Z1805,(R (R Z5393 u109 109) u117 117),Z1805,Z1805⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z5799,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3879,Z6763,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4278,Z7036,(R u65 Z70 65)⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R Z5126 u20 20) u127 127),(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨(R Z2159 u46 46),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6004,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4494 u36 36) u100 100),Z7298,(R u7 Z343 7)⟩,⟨(R u28 Z1349 28),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),(R (R Z5628 u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,Z6276,Z3501,Z3501⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4905 u20 20),Z7675,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1612 28),(R Z5330 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2651,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2651,Z2651⟩,⟨Z3761,Z6600,Z3761,Z3761⟩⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z5415,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2916,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2916,Z2916⟩,⟨Z4084,Z6817,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4356 u117 117),Z7114,(R (R Z189 u76 76) u100 100)⟩,⟨Z1108,(R Z5148 u20 20),Z1108,Z1108⟩,⟨Z2206,(R (R Z5564 u93 93) u109 109),Z2206,Z2206⟩,⟨(R Z3235 u64 64),Z6056,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4560 u109 109),Z7457,(R u65 Z422 65)⟩,⟨(R u28 Z1395 28),Z5240,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5646 u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3564,Z6348,Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4933 u117 117),Z7775,(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1674 1),(R (R Z5356 u36 36) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2671,Z5745,Z2671,Z2671⟩,⟨Z3805,Z6680,Z3805,Z3805⟩⟩,⟨⟨Z864,(R Z5050 u127 127),Z864,Z864⟩,⟨Z1963,(R Z5435 u109 109),Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R (R Z5842 u114 114) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4134 u20 20) u93 93),Z6875,(R (R Z4134 u20 20) u93 93),(R (R Z4134 u20 20) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4148 u20 20),Z6883,(R u1 Z7 1)⟩,⟨Z891,(R Z5060 u20 20),Z891,Z891⟩,⟨Z1974,Z5441,Z1974,Z1974⟩,⟨(R u121 Z2955 121),(R Z5851 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z194,(R (R (R Z4374 u36 36) u93 93) u100 100),Z7146,Z194⟩,⟨(R Z1127 u94 94),(R (R Z5156 u20 20) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2219,(R Z5570 u93 93),Z2219,Z2219⟩,⟨Z3321,Z6084,Z3321,Z3321⟩⟩,⟨⟨Z436,Z4584,Z7472,Z436⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5245,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2472,(R Z5651 u127 127),Z2472,Z2472⟩,⟨Z3589,Z6376,Z3589,Z3589⟩⟩,⟨⟨Z655,(R (R Z4940 u36 36) u100 100),Z7793,Z655⟩,⟨(R u65 Z1695 65),(R (R Z5361 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2701,Z5756,Z2701,Z2701⟩,⟨Z3824,Z6700,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4201,Z6900,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z5082 u20 20) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2052 u36 36),Z5478,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5868 u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z289,(R Z4414 u93 93),Z7219,Z289⟩,⟨(R Z1205 u20 20),(R (R (R Z5179 u20 20) u114 114) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2243,(R (R Z5587 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3373,Z6156,Z3373,Z3373⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4646 u109 109) u127 127),Z7575,(R Z490 u76 76)⟩,⟨(R u62 Z1507 62),(R Z5281 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2509 57),(R (R Z5670 u36 36) u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z6452 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R Z704 u94 94),(R Z4966 u93 93),Z7849,(R Z704 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5380,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2825,(R Z5784 u117 117),Z2825,Z2825⟩,⟨Z3861,Z6744,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,Z6970,(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5112 u20 20) u93 93),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u57 Z2093 57),(R Z5516 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z5956,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4474 u36 36) u100 100),Z7271,(R u71 Z319 71)⟩,⟨(R u28 Z1300 28),Z5203,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5613 u117 117),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3451,Z6224,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z551 12),(R Z4696 u117 117),Z7624,(R u12 Z551 12)⟩,⟨Z1574,(R Z5311 u127 127),Z1574,Z1574⟩,⟨Z2630,(R (R Z5691 u36 36) u100 100),Z2630,Z2630⟩,⟨Z3719,(R Z6520 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u12 Z776 12),Z4989,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1871,Z5400,Z1871,Z1871⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z5809,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3884,Z6789,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4304,Z7052,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z5131 u20 20) u36 36) u100 100),Z1076,Z1076⟩,⟨Z2173,(R (R Z5538 u93 93) u117 117),Z2173,Z2173⟩,⟨(R u126 Z3197 126),Z6024,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4504 u36 36) u100 100),Z7326,(R u71 Z365 71)⟩,⟨Z1381,(R Z5228 u93 93),Z1381,Z1381⟩,⟨Z2402,(R Z5634 u117 117),Z2402,Z2402⟩,⟨Z3519,Z6296,Z3519,Z3519⟩⟩,⟨⟨Z599,(R (R Z4913 u20 20) u109 109),(R Z7704 u88 88),Z599⟩,⟨(R Z1630 u64 64),(R (R Z5336 u93 93) u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2658,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2658,Z2658⟩,⟨Z3778,Z6632,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z830 1),(R Z5020 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1924,(R Z5420 u93 93),Z1924,Z1924⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z5829 u109 109),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,⟨(R Z4108 u117 117),Z6850,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4171 u20 20),Z6887,(R u1 Z14 1)⟩,⟨Z902,(R Z5066 u20 20),Z902,Z902⟩,⟨(R u7 Z1984 7),(R (R Z5445 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z5855 u114 114),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4384 u93 93),Z7168,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5160 u20 20),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2224,(R (R Z5575 u93 93) u114 114),Z2224,Z2224⟩,⟨Z3328,Z6104,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z456 12),Z4612,Z7504,(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5249 u36 36) u100 100),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5656 u36 36) u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,Z6400,Z3610,Z3610⟩⟩,⟨⟨(R Z675 u46 46),Z4945,Z7813,(R Z675 u46 46)⟩,⟨(R u65 Z1703 65),(R Z5367 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z5768 u114 114),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3828,Z6713,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4208 u36 36) u100 100),Z6909,(R u65 Z30 65)⟩,⟨Z952,(R Z5086 u20 20),Z952,Z952⟩,⟨(R Z2056 u36 36),(R Z5502 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3021 57),(R Z5872 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R (R Z4423 u36 36) u100 100),(R Z7227 u88 88),Z295⟩,⟨(R u57 Z1239 57),(R (R Z5187 u20 20) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2249 12),(R (R Z5591 u36 36) u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3384,Z6172,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z499 12),(R Z4660 u117 117),(R Z7587 u88 88),(R u12 Z499 12)⟩,⟨(R u62 Z1515 62),(R Z5290 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2548 121),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z6468,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4971 u93 93) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5384 u114 114),Z1765,Z1765⟩,⟨Z2833,(R Z5788 u127 127),Z2833,Z2833⟩,⟨Z3868,Z6751,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4264,Z6980,(R u65 Z63 65)⟩,⟨Z1034,(R Z5117 u20 20),Z1034,Z1034⟩,⟨(R u121 Z2112 121),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3092 u64 64),Z5972,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4482 u36 36) u100 100) u109 109),Z7287,(R u7 Z336 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5207 u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2308,Z5620,Z2308,Z2308⟩,⟨Z3458,Z6244,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z555 12),(R Z4712 u117 117),(R Z7639 u88 88),(R u12 Z555 12)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5318,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2635,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2635,Z2635⟩,⟨Z3737,Z6572,Z3737,Z3737⟩⟩,⟨⟨Z799,(R (R Z4995 u36 36) u100 100),Z799,Z799⟩,⟨Z1879,(R Z5405 u114 114),Z1879,Z1879⟩,⟨Z2888,(R Z5816 u127 127),Z2888,Z2888⟩,⟨(R Z4052 u20 20),(R Z6795 u88 88),(R Z4052 u20 20),(R Z4052 u20 20)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4319,Z7078,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1081,(R (R (R Z5135 u20 20) u36 36) u100 100),Z1081,Z1081⟩,⟨Z2183,(R (R Z5547 u93 93) u117 117),Z2183,Z2183⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6036,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4512 u36 36) u100 100) u127 127),Z7397,(R u1 Z392 1)⟩,⟨Z1387,(R Z5232 u93 93),Z1387,Z1387⟩,⟨Z2409,(R Z5638 u114 114),Z2409,Z2409⟩,⟨Z3531,Z6316,Z3531,Z3531⟩⟩,⟨⟨Z615,Z4922,(R Z7713 u88 88),Z615⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5340 u36 36) u100 100),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2662,(R (R Z5731 u109 109) u127 127),Z2662,Z2662⟩,⟨Z3784,Z6648,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z5038 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R (R Z5427 u93 93) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4121 u20 20),Z6857,(R Z4121 u20 20),(R Z4121 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4176 u20 20) u117 117),Z6892,(R u1 Z18 1)⟩,⟨(R Z913 u114 114),(R (R Z5074 u20 20) u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1992 7),(R (R Z5449 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z5860 u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u93 93),Z7193,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5168 u20 20) u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,(R Z5579 u93 93),Z2233,Z2233⟩,⟨Z3337,Z6120,Z3337,Z3337⟩⟩,⟨⟨Z476,(R (R Z4626 u109 109) u114 114),(R Z7518 u88 88),Z476⟩,⟨Z1459,(R (R Z5253 u36 36) u100 100),Z1459,Z1459⟩,⟨Z2493,(R (R Z5661 u36 36) u100 100),Z2493,Z2493⟩,⟨Z3620,Z6420,Z3620,Z3620⟩⟩,⟨⟨Z683,Z4949,Z7827,Z683⟩,⟨Z1720,(R Z5372 u127 127),Z1720,Z1720⟩,⟨Z2738,(R Z5776 u114 114),Z2738,Z2738⟩,⟨Z3833,(R Z6720 u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4232 u114 114),Z6917,(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R Z5093 u20 20),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2076,(R Z5508 u127 127),Z2076,Z2076⟩,⟨(R u57 Z3031 57),Z5898,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),Z7260,(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),Z5195,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2258 12),(R (R Z5595 u36 36) u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,Z6188,Z3390,Z3390⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4676 u114 114),Z7609,(R (R Z540 u76 76) u79 79)⟩,⟨(R u62 Z1520 62),(R Z5303 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2585 u54 54),(R (R (R Z5679 u36 36) u100 100) u127 127),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3696,Z6484,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4975 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u36 36),(R Z5390 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2848,(R Z5794 u109 109),Z2848,Z2848⟩,⟨Z3876,Z6759,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,Z7008,(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5121 u20 20) u114 114),Z1046,Z1046⟩,⟨(R u121 Z2125 121),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3121 u92 92),(R Z5988 u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4488 u36 36) u100 100),Z7291,(R u7 Z340 7)⟩,⟨Z1341,(R Z5218 u117 117),Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R Z5625 u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3491,Z6264,Z3491,Z3491⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4728 u127 127),Z7659,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1607 28),(R Z5327 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2645,(R (R Z5699 u36 36) u100 100),Z2645,Z2645⟩,⟨Z3758,Z6588,Z3758,Z3758⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z5001 u36 36) u100 100) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1894,Z5410,Z1894,Z1894⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5820 u109 109),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R Z4074 u36 36) u100 100),Z6810,(R (R Z4074 u36 36) u100 100),(R (R Z4074 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4323 u36 36) u100 100),Z7103,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1098 u54 54),(R Z5141 u20 20),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2188,(R (R Z5561 u93 93) u109 109),Z2188,Z2188⟩,⟨(R Z3232 u64 64),Z6044,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u117 117),(R Z7440 u88 88),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),Z5236,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2417,(R (R Z5642 u114 114) u127 127),Z2417,Z2417⟩,⟨Z3547,Z6336,Z3547,Z3547⟩⟩,⟨⟨Z623,Z4927,(R Z7728 u88 88),Z623⟩,⟨(R u1 Z1666 1),(R (R Z5353 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R Z5741 u114 114),Z2666,Z2666⟩,⟨Z3799,Z6664,Z3799,Z3799⟩⟩,⟨⟨(R u65 Z854 65),(R Z5047 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R (R Z5431 u36 36) u100 100),Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z5838 u114 114),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4128 u20 20),Z6866,(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4188 u20 20) u127 127),Z6896,(R u65 Z22 65)⟩,⟨Z917,(R Z5078 u20 20),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z5456 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5864 u117 117),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z269,(R (R Z4405 u93 93) u117 117),Z7200,Z269⟩,⟨Z1197,(R (R Z5174 u20 20) u117 117),Z1197,Z1197⟩,⟨Z2239,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2239,Z2239⟩,⟨Z3353,Z6144,Z3353,Z3353⟩⟩,⟨⟨Z486,(R (R Z4636 u109 109) u117 117),Z7554,Z486⟩,⟨Z1470,(R Z5264 u117 117),Z1470,Z1470⟩,⟨(R Z2503 u128 128),(R (R (R Z5666 u36 36) u100 100) u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,Z6436,Z3644,Z3644⟩⟩,⟨⟨(R Z699 u94 94),Z4953,Z7844,(R Z699 u94 94)⟩,⟨Z1743,(R Z5376 u114 114),Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z5780,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3854,Z6731,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,Z6940,(R u1 Z38 1)⟩,⟨Z1012,(R (R Z5105 u20 20) u93 93),Z1012,Z1012⟩,⟨(R Z2080 u103 103),(R Z5512 u93 93),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z3046 121),Z5926,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4457,Z7264,(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),Z5199,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,(R Z5602 u114 114),Z2274,Z2274⟩,⟨Z3427,Z6208,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z547 12),(R Z4688 u114 114),Z7618,(R u12 Z547 12)⟩,⟨Z1560,(R Z5307 u117 117),Z1560,Z1560⟩,⟨Z2620,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2620,Z2620⟩,⟨Z3712,(R Z6500 u88 88),Z3712,Z3712⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4979 u36 36) u100 100),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5395 u109 109),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z5800,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3880,Z6772,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4280,Z7038,(R u65 Z71 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5127 u20 20) u36 36) u100 100),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2161 u46 46),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6008,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4496 u36 36) u100 100),Z7301,(R u7 Z344 7)⟩,⟨Z1352,(R Z5224 u93 93),Z1352,Z1352⟩,⟨(R u126 Z2391 126),(R Z5629 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z6280,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4907 u20 20) u93 93),Z7681,(R u12 Z564 12)⟩,⟨Z1614,(R Z5331 u93 93),Z1614,Z1614⟩,⟨Z2652,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2652,Z2652⟩,⟨Z3762,Z6604,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5015 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5416 u127 127),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R Z2925 u128 128),(R (R Z5825 u109 109) u114 114),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4092 u109 109),(R Z6818 u88 88),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4362,Z7116,(R Z190 u100 100)⟩,⟨Z1121,(R (R Z5149 u20 20) u109 109),Z1121,Z1121⟩,⟨Z2207,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2207,Z2207⟩,⟨Z3317,(R Z6060 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4564,Z7458,(R u65 Z424 65)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5241 u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z5647 u117 117),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3566,Z6352,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4934,Z7781,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1675 1),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2677,Z5750,Z2677,Z2677⟩,⟨Z3806,Z6684,Z3806,Z3806⟩⟩,⟨⟨Z873,(R Z5052 u117 117),Z873,Z873⟩,⟨Z1969,Z5436,Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z5845,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4136 u20 20) u93 93),Z6878,(R (R Z4136 u20 20) u93 93),(R (R Z4136 u20 20) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33536 ok33536)
