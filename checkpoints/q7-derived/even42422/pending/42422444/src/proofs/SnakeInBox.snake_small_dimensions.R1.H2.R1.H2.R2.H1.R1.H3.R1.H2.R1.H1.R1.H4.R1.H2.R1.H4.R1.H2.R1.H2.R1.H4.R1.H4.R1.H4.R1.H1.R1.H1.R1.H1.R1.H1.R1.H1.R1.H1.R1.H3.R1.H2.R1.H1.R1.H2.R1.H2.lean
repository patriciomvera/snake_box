import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857688062918700) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 1103472078591655956) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 1044916484390305812) (lf 8523817079) (lf 8523817079))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 15033172020) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 134706147819630) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 1044936279626416164) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 16643981336) (lf 1812127763) (lf 1812127763)) (node (lf 11732696719620923834398) (lf 8265096220299510841420) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1153045214564909264) (lf 7674584199774221926408) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506497) (lf 999895880608301104) (lf 3506497) (lf 3506497))) (node (node (lf 4228112407) (lf 954857684640038952) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 136347495776346) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 666609715228344332) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506539) (lf 8560262142076933308496) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597575) (lf 1105972) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 94566456442924) (lf 11745468587) (lf 11745468587)) (node (lf 1008921229187940496) (lf 1103473179177041956) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 7969786155846221561878) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479093893) (lf 3489988632) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215841098488869093392) (lf 136347898544180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608357357961242) (lf 134705744511046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 8781415882289246978086) (lf 3522841) (lf 3522841))) (node (node (lf 83418980732527781374738436) (lf 918820090991247388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 141300197744825) (lf 9150593979034708475980) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280644) (lf 828759097586614280) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 118759604551750) (lf 3195211) (lf 3195211))) (node (node (lf 12953297041) (lf 1008918473160097832) (lf 12953297041) (lf 12953297041)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 828753600296828940) (lf 1941613) (lf 1941613)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 112156226453515) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 1116987274044571692) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726246480931749908) (lf 1103486373450989606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 7674611231267590848538) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 12885426200) (lf 1433745) (lf 1433745)) (node (lf 1387172460461588500) (lf 12885770304) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 6124949611188743929864) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 972868784883269670) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346057) (lf 918820091930968092) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530236715075) (lf 14227816532) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029808365639) (lf 74771488866312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 972881979022803006) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 123152416636968) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140421) (lf 134699302215688) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040902862) (lf 7674755338759085572108) (lf 16040902862) (lf 16040902862)) (lf 3539327))) (node (node (node (lf 1368199) (lf 9060728922) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1008922871206674484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973385289) (lf 1103486374122078256) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 8560054952304818077732) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 1117009263874179096) (lf 3288473609) (lf 3288473609)) (node (lf 12819194011) (lf 1008916274136957000) (lf 12819194011) (lf 12819194011)) (node (lf 53332555800657) (lf 6124994647185017716744) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178801) (lf 1071950177185087530) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 1026906483659063324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 14228111444) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 8191291192222633558024) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 1071967769371164742) (lf 3375461) (lf 3375461))) (node (node (lf 125355869642914) (lf 1008900880973856812) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1103503963624030216) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 828753600833699860) (lf 2023669) (lf 2023669)) (lf 954848891969896476)))) (node (node (node (node (lf 548871) (lf 1026915282100977708) (lf 548871) (lf 548871)) (node (lf 26940786647049) (lf 8412670155297269645356) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502259728) (lf 134702523645972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1040503) (lf 8781623037976501747732) (lf 1040503) (lf 1040503))) (node (node (lf 1155211) (lf 774704900767711256) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 125351439925300) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 1103500668712976446) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 1044925280483311652) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 85765396955164) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 9150539935839179931724) (lf 12953575599) (lf 12953575599)) (node (lf 6778806339) (lf 6494001586253917896712) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 8191327243009885143088) (lf 3195205) (lf 3195205))) (node (node (lf 1302679) (lf 11543085096) (lf 1302679) (lf 1302679)) (node (lf 57730333745161) (lf 136347898544218) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 7969660049559096819724) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 8560289168072744091736) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 745555) (lf 1103486373316771876) (lf 745555) (lf 745555)) (node (lf 9445854497302812360888) (lf 972878684648833046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7526974222789667537028) (lf 864785690750451736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 1103500669920936016) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7969786164642314584102) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 1026906483658752028) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559225) (lf 9150611993433217990732) (lf 12953559225) (lf 12953559225)) (node (lf 107598678076773038304034852) (lf 7969786148149640167432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342667) (lf 972888582535184458) (lf 3342667) (lf 3342667))) (node (node (lf 123155906789520) (lf 116554273030184) (lf 123155906789520) (lf 123155906789520)) (node (lf 99740291233317385788735498) (lf 125352782151780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 8560081960708442816524) (lf 7315693645) (lf 7315693645)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 116554273030155) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 109957203165236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109332) (lf 1103500667102363686) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1941693) (lf 972878684917268506) (lf 1941693) (lf 1941693))) (node (node (lf 1695883) (lf 109958276907032) (lf 1695883) (lf 1695883)) (node (lf 12416508055) (lf 12885934144) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 7674476113383164837896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375401) (lf 1044926379994955814) (lf 3375401) (lf 3375401))) (node (node (lf 1261056275853262856) (lf 918820093004709916) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 55530505183301) (lf 8486511196778003169364) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 999873890375729160) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 122052099489860) (lf 3391835) (lf 3391835))) (node (node (lf 1017906985415508131) (lf 15301640232) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 130306155323595) (lf 1103464381204840456) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 8191291194421656813580) (lf 131407076245678) (lf 131407076245678)) (lf 9060122648))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1117009263874179124) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 1103500667773452336) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 792723699068698660) (lf 3252619) (lf 3252619))) (node (node (lf 1187981) (lf 7114276888) (lf 1187981) (lf 1187981)) (node (lf 12617859226) (lf 9150593976835685220424) (lf 12617859226) (lf 12617859226)) (node (lf 1585320401457315920) (lf 675614715594063880) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326257) (lf 909828291610361904) (lf 3326257) (lf 3326257))) (node (node (lf 1279072873654419468) (lf 8412724189696705167388) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 40136939708425) (lf 123152416637018) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 8781623031379431981064) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506533) (lf 1071971067906097222) (lf 3506533) (lf 3506533))) (node (node (lf 1368103) (lf 94566456131628) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1103463281961631756) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8560081965106489327636) (lf 2023635) (lf 2023635)) (lf 94567328481320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543830572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920688686960707141640) (lf 9150539918246993887276) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 123709085556937) (lf 1103473178237517846) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 828752501456273430) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 85767946993688) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 15435874356) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 134704133701700) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 1071946878650204196) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 1008892084880736284) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1035940071327088716) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7674593206973476683784) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 999903583229689918) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 123151745187880) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035209) (lf 126458870415456) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080077512) (lf 7453160222693544607756) (lf 136355080077512) (lf 136355080077512)) (lf 3391859))) (node (node (node (lf 1089541) (lf 954873077803057163) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1103500666968145956) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 972859988790247446) (lf 1040507) (lf 1040507))) (node (node (lf 647185) (lf 109955995041816) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 105560230543424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 1103509466550960216) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 101166210400294) (lf 3391773) (lf 3391773))) (node (node (lf 954848892909928580) (lf 7822284264148849655836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248559281) (lf 1117004865827848268) (lf 17248559281) (lf 17248559281)) (node (lf 9003074085041039229092) (lf 936849886690279432) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 1044949475108126800) (lf 3244369) (lf 3244369))) (node (node (lf 1335331) (lf 1117009263874179112) (lf 1335331) (lf 1335331)) (node (lf 112163810721930) (lf 126452293779558) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676909) (lf 7453340366678639755276) (lf 15906676909) (lf 15906676909)) (lf 3506557))) (node (node (node (lf 738671712145571973) (lf 14227767307) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 97318390243469) (lf 954875276826345524) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071191) (lf 1103478677137915946) (lf 6376071191) (lf 6376071191)) (node (lf 14093884496544902529086) (lf 828753601907441700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433759) (lf 1008918473160097816) (lf 1433759) (lf 1433759)) (node (lf 135252682408102) (lf 8265060189303468556360) (lf 135252682408102) (lf 135252682408102)) (node (lf 15034212558) (lf 828743704423596040) (lf 15034212558) (lf 15034212558)) (node (lf 3195179) (lf 8191327237512327004198) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 954848888949997596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 8486529211176512684116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 972852292208869384) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277151) (lf 1044949469739221060) (lf 3277151) (lf 3277151))) (node (node (lf 55528357437477) (lf 126452293746728) (lf 55528357437477) (lf 55528357437477)) (node (lf 129756332400842) (lf 1103478674856214536) (lf 129756332400842) (lf 129756332400842)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931)) (lf 116557292929048))) (node (node (node (lf 79791760605869319544422404) (lf 15301640203) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 126450683035700) (lf 7449485359) (lf 7449485359)) (node (lf 8120901657) (lf 16443179076) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 8560081973902582349860) (lf 3514795) (lf 3514795))) (node (node (lf 11879456905) (lf 15033171992) (lf 11879456905) (lf 11879456905)) (node (lf 1548445) (lf 9150611991234194735176) (lf 1548445) (lf 1548445)) (node (lf 15101321433) (lf 8191029983444245594120) (lf 15101321433) (lf 15101321433)) (node (lf 3506485) (lf 1044936280431722544) (lf 3506485) (lf 3506485))) (node (node (lf 10537312397) (lf 125354795368476) (lf 10537312397) (lf 10537312397)) (node (lf 57730333745223) (lf 1035953265466703962) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 5534689831825006821388) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 1044957166320730182) (lf 3457383) (lf 3457383))) (node (node (lf 10847144907794660253702) (lf 105564659515436) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027448523) (lf 1103478675124649996) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 972878684514615316) (lf 991349) (lf 991349)) (lf 126452897726504)))) (node (node (node (node (lf 1335429) (lf 109960223064116) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1035922479141044268) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322191048) (lf 134700241305622) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583256) (lf 747680006213517334) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017446539126980612) (lf 10469212184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 136347495776308) (lf 35737416605737) (lf 35737416605737)) (node (lf 52233044189259) (lf 134706147213380) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162391) (lf 8781650068370359042084) (lf 3162391) (lf 3162391))) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691421881) (lf 112158642487372) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 118759604551748) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 12885426216) (lf 14966841503) (lf 14966841503)) (node (lf 127557309112456) (lf 123153758896224) (lf 127557309112456) (lf 127557309112456)) (node (lf 109412288176133265261609002) (lf 6493992581253686394892) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 1116987273641803820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995510293) (lf 1103512761596231716) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007709) (lf 828753601236353050) (lf 1007709) (lf 1007709))) (node (node (lf 81605370723245044590002182) (lf 136347495333912) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 6241820701) (lf 1071984262515638376) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 10256524826167014998022) (lf 900805693421453340) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 1117004866230616140) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1071957875511640072) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1044957171689521246) (lf 3424597) (lf 3424597))) (node (node (lf 3422871587) (lf 7114276904) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140427) (lf 16643981418) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438324327) (lf 909804095509413900) (lf 69826438324327) (lf 69826438324327)) (lf 3408255))) (node (node (node (lf 319495) (lf 737287) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 13690830900) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856315781190) (lf 1103503965905731626) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 17249018049) (lf 8560036937906308562980) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 116554273030168) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 8265096218100487585864) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 7969660047360073564168) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 93463186538538) (lf 3391789) (lf 3391789))) (node (node (lf 10671579283) (lf 954848890023739420) (lf 10671579283) (lf 10671579283)) (node (lf 4899528771) (lf 14227947604) (lf 4899528771) (lf 4899528771)) (node (lf 9076870068535266394278) (lf 7674755336560062316552) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 1071984262045827140) (lf 3440993) (lf 3440993))) (node (node (lf 88255274378863047984037892) (lf 16643981352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756332400780) (lf 134699301781512) (lf 129756332400780) (lf 129756332400780)) (node (lf 811091) (lf 6272631656766815633428) (lf 811091) (lf 811091)) (lf 196619))) (node (node (node (lf 900799099506311300) (lf 868363) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 8456454196) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 134704671424600) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 909828290805055524) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 15301640216) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 6493992579054663139336) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 936845484885573680) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 126450951569498) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 6272559594774731063308) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359083) (lf 8781623067663315697738) (lf 3359083) (lf 3359083))) (node (node (lf 15503581351) (lf 918828888023990316) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 134699570216972) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 972858889278619668) (lf 2040053) (lf 2040053)) (lf 327691))))) (node (node (node (node (node (lf 155653) (lf 954857684640038923) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 9150503889449974857772) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553310987325458780586000) (lf 1103473178103300116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 7969930269934786052116) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1117015860944044084) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 134702925643838) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 1071957877390688292) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1032216) (lf 10134659219) (lf 10134659219)) (node (lf 1432213954964602910) (lf 8486457149184428113996) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1859683) (lf 7969732104954111623176) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 1044931877553094704) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 94564040146984) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 8456585306) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 666609715362562060) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539307) (lf 8781623070961850581072) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1204363) (lf 425995) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 8412724198492798189612) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 1103475378200330276) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 8191147084731138834454) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112711552835717) (lf 116553870016536) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 7822320312737077985344) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357895706) (lf 134706147213382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162395) (lf 828759099599880230) (lf 3162395) (lf 3162395))) (node (node (lf 83418980840614172431630340) (lf 954848888547082268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953575601) (lf 1008918475173527628) (lf 12953575601) (lf 12953575601)) (node (lf 107598678076773038304280612) (lf 792708305771692040) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244363) (lf 122058139484230) (lf 3244363) (lf 3244363))) (node (node (lf 15100780689) (lf 1026932871938015272) (lf 15100780689) (lf 15100780689)) (node (lf 58829979623499) (lf 1035953267077333092) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 747674508655378444) (lf 7315742821) (lf 7315742821)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 112157300195339) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 12885426228) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 134701315031078) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105533) (lf 7969759136447480545306) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 954873077803057176) (lf 1695889) (lf 1695889)) (node (lf 12819308711) (lf 1116998268758081600) (lf 12819308711) (lf 12819308711)) (node (lf 8523620447) (lf 630578719186059272) (lf 8523620447) (lf 8523620447)) (node (lf 3260711) (lf 909818389160575014) (lf 3260711) (lf 3260711))) (node (node (lf 48929945329673) (lf 8265060165114212745244) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505150531) (lf 1117009263874228308) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 909801896486141960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 972881979022819390) (lf 3424599) (lf 3424599))) (node (node (lf 11476983971) (lf 15033172008) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 134701181263908) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 7969903243938975268876) (lf 16040902830) (lf 16040902830)) (lf 9060024331))) (node (node (node (lf 1122313) (lf 8456454155) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 1026937269984591924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120901717) (lf 134701986119728) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 828759099465662500) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 116556688949272) (lf 5435957257) (lf 5435957257)) (node (lf 12752224426) (lf 13422510152) (lf 12752224426) (lf 12752224426)) (node (lf 12986944728738600517712) (lf 6493929528659879837704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 8781695107665167712298) (lf 3211569) (lf 3211569))) (node (node (lf 1279072873654468628) (lf 85769021243420) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535120453701) (lf 1117009264277127252) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841)) (node (lf 3391845) (lf 972891874627551302) (lf 3391845) (lf 3391845))) (node (node (lf 125355399856260) (lf 94565113954348) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 1103509461182251016) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7969741118750436147220) (lf 2007267) (lf 2007267)) (lf 10469212167)))) (node (node (node (node (lf 286731) (lf 1026915279751708683) (lf 286731) (lf 286731)) (node (lf 57727649128485) (lf 8486457131592242069548) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858317001) (lf 134700107071508) (lf 114912858317001) (lf 114912858317001)) (node (lf 974951) (lf 6272586621870053474326) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 864776894657298456) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 15301640244) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930377) (lf 1103509464806129726) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 1071946878650187812) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 918820090991149084) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 954875279644983372) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 8781623053369664536624) (lf 3227973) (lf 3227973))) (node (node (lf 1564831) (lf 1116987273641295912) (lf 1564831) (lf 1564831)) (node (lf 99135754527527676485861384) (lf 8486529217773582450784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355080093924) (lf 8191020978444014092300) (lf 136355080093924) (lf 136355080093924)) (lf 3309935))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1008900882987483180) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 134701180813348) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812229816) (lf 999900282413105174) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046280383705464964) (lf 900814488306286616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 9150503900445091135552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869909) (lf 1103509466014089296) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 8560081975002093977638) (lf 3293467) (lf 3293467))) (node (node (lf 954848892909928580) (lf 10469408796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559217) (lf 1026932873683042380) (lf 12953559217) (lf 12953559217)) (node (lf 128108474425509) (lf 8560081958509419560968) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457357) (lf 1071967774337515594) (lf 3457357) (lf 3457357))) (node (node (lf 123158188507292) (lf 1008922871206674472) (lf 123158188507292) (lf 123158188507292)) (node (lf 113813212455107) (lf 136354743648356) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 8781442889593360089100) (lf 7315693613) (lf 7315693613)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1026937269984591883) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 109958276907060) (lf 130303739125925) (lf 130303739125925)) (node (lf 134154714497172) (lf 1103503965637296166) (lf 134154714497172) (lf 134154714497172)) (node (lf 140753864851644) (lf 972862187813519386) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1302663) (lf 13422362648) (lf 1302663) (lf 1302663)) (node (lf 12819161239) (lf 1116998269160849472) (lf 12819161239) (lf 12819161239)) (node (lf 8523604047) (lf 6051198663690790535176) (lf 8523604047) (lf 8523604047)) (node (lf 3408169) (lf 1071947978161831974) (lf 3408169) (lf 3408169))) (node (node (lf 1261056275853246472) (lf 112160655638556) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55531042054213) (lf 123159530176596) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1044909887320522760) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 127550328717380) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 1117018059967332392) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 1103472077786349576) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 8781650055176219508748) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064088))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 116556688949300) (lf 3288719403) (lf 3288719403)) (node (lf 6510288921) (lf 1103503966308384816) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 7453277329477995986980) (lf 3285391) (lf 3285391))) (node (node (lf 11879456909) (lf 737304) (lf 11879456909) (lf 11879456909)) (node (lf 12752076954) (lf 1008916276150272072) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401323098192) (lf 7453160220494521352200) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391797) (lf 936849889374634032) (lf 3391797) (lf 3391797))) (node (node (lf 10537361557) (lf 1008892085552283676) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852103) (lf 15033172058) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 8560289124092278980616) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 999917870841004102) (lf 3539301) (lf 3539301))) (node (node (lf 56627600613411) (lf 7379562415175108132908) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989319) (lf 666609718919331852) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 101165002424340) (lf 1859795) (lf 1859795)) (lf 9328558120)))) (node (node (node (node (lf 1106053) (lf 11543085067) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331913224) (lf 954857687458938924) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724066449) (lf 1103478675795738646) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 8781388851895389683734) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 1008892084880637976) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1117019159478976564) (lf 1450033) (lf 1450033)) (node (lf 136354006204616) (lf 134704670638148) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326223) (lf 8191327236412815376420) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 1026906483658653724) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028272) (lf 112157300310092) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 7969741112153366380552) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 12348604484) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 426024) (lf 14966579355) (lf 14966579355)) (node (lf 128107668906121) (lf 1035951068054077536) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030211084363) (lf 8781325796003048243212) (lf 61030211084363) (lf 61030211084363)) (lf 3252619))) (node (node (node (lf 872488965) (lf 109957203165195) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 1026915281496997932) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133264076869) (lf 1103503965503078436) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 936831191234428950) (lf 1007723) (lf 1007723))) (node (node (lf 385055) (lf 6040223768) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 12885639232) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321741) (lf 1103512765085892696) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 909828290939273254) (lf 3440925) (lf 3440925))) (node (node (lf 116558702747780) (lf 105563585773596) (lf 116558702747780) (lf 116558702747780)) (node (lf 1597507) (lf 112158642618444) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 972878683709308936) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342673) (lf 999917876880851032) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 116556688949288) (lf 2617548835) (lf 2617548835)) (node (lf 113263322349706) (lf 136354877866086) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 76970512121868) (lf 15906480301) (lf 15906480301)) (lf 3539325))) (node (node (node (lf 1105927) (lf 116557293273172) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 112156226453556) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973270551) (lf 134701583466538) (lf 5973270551) (lf 5973270551)) (node (lf 14093884496544902398014) (lf 747687702794911780) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695903) (lf 112157300195352) (lf 1695903) (lf 1695903)) (node (lf 135252682408086) (lf 112163608428616) (lf 135252682408086) (lf 135252682408086)) (node (lf 123160269275294) (lf 666607516205088776) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 8781695105466144456742) (lf 3244331) (lf 3244331))) (node (node (lf 10404368998033136959498) (lf 8265096193911231774748) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926681079912863791333380) (lf 125358553464916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 999873890375745544) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 999917870841004100) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 868392) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362968260748) (lf 134702523547656) (lf 114362968260748) (lf 114362968260748)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899)) (lf 6039994375))) (node (node (node (lf 79791760605869320014209030) (lf 15301959780) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 7114276916) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 16443179078) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 8781442902787499622436) (lf 3383707) (lf 3383707))) (node (node (lf 14026940553) (lf 1117015860944044056) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 126457259802696) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 6125012661583527231496) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 1071957878195994672) (lf 3522869) (lf 3522869))) (node (node (lf 12684861589) (lf 126454307012636) (lf 12684861589) (lf 12684861589)) (node (lf 48933166964745) (lf 125351439925338) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 5682263784414951669772) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211625) (lf 1071978764487606342) (lf 3211625) (lf 3211625))) (node (node (lf 10847144907794593103878) (lf 900814490588217388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966989007) (lf 134702523580428) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 999900282278887444) (lf 958565) (lf 958565)) (lf 126453166161960)))) (node (node (node (node (lf 1597573) (lf 116557292929076) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 94565114265644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 1103496267982045206) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988130267224) (lf 8781415873493153955862) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 112710479126669) (lf 1116978477548142616) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 8456585268) (lf 35737416605713) (lf 35737416605713)) (node (lf 51133398212635) (lf 134704133701702) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277079) (lf 8781695104366632828964) (lf 3277079) (lf 3277079))) (node (node (lf 46732801155093) (lf 8412490002516081475612) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575613) (lf 8412724216084984234060) (lf 12953575613) (lf 12953575613)) (node (lf 1035953273856082082) (lf 765686708007419912) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408201) (lf 122058139484228) (lf 3408201) (lf 3408201))) (node (node (lf 12953313437) (lf 954873077803057192) (lf 12953313437) (lf 12953313437)) (node (lf 127557845983368) (lf 136354475212896) (lf 127557845983368) (lf 127557845983368)) (node (lf 109412288176133265261412394) (lf 828752500785184780) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 13422362635) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 94566456573996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 1103475378334548006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 893021) (lf 765696603612069914) (lf 893021) (lf 893021))) (node (node (lf 1187979) (lf 8456142872) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703204) (lf 125357211287616) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241755165) (lf 1103512766159634536) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 1044936279760633894) (lf 3309861) (lf 3309861))) (node (node (lf 86871553228934) (lf 109961632350236) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161633475) (lf 1008922871206723668) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 855758700554993672) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 1071978769453793374) (lf 3473749) (lf 3473749))) (node (node (lf 6644097059) (lf 737320) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 1032298) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 936825693676290060) (lf 69826438324303) (lf 69826438324303)) (lf 3441023))) (node (node (node (lf 581639) (lf 1106010) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1117004865827602484) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856315781142) (lf 1103509463463952426) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 17248821441) (lf 8781397866791225835556) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 1026937269984591896) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 116561655005256) (lf 16644571321) (lf 16644571321)) (node (lf 14966964382) (lf 8559955857719852957704) (lf 14966964382) (lf 14966964382)) (node (lf 3440941) (lf 936842186350706730) (lf 3440941) (lf 3440941))) (node (node (lf 711654513434574986) (lf 116558702215196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6912811079) (lf 1117009263874359380) (lf 6912811079) (lf 6912811079)) (node (lf 1071984270166999206) (lf 7969903241739952013320) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490145) (lf 936859778536783942) (lf 3490145) (lf 3490145))) (node (node (lf 125905692565667) (lf 1032232) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1103492968507588616) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059)) (lf 1138712))) (node (node (node (lf 109960357789828) (lf 1138794) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 1026943867054456884) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 118759604838488) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 936849888569327652) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 15435874328) (lf 1204243) (lf 1204243)) (node (lf 69823350956079) (lf 13422805064) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272273) (lf 828752500516749320) (lf 15101272273) (lf 15101272273)) (node (lf 3375425) (lf 972874282441408560) (lf 3375425) (lf 3375425))) (node (node (lf 2080595991) (lf 10470015004) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 15435874394) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 6493920523659648335884) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391851) (lf 8781650089261079969866) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 1103509461450686476) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 1044916484390289428) (lf 2007269) (lf 2007269)) (lf 1138728))))) (node (node (node (node (node (lf 286725) (lf 94564040146955) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 918828890439909420) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 1103478675661520916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991351) (lf 8560226080294565445652) (lf 991351) (lf 991351))) (node (node (lf 352267) (lf 1106046) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 123153758814260) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 134702925660222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 90164651655204) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 136347898544152) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 954875278302806092) (lf 1581247) (lf 1581247)) (node (lf 6913040483) (lf 8560027915313891016712) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 16643981402) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 7453151215494289850380) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162479) (lf 8560289163674697580624) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335435) (lf 1138740) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 8486511174787770613804) (lf 11745452195) (lf 11745452195)) (node (lf 696403) (lf 1103478676735262756) (lf 696403) (lf 696403)) (node (lf 136904835801273) (lf 101165136658454) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552966797) (lf 327704) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681310224) (lf 109964048269376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584816600607743361050) (lf 1103509465611436106) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 792724798580326438) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 85767947190300) (lf 117108525670547) (lf 117108525670547)) (node (lf 17248559295) (lf 1026932872340865100) (lf 17248559295) (lf 17248559295)) (node (lf 107598678058756990325784612) (lf 792708305905909768) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260747) (lf 127555697705030) (lf 3260747) (lf 3260747))) (node (node (lf 15101075613) (lf 112157300195368) (lf 15101075613) (lf 15101075613)) (node (lf 99739700883462732043010058) (lf 15301689444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 7453250294686092181516) (lf 7315742797) (lf 7315742797)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 13690830859) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1116998268757737524) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 134701315047462) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 101165405077530) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 109957203165208) (lf 1302667) (lf 1302667)) (node (lf 12819308695) (lf 105561572851776) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701855) (lf 630578719320277000) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 936839987327451174) (lf 3309863) (lf 3309863))) (node (node (lf 1261056275853262868) (lf 8412634117704157593628) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042021443) (lf 116556688998484) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 936823494653018120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 114354578571332) (lf 3490135) (lf 3490135))) (node (node (lf 15235080355) (lf 1117015860944044072) (lf 15235080355) (lf 15235080355)) (node (lf 51132458639373) (lf 1103458883646619656) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407076245678) (lf 8191264172823892541452) (lf 131407076245678) (lf 131407076245678)) (lf 85770966892568))) (node (node (node (lf 40133852209157) (lf 1026943867054456843) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709974640019669132) (lf 1035944469373550644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973385241) (lf 134701986136112) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 7010555471708161441828) (lf 3219847) (lf 3219847))) (node (node (lf 5436219409) (lf 123151745499160) (lf 5436219409) (lf 5436219409)) (node (lf 12752224410) (lf 109959619231816) (lf 12752224410) (lf 12752224410)) (node (lf 1585320401457348696) (lf 828744803935240200) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 101166881472560) (lf 3244337) (lf 3244337))) (node (node (lf 1279072873654468620) (lf 10469720092) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 48933166964805) (lf 1026943867054456922) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 8191327221019652587528) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 999913472794427462) (lf 3424613) (lf 3424613))) (node (node (lf 1026915284114751620) (lf 11543150636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1103512759717183496) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 6494019607249497178132) (lf 2007251) (lf 2007251)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 1026915282369413164) (lf 548875) (lf 548875)) (node (lf 57727112224777) (lf 954857686116761644) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573325) (lf 1103509461987557396) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 6125057705276382412822) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400971) (lf 900805692213133336) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1117018059967332404) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 16442245188) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 936838887815823396) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 954848888546983964) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 1008918473160212556) (lf 1564847) (lf 1564847)) (node (lf 6913024067) (lf 747672309497905160) (lf 6913024067) (lf 6913024067)) (node (lf 3342661) (lf 8781695110963702595632) (lf 3342661) (lf 3342661))) (node (node (lf 1826975) (lf 94566456066088) (lf 1826975) (lf 1826975)) (node (lf 128107668971721) (lf 125359358771296) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 8559955859918876213260) (lf 128108541542600) (lf 128108541542600)) (lf 3482023))) (node (node (node (lf 1597603) (lf 918844280247222283) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 134701180829732) (lf 14295916691) (lf 14295916691)) (node (lf 9187586568371679461560) (lf 82468070260758) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7527046286980775231620) (lf 954857684640038936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 918839885556187200) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869901) (lf 1103512764549021776) (lf 6241869901) (lf 6241869901)) (node (lf 3326235) (lf 855785095410728998) (lf 3326235) (lf 3326235))) (node (node (lf 116558702747794) (lf 1116978477548339228) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953526449) (lf 126457528238156) (lf 12953526449) (lf 12953526449)) (node (lf 130307766132901) (lf 101164197117960) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178833) (lf 972891881070067792) (lf 3178833) (lf 3178833))) (node (node (lf 123158188507280) (lf 1026937269984591912) (lf 123158188507280) (lf 123158188507280)) (node (lf 927853687049044106) (lf 15301853284) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 936849886958714892) (lf 7315497005) (lf 7315497005)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 116555346771979) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 13422362676) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154915848340) (lf 1103509463195516966) (lf 134154915848340) (lf 134154915848340)) (node (lf 69826438225983) (lf 8781650062872800903194) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433735) (lf 1117002666804314136) (lf 1433735) (lf 1433735)) (node (lf 16577257623) (lf 7822338331533634011208) (lf 16577257623) (lf 16577257623)) (node (lf 8523603999) (lf 6124985639985762959368) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 8781559997477323096102) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 9150503880653881835548) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 9150593983432754987092) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1071931485487398920) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473755) (lf 972891874627551300) (lf 3473755) (lf 3473755))) (node (node (lf 55528894275619) (lf 125352782102568) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871693) (lf 1103473177297993736) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 8781695091172493295628) (lf 1007735) (lf 1007735)) (lf 109955994812427))) (node (node (node (lf 79791760533807327459983364) (lf 15033171979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 123151745499188) (lf 3288719399) (lf 3288719399)) (node (lf 8120901705) (lf 1103509463866605616) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 7674638258362913259556) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 136347495645208) (lf 14026940557) (lf 14026940557)) (node (lf 1581245) (lf 8486529204579442917448) (lf 1581245) (lf 1581245)) (node (lf 123710025179345) (lf 7674521149379438624776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 972878686393663536) (lf 3424565) (lf 3424565))) (node (node (lf 10537361549) (lf 123155772080156) (lf 10537361549) (lf 10537361549)) (node (lf 57729796874311) (lf 1117015860944044122) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 8781650052977196253192) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 1044953867785797702) (lf 3408231) (lf 3408231))) (node (node (lf 10846892702916925472774) (lf 864785692495446060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731143) (lf 1103464381473275916) (lf 7449731143) (lf 7449731143)) (node (lf 135256306630866) (lf 101165002440724) (lf 135256306630866) (lf 135256306630866)) (lf 6040125451)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1008900880974168108) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 134702523662358) (lf 123709085556881) (lf 123709085556881)) (node (lf 13872496543863466164312) (lf 6494001593950499291158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 80999653353768227677749252) (lf 1026906483658555416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 126452293746740) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354476007624) (lf 134705073340484) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195157) (lf 8560262117887677497380) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122323) (lf 10469310492) (lf 46732801122323) (lf 46732801122323)) (node (lf 21475369022) (lf 13690945612) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 8191102041038283653128) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 111063023042628) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 136347495333928) (lf 12819095703) (lf 12819095703)) (node (lf 127557846040777) (lf 15033253984) (lf 127557846040777) (lf 127557846040777)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 1008916276754251848) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 126455380754476) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076821) (lf 1103509463061299236) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 972859988790263830) (lf 1007707) (lf 1007707))) (node (node (lf 647199) (lf 125351036878872) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 1116998268757950528) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321693) (lf 1103509466953613406) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 936849888703545382) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 864776898818342940) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 999900281473581064) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375445) (lf 1044953873154637912) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 123151745499176) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 15436071014) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 909804095509397516) (lf 130307430383788) (lf 130307430383788)) (lf 3359103))) (node (node (node (lf 73735) (lf 125351037190155) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 1008918473160097844) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375923735) (lf 134701583482922) (lf 6375923735) (lf 6375923735)) (node (lf 14093884496544365527102) (lf 7674593222366639472676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695919) (lf 13690830872) (lf 1695919) (lf 1695919)) (node (lf 135252279607446) (lf 9150503904843137646664) (lf 135252279607446) (lf 135252279607446)) (node (lf 15034212510) (lf 666607516339306504) (lf 15034212510) (lf 15034212510)) (node (lf 3309867) (lf 8560081977201117233194) (lf 3309867) (lf 3309867))) (node (node (lf 10671595675) (lf 8412670146501176623132) (lf 10671595675) (lf 10671595675)) (node (lf 97926681115941660810297348) (lf 9150611997831264501844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941351) (lf 1044909887320539144) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375457) (lf 1044953867785797700) (lf 3375457) (lf 3375457))) (node (node (lf 55528894341157) (lf 136347495776296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697804) (lf 1103486371437723656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007699) (lf 675621312663830548) (lf 1007699) (lf 1007699)) (lf 123154362794008))) (node (node (node (lf 79174032212100) (lf 15435874315) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 737332) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 134703731900490) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 101166076166180) (lf 3178761) (lf 3178761))) (node (node (lf 1450129) (lf 123153758814232) (lf 1450129) (lf 1450129)) (node (lf 12953559197) (lf 13422641224) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 6272586614173472079880) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 855780690921766960) (lf 3277119) (lf 3277119))) (node (node (lf 12684861581) (lf 10469851164) (lf 12684861581) (lf 12684861581)) (node (lf 57729259986953) (lf 15301640282) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 6051198665889813790732) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309929) (lf 1071984262045827142) (lf 3309929) (lf 3309929))) (node (node (lf 11745419427) (lf 109962706092076) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 101164466003980) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1071957876316946452) (lf 958549) (lf 958549)) (lf 9329000488)))) (node (node (node (node (lf 1204359) (lf 125353654517812) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616842) (lf 11543461932) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1008921229322190992) (lf 1103500666028621846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456441) (lf 828759098526138390) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112711552868493) (lf 85770362912792) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416572945) (lf 16643981364) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232909840411) (lf 134704670638150) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 828755801064947750) (lf 3408153) (lf 3408153))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389105) (lf 1008918473831350348) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 765686708141637640) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 127555697705028) (lf 3490121) (lf 3490121))) (node (node (lf 15100797085) (lf 13422362664) (lf 15100797085) (lf 15100797085)) (node (lf 1044953874766045320) (lf 15033417824) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 109412288167125515646877738) (lf 8560027917512914272268) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473785))) (node (node (node (lf 2483134469) (lf 13422911560) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 136350985551916) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 1103478676869480486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711434936395595868) (lf 765696603746287642) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187975) (lf 900825483422728216) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703188) (lf 1026926276613275712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 900805695837372444) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1035944469373599828) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 855758700689211400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 1071984267011932264) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 1026943867054456872) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688581) (lf 136347898544234) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503516619794991923246) (lf 972854491232124940) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473791))) (node (node (node (lf 1122439) (lf 737291) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 112158642372660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 1103512761998884906) (lf 1777753) (lf 1777753)) (node (lf 141303889002688) (lf 6494019616045590200356) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3288473613) (lf 116555346771992) (lf 3288473613) (lf 3288473613)) (node (lf 12819341467) (lf 9150539933640156676168) (lf 12819341467) (lf 12819341467)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 972870983906541610) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 6912794691) (lf 116556689129556) (lf 6912794691) (lf 6912794691)) (node (lf 1108013067185963174) (lf 8191264170624869285896) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3514795) (lf 972888576092618822) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 918828887084269612) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1103496267042521096) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7969732111551181389844) (lf 679987) (lf 679987)) (lf 774704906874748956))) (node (node (node (lf 109960827576454) (lf 16643981319) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 1035951066443415604) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 134705074077790) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 972878685588357156) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 868376) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956063) (lf 1117002667207360584) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821465) (lf 738665110243147784) (lf 17248821465) (lf 17248821465)) (node (lf 3408193) (lf 936845484885590064) (lf 3408193) (lf 3408193))) (node (node (lf 4228112411) (lf 864785690750451752) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 126452293746778) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 828743704692031500) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3441003) (lf 8781695125257353756746) (lf 3441003) (lf 3441003))) (node (node (lf 26940786663461) (lf 8412634126500250615852) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978771065200842) (lf 1103512759985618956) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007253) (lf 936830091722801172) (lf 2007253) (lf 2007253)) (lf 900814492534374444))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 954857685043019820) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502292496) (lf 792714906532446228) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 8191327227616722354196) (lf 8523800679) (lf 8523800679))) (node (node (lf 614411) (lf 1032203) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1035953265466703924) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 1103496270666399806) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 972867685371641892) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 774704900767809564) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 8781388844198808289288) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 8191291214212866113584) (lf 3178821) (lf 3178821))) (node (node (lf 1302683) (lf 1026915279751708712) (lf 1302683) (lf 1302683)) (node (lf 57729796874249) (lf 1032282) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 7674512144379207122956) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244399) (lf 8781695128555888640080) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597579) (lf 136348502523956) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 134702523777060) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 936849887629803542) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6346382602072256233604) (lf 94561490010136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 918839884214009920) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825607806998102042) (lf 1071967769841221706) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244315) (lf 7674638259462424887334) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 1008892084880834588) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 125358016593996) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 7674638242969750470664) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 130854232637510) (lf 3293515) (lf 3293515))) (node (node (lf 105563720745104) (lf 13690830888) (lf 105563720745104) (lf 105563720745104)) (node (lf 99740291179273090748661770) (lf 1117018059967381604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 8560054939110678544396) (lf 7315742765) (lf 7315742765)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 13691347020) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 918844280247222324) (lf 130304007577771) (lf 130304007577771)) (node (lf 134154915848402) (lf 1103496269055787046) (lf 134154915848402) (lf 134154915848402)) (node (lf 2007229) (lf 936849887898239002) (lf 2007229) (lf 2007229))) (node (node (lf 1433739) (lf 1008916274136809496) (lf 1433739) (lf 1433739)) (node (lf 16577454265) (lf 136352327729216) (lf 16577454265) (lf 16577454265)) (node (lf 8523604059) (lf 7453115184498247565320) (lf 8523604059) (lf 8523604059)) (node (lf 3326247) (lf 972868784883286054) (lf 3326247) (lf 3326247))) (node (node (lf 10330573011789929414664) (lf 8486421093999130017820) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 8412724220483030745172) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 972852292208853000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 118753161953348) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 1035953265466703912) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947140) (lf 1103463281693196296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040706222) (lf 8781559983183671934988) (lf 16040706222) (lf 16040706222)) (lf 9060024344))) (node (node (node (lf 40133852274697) (lf 123152416636939) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488437388) (lf 14227767348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288969) (lf 1103496269726875696) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 792723698934480932) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 125351037190168) (lf 9731940489) (lf 9731940489)) (node (lf 104466222497946) (lf 123158724870216) (lf 104466222497946) (lf 104466222497946)) (node (lf 1585320401457348688) (lf 675614715459846152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 101166881488944) (lf 3309873) (lf 3309873))) (node (node (lf 10478164980977407000588) (lf 1116978477548650524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 1035951066443415642) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 8560262102494514708488) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 1044949469739221062) (lf 3457381) (lf 3457381))) (node (node (lf 125355869642884) (lf 1116987273641361452) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 666609718516678668) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7969786154746709934100) (lf 2023651) (lf 2023651)) (lf 85770362912779)))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 116559775957036) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573321) (lf 1103472078725873686) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 6493992586751244533782) (lf 2040055) (lf 2040055))) (node (node (lf 1663115) (lf 954848888546885656) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 125352782102580) (lf 16040452263) (lf 16040452263)) (node (lf 123159866671304) (lf 134703730999364) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260687) (lf 1044925280483328036) (lf 3260687) (lf 3260687))) (node (node (lf 945840594210685075) (lf 85767947091996) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564831) (lf 1026932871938129996) (lf 1564831) (lf 1564831)) (node (lf 6913024035) (lf 747672309632122888) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 972881985465417790) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 116553870114856) (lf 10671579287) (lf 10671579287)) (node (lf 119311039013001) (lf 9150612004428334268512) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080093896) (lf 8781316788803793485836) (lf 136355080093896) (lf 136355080093896)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 954873081225707592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 116562394103954) (lf 1103492970386636836) (lf 116562394103954) (lf 116562394103954)) (node (lf 9445854496202495295672) (lf 936831191234412566) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 253969) (lf 11543085080) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 116561118134336) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869853) (lf 1103503968992739416) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 101166210383910) (lf 3375389) (lf 3375389))) (node (node (lf 116558232961156) (lf 85770363109404) (lf 116558232961156) (lf 116558232961156)) (node (lf 141300197695665) (lf 13691076684) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008067021611234) (lf 101164197134344) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211601) (lf 999913478834339920) (lf 3211601) (lf 3211601))) (node (node (lf 123158188490896) (lf 14227767336) (lf 123158188490896) (lf 123158188490896)) (node (lf 113263389532298) (lf 15435907174) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676941) (lf 999900281742016524) (lf 15906676941) (lf 15906676941)) (lf 3473789))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 109959619084340) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376071239) (lf 1103512761730449446) (lf 6376071239) (lf 6376071239)) (node (lf 14093884496544902529118) (lf 6494001601647080685604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695879) (lf 112156226453528) (lf 1695879) (lf 1695879)) (node (lf 104465954029718) (lf 918844281186779208) (lf 104465954029718) (lf 104465954029718)) (node (lf 105785658228184424664121374) (lf 6493920521460625080328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 7969930279830390702118) (lf 3162411) (lf 3162411))) (node (node (lf 10404098780955983101962) (lf 918820094346887196) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042021381) (lf 1008922873220038740) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 936823494653034504) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 999913472794427460) (lf 3490139) (lf 3490139))) (node (node (lf 29140078370853) (lf 15435874344) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 1103475376321282056) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 6051207677487115059220) (lf 974947) (lf 974947)) (lf 109960491499544))) (node (node (node (lf 79791760605864921497911300) (lf 1035953267949748324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 125351037190196) (lf 4228259887) (lf 4228259887)) (node (lf 5973286937) (lf 1103512762401538096) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 8456454168) (lf 1187977) (lf 1187977)) (node (lf 1548461) (lf 125357748158536) (lf 1548461) (lf 1548461)) (node (lf 141302345490649) (lf 7969669054559328321544) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473717) (lf 999900284157935664) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 9150593952646429409308) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 123153758814298) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 8781695088973470040072) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424615) (lf 1071975465952673862) (lf 3424615) (lf 3424615))) (node (node (lf 88859811084653856798556166) (lf 8412580083304722071596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1103473177566429196) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 936849887495585812) (lf 2007157) (lf 2007157)) (lf 125353654517800)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 58826892337187) (lf 1026915279752085548) (lf 58826892337187) (lf 58826892337187)) (node (lf 123709085524113) (lf 134700241289238) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 828753600967917590) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000833945388945089052676) (lf 85769020735512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622121) (lf 868404) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454554312) (lf 134705744511044) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326229) (lf 8781623046772594769956) (lf 3326229) (lf 3326229))) (node (node (lf 29139004497941) (lf 774704901304713244) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475369008) (lf 1117004865827717196) (lf 21475369008) (lf 21475369008)) (node (lf 15504007363) (lf 8560036922513145774088) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 114361557975108) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 8456142888) (lf 14966579351) (lf 14966579351)) (node (lf 118761216090248) (lf 1117015860944126048) (lf 118761216090248) (lf 118761216090248)) (node (lf 109412288176133265261609034) (lf 7453178237092054122508) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 1026930672914726923) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 11543593004) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 1071946879120293924) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 6493992588950267789338) (lf 1007725) (lf 1007725))) (node (node (lf 647215) (lf 426008) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 105561572720704) (lf 3557187619) (lf 3557187619)) (node (lf 6241820749) (lf 1071978764957499486) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 972878685722574886) (lf 3522845) (lf 3522845))) (node (node (lf 2080579607) (lf 7527172387765978988572) (lf 2080579607) (lf 2080579607)) (node (lf 5033730115) (lf 13691240524) (lf 5033730115) (lf 5033730115)) (node (lf 1099008067021611172) (lf 1044936277747367944) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391829) (lf 1071975470918910040) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 126450683035688) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1117019159881777254) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1071933684510654476) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 188423) (lf 7114276875) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 112157300195380) (lf 130304007577741) (lf 130304007577741)) (node (lf 7986536471) (lf 1103492970789290026) (lf 7986536471) (lf 7986536471)) (node (lf 17249018081) (lf 7969741127546529169444) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 112158642372632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135252682260630) (lf 954873078205808712) (lf 135252682260630) (lf 135252682260630)) (node (lf 123160269275294) (lf 7674512142180183867400) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375405) (lf 972878685991010346) (lf 3375405) (lf 3375405))) (node (node (lf 10537361555) (lf 8486457122796149047324) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943860034904068) (lf 126458065109076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365787996386) (lf 1071931485487415304) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3408225) (lf 1071975465952673860) (lf 3408225) (lf 3408225))) (node (node (lf 55528894275589) (lf 8456585256) (lf 55528894275589) (lf 55528894275589)) (node (lf 129756131049612) (lf 134699301765128) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007667) (lf 6125057704176870785044) (lf 1007667) (lf 1007667)) (lf 1105944))) (node (node (node (lf 900799099506311300) (lf 15436177510) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 136347495645236) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 134704134553680) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 101166076182564) (lf 3211529) (lf 3211529))) (node (node (lf 1712273) (lf 1035953265466703896) (lf 1712273) (lf 1712273)) (node (lf 12684992669) (lf 109959619362888) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 6125057697579801018376) (lf 17248821471) (lf 17248821471)) (node (lf 3309887) (lf 96761721421872) (lf 3309887) (lf 3309887))) (node (node (lf 846763051944411276) (lf 85770363551772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852101) (lf 125352782102618) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 6124985642184786214924) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342697) (lf 8191291228506517274698) (lf 3342697) (lf 3342697))) (node (node (lf 15503515811) (lf 7822338316140471222316) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 1103486371706159116) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 81368558632980) (lf 958517) (lf 958517)) (lf 1105960)))) (node (node (node (node (lf 1335431) (lf 126453166161972) (lf 1335431) (lf 1335431)) (node (lf 10994736874783047434250) (lf 1116987273641672748) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1008921229322158224) (lf 1103509462121775126) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185305) (lf 792716002487304214) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95118293049477) (lf 94560953106456) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 1032244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825608357357961290) (lf 134705073340486) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 765703200816054310) (lf 3490073) (lf 3490073))) (node (node (lf 46732801122309) (lf 864776894657495068) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575609) (lf 123158993305676) (lf 12953575609) (lf 12953575609)) (node (lf 57731139018789) (lf 8191120055436793167880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 114361557975110) (lf 3162443) (lf 3162443))) (node (node (lf 15101075615) (lf 112156226453544) (lf 15101075615) (lf 15101075615)) (node (lf 1044953874766045320) (lf 1117015861346893920) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 109412288176132714901618730) (lf 8781388846397831544844) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 954875276826345483) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 11543756844) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974708232082422267924) (lf 134702523793446) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105589) (lf 7453250302382673575962) (lf 2105589) (lf 2105589))) (node (node (lf 1302673) (lf 954868679756480536) (lf 1302673) (lf 1302673)) (node (lf 11363716796102272647188) (lf 126456722931776) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338139) (lf 5534653800828964536328) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 91264163282982) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346069) (lf 7822338307344378200092) (lf 48929945346069) (lf 48929945346069)) (node (lf 124258908455107) (lf 116555346821204) (lf 124258908455107) (lf 124258908455107)) (node (lf 57731273252903) (lf 7969849198544423469064) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 104458302816318) (lf 3539285) (lf 3539285))) (node (node (lf 11476967587) (lf 1035951066443415592) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 16644030584) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1071933684510670860) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506559))) (node (node (node (lf 1237127) (lf 1138778) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 116554273030196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510288981) (lf 134702523875376) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 828755800930730020) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 14227767320) (lf 5435957261) (lf 5435957261)) (node (lf 12684976283) (lf 954873080621727816) (lf 12684976283) (lf 12684976283)) (node (lf 53332690018385) (lf 6051207670890045292552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 1044928579018211370) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 954848891365916700) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 7969930263337716285448) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539297) (lf 999910174259494982) (lf 3539297) (lf 3539297))) (node (node (lf 94569074278532) (lf 954857684640104492) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1103500665089097736) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 6494001592850987663380) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85770967089180))) (node (node (node (lf 1138699) (lf 16644104312) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 123152416636980) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 134705745166440) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 999900283352629284) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 8456585240) (lf 1812111379) (lf 1812111379)) (node (lf 1432179870104141854) (lf 954875277229064268) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 17248821457) (lf 738665110377365512) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 972874282441424944) (lf 3440961) (lf 3440961))) (node (node (lf 6375596059) (lf 918828887084204072) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 868442) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757367775272) (lf 7010429357724455305228) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457387) (lf 8191327260602071187536) (lf 3457387) (lf 3457387))) (node (node (lf 22542605918217) (lf 918828889097732140) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1103464382010146836) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 972858889278636052) (lf 2023543) (lf 2023543)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p32393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce41d4503d84e640f2885c0f922111c863d28720a213023413f80d6875f023c1d7510781ea035a882c0eb22010ece04783b2a207273c4e985b913b54406030828101ad43fe1bd8402a1fb030c06a82aea1f70a3c2e350f989da135a87bc3fb09b543b687683b2a1eb00cc04c50f381860aca86fc0e107ca437a877c3dd00aa0ce487750f180aa43be1b7835e8d1b1a3405c50ed8042035a875c3f90b8d43a607480d6a1cf0a2c2e3468d8d1a19e403750e589f6107a349c6930171438e05f90e181a20aba1d4c5950751437e10783750e27015438950dd8d1202e286dc1e703dd1e463d587910bbd436617c82d6a1af19e437250d58a72172a869c54f0b950c0632683008deb1e2437a50d181a20aca867c2290555433614182d08ccb004405c86650cc5432e3a986d4a193017c09d819505a1431e02f81970275431686082d68e171e4c38550c3837e098a860c103217f017c0c4813a8e331be438c50bd863a0aca7fac1711fe941b683680b8a177013412490b9837e077a85bc68b017119ae05c866b029d42d619682daa167424c18b50b1863a0b5a83fc04f20fd42b602a80db215942be30982daa15b025403690ab8cf21a0a854c4a9085212fc25050a581a2429210cc085043142262f89088a14f0a6418b50a5817e0aca851c05d008e40aa850c32d05a5427e31282daa13b03d4159509b8e661be4343509981ea425e14082b2a12b01247e850938f321bfa336c66d0e654246848811702362562848c8dd023a225a847c617211b18f43cb87ab0f511b363c686cc8c3317c4213847d09561862338c6710e79422e21084e4a113180430b50878f721d263d587488f331e6c3cc50858d2202e239bc7ab0e6d194e30484c30ca540de0749036a1070fd42e347b58f6e1ed481046958d2a1e9433b508187ea035a362c0e70d8941fe0de81de8d9f1e8c367407b809201ea83ec1b70a8607ca360c7930d8119e63c9867880d70164101806a8273015c09c507b86220a9283cc0f709f606b283bc5f70576407c30b5075808e01da035c03500d51a063d28680a07340e415050738ce6194a838c5f10ce64082334c0b90d1a19a436081f0a0df1e94368506180b24182836c6890f4619fa827c0dd04620a82362c089008a029a35ec045008e05da337c7190cdb02e433786928cc31af436286610cda19d438b904ea0d71a3405c471381721a2434686610cd219d4389904fa09e01ba834c33520cf02e41af868d20cb1e4c38950638d8a1d4c38b5061836e07ba82fc171034d417647d890320b716e447e4fcf80923f3a82cc6810f4a1b8a82bc08f20ab0fc406b505381724146347869b02711b9e33686e6a09f001c1af5037811205c481b46998f461a62826c1d313c91aa63c486a8a09702e434686690d8207b2822d0450d7941260bd8138a08f1e8c35e46a58f4a1a92387c7a30e1d19ae35286658f4a1a2a004c1510d4a1aa4332866b0d161c9405c8009074901d60738074a08b1e8c33a50438f4a1a527f2c08f1fc9410633686c4a07f1ee43bdc7ab0ef5079e36280b90cda1a420f0c1e10032079a81ec1b703d940ee14f903981721b843d18688a06f012c053503580c20a340de81faa067180432890319f2e1852817c01b005a077a816c6070ca219ce3da86730f4f1e9c31e502b81de01d27ccc6011f31111e2fe8446838b07142f650298bf212242c286268c3310f439e86190ce319c43cf50278bfa192a812c4b509c9408e04d83d8a0431804807501f8f2e1bae3d586eaa03b19843968404a023035426c44e78c7a139c80887a8a037183c2fc865905b218aa80cc7010629405e0e0802ea02b138c809c73720231eac3ab500f8c62194a7f3c2bd0ddb18f47f386eca01b17c430c47398f361ce23a3c7470f6e1aba34fc6710d3d402e39a90098f6e1d1a3a0c7b70e81401e3cd86ec8a3700a4015851aa00b0a1c11350038b5e0f42800c4e308431e643cd87588833106406184209fff17ec2234ffd8bea1184212843a9ff706fc1744ff985ca0ba404681bf0512089a7fbc05d01e201d203dc05d072601ea7fac103025118be32b862e9fe70bbc1744ff185e6192a7f7c0c301a606a203bc05d01de01da34dc7890d353fb606480cf005d3fae2f985291fd318f43b28fe78f361eb20e0c1c10bd93f961fb83b2892f189424b4fe385de28f27f0c05d01ee0e3c03b4fdf81de06240d34fdd87f6035a7edc107085d3f660c684d29faf19643174fd58c1a18b27e9c0ef031206a27e8c0ef035f017403a41ab835e02fc0d54fcf80ba0e4403c4fcd8bf218ba7e5c4f51f930fcc20f4fc780ba03c403c4fc581ea3f0e19682b29f830a142e44fbf89fe192a279c4f30c953ef61f9841f017e135a7ddc18d034e06a426ac65b0c95134626a80d309a13ee60c68fb789ea3ed61f984d69f6718f418987a90f561bf27d8c2f70c953ebe17a864a9f5b12b431a83a30b4a127c7d5c63d0e8e1edc3d3459b8c6a16941d1859a9f5317c430b85231f4f1e5c3b1c7ab0ec53e9611d8fa38c7a1b743c687ae8bcb17942d9864a9f4318d425683a309493e7e25484a09f3b103c20b80d69f3717c430086310aba15842b185b71f33185c3288f978f2a3e563db87b49f2717c430284710c313e46086815a9f1f11a42318b4a9f1b10ac216802e9f1712a431a84bf0852127a30ac5f10c29) (ReplayFast.packedGroup 6 0x46a28dac7790f1d46ce17c8314a36318f42e6900ca35f423430a51ad837e089a8d5c087010a468a8d4d08d2019469e041808102c946963a587992019468e283859ca343109c252519f80b21c5c832904120d6002c0f7519d810e0fa43ae50e9811243a28cdc01703bd466602781e2a32f0d7c888806ea233063407b9118a32b17ec0f1519380720384107838100dd464606e83bf007e3e628c7c03906d20d7c888806ca31b463477f837f1ded46361b483731df5462e02280a8a31316cc1eb5187818603042e351858a7616f28c1c1810271460606f803f078602628bac049072601e282fc0f522ea417a8bfc189064606b212ad175206e05c4025825704aa06ac09985fd1f7d45f627e864aa2f70e3c03e517981f20aba8bbc03700dd3d7e7af83e107d63d6a7afcf7707be3d7a8bad03702e2012c12b81330bfa45ca868d0d1034d19ae04282750cd5411682281eea2e70cc4195864aa2e33f440c48017027545be07c82b2a2db017c0ca80d6a2d713d40d651698f16459e0148128a2cb0c9c325516380660dec1e1806d22c342ac04b515f8e6610228aec2f105d1456e36081eca253017c894515981a2069a8abc32322ab0a0c84e51538316069a8a8c27720d5453e07a841a892f13ec24b514d82fa053a7eec1991fb9452e0f7800f06bd45261fd91429fbb0a447ee51478786025a36ac0e90da9096e312859084b3096c12c864aa28b14e42c743218642192a2bec1ef0d7e1b1c38486f906aa118c2be514385221722887c437024143fe7fd81de8ccb0cd4332468581c209ac042822d00661a1287ac06f208a40f2878c049035d437e19a835e84c33efc0d6425d84c2192412e50dd9fd2149a86dc02903c942b631e907d8e060c52839c4ad0efd41c6081813aa0db192c296825b03c1418e1b08494a06718942c746d5883e1b5420d44d5809605c426a4f9fa0c60d7a004c08700113e66040906c8f6f016486d466980b219a23d9c63120e51ec604390de8f5f0f94887466180b619823d5c0e321fd0ea604383a88f53016c83e47a58c6241c23d1c08121591e6e3188f988f270f7c878478d810243d23c5c04f03bd1e26318903280df0154037407180aa01c2036c05500d901ce02a80728b3f18cc2cf459d8c6616722ccc6330b31165e3198596894f18d425344a38c6a128a24fc635093d14962f985248a4f17cc293414f8106053a0f6c05903d9026604080988437021410d4151810605420a9c08302a50d7e02d835e812b020404a43a7810e0e9a0f9c05903e507be02c81ee83e301640f843a5810e0e9204bc081012d0afe2fb82be857b17dc15e42c18bee0b0221fc5f5087d110e2fa8442888317d4220443d8bea10f215dc5f70575087e042821e8c2f17c430b464f8c62193a252c6350949128631a84a08f0b18d47cf461b8be2186a21dc5f50875194631886508cab18c432a421d810a0872294c5f30a5114862f985208a4717cc291476f8f361dba3a1c79b0e851d963cd87648eff1eac3d446d98f561b62358c7ab0d6100463c980108d731e4c35c475d8f46437232fc7a30cbd1c7e3d187848e0b1e8c38f47038e0a1c0a379c7050de51b7e38286de8d6f1c1435b46a18e0a1a823adc75d0eb51d3e3ae874e8e8b1d743a2473d8eba1cf238ec75d0e391ad63ae86b48ef31e343bf47718f1a1dc2395c78d0e551d9e3c687668bbf1edc2ef47778f6e1de237cc6f90eed1cce37c87328e1b1be438647538ea61e2a3bac7530ee91aee3a986ba8ea31e243a846638f4a198a384c7a50e1118f63d9863c8f5b1ec431e47a98f5218f23c7c7af0c79199e3d6863c8bbf1e3c2ef40118cce0042331c6630021197e32f8010a21b05f413a82fea07b016481e50498202015c82450a98c6a42a2329c6310ca540a63069028a00b0234802462f8bf218ba7eac5f91fa93f5e2fc8fd69f9703dc7e540ad811202b2055c089015514c62fd8530875b023c1d643b1811e0ec20fdc06103f5089e04682268c4f17e4313407d80ba01f2054c0890151029e04480a68277017c09d452f8bf614ba29bc5fb0a6d14ce2fd85328a6b17ec29a444d8bfa1132224c5fd0891112e2fe844a80f3017403c46298bf218a2316c5f90c5918ae2fc862a9f23022c7c8415b8116056a7e3c0491f8d3f3e0798fce8dc716bc325433f8a260cfa36ec78d0db901ae070806a8dab0f3c7df44d581d2022405480a7034e13542d982f304bd135607480890152029c0d481a70b66096426a46d18b66097a342c21b0da21b543d287530dc61a1414f80950622443203ac04500be01d28a0c5b307a13eee0c68fbb05e6069a89fc4fb035544f60c684f1035144ee27881aaa273063426d51378c4a125289ac4f11fb144ce07b841a8def1d4c37b47298df21ca2351c7a30d4544c604080dd046200f404a512f84ca03ac159512d8116064c88d512b83a63ea2894c18901ad40ae03080492055449e0de81e2a24b02fc06184da9fef01247fb51238516172a890c05d009201e2347c361081102e634780b8a23f011402e8074a23b10a47d6511b81f244661f980d6a0db41b404c5117850a0aca828c05520a202e288ac3f921f5414602a9050a03b19344e8468981724074344511381ea4402888c70f0ce9443e02a80870cde43ba886c15d034d1a4605c86910ea61e2c32685be8d1702e4390868a8753)) (q (ReplayFast.packedGroup 6 0x106a999d333262d4cde27d8f4ea66b106c2d78590a6674ccc1b784f11e914cce27d84f11e9d4c5e98b886aa663174c15e41bb86c24b2a0dcc1bb0372177a98bc4dd08ce4c5a991c3671a894c5e3f0931726460d8406780bd00ba107c24a8d5ea65f141c2d18522a5bb14442984d17a5ba345a996c5910b1e4cae2888534a653033405e85910b620aba993d04103d94c8e9859322a64b14142905323a6460dcc1b4931706c2033c05e841f1e994c8e233931706c2033c05e841f1ec5157e37582c08ab7157c2f3855aa6430dcc792531f9e3e4c761b48f16a62f4c5c1bd838526120d843f084951e8d4c6e2ee85d308b14c66300864ea62f119c984805d2616354298ac5b3014a0f62984c36b06c60dbc1b0805d2612351a989c5e905ad4c4619c83a4a61f1e5c986c6eb057514a60ea85ab0a514c2e1b093098fc21252983c3631a594c1697d8d2ea6071cdc3ab9301896213928cbc00f000a465a97fc05d0ade0d6c6aa528b8b564a2a97ec37b1c594bee1b7837b1e254a4e30782d925254be61b7836d1ad54bde1b78f22a5eb078c979c5b10c95463e08d8cd89d4f109421d4e55866a463a729ce5304123a92688c06100ba344472a82091d4d4bc60fe81ff1a514bbe40e82baa5db332c09f8cde9c1b338c09f8cce9ba3018402f805d1c1a33840a18dd09c1b018402e8141027e333241ac06100be017467b81411c191f563ea846b08de20d23eac7d508ce1f2a975c5eb088d4ba602f805d1aca33c42298d52a5cf06b417a81a89c5734d4715813d1be51f863f092e0a5cb0b640d65201a4021d52971c5c70abd4b86030805f0c1e0b5296fc3130e061f0296ec1fd1a554b6e37582bca5b3081467c52d7819a02f415947e185b24b4a3e2c7e10f894b5610181ff1cc54b4e06580bd03591f1e10187c6a5a316c429b52cf8a221572966c2031dcd4b2e06780bd083d4b2608d91fca4bf191c92f52c7872601f2962c26d0f6d198633081eea58717ac0e452c1844e4afe17782e4a57b063c09d52bb83664ae613d81eea56f111c09740b786be02dc0f75205808a481295ac0d3018606b2959c0a725630bc432552af893a054a956c33d0bd94aae13981f2a40b039c03c4955a376186a45ac09b082a0f6244ac7790e99206e09d82d68fa30bb490247c98f921f4444a811b12a91f4608b811d11b51f2645a89290232298a3e2c7c50fa204743e447e190361f7c08d87e09037046408b881a8e8f01840fd802501ad05963a38164a5530bb432552a78c0618527f8c65b1fe14a96307858d0c4d4a8e2448446a3d30d2c8f4843f0bb21774293881d057947a639d873f0ece1bcc8f452a18a0e148294fc5d10ba649aa94ec18b0d294a6e3008614a3bb0d2c8ee51f5896247d2946c51125194a6625484c1093d4a5e17b85b3014a098a94acd0b1d5e0da475852938cb218a2822d04500dd4a463a0845aa51f12e408c926ea51b160c297528b83a214a2944d21709c94a1e25b91a8a50b0e8c7c5423d852608f2941c2bd0de61e84806528181120234131825d0b62496293fc485088d49f6291881d8ece1bba3f7c81d039e07543f7481d8fd6074440e527b8a0e148a93cc3a30b2d49c60448023002a022c93852778746127a93ac47724e7109c21e5271825e05da937c42508ca10f2936c3a30b3949ae21e9269857a499e379873ea4cb005401281dea4c710a47d052618a9217b292fd19504c949763bc8598a4b7098c06380bb0565496600a802503c5495e8da8598902b21ec2d38814a4ab15cc3fd525389821282928c03300da42ac3c6524f8ce210f2926c0c701760aba8e6d1cd0ccd492e8f2843aa4930a1c0e181faa48f0a0491c42378bee1bac3bf8237058140b631885a70b7240b2922c1c70bd9490e321863f248317b40e382e8a47f3e2c23484bf247b1d243ab84e4a47702141359084a47306f40fd5237865a0aaa91ac20f1d7503ae0758245015548ce3038650a46303d40c580d6a45f0cb4156522d81ea48ae0c680d69deb0cb418f8ef4a45315c457952278ad6159457747b58f6a1e52912cfa70c2d488e2838526a44336240a08d70a10f421c250521f81ee03a46c3521d893a0e9290dc04f025d48660bd8101029d485e3ad87aca21f01048874695811a0a2406b412186fe10dc0368695024148563318676a4271bf418a52118a2e483e30885eca41b0fb429d835ea4171664904c2f9042a0b8a15ac0eb01550ab615a80c10559481e80386fea40b0c1417144c9899216ec3275203953a264c2b98a8aa4033e5432751ff8a0a148a8fec42508be10f28fdc44f087947d621291f4a3f3130c32984e523ef1d6c3df51f588be194c21e87390f7504ce32c864a825b04cc00b812ca3e70be432951f1a3ae111a8f7c3fb0b9147b6076841ca3d71d943be51e9857e176c29351e781da02aa8f2c73d0f59478e26091e1895213928efc5a32355477639b87630a42176421d44a7898e129a8edc65b0a0147663c787790b39475e2f5852e8daf1ddc36b51d585f20b9235ac6b50f59474e3ab84e2a3a3130425151cf8f3e40328e6c7390879472e300900ca3931c2439746e38bf61b8a8e1d1c30579471e093844aa38b1454289802ea34f12d48d351c38ba640328e0c3ff09c546fe23a83d907fe13aa8dec2ef0c95468625591a0a377424c18a51b98346067406b51b788c6) (ReplayFast.packedGroup 6 0x1ac22a81bb00ba01ac1948d31267a34d4278930886530d8406780bd083e06ec035805d09f613d4699844f1a6906ee035836f06d20dcc78c8f1709f601ac1b4836f03763c5a035c361019e02f4194806b092e4bec8728f1e892f0ca402f806b1c4a0d849aa8f21259613d42288f2280d70ca41b0806b266636ec76f406b86520c9c0358497027a1f5a24bc05f1c6501ae76d811106c2033c06680bd003e36ec8c6844d00d63a3420d85af0b66089c24b880910020d2c2308f46892f213c2308edd1b790b760d287c480d706ec16e8cd300d50b761b085fd092e4d42035cedb06c2018402f8ef5231a4d447168e351d8e04f407e806b0cea1a648c18f4325963efc16e90491c9538b61b080cf017a0dfc20f805f1c5a13d42288f489deb13ec9694edf9dbe0dec1c08f669dbf3d141c38f4a9db70cb496b4ed982ea192a764c381191938ce97e8e329b67181422c8745239d33a60ff8e68880f069416d432980ba3b246a7832926923542194c05d1d92353c203805f19d234bc5ec83610fae04dc27e84f11aa63b64194864b1db616c42c88db29db70f84030805d1a1e033405e8edf1db609b413c8d251dea0ac276dcf5f00c2017468780cd00a6007c83586c11db63d6a7afc0cd00ba007c0428f5b844e347276fc0cd017a017407292371a493b6e0db827306c240f40f985390b1e4bfa76cc6251b650ca619482da9d93101c02e805f19d213d427d8d5308a235423eac52f0cdb17ac225440780ba34bc02e8361019602f43ea8d5125ca1252193c361019e02f4203841f0cda01741938d2f1a5a0d8c69843278cda0c9c6d9c05d0d0a35046a783791aa91a169918d4b06c6358a193c32722ca101e336832725d20334065805f00ba014c26e86851d9236cc76d8d4119d2335427d8ed90306353c26a83e1198a020406f83c31f8a349413684069db713ec22a8cec89ab417c81b824d09a93b26336832700ba34bc696836309f634c2746c0cf017a0f3c20d4ced80be0174673836319d936ce02e801d002617f40978bc68d0b19b4974806100be0174687845519c119b6193836100c219b46d9837b07021a147588ec51d92386627d91368d0b0c9c34284fb03761a163428db307020dec336832706c23c7c6fe93451ece38647464ed9a67e45f2746c62526593866312801f05b61e2c7f884948d0b36cc1c0837b0cda0c9c1b0801f1db23d6c34281b703663b7c70c8edb268e3a3276fc0cd003e3b7c747824b044d3d6e6fe8e011c33189470c4ed99b660dec19383611b764c7a342cdb307020dec336832706c21a146dd8f668d0b0c9c6d9837b0cda4ba425e8361019e017c0108625265238647198efd0306038410186850f86164429c92c50b5e0f9c1d68f5e9c33033c05e93349bef08c404c4dbb89f64b2a342c0cf019a032c05e80210026007c2c485af0b62106c1d685c5044e02ac7ad8f691db61a146dd4db38cda0c9c974836100be3c4c6fb8c8d1c5a060c70c8f4501c60f841c38f4b0c4a464499f84fd0c963b640308ebf26523bdc101826d1b6645140f74ed980c23afc00f81b703663b64742934784961e2a6d9c0611d7e09b402986c1208241ac91d80811db236cc12690368d0b165434251919e8a0e1c7a591658c4a418a70cc361019e02f470c841ea03f14442974f5d8f3a186a70cc4fb064d19b61b7836925d20c9c1b08455019e02f402f90e51c5d0cbe1979164880f19b42034dff836607b26eac2f102b5356637982c08dab1b54697837f1e251b561b99358879318148064327a5d2017419383c90daa4d1c22786d580ba017c6ac8d508793017c9a7934b070a1144719432780be3754193836906e638c49748455064f4ba4030805f064e3b1c2288e18864f375402f83271c6a0dfc7164327a5d20c9c1e484511dfd0f2697481831baa06ec1b080cf019a02f4029801f04da1f5c0a08dff193a4cfc7df8f470daa0f2420d91891b7a3d741f3822723223b761168edc9bf3185c80f82bc9bab4ba402f805d1baa354422a8cee9bab4ba402f805d089e35662288ce899a7196c194864a864f01741938d5919aa33641b28cd29ab30c9c6ac836906e637e26acd2e900be37542288dfe864f35649ab933d064e4b5a9abc6470c9203348b9916e9ab34ba402e8d5926ae34bc699935986ca34b29abc05f26ae3c842288e24a6af0da41b98f18a67b4cf49aad35506e60dbc79653559e420e1478f4d59a5d2356419792d6a6674ccc7a383891e954cce1bf83811ed935666ac9332a6a332741bf8c8ca68b326c1bd8c8ca66712f41b0864b019e033406580bd065a06b4280914f0b660ac2974d31726664ba49a89344a6a706dc3db5351a69e0dcc1b484f51ea54d3e1b98369269b0dbc7a65345a6664ba49a2934b06fe0e147a2534b9ec60dec7a3506184e641829a2d31726664ba427a8f6b06fe3d22974d33300ba4ba49a28d511a9e4d261bb8d40a68b01749a293479abe0d8c6a3534580ba4d0e1b583651a894d063da9088a67f0074009817302514cf602e8d2f1a660dac69852e9a62e4ccc27a92e8a6772f641b28bd6a67307f49625333a62e13ec999805d26724cec6b083631a914cee27893169ab3007400985fd025d33266ac83bf19914c8e1b69322a4e712ac9395339a666017498b84f11aa54cce98b933306f60da427d84f11ec90f2606780bd0792))) (q (q (ReplayFast.packedGroup 6 0x16b459249fd8b4e16944fe53e188ea04749c54953a7c24f8c49f84b312a54f8e25a84bb16014f8625b84b10972250a9efc7690ed61bcc39e93df057d4a9e2b292a6a7174a7c9c553df8bba11029eec1d323fd4f6e0488266a7b3159430b53d78de21bcc39e863d0baa11029ead30908814f4e2fb91a8a607130c9818866a7a3130c94447c1a0fa1f029e7c30f05c54f3631985070b464f2e7f485229fdb0cec0868fed07654cce411933310e14f261f8844708560eca9e3c3f1083d4f163068560a787030c1d953c188d22da29dfc61f071a12529dec4bf0c6a4a229ddd37320194ee67c68446a76f04940174789a6ea1e229b5cbbb26d62dfa9dac4c7093d4ece25f9288a76315c452653af8c12131c3d953ada3ee138a9d5c6310f8d4ea61d983f107b14e9e3be87652541221644284c310d54e969968536a58b1814962432986520c5a9d1c02b003604ba8dfc475237e186a54ad2a715294e8608882bca733104c06b402180424e629cfc5f90cae192a859d0b32019186608d8618a347168c8d1539d85b6309a9cdc5dd05754e6606783b2a72f0cf41d951bf8f3e1d6c8df53958e7a1da29c9c895094946963008475234a4dc29aad3550f754e4623c8ae6a71f0b4c9c6c18f0212056a9c5d00d26171e5c375873726154e2607b841ea61f4c3c30d53458c624d129c3c2f90ca14e163cb8616a70318c49c053838efe199c3cb90072662185a9bfc5810a224dfa80fc581203d47968f28440a7033eac9b84f73898e3dca9bfc60d0aad3dce1ad8f72a6fb401c160537b8b722bca9bcc5b917214dde2dc8b56913b047408d889ca6eb16e454853738abe1e5a9b8c42725314dbe21d845906c6138a805c4272342402c21d536d8b72394a9b5c4c726814da608e811b11154d9e0728688a25715cc8954755a0121d529b2c01b03c504ce2fc8132a6c703440d644218842186a3dac7b520194d861ad85448b3f142c2dc859ea6bf130c272535d837e14d29adc411091614029acc65315351ef63bc87bd0ca14d5e0ee8534a6ab1e64844535192f204745af534fa00e0af29a5c5f10bea29a29a4c18701ad4d1e0e582c0a68b1dfc3cb9088a3b318cc8ec533f8c621dfc3cb929a903301ac40c533d84fe0aca99cc443266f499c160482f80d620ba99ac5f325f94cce2fb92fc8ab70e342ad53298ac2162a991c5a317194c7e2d18b52a5fb18cc2d192fca62f2a442dc8a9ea61710f4984c5dd05794bfe3cc86b2a5fb141c8ec52e98c624b9630091a8a597423430d52c98c624b1e3198a9aa58b11a48d452bd9516168c54b466b82fa19aa091c0410245497e322925ea57303bc03e52af81ca0a928c2c3ed23091ebe07187ae9f33168c7cc4ef587fe3bd28bfc0f522fd37de01e8df6a55712c4964527586ea4c8a91bc4ab24e948c60bf92aea4531594914514781be451a913c2832461129e21484a6a3a312a48e8516381be458a1d4c3e507511ea613b87a88f4700cc3d1479b8be21e6a725c3dd1c95244e0c98912a447064c0ad5217850a3f128fec5a3244545f608492bc90cf12c48fe478d81b61e32432c1931f21201e9138081010a201c432917d10cd46ae1e6824d2356485c0555227900e075443252178032006c11380d50759473e2a18660a35703040618227005a0eb236ec879104617dc8d586330b42204c3c78081010a1b7411f81cf0ff146ae31985a10b6221c48da91aaa323075411f518b8ce23e4a8c1c44b02220b0241bc4850a0120c62458487106e0d34418517d847e1b5c8d55165823649ba8a2c4870c5544de22385e90c4d44762b481d10b5647fa091c4370245418e014801703c5417e0708660a0930fe48914661a32e1982818c1b72555401602781309ebf12ac7af4f99869a488a7b4cf69174a16a45974f698b4a168c5934f5f897212dc4a04bb78c1618143048bb69eb723e446a834d11bd3c16263911c9deb0dbc76f4edd8c2214442ab4edb81e20aca767c2e904863fe2576caf1244e2bb2073c0e723153a3628c802e9ca71804818864e9c970cdc1db83a49c6b070c8024ce99ca6080c6744e3381de4b1a494c04306f2147c1a9491387ee135a2e1c5c31226245c0e9891a9227073c0e889288b87241c48981d5121117062e080d50b8538c614081fa9c5f0f7c19a8377078600fc06f846508d60d448e484029c5b11942358471169938961ef83c3007e04dc7cc4ced83523fc40d34cd381e24b1a16ec5a90a4106ee2a192b880d7017c16e81bb00d6334c1b983691c61334e02f805d19de0d9467342dda62e13ec16e46b986ce339a342c6830d72076216ec06b0376017c676836906de38ba0ddc06b05ba06ec1b4836f19a613c4342933699a74c2c16e468588aa01aa0ddc2dd037601ac66986849b7b0d8c6b04cd380ba13ec2788cd306c611546a44cd389e2017422a8d608d0b418c1b0805d0c4a36ec342484f8956109c21d480983664ce235fc6bf03d9200682081ee8f8f485c275449783be14d2193c4f90c950b7603582dd06de0dcc24b832703761f1c76d8f048f8f0184767813d0f8d1a6633a904703e1125e24b84f505ba01ac1b4837308aa3d4a24bc361019e02f420f806b269e0b7616e845300d50ca63ad870085bb0174035832706c2032c05e8d4706c6357c16e81ad09ea11546b242dd82224b2c22682dc837701740dd805f19ca) (ReplayFast.packedGroup 6 0x4d7406080d507660cec19e8447269e14bc1c6841ea70328a41d093812931526e0a684a4a22b4dfc88a855ca76b10a49da54998c6617dc2d387a720121e3c3bc85fb16d62e749f18b910a2218442f6842327694e062d383a12701525e307946d85e251b2a4ac6ff062d4df69be86daa70317ec5b58b9d095a2c7c2d792b10cba407c5c884c7287146962fb9492970718c431a8b8287570e841d591a5247e4e045ca541f8c6a507aa49c77f29231bf418b51a5972a46941d58b5917764244a47c45f2605522e28893718ac614ca8d2c3ab172a46949b8945129154e062fb9380a6e32e5417885fb0b5e192c5ac93710cb22ee29b8cbbb0cba407c17883a116fe2ebc26093710c0e1d3c3df900f05f2183ca36c2e505c605540ab946ca91717dc1d09381a90e2d645bf9381177546961d591a51729521e25884a9167d46961d08b5916fe46945dd547d8bd60cec7fc83b128f716bc29a4167a8f2059a9f7c7d1060a4fbaa37c4c32049515611882c0a8a32cbc2d68a36a56712d4259894887570eac9598b9516fe48fc2fb83a109525142959c3a1172a4acca3e8b7f0bee2cbc51b85ad28a14ace5ca8b7f0b5e0e84959844708ba2ee45dd901f091213045d78af50c0e0d6c2148f8b08b21d2e3a1874aa56716bc01085fd011e17ac21585350a5e0ecc06183f107b201340538f8d25660bc47fd816f089a187c5dc5437974a15c457a4963829a28b21d5cb950756258ca1b82ed0bee0e845bf945128f651143cc9454a8a318d4a1d543789522dfa4b1c9631ed20ec4a3e833b2783112c223811108ba2dba4b1c9630896111c088845d16fe12a45b7923f974a16ac51b49638bee0e8421583b301860fc491f85a112c611a4302943716fd258e254896317064f04a37523f87b25144050804b089a117491f8bbaa8a3184c2fe9486a6d718149e943ab972a0eaca4585af05da4dac225844702221174a28948d889616bc28a833d05120ecc08280d307e24d3c0ad536b8b5e0bb42f5842b0a5e0ecc2b180d526ba0b8c17c936a87572e541d5948b876251f4a44c33b067a112c223811108ba51442d08b6f96de17342eb9282a8a314d4a28852e875716bc1d583b306760cf422584470a6a14bc088845d28a3072c2b1947ea4870b2c17543ab8b5e0fc41ec83ab018600842fe808f2912112c223811100961174a2892b3014e04940b79243005d52262d783f107b2030c30985fd0bd614d402694878cba4acaa42d08929073ea43cb85db26194bbe2e992eea9031d3c2d487ac9e9f3d3c7b283691ac151fe9b9861aa8fb12cc2548b12a47f258c9b7896328fa16ac91f8a1aa8fb258c91f8b7292c712d42548962a8df180421583b301a610b42f4900d0f2a51bc7ca91f2a8f728ec2d58ba8a8f317dc35986b7200e18f42eb82bca8ef12d40b15475896612a4587547383aa074c4c2547189825082a37c2f105c651b671a881aa8d7184428c85ec92df07540e9898a92cf259c5b684af12dd259e25484b512cd51a6034814a94e318eca34944114e1517e71a82e294fb17ac2f4945e94e329f42548a70a8d329e42548a84a8cf02841ec534f87b205bc225428985d20b941448226924f4d3c49384af14d94d3e25484b512492dbe2f8934e96332dbc25484b3163151962f891a896df2c8c2568b6ea8c73ad41018d3096372c6c2568b64a8b3168c2839458a8971774a2554618952243aa2fc1f70ac1517610a91d8a35f17c48d7545b85f20b9a998c5f10cce401c223844b08ba044499893d2a8b31804a2bd12b1369515630084692019514e1c1837d06e23d12a25d00728960afa9a7d3d30cce174c9a754518bce17fc29a900d03964dca4dec1cf1379513e9fb91fca89b07444c8544b8222112a93ed27d0581512618682e2a88f12ec48849219242295425d8926924312cc25a8920a88b13043a587bb23a2510e81091d5829a475259ecb3d095a2c0aa20c5b927c640fc9194b45968a12b4585543f8bf2183c2f6535da6ba089aa1ec5a5287150ee3d6874f1f1548962d19225254150e69f1903f284150de31a91a8a86b16ac3bf497d83aa074c4be5433895612dc58754319fd24a82a17c4ab26dd50b608d843ca857046c9dd535d8a2a4d72a0dc6f3283550a61a6924aa84f12ac25b8b18a84b1d9437f54238f7e50862dc86070c9d507e213924aa83b07447d4541b8ba60aea586c4ab096e12c45865419895612c45b7541782364e2aa0ac21504c9504e06a802d044d504600d81aea81f07549e6540d81d2029a45dc1191175502e2f085e30aad502622a8d8aa80f073c4d65405842a468aa01c7750e2d5006333900727c94ffe3e883050c1e0b649f753fd83a626329fdc4c30c9d4fe61ad856b08da40343ce87710a894d8628585b926c126060e98980a7ef2074160536f8c6218049e947458eb61d1439e8609084a130c9b753f59ff214d29f9c703214d492e2fa924aa7db17d49f687aca7e30be43d94439a01a1e5c3b186eb23fa10e41605207a40e0b029f7ce3505a14fb639e9164a4d349a48b253eb829a058a350c73f0d42052a549caa10b722a4a9ecc60327b1282e31989f7141616949f353e9886e47f2956c33b255935666ac863ca7cf1e3c3bc93e2a7cb075416049fd8b4627f29f1c50b0b72165a592c5a70b4a2772516c2ed060a0b924ffca2d0b5616a44ff4a2d945a)) (q (ReplayFast.packedGroup 6 0x11a471688e0a723516c9c893b6a8b72d342368ad8a87b022c0128288a04703dc81153b788c22ba288ac0bd222929c62d7849714e14d7609d82ce94e34cc432e85af1c9a02240508a710fa144560678021083e0f42538d35d019a0894a604497805a006c28984968f4b2a6c2608a7287570e8c25484e30eaa128a0b7c16f07562a04538845d088e17ac45885870f4a190429748b188ce11ac4584a7182de4edc2b18a7109121e947bbc4470c82475a538c16f075629c4540945109a21064a46943d1eee183488a4f7794b229d454b8a4d07463dda9dbc3ab02de2a04a4684d1276e12242c38f88a76f0eac0b78a7115025144268841928b64edaa46c4c3097e29e2a2dca810b0250f652c8a75152e2a7c54884bf29194ede52c8a75153e293426384011f093dce53a8a9f149a2a449ba8f7294e316bc998945b287a400c1eb812714e2026c22392a3083e187c06793b70a5d4d3ea288a5914ea2a5c4308a9ea59711a4540416f82de0eac54e92c928a217c454094c30efe1e5c7c988b6a5370bc49d4818b05c92a564c9857714991e262f892ca82df0bc42d78789152a14bc29b851302dd2a56998865d0f1229c422384950b5e0e349a783d094e316bc17885eb085614d40b7cff902de39323c4c5af07560bc4226844b092a117421185eb08564dfc29a852f1ff239342b1838d029a02841e883a11fda06fc17182f9152e2a745388a950f121e5c53c87490949295e2d68a56952b4a6c54a54c3896612a452948ed88d623b2a60c2f1005e52fe0ab8288918f11c423688c6a97b01ac41c54bba152287aa5cc08b011205daa5bc51503914ede2d78513276e02247264fe78bee3f9aa52c63527eb1e9c80490a8a75305dc07481aca70318d43198b80a36312fc7d651378f4246c2726d3a907ad0eae26883aa90c30e8ca0947c78bf614542f647a58912161c89b43ab8f4a0eac24ccbbb0b4e28fa1d5c7a509320eac58c8b870bee1f1c430845d088e108c25f846b1f5a235a430c46b11fd1f1e2fb93bc875739341d582f10b5e0f5c43093f5095218d480183ff0bee1f1a430c0a101124cc42d782f117122184a524e4d9776393458c84690c664daa726c5af07560f5c30993310cba39345dd86330bee199c3cc86052701393605085af0952218472654b582222dbaa28d4510b4a169c50054b388022b8a984d309094152c62008af4a93b17dc25992e8902b142c2dc920b24651e9624c87a5293a52b440a94af96fe169c50e48158b4217ec178864b287a049c40a863b09821f849db852f0a6a187c0ef84471ff606fc211814d05c6128417c874f0f7e194aa56cbb90b4e28f2a54d4a90b4a169c50154a9947216b4598549da93a1e9424c94a90c6217dc58a8b85096652ae3d38f95293d52a61d585af07ae028404493310b5e0bc442d8b85294b4edca1e853502de43faa4ec7a509320eac26084a90c6217dc17887a70f5a3e54804875b293a5294a09942107462cd459685110b0214cc854814d1ff1529625486310bee1e9c7ca94a4a94f160431654a59772527e5108652a93b0bc42d7900307ae0ffc27193f588ba111c22685eb02de4fd23d2c49907560bc42fd86130f4a1684325865d293a527ca51d4510b4a2c52a4fc5a1294a0f5aa4ec5a1293d1e9624c94a30f4a17dc58a84b308d24ba27bbc4011eed1e9626084a90c6217dc178863d0f4e1e9437990092939528e1d584990c2616bc99883d70cba528ca52c0a10b5e216c72654a38b5e527e178949ea9431174226549f898218049c087970f2a1bac3a48f95201e527617c93a129121e129d0c4230bba4e82a46c3a32871126624c8b9ca9130534172449989322daaa3ed2df0ca1206e182881aa76f17ac28a8513276e112a24dc1cf057512665ca84990756126c9f185f70c622c7c1d184ad0f4e40249da449b8bee16bc1eb933127c6126a726c089145a1f440b7935d089608947c6449b8c622e6c80f85c126f22e44263943928421ee43bf849b1c9a05bca1ec44d0896187c8eb449989324f8e2d38a28a68f108c2234499875651f49a386010b5e0f5c9c086310bee1e5c3ca877b0efe3e542d784990a2250f429a4499a6f22e4498c849927c551f6309865d26624d1a9e0c4c726314d1e31885f7268e12b458f53478c7a4ba49a293c10de611742b185eb089a14cc0889346a87b42ec3e85381a01a185c22e856323e14dfe2d7928ca66317ec958c5af2561445628885812229288617c949687570eac1d0938126622884a2d83af07f24dfc51f8a1d09822804a1e8a3494434cc49c082f128fa2884254934f148217ec32e864b0b5e52241d8547da6624e041d58a1d05e217ec1d0934f0bee197432585a12825516e17885fb0b5e5234325852f0c3e4f24223844d07b205bca3e54138952504a998c3ab26624e02a09c6330f4e40243c787790982474494c814d0bb217442ce87b3042a516a729c4c308d2394a998c5a70c6617dc1d09331292e0be418690eb28261e9c7ca90090ca652667c58b86a82712a45c384a926fe169c1d0944116f54cc69a785a705e217ec31985f70cba192c2d783af07620354016833b067a089c2f682e30bfe0be4a09949926622efaa4cc4c30f65504e2fd865d0c9616bc25984a916294e061d5934f27014e869d0844aa69f1f449a783af28260ec2a46c5eb29194d3e2d78a2d0fa2) (q (ReplayFast.packedGroup 6 0xba4014802d085e4912529c5f32799291e31985f51fd23e623f0d00d1f2e1942369c0f7035a034c20e43c78be24ba20b7c16f0da62a0210cc491073505be1e3816f299616bc10c82f10b0e1f82505d3f30c7905be369816f14ce0bc42fa934e8f4b0fdc1d743c7878e0862395c3f1075d0f1e369816f16261cac2c086d302de0f1c998861f1502299c54f8a97055a17049ba8a4d08e63c2c4f28a430532264a395ca0b078f0f1c369872b14a91d1680484a08e5705bc1e386d314a20f1c3698a530bea05bc3d283c717061b4c395847314ae1e9c3d690090e7a537a395c6d3148d0f1e369816f05e22a041da8a570f4a2e0c3a283b50f4a299c1da8a57078e1cac525474594f2297c52485f508e61d143d64b138cb24cc45408a5914ae1e945898a4d14ce0f1e23983c696271e9453c8a5f14920d1c2008473098640547fe472b874617d421394130e56293a3e3c01928b51b4e10c87c70da64a4a4fbc6350c662c4a369c2190f8e1b4c0b7865926621e942c3858105e251442fb8b830efe1ee44fb90ff0bee508c88a8ae310c22bea88ac4732229508e5b088611681445620085f70c7a1bcc3bf875709c644541a3941f249628744dd85dd093544562618b60a1ff2d6457a94dd16fd27de5978b37162a51c459647c793ee43fc3e34a07874652623e3ca070da617dc10c9115170651440b787a50f4e1ddc3d6874f0efe1ee417887c7029a42a4934cb87102a2dea88ad4cb0b5e27dca664a0b85e250f4a6585af222a282a503c9f70da6281c10c50ff84321834288901f0c8218a4a4b82c30ab940b671a8b6985860b8a580c511142716bc2974a0782de521c5c185f705e2284ca2887c70f5a05345034a1385e216bca6587e1a87a1f84505d4d30a5d281e3a78b5916fe494c5dd49f782de2da43d28b010432160436985f705e249a431994510f5a1d3c4fb8a07166e535c5c34a07a876284a4fbc6330f5a1d3c4fb902d298d27dea1d8a0b13ee0e8c5034b6984324cc4310861f0b0e2c042c086d302de0bc45b4814d21fd2da6a658b68a1ff43fc31d94d1093252bc2d39253098228d43a79422a1ff18cc2fb94a309621eb43a790ff147e531e2589253143943fe2fb82ad205a2b244ed90ff15f540b631984b10f4e1ddc3d6874f205a494c5bd54a38bee48dc507943b96c218cc3d38777205a2d5a91bc4a916812c0691b94510da617dc0b78b59160249a60a682f1298e08640b79268a46f1b4c0b78219266218845ac861f0b0e48da934c2f1051250fc014802d085d48de1568a371582274c57a90ff853211cc7764b01970612c43d6874f177612c49298b7e93f7046c93446d384324ffc5ce8b0113f617dc31886d30efe1bf455c8a29214e270a3e3c60f051200b43e34b97a8422e42369c16f0da52c06a658b0116d30bc42d794c721fe14d25a6c5c11ce52c065a68b01172a17dc5b493e30f5a1d3c0a68b6b173a109c26384a0969b53245804b0d81861362538c77f0f72193a52dc3f707591b4e5a584b7163d0866538816f0f4a08649a58a5714b629dc0b786d314bd296e0b78219161a29a45388a5b15064d2c21391b115312c36538821902de4d2c58682f1269d2c360b787a514c2295c369d2c9236d180e08d9236843329c410c8b850c061b4c58684270bee117c5908b9f164b131c7d64b0d88be2e5a4eaca3905ca0be480785d30576073c4ea46d38c0605bc3d285f7270252a43d6873d084e10f4088874f173653640a68b248c0705bc3d293810bee52a43d6874f169a2d6c9428b08843329c45868602836b06d400886d30431180e0b787a5294650eca72816f0f4a180a9b8c6410a6d180ea5184750bee2e0c3338799200e539ca7485d30c062df42889370a9d32e0c9e954e78bee528c97454e582de2d02a1dcb6902de2cec2fb91b6a3a711f4a0b4b0d94e2474c58651d98cbe1c1c1a951d3a3b205bc3d291d2a6e3186c9b882baa417144429951d3a8a211d421386350bee1eb439e874f087a04448e98b2585e22c928dbc605236d47660b787a50c6a17dc4fd87ad0e9e539421382f124160e8c7d0814d05d208548ec85db05e20a2400c8fe70222536a905d43b164540b681685b90a16482aa72cb9902de1e944fd943b88c64dba586cb0d160205bca7086350bee1e9417894e5074650eaa72c6350bee2d7430084c10f5a1ecc3a794e385f20b948e9c14d21512c360b78b06960305bc5a547a5961a2c021e3c427068e10041e3884f07461cdc3d291d28e5711cc1e3c347080210ec1e3872b0e754dc60e59370a9bb11cca6e5001a0024032a70d4e10b5a169450654e1960a169c4fb54df85e2109ca6f843d029a0444592c2890032536a52bcb2514ae278aa6fd253234229741d18a9aa9bb0d1ca0f54db82ee03a405554d9a4a6468459c83a31779535e2138fa096d318d43198b6896032c0425984a915fd2c0658084ad167517462e8924a95b317ec288920e959b2b342598ad8970718cc5c15137a26e1bcc15d85d70ba646a2929c42724a527eea6b85a50b4e27eaa6bcb1d0b5a289aa6ac5d70575534e28a8513298153465ac85a7141d533e31a8633167d533629785370a2a077aa65c5af0036028472654c989562daaa63c5150511531614c8312a9871094925500b8956402aa2dc029025d1f1e014842f0f8d4ede00f81c9044a035a9c8d39108be) (ReplayFast.packedGroup 6 0x278c2d584a90c6a4b9454d47b58c021ed24c1c4e9291a168c25486350be64a222ddcf5d0a4513a6274860314de05bc3398a75170e11a43e88a2d1c6a055440d86110b76286c5bc81d50a0a15949538fa70a4516ee3008507225616ec91f81d509864db450c45bb8aca26da274c60314ea2e1c30084e91436168c283898289d3180c23489d5096629d40ea85ab170e180c3008ab3201a52143cb87950f3e1e642b886eb0ef63e543a0875b292a0aec14a829b0bba2dfc8ef86010986194c22c931905fa016c2dd868909d1275653a85ab170e180c234936e930744ac4c14905a42251aca604861a5221e523c2d0072305180e301809b14721e14516814d095218d44ea47858c0612a431a834f013628e42f982f110c2199c3d39009120a130450f814d29761e140ea84232895287e2f982f105ca0be49d749058136180c2548635147224140a6809b095218d451c89d58be64fd2482c5f305e20b9456582f92159218631a8a390be62adc550477386ce1162301c09b1709139e2b9941c869f026c0b78bab01362e6c04d8a3d0ee64f34258809b147217cc9c08603069e2e043d3900912c6494a1a7c09b1472180c537938105e2057428387d1042a38d42738861069d139e5168155029a1f4410a84b114ee494c3a687790b322a4c308881a869f07542f984b10f1e1d9c8fe834f068a0d2c3d387770c7a1b7c28392fd0b32464411d85bb01ba025c33f86870e0a1ccc1d284050982139a301c4b10be64e045508b890cce1ce430189048ee7026c51c85f327020bc43b98a41156e287a3b9c09b147217cc9c093cd09621e9c804863d0de61dfc3dc82f10ee62ef454c8b810982494c0a689d48ee70bc404d93cd14722efc43085f3270212c43d387770efe1ee440a878f0ece402431e86df02ba4fa40a6925314ee2ad40ea940f23fa0d2c1a78773042a47cc171477383aa2b148c8823b0afe037404b86810ee54fa604d93cd177e28e49c093e890c312c42f98861148e075453b53e98be612c4178877f0f7247cc1724a398b56168c51c53cd81362d7a81fd03f0b314ece0b78b8ca74f026c5d553998be616ac0ea93e527d244da9bcd09b08054d6607284049ebb1d9c7ae534fa74e27b286dc5a31322436c2b9923e887310e4974c433086a513a96fc09b17354a168fe8437058148fe30a8fa724f547561a6834b15a543b610a859c8e9710a43a584a0957b0be455e50db83aa513204dd3ff0135421ea0c8b4e957b182421484c7210e403a3e0c3a32769026e04d949705f22ae45b58b9d0c12131c3e0900e94df0bc401494be940f2dac2558b4a93ff023c87649f9a6f22e724cfc1d5133d026e9ff809a93af013c86d499fa7fa27a232ac9ed207e195204dc16f0136267ca3a89fd1706275c4fc94ab0bee2a2a4fccb2b17522a3c21484bf0bee3eb24ebcb770986182453785f71579267e0b7809b133e27f45c182f113f227fc50389d6958b07545624a07895217cca5549d7895217cc5c187a72012275c9428a3a93af12a42f98b830f4e402431e86df140e2a6c0ea90a9029a0ba44eb8215158b0a6411d49ff93fa12a44ff85f3170627f4a554ab789522b124ffc5f317062ada4fcc5f305e227e44ff4ac58efe1e9c3dc900929c6194a4fcc4c1095217cc30487b323aa52924cfc16f01362e0c5598b87133e12cc2f989fd0efe1bf48d99496933f27e4a4b82f9133e194c14c92de956f12a446b84bf14e527fe5568ab713fe2b1204dc16f0ce6026a900c4b102363562339d23f0b4e168c517409b813605345c1816f0ce648042618b750c1242a43a787bf14432884807520196ee42a4254874f0f5a17dc54749eba4021392339c673013605344f5949721ff0be47b9c7c10ca52af69f8949694e711ac94449eb956642a43a787bf293d19ce04d85f3029a19cc5c187a7201222c68548b868ce712a45c3409b82de19cc9a7860f0ce64a6c08882f105ca0be41748e35051200b47fc84d1170617e40b78a552482111404d89eb254a19047269205116127ae17282f905120ba40e38e3500323fe45c18abd018606bc458ca73116119ce178828905d2071c339943e8f7b1ef44f6467382de4ba40b784d105e20b9417c929b051200b4014842f088a026c2f985e921fe19cc08882e9042a3fe47b992a50c823934048823f0ca61f044f54f7382de134417882e505f24a6c144802d005210bc222809b0be617a487f867302220ba410a92a50c823934048823f147d19ce2e092bd1ee619ca87fc2f105120ba40e38e35256a2af24f6c5070b3127ae4be89eb13da119c2638e92957b439c2b048b1916252346b28e931da207fc4c9409ba56a026a539c5f714e6130c55e84a916e92af62fb87b30ba63f9a539cabd14662ddc87f89cc81370bc4144802d05ca0ba400f830f013519ce5c18a7326b212a4339537d8b7228d211fc1d526fa08fa920d24105114d3e91f85a7145d4ba62d1923ea4bb18cca185237896248da450c1d1114146c60ea81d31311445631a863316e543fe2548a0aa02b1e3c283925ca0170b04375869c9ffb12a49d9474b8e96116a7ccc3f9255a0eca7cbc40b27312c4e44a85968d2b158c291409b87661a5404d841307a51da61a5941e8e3b1da438e838a8e770e8c1a6884f20161cec0a68779280a0ba253cc34d298527fe21491b093fb27f44ff4a558512))))) (q (q (q (ReplayFast.packedGroup 6 0x15c44fa40518872026c2428021058e0144a1b811128fe16760ea8a3680a3141c16380210c2610e404d8445024e121433985fd0b3a16ec0ea805100d61ff2028c09b088a049c24285fd00a217042c482db1e7a4df451f459da45252f402842c7952e008404d8439090a4ec4309809b088a049c24285fd103201442e0858905b64c5c79e42b1842a16720d8c42b1c99008621c82c7153a008416d8a6f0136067409d81a31c522884178815d1ff20b9414482e91c9239f418681b11c6a48640e982b11d6e1a9c776826d22b50b1e0108439038f078404d82f1273e16d4a4b830f0cae183c31582c30bfa068c0e384db07f626dc32b85eb058e4f1495241c781360bc42808a21081a071a2ffd49701360bc49cf85b5061a0c3c32b860f0c560b0ca1e85fd136e195c2f582c7254a20641a791b90a020fec9e242c788221134851839680430bc404d80210872121c53782c705c916761d0859c858f055409d82e31c6a0b6c1674021813613f4010405185e250f4482402185e210e4010805105d205ac2254051861a0be404d8487147217f4178821505c2089c920946b0bfe2ee45df87bd0b722eca010c4390bfa0bc432585b5013610e424385e90bd628940aa82e1061a29bc09d82f9034641e4278816d05620f4c87589ff07b60b1c5dc809b0872121424383d300420e8422283b505e250f451c86890396285418a86fd0ef6165c4c08f8d00fa01424c0ca7d1302267c549468983c2397c7088e631b3639ec73f8e751cee021402b826b01be0d8c0c18688858f0c3487583a105f228e416382c30ac226045df4a2594de026c17882e91c6a067409d82db05a90b1e5c08ac3058e2ef2510c16b0899285e72f8e830b2a39e22cbc5070b2d28564be8a448acf159c5d949c1895a42b24c1c5710ae626724c0d441176510e621c84c9834a026a21cc4c905e219cc5c18983130210e454b8bbb285e2dfa4c0ca3f0c02260221cc5f31382075489b8605087127062f98a9f0ed229d24c1c98316822d845ac8a0f10a20a545334983970617cc5578ab3159212ac972498193ca287425593d28f234c3c2ed85ba8e772d042568b068e5f0d343c8460383aa26020e3d43d05ca0a2417482c3038e4eda274c2991cdd132639789fd09924e041788b5f0f7613a421493810be6260c39d860293071da459c47738de64e6a397c72f0ee5201e5ad8bbd0ed22e023a2c7450f4d1dce5df9381147217cc1788b5f170a1da6255816e8e5f4ffc3b4872f09562d642558b61155e283c30484c70852201c56d89830ee607444d749838c122882403c09b0cae122c3079497058e18aa397cb7f170e026c5a0872f15662874571834b292e0be440391fd20fa1daa403c1d514e91cbe39785b90f662dea397c65726b6063426d83fb07ee0f6c208848b06c20ed426e88071ef23e0c7b780e50672100c1d287218e421cba403c65709164d6c0c681a309b603541fd82b11e151ece30689828ed3183c178809b0ce61ecc40385f914aa05544e087690be618d40b747698ed22bea4e0c657130b10449ad84db02da0fdc1e949838cae122c44ac5850c4d201e31a82f10be605bc5b047b3813619cc5a0949705f22e0c32b85f3170e182421287b3249612f41a5935b15c51eee3dd84ab095a2c223ddcb43096e2c5a3c8c34b15a9194e1a485752515180e5ad9429166113a653c8b1689930bc404d85b5273d0d3e20a840d01ad05be26389c081370d3c9d9834f013605bc2648ba708d213a42548b7289d305bc04d834f09922e9c3028a89222a19cc9e944c989920d3c0b782f109d218ec2548b770c0211a480687970f2a1dec7ca88150ca62dc417c861128d913a6264834f02de0bc427485a71466285c261860108d2260a274c4c90c6617c496244c982de0d3c9d344a38b2e2254251434f89d22e5428384e9099205bc3398a6f0fa228b410a8e3502aa206c2ff8611069e28545158a25098e16e481f864e869f05bc1a784c90ce6180c27487d11c6a29bc5168155103618442f4821503aa141c4fc85990f0a1df2264c4e909922e52332d2ef0a4513263dd860309d2168c2838a270c0244ac4c287bb0c06289c27494591572180c2d184e902de201c14a829b88e223c214ac4c70852075430085070c6617cc80693bb0f2e1e543cc87630f223e543a0949523fa0adc15c84c92042116414a829b00820bf402d8664944f13a45ce45178a2e3a323ddc4e925bd1dce2d187b90f761d8c3a1927b0ee647f2163c60905f20b0c1638a7f0df60c524e0c4290f5a4ebc3a782f9291212821a7c60309d22a6451381d50b560d3c5cc8601290a15cc4e04a999532141c2d1834f0c0613a454d860122562ad455084ab130a168c31985f303aa199c803876525092a862d1850728ad2a6628385a3069e180c2748aa10c0244ac4d585a30c6617cc8d484ab15312ad689589aa95430d3c30184e91537168c31985f3169e28ac8438667200e1d949cc4a99967628540ea843894ff1d047ca8429098e116c8078a1f826a436250cc4c713a9180e50c92cb0c0528662748a7f0c0613a44f0860521b5180e274809b150513a6301846909d1278e16081110899260e21489e289d3260c274860302de12a431a867326d5278e80689d58f2e1e543a48f95288612824dbc44902d64902273c5070b46139a4c1c60308d213a430185f31306) (ReplayFast.packedGroup 6 0x106a908c487203540ee042826b045640ea8bdc0f322f547f602481e303be47de2d8852ea3e703bc0c481aca3db03cc1c8841f240a10641f883d6a3c314442c08530a33f03c484b47b783124ea237cc0ef03591b1e29e92bb0d8e1be42bd400da33e0d7c006800f0f6d46e614290f31f8119962d385bc8b9f46e42e78664a373520c30b51b1823a12e49c550cb897e478270dc3dd08091a8635084429b27386c1178d92a0bf17c425d9344a0ab0f2c8f650158cae122c3134fa78be64052393c4631f4e472a367c26d20bd0fa64e983a78b4a269a10ec2210135086e0c3808b01ee4152003c59504e20fa41dd821d045a001c00283a70436432c393421d877608b42ca827101ca026433f86cf04391a3602a868c96db05445b6806c92530edc49451a9811a0a1c06b519b8212488a090c03502410c6e192831b0c95460e19a8365086e0d428aed26710cd456e070806ea28f16c494650eb8e160d4a42dc85b25a6018486cc05f21b2436e18f82d6a1b3018402f82d4a10f12cc3bf488585e20b92435c3ed036606ea42dd0d9110a21ac84387d710b63e4c3cf875b23c14366843846910d511662128458a1930da47a850878c1e21fa7f4cfe905b941f6030805f0bce0b52829cd0b0a8634ba81fd21500dd3fe692786149f4f1e5c39b8ea69f3f018402f8f838c220b5a7bcc5b10cda14d27b8c6110ac13d7614592452581135632284d49eaf09c49574f3d814a46222cbc5a30b2d27b62d189ec9e1f168c9504df781ba37da5a2c5b11689389602b8e249e0b015c82941bb8a863e7c0dd4efd86f600e403642378092405a11acefd0c6e08d411b94909dfb1dfc33386fd200e515418b4ef98be650d2746c4e323ee403a154c2a9054e035a741c4ad0ccd01e602380789cf303dc8404e5fa376185a724c117250537c6142922c9b372ee42d28b34974f37c4699813d1c512e06044808f07ad2de62f4810e96ef022c046915c96e7144c2974b718bce0b4a5b6c6a50ced15562aa85ec95a3109c2204acd959a12c425b8ad0969f18442ae4b458a2a076c2984b3b820e05da598c0c126c52c5e017815705c92bde215844a95ab1694a4e4acb811602341744ac395863d02562c0bb018e0aaa561cf530c9a3d5a55bc03f228d2ad6014919a954717c499f4aa18b2a086a54dc33b07592a6686482d4952717ac29a4a89898e130c5b64a7f9a663bb41018eb694f317dc9a54a6f851a07ea52acd271df20da477e4a4f9e1e3ccc3268f369423284467d92d51ca1231e23488c694970b54522c10b0bd928e67b892f91f09289e1b683871a5d28465138a1094570a3c0fd47e18c021f8250dc4c31435289e10481fd1a15289669b8ef104063aea510c0a507a9286e2638b3a942b130c26388e491df12fc4774a119d464b546904a0d832e0b3a4f9cafb08022cda4dbc60f05a1261608385ec92fb046ca4748bd917a3a8c1038d20920b189478b48dd895a4eba464c6050c2d22f6102820f1a15201e2f88463250d1da69aa9318838f1da423081c68ed32a8c23788be8b77509c5a2459d88c616ea0e3c465117905be264802108ba026c339816f058e16740e3943711ba1804482883b12f9071e010845d0b3a05bc0e38bb88b3b008422e816f01360b1c339859d0ed222aa2cec02108ba05bc2ce81c714791da630285ff0ed2260c41d476988da29322ffc46d15f516762ce809b004211740b782c70bfe2be423789008bff026c010845d058e17fc14c88a508de26722ffc6730042117404d86570bfe183ca4b862703aa0be42b18313284a49ea2cec09b004211740b782c7154a11bc46044e783aa49f20b7c673004217cc178816f0ed216743fe84e68ed32e0c5068a3b0ed2286a273cb83100d05be010816f1192118c30284e7135d05be0108673170617cc178816f130a2e1452087691421261604d82f10bf2195c307949714aa0c3c5078985087105be339859d02dd1ff623187fc82df18cc1788b5f170a12ac0b78bbe8b7711c446c459d8ce6008422e809b0cae183ca4b862705f2158c5c189b70b3a17cc17889f30b760754974940e93e7141c53381d50a461dac83e8aae936f0bc404d85f90c1e295432b9497061e261214ac3a107a9014614a846500a126065af8465120125f623689f2920b11b452548dd88da2bda455c46d08e222aa464c46308e222b23c8c4630f211ff623888dc8f2311c446f416f8be605ba344c461149916ee2dd84610ed2293a2ddc461149116765ac846508c2232221cc46508c222aa14ac8e108de2b72028c4611199008604d81a500a200843448673052a141c8d885ba852b014434486730b3a0082028c021087201443448673052a113408887910c022dbc9dd81d5143a12b45004791a96a2cdc2568b86852b008421c80510d12026c1639437052a1ff2344c051004210e454b86890be62a7c53a8f0514b11a2604d82c72762290c30d87a10e06111c2f491b328d90b1e2088447089a10ac163864102e20f62163c50102e23f941e9405180a210e404d84850ce6008434482c7286e16762ce879090770754a4242c78a0e241414a861b0b761e540ea8f95089617a4a3682f9133e180480784c714390a562b882c715c620ec14a8afa920b141c3fe897d0b751ff62b88aa48d13014421c809b090a00849d8861b0f421c0c22585e928da0be418a8a42858f)) (q (ReplayFast.packedGroup 6 0x1ee43bb91df20d60bf426290208e3f0cd46c046e98a760db413880e507be1b9437086e920ca1c7c399920d0b7e4d6420483330672130c1da8d8514b6362a2a6c54d24c1347e68f934d1a8d347e1b183691abd277e2d585a9140906461778190915b22ec4714889911222b448c811b122d22b608b811913bd22264568889023a229a68ec26f0d19345e6188c0f08a630b2683c335241933ee2fd912699ef124463c4cf18bf217f42484ceb997632842a18c4c99cf17e49624b8f81b64942541c5f905b62fca530c5f9273904c60258130938b0edc70d49b18bf217f44d889c508be11a453449c5936217e45418a60936317ec2fc89b114c2118c5c781d3138926c62fd85f90bfa117c23489b0935b26b423189ca942b306450a8c9c989f313c29e853f1945313e627853b18892a0e2318a8299bb426c2024cbfa492491c1324b138bf20b6c5e94a25925e3a0475d81ff1a6d24be4978207040233ea497ce51041a342a0c8cff303220b8a45ec8bd144922ee44e88bb125d2c0e10082071a0d079668b8b1303ca2c0c68b8b1303ca33e25b7c0f300f12c4e68b820b041a08046844b03840a33da194c32909c92b161b783631a9521ee1bc8f6290e703c403e485f9ac20dd47b24847897212ec58148078b8e3b723edc605100d031621284630879001e003880d10e5001e41280c501761fac0d3800702220bc4a5c400790be211c3ed84ad10f6001c2d2847116dd21de242844c90e721cc92a800690df0b6c169481f8ab22652407c3a30b4a2c4c24f47f3845e08b46ed47eb85da2b2a391c5b31f610e9625a90ac8557158c1ba8ede800f001c06380bb11060e943f582ab05664a02155c7fb074a02ec06382ab041a083c02a808f011201fc00a808d004a022c0ef87231cc639ac71b8e691b3239740fd82c905860f9419c837501b614e47078e6506be05ec13a866e8fd71fec30783a50ac6190c31480c501761fac17b81a68fd70234045872305860baa391c0c70176005401282ab03be07921d2c56325250796103820f041a393a003c723004a031c0fd87eb03ca03242b185c51106183c1d287f30cae189c43b84fb000d1fce1d280c9018e17143f9880d8b5e2e023f9c025018e07ec06480bb083a21dc003c0070fe63462003c08d101a023c76180890a7a14ec003480d901a14f429d8e9e901b3b8429f8ea08fe714fc6ab47ef811a022c7f947eb818e02ec2b182b32526220a391c1e50ac61c8c00a80250ac6077c90547e9896e4fb2391c51123ed1ae66ba851f1b0107960f283a5817600540d741e5874a2b140638015011a00940458ff303ca1ae429f8723101a1fbc0fd8cf68e472b1429f8015004a07941d28569018e00940fd87eb0fd2075467b46b9802a0094046808b1fe607943e880c7017621bc40f880f03aa07ec3f982ab25b233da1d2cd1d074a2b1404786b910f61c8c22a8d5c8e471c8c2ca84551ad91c8e0468d1e8d73032406385c6874b34741d2937d0192031c2b1861105964b8a1d2c539158a023c0458cdd19e233ac24e83eb067232fc1d2872320ca1ae41af4cbf811e33ac0448cbf077e339a9c9c0c9018a13629bec08b011a0baa9b6c08d01164dae17682e69a3f115468f4ac5958a220a68ec0c9018a136a562c089018e02ec00a808d004a158c94981e319fe2b14662c2b304b92b160448cc5011a34741178ac50fd2082c6925363891211329adc66d28f54d5e31985a509761dfa9aac63b1cb315cc72c41b183624a8a9a5c5b126ad4cfe28a81db28f54c5e2fd85b1237a029498a8f3d279213e472693bf16e5044e15c811305794c3e25a877ea5bf17ec96f530d869a3c3a977cbe325de32aa957c5f90bfa2a749578b5ea5fb03bc89052ef86de3282974d30d0bb61492972c5390b15457e2d485ce94f7038c0708c66944744042ac49b196aa074c4d849e1a2be19f24c8c99114f607444f049bda8e626f451152df84a2078296ac5db05754b2e2fd85f90b212d1e63b8e2f18e529862fd85fd168e26ac0e98a60a58b0b6c638441b879603b420d508da11a4f62755c5ab1d55200638b81b304da20020f7c1b304da07ba95dc70f0e0d3bf60718efca4bb168c92e492d92ba046c49652af823624028c1c041230528562298451193d23be50a88ef11e9128e25183a30b3617649c944a38b4a0e8c25684a2a54f17f47d852a183a24cba765c33b07653b162fe8a4b85a20b540ca8a4b02753aae0ea85ce920b24147a64ea584463fca056c04b015939660e985ce9be316c42984da387f637c268bcda31a2e34126d1cda3040607fc7384da39cb2082475540079d8a3b2c75280071b454a4615b82bca5170bc4171483b8c0216ac41d51e7809a479a943c42924ed4a162d78536a50702341458e78a4f717a416851cf87da473a933c0db00dd3bc69338e811de207f475d5267a4ce082c1008ea2a4cf398c1028e5085bb0d2416e524f81ee14027b0c5f509721dfa766c657090e189a761cf611d8614ec7664f618a7e14f47b0524b86ca0cd40db83ed03752656927924b13b1262e4e5899503aa262a546c1cf03a22a32927d24f139215944e7524f8ada15cc5d0524b975615a45d946858aea2eaa01ec03d04621a146fb5245930a04a28ccc1c123314906702836f1c01435e86b829e88370fc420d523f86720f941af5219806601b290ac0bf01a6) (ReplayFast.packedGroup 6 0x166058821f1b1e0a3c6bb8059021235cc1428d7b269a054406a8083059a00ac360875120d5087e0a880b1021235cc04182cd058a35ec140821f1afa360c6bb80591d860fb485b91791b0e0cb413090791b11087e05882c51af609fc6bc82811aee06dc06a82cd005641bc10f85950e490b1682282c51c6e360a162d293269a05440848d7301060b346c185430cd1054605880d5018204246b982cd003a008c057817f02fa362c6bf8fdd0af2489c1468d8f197a35ec6bb82031b06473c6cc83612392107c6c340b181620b146bf40b1821235cc07d80b107521aa40a883fb07f2133c6c54151816205440848d7305f21e4c6bb810b004600a45f485c50a7215346c18d8d0b961ab40be82cd0056393c3a8c3e50e4b0ecc6c245cb9d8608141038d7b247632f22e2c5cb0161133e9188d84875302c40a881091ae605f43c98d7700b2020c16680b9224e02c40848d7302fa020c16687931aee01640a880b90046007476183db01ae0ea46c586c305f200a46c3911b01e635ec65e82030b8a14e483086ac87530f8490f4151803a008c76180d922f2035c1fa8d86816304246b9817d05f203ec00e802300523b0c6c78f5d01b245e406b8d8707e60fc46c18d8b1b0a193424e80b10e4a0ea435640b1a2f2361c1f98d8b07e2361424e80b10d521d440a884cf02ba13747f74f5d9eba363a885c5431b053d769498d830f2635dc2a18059021235cc04182cd02fa421482082f9005240c4356d2c11af1155601481fa859b1ab416692c51b1d0b362aa83fb1b06362c9cc86ad17d2042408582cd059635fc7ae924a8aab09a4356802917d2442c0fd85530aa9442e761810b1ae2360c22a84db1b151ca695f8e3505d51ab600e80231aee09e41368d7f1af6489c6bb827b1b1e0fe46c283fb1b1600748858d8704e635e413c8d7f01f60b846b9849d24621ab43948e4b1b01442e13d8d8f1d860fd48854fc3830605fc7e1466583060614332539b8b1626546c64a7d94fa51aa925c2751af145566bf8ee1830235c40be8ee0a1373b0c09d424384fe090a840c20322b541a614290809eaf0b2491042618af232f407c8ec317d235dc7ab81ff1afa35d4917832d049f094c12782609eaf35dc6be8fc504fe35e49258d808afb15f40c28d7f1eae45522bec36f22f20fb402d8277010a1d7433a90692136150c6bb92471aea00dc037857d273311546b8509b810a09dc1f6906900b645e4842904106de1c4c22a8d710afa1ea46bb5069a2f20dbc76185390e2611546b8813b0216426c56c90631ae93f061b19068954309dc5504cbf8a723f046bb828105660abc1798cbf0b62162c16c8d7c9f8314e42a18d8f07f63f0290bd2171af940e6042822b20714df6079807ca6a74104818517981c64c9a121c24322f13b0e0c48ec2a69b0384993c57919794b8e92a80709d8735c47618d82a5b311546c152c584fa3a82949c3ed1b0543961c690e4a503090c1575261835e32f235cc0070d723a8672e8d7e8d7309bc13e8d7b1b1e03e41fa91008afb491c84d8d748af31ae46c1857d0af236246be87758592114c6b846b98d7235c46c187751b1a42546ba8ea11b0e45ec363c4531b111ae63c9857d9aee1dd46c680ef0afa363c3638d7b1fee01f46ba836104021ae2363c7751b1a0814077807d212a0d846ba86b98d721b1a2becd7724c235ec6c187751b1a08142bc8d891b020cd41b8853f04da03bc0d79095006235d435c81b30af915e63ba8d8d22f642546c38d750af2360a930c28501de24a415947758eea360a2bcc5791b0149561c08d80854309ac11582a0a4a339746bb523b80ba03c406b51c986de0dcc6c384ed1b114616042827520d5449e1ef8d82a21709b41398d7b221635e284dc1ff208b35f41648d76a04300e46c04fcf859235c27e1cd711dc345f46b94dff83fa06cc13683f91b0a0f7c7358ee106721dd41af853f1b1934767358d7b01ca082401b806f0cea411c68e8d7704da37fa68ece6b1af60394104803700de19ec37386750e1e0f6c38f85391f62363c1fd83f91b16361404384551ae245f41658d731afe05f468e4fb19af60824072827124920a841158d789eaf0c746be4ee1a64e1c5a76fc2811d974274494c32d1af91dd67198d8908a645c46b8457ba26a362a2bcc3351cd60f7c00385790eea147c6bd80e50af614fc6bb828f1d960fe46c289c5239224a2765c0ef00ba44a406b8d711d870634a044ea1841a082c65e87751af53a7e071806e8af715ec1af47759afa15e414280ef1f8515e66c083351cd6363c2bf853b241a35ec38b8ff70eea1ae42bc8613216a35f2740c0e5081139ae1b18d808f0f386c6bb80e50f0e41943a983ed00b61c7c29c9249247235e4146923b1afe06046b88793859235f238fc71f0f2515eea01857a9ccb0fdc7654e5d858635f2727c08526a538de10281fd040636346ba8cbd1c363f3c6c34e1b9b32425465e4d9981ca09ec101836f239d35b61b48d809abb3e3c4ec42c5858a35f26abc00100164112374c0e507be355c1af90650e62102426e89130dd1355e1998fe48dd335cc0be817b0ccb35fc1658d708aff1ba42bf86651ead15fe2bf8665841e082c65e90951ae915fe374853b06da09c407283df00b62f9c5f582a10e3e0d7c38b90650eea1d4c398857b0afe46142df866526b210242598ef90f4e))) (q (q (ReplayFast.packedGroup 6 0x44046bb8929080635e415991170506363c6bf915507b5100e76192d722110f6e8c286c10f5107c606a8eca83b30dbc74f4139864635fa03dc07b1aee24a488b910b1b1d04de0ff81b3006e3a7c0ec86bb0cf501ee29c80031b1a0a04923924900f6361c8b782af05e609942d8858d27360e3480d407b8a72000c6c692491af217046c78d830af232f42be8cbf1b15000e003800300f635dc0f88d830a7602c66c783fb1b1635f422a8fce80f7000c29f8d82800715e465e800300c235dc10387f11afa000c7cf80cd2179000e2bc8cbd0006081c76f8d768007485c6c780070af232f4761807b1aee09ec20180d700060a0c6bf8137021e35c40c09293016104de2bc9255197901ee90b8d8f000e3b0c88083db1b06133c6c383f107e61ae46c28d8b0af232f419c807b0e2a1bd40438375050219943898137059604e484e44cf8af232f41ba8d8104c200e438c867d1d3d07160e281fa880709ec2bc8cbd07b6100c6c1845786ea1982201c10f026d0c0613f928085ff09b41ef836d0a7e3a0439890650d82452a166d0c71b1509861ef836321bd00366c18d77001a35d41668d8f1b324c9a006c26d00b645e41ed80c31c36363c1fc83fb1b0a362c0438e6b1f860034842875d0a7e410433a8d8d089e3624130917519790b361498dff1a3a32f20f9cd8f07f6362c02d917907b606f40e18d751af209ac332903883e33b0c88941e79b1209c49a68373037235dc71b91ce83731dd46c441519ada19820a7d2171af636341fa8ec30af203dc65e814f040635dc147854f0e8d053e0f38d89269a0fd40a781b91af219d40a88d77051e434a0f3c0f707ea43920dcc579197a0004761845d037201cc09d922083730dfc6c04151a08e40f20a7c0f707ea3b0c046828b250644a46b88d830d8e0e346dd41399afe0c4418041379ae245e46c38ec31b06036409b916b281104de9a689291af5000e65e8003021f000484d4003a69a35ec8bc8d871d8635c46be832d000641e49104003a69a35ec1408d77040e0a146c7853d04fe35e483090470cea1b0c34d80af0272000c971407b86ea483202cc0f920d100060158d8300020f6c3a840018372362c6c180591ae23b0c2298d89000245e422b8d8701aa43e2000cd8300b235c42298d89000235dc0dc8d8b003a008c03d81811afe15e42788403197a363c08791191b0e36646bd922d06464ad2087c0d5226901ee6c180591ae2114c6c481b91b1604dc0878d8f029e0fec86a80591ae20b3407d8f0500ae41ac3609065000235dc6c180230cd207cc2e5800f036636341af8d7500d201ec65e410f826e00046bb81b91b16043c6b98d8300b235c402b82cd003a150c0a8906b0cd241943608e3703e635ec00781b3225a0d7c6ba8d8706de3fdc65e41518372362c01580871fca361209bc02b01aa04dc0438724826f04dc6bd80c1000235dc02c8d7100ae0b3400b906b0d82079c6c7828b02a235e20f3cd83059a150c71b81f0826f00046bb8d8300b235c402b82cd050a09fc6c78d790a8602140f390308003000402c8d7101aa06e46c58d8308a644d46c44001899e06e46c5810f1ae6360c02c8d71059a00a42298d89000204dc2bc8cbd09e2244c6c282ff0f5d000699380591ae2133c0dc8d8b08ae0b3407d800120a20604750440387f644d2000cd8306de06e46c5802b1d86021c0008d8500da0fdc1d6867d09a60ed439984dd0805133e0dc8d8b003a008c88c8d8688af00740118ec301b245e406b83f31b0d0bfe29c81fa829f00ac0a741b980b24b646b8414f810e36141fc83b2821f008c0878d7b03720074761845701ae360c0a783df243d053e04182ff1aee01646b8817b021e35ec9a6814f0a7220246ba8d83059a19a42298203040a362465e807b1b19043e0878d8f003a008c7618285220e115e0878d8f00b235c46c183fb2811053e6bd814f1afe043c6c780591ae2360c22a83a9a292362a0a7c1b9269a053c6c1801d00463b0c26741b9a69a043c6c78d8300560354148828b1afe35e43a885c4821f043c06a8d8300b235c4761845508a606e46c58d8922f243e46c341b99b060fb402c8d7102f60b3404180570d261c64842904105fe35dc2a180fb1e0a19a40f98e37001e06cc6bd835f1aea0d840348fc71979043e6c183ed05fe35dc2a18059029a35c40bd808300ae0b3407d801d00463b0c5f38beb021e108c1d490850d263c1433490410e32115422b8e3703e6362c6bd800f036606e488d835f0d92361c034836d04250ea66c180591ae200740118ec301b245e406b8d8707e6502217fc02905fe0ea49a68e311af50ea61d4854d050e0a346bc85c51afd153617f85548753360c00e80231d860fb41ef8d8f1b0e0a3c73c42ff9cba01640a68b7905fe45e49a68d871af60a04850916e85ff35fc1d48d8d0a9e363c6c183ed029f360c02c8d71010605ec07d82cd08a6362422a8d8b00ae421437b90b70d4a0bfc2a6814e8b8b360c02c8d71010605ec07d82cd08a6362422a8d8b00ae421437b90b70d4a4534886854d82ba0c4489d44cf87b60f7c90f80d6875301640a68563075235c46c18ec308aa43dc6c543a996f2155c2f5810e858b10b4225426180de001600281ec843f1fe434640b1840e355c33440599b0602c410f8d8f051e35dc02c828b1af2005c06082851af6054681e820324c1) (ReplayFast.packedGroup 6 0x5da364d12322860b8a363c52f0a263932361c10502b51aee08286b9830e056a356c0e9009602a2352c1d30ae649f234dc4c113d5127e2728755093d19be25484c1247a1282334d4b31629159e5448b9e8007000c2b385710ad62e822b3c567175514960e985250581199668383ed0cdd0cf619e83b08cc3168c7d345cb8b963b4c74d81ff1add172e5818d19041a396a2e2ca2d0fa20c14084924905ad15fe28885830a65149640e85248afb01a469b457b9c6a3e0a2bcc2eb1baa0b8a2aac02b003604a22a6c54d0232046c495454d92b6045c53344cf899e254408b8a5e899f046408d892488af023c1fb922a800b00146d48d9d0456369a201c979022e2a721edc41107b10ea67138def027a34c219ccb150b522dd2166c4c316cd0a965b584c3170d0a86225849084e72e9c1398dd302863392139c141027e3342127c5e905a5090e6b28d690c9a34fa0f9cd1f06f635420f6c60f03cf45f416941b98b6214d20dbc4291431054617482e3029a2af20a7c19909b104e62d9809a821f0f441eb80b581da029a03dc2f1204d01ce2d98a20801b179c168400b87c206143ae4005800a3b541178e70800b08c41168e6080072bb49148af88003000407a8d7b000609bc6bf826d24a1000e001912700f5000e0028d771cba000a002c00d000215e465e921f001619d4002400b800615e465e810f1ae2003400080d900aa411c005875d02f640f46b982e11af1002e00581ec801b00042bc8cbd040601ca001cd7f001a35dc0018d80816313c448940038002000c039c0f51af5000e00180871b0a02146bc8001243e01cc38780b1249101ce2bc8cbd06f600040618be90cea1cb48c98d8d2492152c30885ed26b20ed454d4003821e35c40c0800101b203042bc8cbd00aa1d74835867520ca01ec0398d7b1b02000c1048d75247202c66c1853904c101ee90f800080e703d4000400d821e35c46bf8181000203642bc8cbd243e03d46bd82031b0200e4001837b0d1a19d4005904703d900060008d82800b3604001c03906f63a7a000c0011d86000c05a800c800700146c38579197a000c9a680731aee09b4101807b02a1003609d800c80f7150c29f814f1b1d00360028d87000601cc6bb826d0af232f4101934d1d86003429c807b1b1e053c1fa845707d6090a03dc579197a000c0398d771ae200146c3826d04064d348e7836106e611546c48d8b09da3f22006c00300e635dc1368579197a080c9a6800d1b1e150c1f688750cd100360028d87000601cc6bb826d0af232f4101814f0a7e1ec46c290491af2418482386750271001600180731aee09b42bc8cbd04064d347618d99001a0dbc1ef8d8f0cc214e403d8d79011a0a2c06b805f1ae202c43e1805520d61a343608004816306040db8d7e80f701cc6bb8579197a000c101826d07be4d341b786610a7236646c7800d000201ec6bf8291016206dc6b8916d011635cc0bf82cc836f060c1d440b180e635dc0db808507be15e465e800304da080c9a68055209501ee0398d77036e02141ef8579197a000c1368203269a0154770904a80e7000c9a68579197a015403d8269051e0a1c1468d8f1af235fc04280731b0e0f8c6c1836f03e235d43c380b10a7216fc2de864d0b2a362c6c286e91f823602058c00300f60a3c6c780731b0e360c2bf8d8d016235f481981b88163360c2bc8d7d00f601cc06a8397059235c422a857a80e701ec1478d8f000615e465e80b100e6083c6c68d7d071a079c6c1407384d20a1c6bc828d1afe0d8406a934d0af232f476181f3049e19d43708073054a35f418890791ead093e042934d0af232f402a8ec30eba0614121cd8b09ea135a0f9c28f2526363a0f8c037041201bc33d81bb8dce0a82058c003016236342bc8cbd041e36041c0899c8273464c6c040b19b0615e465e807b051e363c0018d7d1c32079a03dc06100064d342bc8cbd00aa3b0c0588d8720ae36140438d8300f60f9419c820f0412053c6ba8d7d1b1e48e416182c904e214e46bf8d71030241ac8328d6d06bd01ee0588d8700c23b0c09c8d8b07e646a406b8d79000e053c03d41398162361c0018579197a04e41ba8373029e36246c7866504e24d342bc8cbd00aa46743708ec304e241ec83c413987ca021c0588d8700c2000c9a68579197a04e40a78d8f04e21994389868d0a7200dc91c8d748273000c2bc8cbd1d86001c06b83f51b1e14ec1388fc30f6102c603080031d8604e46c6800701ae360c2bf80b08273000c2bc8cbd1d86360c1ef81390a72153c6c78271037607c41048d751afa1e1c16182c90b7e35fc6b8864d0302362c3d78d8507ee27fa0f8c579197a40840ec41bb8af232f433a870f0e3d04e66c18003052615e465e8ec3247235d401b820903b219ec3738fb103f607cc3a34003800635ea03dcd8f0b2a1fd2001c929099e360c2bc8cbd1b020da46c1800300f6360419a814f1b1e04e403d8579197a3b0c5f481ff055a093c6ba413987da06ec43581b71aea090c6bc407b83e2360c03d8ec31b0e0f6c6c282731af2023488491011aee100c02f8d710af232f42a687af04f204e22a6c181027109ce13982150fa109ce1ed8d851b06361c13984cfa12e35da139c07b0af232f4877871120de06dc13987af222e363c8aa8aa10506433a1edcd831b0e0f7c2bc8cbd22f207c402a8ec3011e)) (q (ReplayFast.packedGroup 6 0x209c41c909f1c2a014c3fb805d0196340c82092d71a51032e06587f704064b5c70740cb80a61fdc06680611cae42748208ea880a71f5c3fb80cd1c2a42740298e0f0406082441a4053819a1fdc70a909d00c2017c02e805319c633840fe8cde80a703343fb80cb1c2a373c84e80bd034e05c40b5815d10b61f5c414806100ba014c6e88d091a1e33cc6608835053a0a5c041817b226219fc3ae83df1a2a13d46884dd1819a1fdc84e805d1ba207f42298d249ba3385402e845319fd373e3eb87f7019a017c02e8dd11b9e427470681fd25d9373e0a1814103fe373a706c05f00ba383270ac01f297a004c0f18839104e161c16d4e0f8fae1fdc0308e0f028239bc0ff8ea89c1f018402f8e0f03fe385241cc82700d620e402e82db207a0e6a825c2f91cc13456030805d1a2a0fac68750498b624a9a822c5fb0b623efa820c06100ba08240fe8d129fd3162c0f24e838c6a3a0a576c46915d9388617b80a50b66099a6f9c2f70b624e7a43fc4551c41214e2d485051fd1209e3eb92e11052017c02e801d0026214c218812f04e64b4c278887f104e046c6e9cdd31bda11546f9487f80be01841678f9305f246ea429d2e110fe20a442980cb017a017ca5e81ad090a018465f844690a7018402f805d003a004c097885304e6180422e900d0f421c0c8d982cea07b122c42d503983c62842819c06100ba2842287c50d0a1d40961048d129deb11c48e5418f8212063c40d4ac5958a358c8648f66958b3bd45628d548fab16bc3ea4d6f9ade0af42eb85dd23c93dde2c384891eee189a810c63b26713ffe2f484891ffd26f678791eb0b2d26464de899094db022c9a4499fa91a267c53650178d0a31fa4c1c4c71b151a16342898315de15dc4e4468595f21a144ec487b86ce21ea7b6cf551eda0d8c7c05005878600fc1b1833504c24aec1a94d978102021c6cb4a9b87ee2a6a7fcc46316c13f7651f8299159116fe1f182710b7d3f3e17782e29f930a6451e4fc39f1a112a7e0c3351ae53c064b684c312f5114622984511e0135ce02d83ed20cd154e02481af018248e40de8d730a9e154c8fe4d73809206bc0609239037a2a140f1494d8b660f6a49fc93f129a3d7c6b94fb192ea16944a5440987c610227d3c04903c53e8e8b780d515d13e7e0c685009ec7401429a4f5d809a078a7abc4b3288d3d167c78f059736117c5af4ee1971a130c5d64edf8bee12e408e8d589dab27e45ca4ed39b32252c58fc4b5163d2a162c18edc93d30fe41d6441f817e034c20f499f898e2a124cbc99f132e07440e989e89d97153444c811d116d3b0e1f193668fe71fcc0004ea1855a3baa574c0f9083d23364638ae908d62332435c86b177d1ad6a3b84b50d693a7e05285b31c993a0621681289cd7111c2f5947a9cc3181c260900e9cbb17cc92e4e5b88fe51a2239c47708e62232727cdf720b2413a71bc5f1270538c618b90b30dfa174c96d4e1b8b064b7270ccb590b4a2c1a6ffce7d1dda07f475b4dd58a2206e26ddc5070a4929ae0fc82d691b30c5484990889177169452c48ad917622b44af811714d522ce0c48d9c899f133c46c811d116536a61b0806e9b4f12bc0b186b30d5e401c80493089b3b493c0d3492d862a1bf437f86eb0f32470a45cc4b9023a51e4461489b913624b408c811714d1226e470889b023a22e2201c4031201366625984bb12d9363e7ca923297132eec2d18bac84f323e42d188fc84eb09e413a8e9c95132a245c448098c0e202217fc20505fd363630493fa958b0db45624d8b895a4a1a6c4c18d22d5361e1f193589b0b16bc1ec416f8a3a05ba010c51d00410b1e24282c69b07080c91a4d8187ca4c426bfc18920f135f604491049af7036c90c4d798066499a6bbc3f120a92ede3098bb68d5b05c43564d75871e2dba35dc16b0d7508de02e82369ae717d48db4b1785e22c5a3dec5a30f7919562d186549ae317dc89b4a478b52291a6b7c5f527ad35b630293f89aaf16ac8c8423f8b5608fa476c46911d901463f880509a3f168c9a74d1d8956494a572c4b927c12b8657284c315c129de2f885f714ed346602790169a0f013c9dc921a99a30a2c8d64cbf8bd20b52348c1850d2107ce0f98d1f06e64d0a0f9c1f3197e0dfc1bb8d4e997f3d141c28d4083e707cc7a34cbda60a3c7a5f5c4870cae14025f4c127024a145a5f3c5af08220f425d3c39126291086240842120492de62618e8c96cf1c8c04d450f8a0a143c8ec4b038a3a162a576d08b07911c7616e83490e392af692482e295434474a1290a6839307dc0e44a21890e042e09d810302161122430c8610c292866288947a93ff04647fc49eb8be24d12498c5b3237924a62fd92f2818b12e408c918b018907ce0f98f628a471d8c39b85230c7649ba461c11d0972058a435cbb30b722ee240ec3f5083d202628585b90a8d1fe604984bb1f4609023fac1cf03a22a2a3f8c46d08e2118c46147c381ea06b23d8d3f723fd1ea616982d5051a0712317c4870c5d1e4e2fa91cc8f0f17c4847477583a60522202c3df080905262fb878f0c7a1d9c37981488ea316ac0ea87630dd6052696a852280af015c02a81488e8f17dc900466580b61992392c46907911c7e8ea8adb06922c1a38ac117023624c21ddcd450776350a389c0c122b11bd632d92a8824303fc09046e987ce4872370c04f009a) (q (ReplayFast.packedGroup 6 0x17a485f82d69c1f03140038563009e1f4418290b923ee179c7c68af095ab201c18e861305b649243e8431d832a03142b188070ad6086418e8e0f1f2e15b45c88baf165a2ed456a8a909f2f201c7cb8f9d24f6112a7cbc8071f3a43041674e0f8ac606f47cb81fa863b284c00687d4832b03142b188070ad6086430985330bd6179c225800d05b6065418e90c4832b383c1cc400d8bce17ac2fd87a9020604ec0688195001919c64e18993114a19c44d74219900e15ac309856304313e7617c87e09f2f35c41cc4f8d82060b5a18ec2f9063a07943f0c9db22061f8270ec1fb0502097a688c56d11f62a445ab8d111721383e94285330a2a07ec6b8c0c101aa10722b5c56b133a15b4579456b8aee15ac4e74807818a158c30885110a6635c470e88070ac60e626b8c049035e40ac8c38558900f0314288856323ee184c24a80c50a2218442b1880729161574566d07f0899201e06285110ac61fe40e5852f1426201c4638a950b4235c23fcd48b01890c862fd80070ff10c6618c8320900f2b342bb8e0f135d07e628886110aba07e44034e1d8ac6031476e8e1d26fe3bd607b841c9dbb0fd476e4e798a22158c2974e1d8ac62c0420c4e11802e38747084ce5820604146724e1d8ac62dcc2fd80070a5e17ac2f387f89c2b0dd41b68cd69357118c23489aa801b14540fd800c96932cfc2d28afe93572d242b689aa9c23158c29b49d1896e51924a3c4b7128d15ce2d283a327cd15962b28572838b093c0e24573939a15b45d145658aca15cc4e84e0f896212dc4d04e0d895a25422bdc305013615ea586c0bf1619377e83291848af728b43e8938d0af5154e2a983989ba70c3418780d69ba30ec46e7c0a31c992f1e2f58bc70891368e215844697d30b44394c1e70e51258e12f8f5d04c5236e30084a9098240023fccbe908951c9625c91d28793066406b40c58c26265406286130d0a1c949018573114a11c41e489af090a22947c986110ac626ec4ed87951f2a4f042db92eb0aad0f26212811b0c0a0f243cb8737087e147c9dd47b5860a4e3c5164725818a15cc274c9c3114a11a47c9879f0eb6432c4dd429b88d20a6a250c5ad0ff103165d680c50f6a23e44b88b75095e10a42638ef50f2e1d244b184a0818b1ed439286130d0a25c447c8bad018a2d4c238848516ea12bc55d89c9239606dc1778a2f055a07843fa84e890df11c423188da8f6b184c4ca8725034a184c5d686050c2223e42388f930f2a1d045ba8429098e1ed422d82f9026a21ba68cc4c70852118c25589d507911c963928b8c9a2b45f416b472588d21c943cf875b21962dd2688c4b1282d2b3e9f592be86170c2c06b4937959e24dc49c4d0995ea141c895899c93ff11f44ff4d07898e2b82679c4b713d51f5e3eb8aee8383098c0e08f5c99cb1ca416b44a58b56282a0b2c165094933262d09026959f12bc25d8ace926f12b449b45498a9e15247624cc78186034c0d3405380a633241db83c3198d338e70e8e11041233921ddc2f707753386897825e99bf45f43db4cc38bd61582338d2ab0ce21c92660c6050f0d004e0098fc294db004c5364be9802634625e3c01317d12cee0098d0688af004c22b45178026145a58bc01320ad0166009805895e3004c8e24add80264ee2522c01325050aa600982a8937b004c73c485b8026368a1a7c013069d20e60098f96906b004c94e482980264422413c0132459208600990e89023004c88c40d78026035a3fbc0131f3900be009802e8fbf004c7c647dda66e45923ebc5ab13e91f2e498816e8437004c05293151e7a086c0bb47c58b462bd2397c2f7014a3cf40bb83a129350eee2d980a504c90a761d189bc84a72b743978af0826318cc57a412f84460294097833b231104be00982f1162e00bc1708b3a820f061c0b581a6819f004c04493b9026103360b880bd825204b40838446815303d499e406b81f24402030ca450275014e1dd8cc28027004c02982d900c21f5c14e885a80c301ac42d8013090e40f409787ca80bf0cd41a8405d9e423adc2a18f3680271fdc00994bc803f169493c401d83fa2f32009c85b0152017400981110f8a06940294013819a02f41578053034a007c00981df003a1f7409487df039e209a02ec053019e018402f805d1fe2178486d405d80a6033c19680530cb6094c2d8806100ba07942c5861121b2014a129c05305e6004c00f919525e9033e029865b00c20174009801f04a62044179864b0b62033c81c4811819a02f4030805d0026007c15781df1421094e030805f0bc20b52067d07d019e0334030805d04a6171c5128f710b1502a63eb88111052014c41a8839002600740ae8129104202a419688269043045c41040a98026014c00e815d025202f4030805d198202a42d98ff1178e07fc6014cc180a6018402f805d19821f4418282471f063fa2660c05305e6018402f8ff104ce1784858483980a620be2fd882e905320a441ac811003e004c8ca805303c620be2d88ff0905340cc030805300be0c8c1674811819a02f4157815d003a004c00f81df0252204441387c590ee1f12408c821039e2042413c06100ba375c66582031bb520666ef8ccf03fe376a14ec0530026017c02e8273003a0a72097c82f00a602f402f805d003a004c097881910b609cc08d81a5227a374a14ec1a50251032e2328ea680a7) (ReplayFast.packedGroup 6 0x34fe69f83691e852df61a68b5e859b0b3425f8b7c95130b345c945678b562eaa1c1c567097e2a221bed0251cae0e241be83831a8933361bd836f1ded332e66581fd1999409672b902506fe0ddc6b150259a960e147a84f818b4627227aac5110019395e72b8f5506f20dec6b34f559abe0e047c04ee583fe09ea69bcd371e6936f68be82ce91e723cc47848cd9b7a342a463c8c711993b1e8428af491e7100446a48c7918e23ca754ceb70282385a36ac6d520d1343668783651a1914fe754853d0a7e3c9a754ceb10a763af26deceb106de3ad26a4cd491b7a354a72bcf551e9a0e1c6a34d439a864bc468182031cdd350e75490251cad344e6a18d129a9b3b9c77283691a41350e76083691d8d341e87081a895c3341c57084bf15d52b1669183631a490aae1558ac49a37346c6a685951a8541ee22e837f06e646341048e849a6f4c8469b4807900e41f265eccbd20f64c7469848f388ce11bc479508f8b5e409a846c41903e541f669b8f3106de3c92152d07d054941a68348f18a11718249b050878b6633b2842d37b15f541fe2008b34854b2e7426382a4a0fb12fc152507ba5f64c1a837d2f71e5d41a669983691e41419e3668212a0b31b2c1095057968212bc4ad446988d21cea3e7c47108da1f3a076d35b101a16bc57b8e4d009a004c99f80a7018603b41d99002936b142c2dc9421089e1512492c9b5124a12ac49149b5897212bc52f490f921e12ac4864911922212bc4da45178a2e483a49fc93f1ef14156046808924b541462ec84409dbb0d1c0984b65a6b64cfc49fc1dd00251cbe93981110e5d165e2838edd265d09de31d893e836b477c2cb91a304ee06d24b4cb65095e25a2827c46d15a541062d389e4a07f1e5c2f8892b26ae296281ec92b095e29d281cc6330a0e4d1c2ef49438c66250a819c5af13734cb4942488d88da22324d2c9a51d0626e2800d4c5146d3f0e08b8fc305813fa69f987a09f8708240a54faf9c4202a41dd48bf871a164238ad3690e2a22fa7cec127024a2bc27cbd35b28f6049c092880d15e13b2e2d389f08a9b3b2c2a688de96df2dbc7c6c3691a6d3d7e2d288d49eaf1c4c4104edd83960ac2761d2c105d5250e2d3930e92831f7c11192c282b3250c4a0402380460562204c0e50811362607b8d889cf3144c5094d978106365a712c4b1237d38762fb908c846b17dc11a4e0f8c66495a0f6c2d903d9383602a903e893f12a424f469b89521a6a523c2711d85203e06f8e248d8f16bc36346618c661982090c14302411b3e256880e894712b4251427b84f6473a290c2030d9d142625b8a4685630eec1588f3c86830d0428485209b673c7479283631e6114c62d78530998717a46614d4f8036373a58dd475163527fe2ea8633299e25dc4ff88fe92c312a425a8960963b118ca67496ba56625ac25d8b1c9a8320a41714aff842a3fca43cc6410c86097a234c4ab08d10ad643c91df10e1094612882b48fc34c7c5ac47db8fc212ec3ed49a18b4a2dfa4a3c5af23e124fe7af893f097612bc57f49438952250a423c9a1108e251a4a4cd4112b212dc4a44d41897212ec582493f8c723d7c706893e9a2312ec4b84ba988e222da587cf5f160e12ec4ad4ad5809e1132094c1290025056617782e305ca08840ac80d6859b131c1664acd884e49da4d0c84712ad257e4d0895f096e253a4d0c4b909762c2a485cf57134212d4485469187de1a4254ac5a7175125ae959896a944f1ddc40a49d18c264e424d5c4711195266e2d99026929725144a584ad12c9251625d84af162922ee076826285570aac93a8d4106f2353a403ca271a620dd478f47f99e420dd469947e192c212b44a247db895e2c3a338caf50b4e27d2336c5d50875186617b89288aef492470e456d91762a5a2b5cbaf0b4a2cb2297d285166d11f632d8fae843323f42d388ae832b18cc5dd40c58ac6065410c80c50ad60c8643b848521460e6a062c0c50432065423e85b10ac60c8443b920b20fe14ba190c0c5043211f42d885af0c2217c42b1948b0c3207e481792fd156a117476e8321084615b42bb8afb15c62bd45928ad28adb26744ed89bb24ea15b230cc5b10a22158ca458acd169d15b62638db288d312dc58a4219843215b42348b57176a18042b68a9111f618645bd4469818a11f42d085af08d2299c54f92c914b2118c30089d088d317c433688df1f261e64234466d8ff2072c23186052776046c48188d50c621f6a23ece79018911a65838e191d062d0210cc0c50ac608644c989af114a11f408d89d3176e4eec0e59285074e19b423442198cda0862297c611259d086610c80c50a5e16849bf84688a5f03149468219914a19c454a80c50a22158c2978a13043119c623e8483133508662d082188cdb118c4d74469932608664d389db135e12dc9b74195900e08642b68b9108d20864403856d176a18045c880c5032a17c42b1900d0f2e42545d78633250a14dc59685a1210d086645284710fc2184c0ca821905b619c48158e0f0cd91f860ca86712056086445284711f2d19c606285630432065429985eb063b428c2254219900e26ac6888670832b201c2b5819508ba158c1cd4195900e031410c86130ac6065418e82db176e403456a8e0f0faa19b42b68b91165a2dec5da82ed096606da336c0c50ac6201c3f082f90cda14bc2d8844b156a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15244fe81a516361e1a2a4c00d018a180431889fd0fb61e1a0fbc90b130d063e4f58e59124104de72c89eb122e12ec4ee409385f22212006c00d1baa00342bf800d031e04dc06294510a92117430982db0c22144456c8ec50f9e17fc0fb87df0c021134093804b012515260068611026e184c0c782db0a223b1439482f915b210ac1d88e3503ee031430d87a10e061e64a2885f1241614d42a48649051205342e8881b0ad6285c0e790d48ad751442b590011349206e30d87970e92434c51b45d18be2295a09bc00d0afe03143f88469026d10ee25b8479068e174209bd4511036186c3cb8737217a10ea006c847001a184c0c781370cba1862446c1cf1cc5211e09b809b001915ae5538e83156104de006818f0c2604dc2b5887724fe0b6c2f485eb1d8a06e429a8e350c9205ac174456b831e04dc006856b198a433a2b5c0c5176e185c3ce87710f3217c42b545779a2a0b922b5d451108e257c7418ae316f64d845bf41378f2204da0fac1f50aed04de2b58361001a063c06285fb0a3a184c1788937045216c48de81b90bce145416d8577111a3d548be8177208a13f488f81368ad71fc40c780c50c26124c2b5495f966e2cbc5699361165924de5c1945108d21e22423cb87166e4374741456b8b1e056616d8f34801b211c06285f10ad624dc5db86170f2e00345c187871b320562006c45d031e184c2d085350bd6112416d800c926f15ac42380c5176e24dc5c1894992961e1a49bc5a1126e2a4c93f4937a09e16942368af48ad7211c062861b0f2e15ac4a48937031e184c2d094510a6a0b6c7aa8f78929315ac062861b0f3e1d6c5db894912be18cc85c495f92d62e0ca3249498b4a43247d8946f172924de7698b328ad70314423856b24fe17ac5db8b8303725144874456b926e2cdc2b5894b078d15ae49b856b165e142c2dc8d6d15a524de062861b0f2e17c449b8bbb26ae25ea49bcbb70c26031430d879d0ee225241e384bb12ea24dc9b08972929316849d2415993ee0562446c2db0d75024e30982db209e2234455809309762fd43c3466d89b2053c50645d18be219b43cb86150b9a1742336c7370cd9211e0628bb70c2e1e5c3ce87950ee23e544ff8b1d1c322a8c4a48847136a257a58ec46313ff03144ff863b1ec52a8e2f88b1d0efd206e3c485cd0c2a1e5c8d78b331dba533a2becce91a1e33fa0c7c18f0afe15f23d4c5eb1f3a112a2bec7a90afa1f4451681552492055c0dc85e710351ea6264857d860a15f235dc5eb0f5115f60c7857d0afe0bb4551857f05da28b45b4917d05ae17a435d844a92a71f44516924921c915f62be8f8f0afa03144a989fe95471f449248b2a92a7254c70c856d2362505c44c49ff93fe1734870457d831e15f43c8818f154615f693f85e90afe15f286fc11d1f612a8e417818f0afe2edca2880c513ff2c3c8708aa313fd15f651685c5033e056a0c7c9ab0c26437c0c7809b034a063e2be85110372063a7b1ce190ada43148e98898930b26147b1418f831e15f2874c94b235d43969c682cea1c32c3c3c450b7892a3e0e226812715b9063e30883050fa228b471a818f1f0515f630990df28a242dc06286132572163c4a58aa312062bec2be89daa16f184c85b8649274942de3098305145a2da48be82d70bce42da86fc5b127492236238888ca1bb16b451f50dba9622e521f4d0d907d21e1a86cc9c30966269a86ac9bb1d06269a869ca0124c6287252bca5714ea3a0c52c50cf83723e747bc484f970e213c5b050c98b4a2eea862c11d253e4c2c30a50bd8baa1e2285cced30f112c7e078826693ef27dc58f877e966717c43bf8aa30c662cca4d5c46d135504de73e8eb71e5a04dc699443b887653845518b608cdb19b43bf41f5a49207d46704b69a4922da285bc58f0a653be623c884e930f180431890890f0e1e5c4c38ef90b5225fa4d1c46b28dd261e4c385ad13453f267e489d890c3181443050b190720f62850d32317293e067c089d2998b023404480bb018e331284fd11f1fee098a84dcd7122dd343e6748d0f03fa34927e4cfc9158d425e0c8815a8dc31b84a6d4251809a0942666cccd1391424e1a181b4a10b16a45834853869a214a666c5a9134d2b164c485ad134d243e48784af097226a24b4c8af0b5a23524b0c96112d1295652a8ccd158941f65dc85a3175536ce95683d696df3c9478e8b6f1b652cf614993da96532cf428042539652094a834c5f321b92df65be8b349bb316b459a48f391e6232a6dece4d009602d405383d101864e5a0ecc03703b134fe3f98dd8965736f417249df93be2caa59ed1251a7d2c4659e84ab096e2c4282bc5050a8d409682b84b909562592351c6a302a5281e91b8a069edb16a431e4b2b965616b45194f41a482336a361c2e9279e1b0a79fc0d1044e4f3a4c0c7911301159e2b38a3c9a7f3e7c0d34d3d87220f6269dcd3b1a7a34fa69dcf3f1a760dcc7a04d3d86fe0d9469e4f51a78e0f5a458c8b117393d3695a91349e972d847a3d37716b12a265aa8baa94e3030406185c890f718c453842cd859a2a2242fc85f070e4be46a9436d86da514c8128f5106d63d2a1b6cf6d10f63d341b68f46a04b0ddc1b28f6693f327e45cc4b558b522cd2594d02516aa0d1c1a58b28a04b0d241a58b088acb15945df4f438cae18aa72bc8d50b5223e26a2c5f32795) (ReplayFast.packedGroup 6 0x14640e789f51be61704763812d1be92d1625b84b915a64ac449d47e9963a0b6616c8b4501363e747c985811196183c52681310cae3b349cf86e315b616843f48ad2968b0b647c98511287e16044658a4d15f620f45318b451be607743ef8ae712fa2b6a16ccf930a2250fc2c088cb05b22a94526883d1276045c7408a63168a072c0ee87df15b6409428c4e81933a27d47408fa5839e481a7cecf930c92407a7c9c2d9154a232c4ce8a4d1f3a27d414c81cf1f260bc47a8893a9f2729347ce8fa515ce195c57d8af30bee3e4a7d2c2d9154a2bec4ce89f5039e2bcc465860f1d021bf437d86eb1f2a0b0408b893b05e22da4571904b0aed3e7657982d9154a183c57d8f9d15ce0bbc87f8f769f3b29342fb8afb0cae0bbc7c9c6e315a62b8c2b98af49ef31bac39b8f789a132bec3008aef149a1f1468449378b72168c49b4f79857a1774a164f7796d215da41dc0c510753d4608b8f4fa40e0c5a719d2091f4938ae06289ea8a6314c40064cff99fe2aea6d7cdaf1e9e06aa6d7cf510b0a10b40ae844d090e42fc3128e33256a38dc7ec8cbd15c234d46d78f2f1c56458c78d489f913e23e27b1ca1d053226ea740ce8113393d462f48ecd256a17ac2ae90fb0aad3d3e243844c9e9307740ed802e9e87183c16d4f3f88a23bfa77cc05b010e0f948354b0386c62c0a295c52b20c52c0e341870b20ca0cd413083530a722c0a6f8c64107b114f629e8205139d20a63218641055a4294414826494c716046f84a099412501c5314edd9596145a762c0c50c021e1a725d46703c515ce25685729ab3196c37147218bee35621eec3dd0e42392a1eec3dd076e1eaa202c36308091b8612c86e09c4711447844e1f9d8a3b74454445188a2388c2278e1e9dbb0a644574ecb941e0a645574ec585322302740d0a713e9343e83d8d0f06ca348a734c0d521e5399685287c2963f447c58f807c9c6f4ad49c442899e7e056c1444df9998e44ca687cd0f1cd137b63078f429bd70fbc1f68f229bcb41bc69a4dd18c8605dc0c386f89b33190c0f34d8fa2fa490a2e4c3f50b912a4e2f48a929a933ac41f58eb89a2b37bc6f583631bd934462c0862899ff272414c8a2e99d306947a244a18532128266fc51517ea49fa0e4c22303913316244901a94df492453782e299833d3c6a4836f06f63d2228ac5b10a2a076c29a4bf58bd64d2c3ef4bb7a3c6404c9394bb1a4fe163a58ec60f16392de62858e0e94730134a06485f90be28e25b1cecb1581079e0f382e4966717d42fb8a6692a717d42fb8a628eab42a43aa90ca8f6b0c144a986110f691d1e0ea8746963b195c8a24a5383a6294a4d1c8672026268a576c29913c92ac6558904d13112ac60e881d513252a6654c903524720b4c068813a955b3d4420c48a78b5626220e2c60f0bf2071416747f380021fcc1188de4914318c49e8489f9142227c0e988a6954f41c466f451b80c2146c09d41ed860a07b45164aa38aaa2bda367d2ad076115962b286ce918f12544638f88952717ac52548538be612dc42940b5809a02d252ecb39069a2d8a52bcb9b20fe2be2011cdd3004522860ea88a0942f4dd454b4a0da40a4484502c0f307b127fe111928a93ef028c4a649df888e3a0422649dd8c864ea24eac15705d126d62c482aa934b0e5c2c8498da74639324c3c38d262925fe016936492db078409b4837882220dc93f88771cca40dc1e9496ba6aa243a4afc5ab13c9244648884b528c125564aa84a9095e25b24aacb6b096a25924a7c34b1df124de8ff8d8f0ec1073600681cd164e17fe0e6800d1a2217fa485c2db17d117fe48580c50bfe3302485c1cd001a44520dac3a103690fa626383e888830d3422041cd921604dc00689371ed2297472c80c51d562ab44a78a0511ae18147c9847112aa1e5c3cf87a105721d8c358869f0e0607324aacdf9022e235a49bc0c5001a3da4490c94b13d507362e781cd03ae3aac08b895500ae0c5c0a582f901c24afc0a6816101021e34341867900220d04037490b921612b425d8964922f0ae40da490b818a16a45c18cc0920f27ac9638cc091b718149124847818a330240dce370b9a175c6fc451982361f7210dc2f70435072628c81c88fb73ffc7bb45738c6615ca3e7c01b1ba105962578164819f012c067469184fa1a42332c3670cc904be046812e819b012c06647298c122de2267c15d099d07c607081f08d9f3c3c9928bb08ba311e486245499d5626221f4c4290d9d04de06283e9026e15242728e5913b513962d48b3687d304dc0068bac826f174484487970ec6152409b82f3001a3da427287290c0218c43e7850722560fa23e7d0890c022e544e984b32256176415289d516fd139659390890f3e1d6c5c688f91dc212cc24084e48e53269c0e9932f165d17460d285d08bff00347b445d18a9200347b485d10bfe39644d345ff9cb227ac25d89148ba32c9c68886010c623da43c34549953e003430992030a92296454084b309862bb22a4c1a50a9115ae1ff88da8a932a5c81f908883ef164463f418f88e2240a09bc00d0a9204dc0c789df018a3aac72c898c831f2a7c09bc5490ad600340c781370135063e09b80c503ee27f40c74137818a069441d85d112fe27f409b45d1907616a42e8905f120d17462d4883b026d15ae06290890f3217422a4c00d175a03143008631001a)) (q (ReplayFast.packedGroup 6 0x30fc0ba864b0256342c07181711bc205b471c80ff02ba3ac41ef805b079a46ac3708e9d142219ac8ab8eac848f038c1ef89e100dd04ae88f800a8097012c7fa400b80163aba081c0690261031e75b8ea9028643046f0405f835a3e3c7eb8f04801f037c66e8096801702ec005836106f601f4685400b9b42003c02f800b018e455c9b6909c80170f8c68580550786455c005822923021a1c39987ab09ba399419583310452460433f8ead07c630fc0818275048e192a081cead01be02043ae818102fa2b8a005d1571d5a0f8c685805501be020405d800b02ba2adc33f82af21c609a413f875d030205f470b8e39021215e2005d1571d5a0f8c68580550786037c04080bb02061cb415782690eba002c0c0817d1d72385c8cd8e3882071eac26e8d0680bf003c6858da11d46040c385800f1a163a8c6d0805f02070f0c34187310f1a37dc6c38229045a39445778ebc80bf3a8c6858055078600fc04090650cf235e48c98a110412216c6f0804f02063ac46f0833507be0d7c02f83530c1610c4282812b2182148c0b58e170eda38e40bd8a4720ad040e6f0805501f6040c0828e171c7205ec5238eb1066a0f7c1af805f06a6182c28790570a461db242dc13d1c2e3ac419a83530a3a418c85f400f9b420f0c01f8ae7002a005c0248e5115e63aec28f885b1d463bc46fb803d0d06003c875485b9d62401429f885b1d72115485f8e1695e702ec03e83931d6e38bc758469d8d3a052a1f1c3e307c23af442d8eb895cf02ec0d74827a23e3682074c0bb00f903661e19379156d02ee07480ef1a162cf475b80bf15ce2cac05d80c301b203044138ea301de342c5798af9171d2b9e754814315cd2cf606c80c322692bd61cc813081b302fc06080c301ee3ad475c88211b422bd405f80c1018620846d080f51d462be405f80c1018603dc75a88211b4203bc68583e115e6036466e878c965703dc57a8eb483b3342c50881d91ca12bee6c18d7881d303a46d04af9845208c41168e51235a3a7257ac3c31d5d2bce07b8eb51d620d8c7574aef99a23a72573d0711bc12b8e71c917d1c2d2b6e606864a95af40bc55a842e95a7509488e4aa5818a4d0254ac6251dfd2a360cb8fb4931f07841568e70921b183431345cb8b9646e40f248a3921a263c08b88a2930f261c17b85b10bf63efc98a498785524ad479e83b305523cf405285b10056006c73c833b262a408c55681ad130e034495b821a85532a3479e931507e206840cd82a901ae088494b4a8d811e3cf2538c7030d6e0c5c59e81689493088c0b74a318bea35ba4fac839262901ce41c8072857f0afc9ef86f10a4e279e39e90508eab11ac3aa49cb8dd61d24984499d823640848f4498b94e201f24b7c54f051e48e249ccad71492047449c49538b22405a49dc4c3275a36321e4c3f307910e7e2458411073d23662f989528fe71fcc69f48cb8032459a41ec08522a11fa65788a128faf078461a85d98bb2262a3e2c30505da2caa34ac1270fbd17662ec8a8d12de279a2ecc9cb151a28c2284ca9514650a2e819800c83871834a53413183862be40628afb03862be4684828b154a070c57c90890f3204c449d85f10bf6142456985d908fa16847418ae28bb32b9c2848ad305162a940e18af915ea2b8c2d290890f2e1dec3a484c107464d0494c91d105f217640a690ed26d514261458aa503862be42fd8131127616bc37a8ae701364c5c0528e2515b50b46a3d800c8517070c57c90890f2a3e543cb877b0dd604c449d883d05a2142417c888502ae0a2c00694cb0b5e2bc429a467184420d3c98a428b826224ec17c888502ae2b8c17881c315f220f40e5828b1e92293416081111a322bdc56d428b85f204c449d82f105c606fc57a82270ce238d440a828b15e6330c56c45098386236457c42d18386342457c4131949a05740e18af9026207340e582d11196045c4d5947e85b318f4a0d878685a3070c0628af88263070c57c80c502622b6c25c85088263070c57c80c502622bbc0ae80ed02220b640e18af905a2206a16cc13115de05740e18af9107a19c406282d901da4cfc0888bf5088e1174a3f8659839640ca284c7f121890b660e18af90c762b6c08e87f1271504c63e281c315f22bec06281310c021e1c168c4af15c5070e16881c315490b4616c82d115de17e432c85090f9624ea284ca4d0cb20b642fc89311196045c2848ae7096a0b4457785f3026227d43eb940083872bec2848ae703863dca284c50903da2a92284c5091276070c1688aef1196293408b899d062a074c90345098bf20b4457786570f960b661688aef15a616a40e185f315f6237457141c385f20b445778131119629344ce81d303862b6c08d82c10dde1de43f48fcf15ea1f1410a850923463b7c56983a11e7a24ea0e1c1ed154a232c5268b45029a0b44577899d03a6183c2f9813115ea1f1428381c31276045c35a82c115ce1bbc76687670d29070e30781ed154a232c16c8a4d168a45f416b87e91f9e070c57a82ef05a22bbc2f98afb107a2b8c21484c71f5a2b4c4cd86231f051fa630781ed154a232c5268b4522fa0b5c3f4893b05e2517a5a2d2bf110a24ec3f4c1171d010b663078be885a3232c5268afb0fd22b9c0f68aa521fe0b643078d990c1e0b4c1688d112492363a3f4c5f90cae1fa456d8b4502360b643078d11133a) (ReplayFast.packedGroup 6 0x19cc2e7404b80b2025c0508ab103c20ab40538a4315da012a053c059012e3aaa050c5491325025e062805880bf0ab467f888d139101661568fc903c21764025c2db1cc501069f18b94800f12447a28cb0800b001c044808d249a001440b403b9eb237341df8f7c801703041428a2280130164005803b03120104759804b1bc2002405d90bf22fa005c89e81a91c723ae427d8fd1093a23344628891090a133a005c03b00823acc0258de10012057402f8d0b006a016407e917d1c72002c27884fb1d723ad4466817f093a038c5b640599d623adc2278eb900be342c0258c3f012e01645498ded0892014202cceb11d6e0dcc01d81891f6a3ad402c8eae812f3ac475b844f1d72017c00584f5072d017e8b8803b9d6202ec70b805f08aa114c75c8eb7227a057488f8da122f600ea02fcd0b1c2e3ac4757929508aa3ae4229818d1d6e13c402c8fb51d6901660208eb300123bf4071867d0e662712020c05f017601046d0805907e20f2c05740599d6a3ac40048eaf00b2342c77e867d0e6619e407180550082368402f80971c2e42fc8be8189002e38e404180a102fe3ae41fb913481430f7c757808f017641ac13480d707f23af441e82711d3a101475183b501d5025e1ef805f00123abc02c8d0b1dfa19e407180550176115475c84f11226115c71c8269010605ec8354059904e010602f804b1bc2016471c815f007645ec94a804b00be378402c8e3902be00ec8bd8d0b1d5e010400480b3076a039a02cc05f22fa385c05880591d71017e05087a5012e368402f80a5079a02ec61f8fba80bf012c04b8da10f4a113475780bb1bc2017c71c80ff076a0f2c75a80c7014e05740048eb7221e1a5c38691831d61031e0258de11d6e10dc0208377001201140268d0b1ca23bf433b870920860d5c301812280bf3adc02f80c71c2d017e02f8eb903260fdc04780bb0212374c9ae40979d6e012c6f080e91a16036c09f8e3902be025a09fc05f1d723ee402f8eb91d6200ec0ae919b02e903a60748eb11d6e012c6f08009027e0e447578ebb086e05e42278eb882f336247eb844d018a238209fceb10096378401d815d02be38e409f81759c2e115475c922300563f9209fd19b1fbe476c7e9412b86fe04c2090c401026100ee75a8eaf0096378401d800f1d6103f60258de101fa03fc571400f87be0f0c1b1800e81cf012c6f08e3902be342c06d800901763abc8b181211d6a3adc1f880af89f6107204bc1211d5d012e75890c11c2e012c2298eb680973abc005812b0096002c04b84850259025e0578eaf01ce036c04b40e782ba002c26e80bb01ce3adc09f8d7500f23ad4758836107be036209fc15d0012342c8b1812b89f63ad2073c0c72182385a063c4531d6102ce6bd80db22c102be0b88da0812f428c685404b82620d8c758400b801213444778eb88013012c68580c700163ad405d84fb001206a489e81891d72385c02cc4551d6100260058eb509f6002471b84190552026a004c00b1d6a3abc7588335071a3aec003836102ba13ec0048da10096342c06d80810176025c57d8d791d4624bc73291570602066c756827500b23af433281850655025e0048da10096342c01980db00163ad405d86750cee1c3c340920d012e3af41da83f50839012e0058eb522f6002c75a804b09ea028675c805f9d6e113c758404b8096428c6f0404b82223adc09f8e171fa602ec0c492e7001245f40bb400980163ad4025817102da05d46f080af00be02841e780091a163f8475b844d027e385c3db81331c5900260058eb500be0f2c75983cf076a02bc025816d1c7205c46f080ff02ba30fc09e81431c2e3adc6bf833109a20c6c8b98eb91d5a3a8c1f3849d04de0384004405f815e002c75a8419009605c46f0805f1a1604f470b81431d6e02bc0058eb51afe134475c818901120e3475d80b300b20c8c1288ebd0a7e156c7568a25203902ce0058eb5009605c46f0805f1a16050c75b8eb11d5e0cd41c68ebb06c204f470b80af09a235240b68e390662062401a808301fe022475188bd01c23834346919704d226f429f405f815e012c0b88de100163ad405d9205071e0e442268eb7027e385c0c4805e815f012c0b88de100163ad427d8eb7028602ba025c00b1d6a02ec88f8d0b016606a427d8eb71d52050c0258de08167447c685805500163ad47578179030e06340c581891c723ae47568e17010604f46f082550d5a3a8c1da83cb01c209bc759833707ce1a2c37440afa23e342a005c12b001602ec61f824701ce342c19280bb02560a8412381a7033e02bc059865b062230fc00580e71d6208a4676825904ae3a8c50890d703b1091e1238eb0833f0a84095800b017630fc0cf80e71a1609fc192d037281a378400b813d0276385a13fcc3f0176002c09582a1033e039c68580e30cb60c4475883df00b609646768e51049a095c13f40e781ce421c36242a19d6202ec09581a9048f062470b818d08aa3ae2095c00b07fe02ec61f81711bc204ac68588cd027a050c70b8eb70312091c0d684d11d720c9454989b705410c960ba817107fe45fc1928a93133e112c570811b0732286c8368a1113650cc60bf832b89a23ae213fcea3142240ec74e42479d5e002c0b68e3902e237840958d0b02863adc2788eb909fa137401a83ff119a3ac4123827f1d6612741ee427f8016))) (q (q (ReplayFast.packedGroup 6 0x2b4ca6245498972047429fc1d3058214944f386f08a4722dc274c1d3046512062d18ec487f339ac00643a78b5212cc3ba439f8ec6074c974424f9146046408d8908847f161c9429095073d017e02f83f8846704cc02f823e826708cc02fc13313b6017c12789d9199a049c86c8e2a849f276c09389c303da12044cc405f824e026c09989d3074e16c44ed8631024e0bc486c824f0222264c2fb8ec50f1e1e9c33389d90ef23e5480388150582017c4e74133824e04cc4ed899913861206452846b024e270c24082f9062a1c043ad91e313751206178824f0222264c09389c305ca26ec0a684a90982478c4e587568267276c093813905e204cc4ec89c3114a120404d89bb0ad64c52127c523132617dc09389c30ff613a486c853f049e3334226845d277a26ea29fc127138613a45628523132617dc4dd863529423ff2274c53f05e2148c2fe89930bee049c4e18b67137618d427489d926c604c44ed842908ce3ff42a488a713921f5430f844c8a9302940bb814d0cdd13a609384e88a7f0fe40f682339332229448a82331325148e4c989db135e049c4e188a5023611dc5db89ba87f30fe44524515895a2b32123c187048d02c630580b0816700cc0594441896e1102167c5e7059d143e2fe8ff0896b1444531444989562b4221fc80d16c9109e06b8a9c85d70d845b742dd970242c2167c5e30d75093e28a893e824f22944c98127122a0bac4cc8233822e08ca093c12713b60b744d782cf13b237b422e8609084a109c39a8f950e8226ec263900f08b60be409a824f16e250fa213c2cf13b2049c16e89af114a37b422e842724e626ea213c11b1325003e01f800e85bb0b744ec82cf859e26ea16ec12716390b3e4ed8429098e049c4ed88a508e20314552886105f204d416982cf05e2184455e412785ba049c21389d90cae05bc99889c8824f264c09389af05ba22944d384b7158a0aaa213c2eb215d0b7621f8127135e17e432b88a5132605244e48f8105ba1c8c4d342dd823612dc1a68a30829316c48de4127829210fc3078127130e109a093c149087e274c3078ecd0ac6121c32b89c90892269c25a844d1376108c28382f70ff6049c287932f05ba072c098902916d22502287c76120121ddc286cfa106ba053457f44b5890e111a224c6570bfa1c8a21fc2eb05b50526175899305b6183c7668563087e272455888a70892269c4dd8635095a0522224c6570bfa1f2a21fc60f090e109c2d7844d02e64e7a213cecd0b02273c2438587257204c4452846f06b607cc89983f522063dba175c1a5047f22940f683f8846b0d1c098423387f2109c32b8233135e121c48a89bb095e276c31883111652131c6d3814d046a0c3c7db8d9c846b4afc1758989042a08d40b4823f0d6651e44e49007158a0b040e58e6a8467245421f86fd097208cc28c443f922a1cdc9474233922a0c5c18a82f909724a3c155873f04661adc5678988884f0c440d5440594e21cfa1fcc91513b2264c08b8405135e03141fc8999084e270c25a84810c36206ca3f8e310f42168411981cb13120bbc538442793b2109c3cb908913b5109e4cc89151326276435886eb05820af40e585d3039a185c72f83b50f420be4381831704de393c0b0814d05ca4afc321804b106e40ca1fcc9d9122a264c4ed83cf0f2e1ac4516814d07f2045ca3b43f987f2270a202c91513261c944ec43f9922a276423886050cb6031430a89930f2e045c375873705824a3c17681cb135e04dc4cd86e3156227221f3c58124150b662f882d887c7168c2cb43dd95fa2bac49e8ae515bd0f3e0629088879b418c0ad43c7940e17445a5401f8a16007a1dfc7370e9202ea1aec5a524d90d5e816857686a721942f6433192ce4e0456391a515390cae2088837206e37c2192cfdd13b50c6e27d8e36860f387c45243019ba63502173ce69229d0aee9028a0500f90aae4fd85d727d90aa616d8f54854337bc3128e02850b34843128d2a84ff074c14c875120b109d65a58a070a31037e5f18ca106d2325a06cc0df01b109a699b843e84af0aac0984255997a04c2123c16d1ead090e38a891e844b28b40a690a911d507661da85fe8353160448641a785de205205ec877090a013c05e419f88220f6488f8396832717a42168a98831b013c8b4417f844a51220bcc997139a28cc0e78a8e82eb12e4862413f85de099c43c80a3044600ba091c22113e903fe509880d0f5103ae22f86310bea4f4206bca97018a035c5338a75095603ac1778a9f036e4222075c0c501ae299c53a84ab2082241a074c2ed04420c1c17340e7818a489206bcba914ea2a7c06b8a59095a15b41e340d781ce035c95e80e9153d039e06b92bd01d5035e07f8a9f01ae039a07fcba90c0a031407f92ff0c2903fe81e80ed022216bc4958aa31c9a02440b440fd829a0be495f40eb953e40f471540e9818a42243cb877b0ec62a5c0738a8b265e165c55840e7818a42243ce86cd104a261c3d4947b0396039c1638a4d116e264c034821315da069452140e7818a2a044f584a914e9035e54b92bd130e4102063caed132502ee213872e81630d742868544815f34ec1218ac306d23dac3268f6e814f34e41018ef28143414c69c4097a5fa2c7a02fc1cb23c101668ff876b0de60aec2eb8148809707840258a2f15160b6c02f404b812e0164558804b13ca) (ReplayFast.packedGroup 6 0x129c42e4165825a17f49224081818a2322000c72d10560204000881281030204411812f839e08ca040c8230102021614c8232810304bc040808504721b6c80382c1022e1f62000c1b100021f9c4318083010e02040b241b1836221b44408657025e021c04282470f021d3c124821d056a12bc99942b5910217e4043808510aa4cd425d8931108109260418087094e215a123c2b5043b16c444086570bf246f20d8c12f0106021c04081b110c6059621481648363020c04391a70d5e40248e8885c827317cc7b6412f8fca00060008880808b121456e40018e5a000402240bf8bda0b94956810d085d01fe3078f7680e7046c5a5404581360114123807f05ee01cc09c80bf01a605540bb83b3274606c4394407f808a091c039813901060204042807f1b2a353c097943f256a4e5a03fc24700fe0b843e1929680ff27fc022824700e6261c09c807f043a0eec3e781e280ff0114123931500fe27d403983f104361c54710804f272e3fb4a1f4073827201fc0438081010a0f546d28d9704420554170908300e636c46e38fbd0491091e12392b5008a02040438d97010a36941708db102aa020404380851b4a439c26b8dc704931d946e24247867a0ec419d943e82db0d8c098404582da0bdc041808710da221c42e91d10e9a1d3c3bc87bf257e0ba417c8249056a398425a88748003020c043808500020bdc9cf8045049a091c0b68e3e848f0bdc9cf824d0bf2195c3918df3010602143d283af0e560ec40698501005605b409d848b1c7a38ec7058083010a106c720920506c633d43e6882d028220c4721404585ee195c02284870eb5011602280870102370c1238dc5089e36e2123c081010e01146dc8d970102021c6e18157010e020486384531b21011617b85f90cae1c8c3d2872b17d61d6a000c72d0cae194c24586d70eba1b7439a85011f3e068c000810709aa365c54d8a5b24fe4e8a000c48b0346195c2808649089a0004a6d8177008a0e5a000c081048e000421a8a5b28220e5a21ac0870102370c6e08db5086a0f0441f47358eba1b5c3298417081e06743b588770eba1b7436b8845096e192439a476b820e13541d78d968ecb1934443475d85e24e7a36bc6570bf21b5c2d7875c8daf195c32985f91db20f6a329c82305e24e7c36e86570bf21dac32986e3108a12b442e465390e2195c2fc86d70f96210c04080851aae1b6c3b284ad1066194c3f6476b8f22202c3e5876a8f231b8c3b5c7ff095a20120d4c1a919fd1d763e588708e6b4e7c41186dd0cae200c39a883f095a21223adc5f9273e1c8c36e8851096e211239ac6e3109a1b5c425472f85da356236bc081010a477c36b8d568e5b07b4440430b8c260314755842686130c241854729814a2ab498a471581f210642d98aac8383070412f470d8b66353a385cf950eee19444f68bbc8e03430c133402f9d4a00ba346c68d005d1ba65588a2e8dc353448e982188d7745bc45d424fa0fa366c4c394ac83a3227c3e4888903a2093a359cc090c951a960de8f5c8d2f23ec2b488f88d1b06fc84b8ffa86fb0df4098468b853622da11fc23f0b5e0aea343c46508d62d2a337c12d24361c8c55a4617839e074c517459d88f604c22cbc1d30ad21ec22b6d07508990afe25b81d30b520d3415f456ba23e43c4133446188c204c2238d0632435118e6898d0d06fe0dcc75f43f999de359422a8d50858f11ac394429b83a623e20cfc8070261063e7a18ecc819f0a6c0c7845d0f22033c1fc81cb018a184c84487970dd626ac43b811101cf0b0421340cf819e11c447c40cf819e039c238851d018a23fc13c89ea81cf168c3198847019f033c23180e7095a067c22e863b08e2234c283844d022222dc3528232819f118c0cf845d0cde033c06282c71b4604c42418e9f116e3aac4554463833e19bc0678463058e26aa231c19f08ba031423183f9089a072c0888ba905821bcc3d088c888c7039c2568b2681cf19bc0cf80cf01ce0b1c23180c50c0a185c3cb877b0ec618ec2b685970ad622aa073c463018a18140cf856d01ce185c3cb85f108ba1e5481c84710ec64cbc021877b0ad622dc3e988cf05720ef4849456d88e223a2231c19f018a118c23888e688c7181430b87970dd611741fc81cb089a04441608ba8833f167425684ab160e118c337845d0c2621bc02885af033d118e3fe80c508c610cc46d446388d2141c067863b018a118c30286171f521e5c0e5877b0561118e0628a0f1d56035a067c463019e25ac492446d967e12bc4ac40cf88c61474337845d018a184c238860508da185c3cb87630ada225c99781cb039a04c4223842d0bd211342fe8411065645044a68f99019e0e5453e858a8adb12bc23888ea88c711742318687095e2d04257894b0ada2dd2343c95b129615b44b8466f92aa19bc22e8471140e239425688d11b463a7c04d466f8c2612a4476466b9032332c10482031bad05ae0b5812c8c3f0a64514461b83fa33f230ac34b1339180e37992d48bff119c9d5459b8b4a18cc25683a30b36329c8da4247848e05b466345d18c1a22522bcc48b0cae161c3138f431f9915b60768e6b009e277a2b5d2a1046505260a488b704f2180447c8507044b44ac11941498c261374112865d0ada15ac2fd8149115d08962b68749044915b630080c5270915ae2f889430452137404d88988ab7)) (q (ReplayFast.packedGroup 6 0x3665ea8e55190502ce64482c318f1002e323863f0bfa1914005812d01520cb42a686b2815303d4868400b801604dc054815d01ea0d842fc90a505b62c4c0d69117190202cc5f992df14c2036463c838d18e631dc0718ee52132002206cc5fb0bf217f41408901116e08cc0e9886e816717e416d856306c217ec2fe80d918f20a0448088b7046602cc3d1886f039e457a06cc4dd06c20e342788deb18ee036463842818c8e18fc32281410286305486086b2826f17e42fe832d054d02a632385f90bfa19147fb8cd30722428c88f817707b245f468b80a9026e0cb46748c78826f17e416d8ce715062d1c63c40a98bf6191c2fc86451202227c09b80a904c9001e2fc85fd000d002e2fc90b50502002a153c1a519d233da140c0c518fd002e2fc80f50bf6002c2ec8281056617e448085fb0bc2191c31f85fd0c8a0cb41918c7f24062d7c08d86b321820b4a005c5f9120203d42fd86470c7e17f4322800b05020acc1968c7f184e480c5af90630d7d0a062fc8281054e0b6c35d400b81ea002a157c55d1329002e2fd85e30bc217e487190fd055e1abc00589948dab17e459a42dd85ba04da35fd21b02361aca35dc5e121991abe2fd85f90fad1a4e5d285b917591a462ec8c008cd304644d141b1898206c2332c5ab0e8d086e088821a8c5f074c7a8418f831e18ba331c58f01fd0fde1fb8fd8870f3d0470a83868c6f0ab473145dd83a653543ba41918efe18dc3198191152d173606791b08b8f184c213827923a61f822ddca0f095628722cdc7970101056624981588a0718d43a244d58396039a23ac04108ea53420bac47902e9116e1fa913287bb169c4ba43879bfa33541c38e00803f2e1c5cc8b93003e2c8a1e3c5872029064606285cc82af0bbc2d88157002e07741e381911fe6099404f815a878f08540ab81dd001a006c1d8845b0b8e17047a583c71be62c245ad859b16850f1e70c94cf0b75055e26a87ef07ba2bc428194cf0ef6171c0ab8ff3042a0f1c6f98a070bba17dc70c877e8bbb294454b835d14bd171ea6782ef0b62171c70c939f0b75171e5848b5b14f24d5c4ae45bb940e2ccc3bf44d588b60bbc26a43dd88b60bbc1ee84d581021e547ca85f1299e135428684d50c762d242d281b7161514363bd877f162220542dd44d5960a2d7459f84ad036d0f7626a860f16122d6c53c94cf0b4a0f7226ac45b0ef61d2426a85f70b8e2c245ad86330a1a2d0a2e3c2ef0b62533c70c877f273e281a286c5a520e513562fd85ed084629445328a970a16143452f445b8b622b64057845b14d216048eb445b815e16c4a6785f7203e38641eec7bb0efd0f1e5848b5b06ba2d0a19fc6210c46359a186cfe70bba1e4a170c37302610a2e215833e84ef17ec28886110bda0b8413b87ef039307245fa427783f2184433480bf0516144416880c50c260b6c098827725fa3cd427d880685170c3406b851105a2072c062828b06af026c76942e185c202bc186c1f91602184405f861305b609da170c0af0c2217ec28885ed15ae0032145d4510b9909de309828b09a902fe1ab93ee815f184428887ef0bf60bbc2d886690bda07e406b8277130e02bc0dc80bf061e0c347c8834f05d242ec1ec40bf85de02fc3328fce8393076c0e440af8c2612342d889870cc60bbc04082e109a216c44c38663018a02bc5c383c7115a381a1e3c4bf078d02be2688987018a02bc26183c7878e3c02057c6050bf617b421180810f2a1d047ca845b201e4c6409a82f90b6e0b5ca3d902b015d0b862688613091a281c57083dd1c0e06dc49c427783f2171c09885fb001a07e42d8861304ee4bf437a82e084ef00342fd81f90b620bbc309827720560b8416d869085c31234846427781ae003485d86110a2217ec1778669018a09dc2bb86110bda0b840bb93a31fb509de3098b8304ee1e2470c81751f61171e30885110bf600340fc85b105de19a404087970e6e184c3e88fcf05f2171c0618e692242098c12c865d02621a441618f9b166e213c1a38b608d2332f419386d48b8f0bbca248fcf0fa21fbc30885c71ba6158435d902b05860952334c45d0a22035c04087970dd619a416881cb13c519a60fc87f085b3031416c4357860a0bb41ab419581021e5c06285f10efe27ac0ca4665a1760f5a2e6c2d90b9a175c83b46638bf626122bfc57f0d7d000600091d88cbf00047e04653800235ca324c0010d21176e00086648b070004523457f8002198a293c0010cbd135e00086928173000405c4011800200421fdc3fb029d07e62bf8583150a135c1fa81f889af14442c18553169d135630885110bf6292a145c13109ae164414584d489af18449f7902b197a0c6c36a44d5826228f430893ef084e3f24156805f039e398c8158d4c88833c747c68f24857f0d340e985a9057e176c2ee8527272a110225dca951e0512d66a886251aa9129e23d8614873f3d8c559438b80d215d41b08b150cd20d241c5839f0e351286160863b0dde1d9c11c443594ea28747558b74879b0f345164285850a34a220dc11b1ef10f562ba8a52879f062452243bf93ae486a1b5c36b02610cf61b28130856b1c047d34249a8f6162a0f9c1f3072e04c2123d15d058108e62b493dc843b0be40f341b1877e4c543ab91c0810f18c425040839196013c16d882f03bd00060008083010e221c1e787970e92) (q (ReplayFast.packedGroup 6 0xf042629288801f023401b80070bf617e402a800f193632842a7859119460d84119820918e630b435282c3059232345fc8c8518320f0c0c08582801f00dc003800f0a9e03369778af4801f08a40468539000e17ec2f185e10bf2155c2c88361016e003c64c803904c21c4438c86810cfa46040478bfd0d4a30e2007c3df0016001c53d808d0a7217ec323863f0bf219142138233041203346138c710d4a0a0472a8bf3001e1aca066c22907be17ec16182c9019a303c60b86a5050239545f68bff001f045c00740cd84e20f7c2fd80cd1852036464186a5101e2fda066c27100aa060432485830ca6197c3d78c95076a0ccc52d8c8e816f002c53d8cad192209c432f8c7705860b2464381811835023601b8539000e002c6368c6717a2153c0718c6518de0dbc62f82c305923184609827d0302197c6314037800e002c2fd8645006e319c05b86a518c60f640468bf0816f002c01b8bd10bf23094106805e806f00dc0038bdd0bf61914119820b17961a941ec8bc517ae02361e180c50da901c628f85fb0bf217f44d64037841e04da003c037000e0a3c8414007800e158c037c5fb0bc617842fc8557132900de00385630bf6178c2f085f9055d001e066836100de0e345f1800704f6002c6368c35011e19d438780370bf217f403884ed092101c61c68ca1192e0cd41b08cb507d60d7c29c8455183e01c41fa914280e30b2c09a406f819a001c2fc806f07e6103c03880cf070626c4619407180de0fcc066840f07ea17e45c185fd140e17ec2058f69000e30c41a88cb3195e0b34435899f1c3a3b82037c0cd000e17ec2fc806f196230c41a8858a80df037c0668361006e001c005817d04f601bc0f8808d0cea01c46129081184101c61b0800b011e30f40ff8070811b002c3879047016e023410480e1011e07bc33d81bb187502de0058c251842308c1019060811b319461e8c63066a07fc05b406f800e033401b80df02fa09ec0f8828d06c2002c323864504be01bc33a808d0bf617e4322818b1042176416e804a811f08248ad406f8016191c322825f051a0d84387821f00de314c62a844f066a48fc62c835f18ae06641f6808f0fee0fec62e421f86c230b491f844f185e0a1c619406f801601bc63284530596304a037c3610bf617e410480e104d608ac037867b0dce0a7c188804a83e303dc41a417d819a0e6c29c82a681bf17e42fd8be325ca03345f18bd9000e2f2c5ef800b17a200dc2fd85e30bc217e406f8bcd26520a440be81fd100105f61b0923f089e26c45ed8be1082e066458b40df806e0b0c5e940cd8bf617e40f8817c806f00dc0668be3071a4b2a066c03701be14e400585e30bc2033410f8361071a1574650940b192e31b41478335041203848bb86750e1e0d7c91f83eb194a32d4143c08f1021087e01b81f18bf217f427d848c819b00dc00385fb0bf222fc61a403781be14e4003800b066e0d8401b8c25179630d46168c3104f630ac19a808d0cea1c3c1af83ed1872153c1918c20811b002c61280e1210201b46108141184e0b246074037866e037c1a8803717b20cb42278be0806f0cdc1b080df0a72002c01b80cd18ca3284642820901c209bc0378675208e07bc622854f194607c410f8c55193e02341438810819b037c19b80cd06a10cb627a89b0819b002c1bf89b109ea113c635407186c2002c0378071065a050c0668c0486ff0824119435186c214e40058cb117be31a464e803704120384649806f066a19d4387904706be0fb4659854f189202de0d980b6866f17ec2fc817d82fa1644658417d82624cec098837f06e6323206fc5fb0bf205f4098858901bd05f60be85c1000e17ec2fc83610b16002c5f18c6d186a322c65a8cbb01c2082401b826f043f06141f7821e865b002c07080db17e105f61f984bd000e002c2fe827b054e325c5f18c6d186a322c070820904de03dc7e584f5083a0d8450383b500de19d433b86790e1e1c1434087091bee2fec6bb8ca5066e0d44196845d19423be491f8d81030205f4305874a865b191c31f8645196210dc0668ada854f17ec2fc858a84f70a9c5eb8043179504d66278cea8113002c103820517a1001e00380890ac60e6c2fc85fd09f61242028c5f90bfa2602003c08906c2014419681350736325c01c8007183e0b2413d437592c6078213dc00b18da03846508c4d040609ec65d83cf21ea316a003cca108aa32d42768006826b022402885fb0bf20e3492c858b06ea04d416d83810bc20c7c5358810870304d450a845508a632ba1bac5fb0bfa11c42fc85fb00a2162c29c808906c20dd46058bff0072002c60282c90646300a1bac5fb20c602241c690bf0bf217f460e8c17086e050c06788e0865b02242fd8bd917c60e348318bdf08a62f2422790c717c1022609892cb01110146638800b0bf6178c2f085f90bfa25fc62f8bd300a231fc2c8858b071a0d8429c8c7318f20cb40048561040614841f28c751aba10444f4432d8016317c07086470c7e19144b7828119021acc1f681431ca90c8e101826d0d324202028c00b18be0056107823280170054028800b0bf617e4439868517c5014600a800b026217e42fe80510926324c1c08cb0854f00e401b8c2a8113037c0448ec917b102261b3837517ad0056965800b8016005404680250112497c9264281809e33ea09bc5f900bd) (ReplayFast.packedGroup 6 0xe7c31740658b0e015e3079014807b2e144b28a750112023c00881310af22dd40478657007a001c28e8931067100f601e8b870c622d0481293ec807b023c32b8b870c62183c0668ecd046625142b18774802301c45c2896514ea045c3028483013203649dd892d2166403472481cb04de1e5c3ca879f056e0ae40ec86b10dd61d0434f8fc300ae052c0a2803d00ca019c0c0816102a61a9c35586a900221bdc05c83590606132c98d40d981122aca04cc48312ca29d408b857101021e5c3cf87630d621bac3a8855f0d3e044c94881cb03ae076402b814b028a019c06c8011068218ec0b48163013205ec351867e81b31a0c353878d02c205ec0a9407192ca01c406c844d00e20364860846f01120d842b6823300d2331c89c83f881b308cc0968a75022e01c41b0806901b211ec5a040d9a5723362038c089011e121c0968a7500e2036431280df227e0e1a06fc3612571036689f8d148167045c0e9900b1cb5023e0d5808981122dac06c865b14ea023c0f68b85170e0bb437180b281b3023c0f68b85039a0bb43e880b7837e2ad414440b3943a20ec5ba408f811e196c06680b7016503360038930816f023c3e88a2d05e607b45c280810f2a3e543cb86eb170e18c453b81cd0396092c16081870a1e0f342679091015e3ec428640b383da035c5c2408f96d60226047808916fd023e26e82a4811307b45c280c5170e0524210896480eb106c3ab4071822e046c4a8406f83a61852028c32b10ed002e22582a915b2284c5d8865c800f17f400385f91301001e2fd85f900161644005807100a2001c2fd85e30bc217e41c9858b0ac20b2463c400b80e2002c059806f18d232c40478071016601bc6588051000e17ec2f185e10bf240ac40f406f800e17ec2f186470c8a01bc8fe808903c101be003838f00ea01440374075800e01d461a8c971956002c63686470c8a0f641338bfb078608c450040b38bf217f424985fb0bf20332038c5fb0bf201c405980b7019b1a1465840b7a59602ce1b0805100e232cc0058c6904e2307400385fb0bc617842fc80b7072232746498ca901ca162c29c85610cbe060405940b780e217e465885fb132a01440058c691962001c2f185e10ab240ac047cc31041608ca038c07109e233c2046c73309ad01c6003807122f630746578455193901c600385fb0bf201c4046808f00a217ec2fc8ca128162652046c63f0a020a946574071811a17e42fe8491000e014405b940b001618fc32285fb0c8e17e42fe80ef019a4254851899500e215ac56d81d118690336028800b1902305463e8c7718fe31c462f8271030603942ed40b7800e17ec2fc808d011f0e4c2c8408d983a11546574051800e17ec323864500a201240f09195011306fc84f40718bf2101a028c07100a24aba038c0072146191400586470112099c02885fb0bf21a42028c071000e03bc00585fb0c8e17e43228051011a03142b5911f05b625b41ec8391071e32c2046d2b9000d022688f800680e301c4044808d18fe002c62f80070bf6178c2f085f9132a08cc2ae820b2056309a046c0070bf217f41c98f4518f102260388007011231cc63b813106c631c2044c0f3103901c60388c77011204c4046837918e1023604485fb0bf207da044c07118ee16dc003863f0bf2022463f839318e631e42808c71097a02344808e2f223e2fca046cc790bfa1da47fc40898016317c0388c7709ba001c2fd85f918e631c417f80092056309c28f80c5175501c600385fb0bc617842fc8089072231fc157800701120e4463f8c71071e31e40058c5f2056309c1058070811317ec2fc8952806f0ddc098401d9206003e08d8b60800f17e402f8089006e003c003801d011a023c5ee8bcd179e09b407285fb03c208a429c8b13062240c436086e50545023e00585fb20c614e42fc85fd00aa29ec1018c47001230ec047847105b6300c09e8c11063e431c6218c451882312c1ef8261030a377a047c53918863bf433a870f04c23112046c0890016003c01b800718ce314461e8c630a72002c632826126a61c5a044c00f000e002c2fd85f9011a07840df90bb045246540188137011e319c61e8bf118c602248c083c318da2c0c632408f826e02340df9195006217ec0f082292176003c00385f9011e083c1018c4717de310c626918107862c0c622408f800e023485d8137037e465401885fb03c208a400785f917ba2f345e28bd7011246041e18be316062f62046c00f0bf2017c00ec08d003a2f2c1018c20803b082400e408d80162f4461281ff187900de007800b0bf617e42c5899517c631b4626820300bd003e00585fb0c8e17e4322800f0b1626549248be318da00dc0468c3504be08244c4408d801617ec3238645037a0dd201bc5fb045207840058c6d186a08ac62d400f8bf617e400781e1006e2f2c2138617046500de2fc85fb001e012c18881e1011a00dc29c8007019a153c2c8808f06c202dc64d408f84f6002c0038a7b0a7217ec2f185e10bf2155c2c88361072e117406c8ca3193230e41309111011d03662f78271046608246168bc31856098432f871720ca1b9c3a98731054616fc6c384090b5a0362007c08d006e14e400385fb0bf2003c5f1854f0b222f945ee827106c22f641ef80e5178217bc5eb839704c2197c22e871720ca1d4c39885bf0b7a361c20485a501b3))))) (q (q (q (ReplayFast.packedGroup 6 0x66488f82db142106663ed8131240a28440f286250331002e2d881f704420bbc8b78edb00161f6c09889290cae13441528de50c42217a005c5b1016607dc1108edb0526076c1778a6f0fde2fd40ff800b211d07fe119800d1b3607fc66f90cf066107fe2c7886b0b9507de177944919c1076e2d882ef03b502e61778ba516b216c405980b903b7076c11194b70fa207d205cc7ef17ea02e421f8027039204445dc84270cb207da05cc0b30b620bbc0ff87db17764e7c5d7813106b62cbc3058b950832436c25984c308ce3c7c05c8e8c83ff1fbc5dc8427001a072c0fb8111127d07de9b980808393111c177908f087e50fc3118f5481671fbc0e48ad8800f0bbc2d085a303ee4e7c5ca81ff16b2009c0988a97000e25d411980b311f9001e30880a5000e39320ffc5a305de16840fb939f172a14745c481ff11f9083e0e5840483ff25f454b41f78a3a41f404082ef0c762e240f8c1b70021042e2d9810a837704c40e9834903764df467e41bb83a604c42ba83491d1206ec0e981310692147412d8e7483df152c2a88050837704c403181d3069206ea0efc2e7203616420ecc657254906ee0dd8cfc80d3122c098848708ba076459b84b7120608cc00e80690d4107660988347166d075678d8f15093a39120e8c0c10032089a0e0c11b1bf506ee74283731d0d06be10182328333118c6a1857d1a1e41ec1b2861a830b09dc3314007800e36ca0c1c0070cdd060600381c082fb001c1a9417b800e3b720b4c0071525058e003851a82c3001c23e4061800e01820a9c0070f9505260038b66828b001c37a413d800e29f209cc007233104de0038722826b001c11b4133800e46f2094c007064d049e003832e8217001c7f840f3800e0962077c00722e5038e00384f281bf001c7df40d9800e192a028c0070bd9011e2f984a4804f038c0138047082206aa023c047004e1044662805101be113404d80110222078406c80c501de05e44c885c30982108444f40ef89a20a940678e9281b3134406c80110c6a07842b389010bb20e0c3908e9308d62a0206fccc500a2011c01384110816117407180d9002218d42bd82ed0d9219cc4ca878901bd038e01380470822026a06fc4d103c217641c1886b1d31014601380df00a2013456a838d0d8d037e735838d25090146013841308162034184804703be2ad40de87e9071a111c98981890215011e2d980270822011c0288489000e19748de405180a2368c74f40518e1a277a023c5b31702009c2058413145a008c3e88221044620e40aa8aa31b9e04a2013c0270b660f640519141262a2a8c4ef84851fde0eca013c007004e011c028937f0b5e361480183b301aa034c05e80df247240dc2258a9326260c6416d40df8b5e2034a3d935b0f5236f2028c04700a2037c2bd804a81bf037c023858b073100ae2d78496804f2bdc81b80070856006c015802701be011c6c283990a2e162a06fc047223e361406f911f07a60ecc8518af681bf035406181af0032089c3e8804a808f4d8c951842b01be011c88f81af27860f4a06fc489072d03664888967124e4d544b040bda0e20b1409d4099960e50ac46a408f9a6e1fe41b883891a5d01c630786288023004455981ed00e101be2458dec802329d4047809911d601bc0088b870c6217dc03886650b5602f411981d50b560c4414c90a70dfa1bfc36c86eb0f0a09041608091022236ba05ec4dd0c62281c50589a8813300440478b7b15420c44099406f811e00441148b870c6223ac18880710a3a16ac0ea8b6b00de2d0408d84a70e420b0409886ef09161d9c307901503c20e7c15685631cde10cc294406f80e2004411483110c1e3b342b1839f0ea25242008c8eb011e02f404c8b8700de13444be84c301b2004409840d980e212245a04011800e0d8422e801100e24ae411980690aea0e2c6b58d350c421f2a05ec06f16d502660378b6b011e13a411988eb00de2e1c268831100e2130c04c846b1cca2cc484a8f091aca083c10180691f123b440988585247102662358e9280df287404c81312572001c475808f00e2183c32b8011046601a42ba8b7f0a0e0f54237806f0f961b3c5a08b15090e1c741dc8d5a813301c42458ded0f66004417b809901730be403f4099811e2e1c038860f202a158c3d98b7f024e2dec0e98936811f023c50e807116ea02646f9801081332dd45b58071170e026409887db11d625f45a040998022023c50e8987162a2684008808f143a261c5b58b15080212cc5c385f70bfd023e047822901360042047cb870c6208a4038860f0622004432b8b7511d60f1c1cf82ad046604c40e7806905e21d7499892b90b4233e4044852d031e11a2044c1cf053217dc7198fb280e32dfc5c38089170a0044038898705ee02043ca8f950f2e1dec58a85a5102a09dc5bd4089884e00440388229170a02043cb877b0dd61d8c3ca80c50be22e1c5c1860110b22dfc5ba85a30b9e141c78781d709020f8c58a846927420d0c1de89170bbd01c65c28b7f295e02043ca8f950f2e1dec00882f124d22e140628277086901168e3804480cf16a431890690c0604e201ec34b02610046475808f002204c401e807100ce02f40e6407192ca29d401e87251681019e028848513ee277a01ec08915662e140088131011e29d401e860f202a161c5ba403d92ca00f40478089024e) (ReplayFast.packedGroup 6 0x26406290890f2e1bac07180d7011e0b040e5872f0399023e058809901c604442a680ed011d02c6000809901c6031406b89eb28a21b8404e818d01d9023e31d80c51241000607185b1028a038c04c80c521121e547ca87970ef618c400380af001600047b08975034e25ca000c0e3000e002c06b82330132031484480af011e0ed43ce87710c7617344ba87e312e616e440481eb019e4e2c84587270162045408f8000811f1fbc06290890f2e1bac3008631001a072c047813119be055c0598b0f0f0d02ce30980e721be109a047c361001a031400380d7011e002c58781751f6227aa04cc0e3000e048c07c80990262002c0578129018a42243ca8f950f2e1dec21d8b2f034e2cb2057c0b3015d026607c80e30b620bdc0d2905519be048c00681cb0c02031400380cf01ae04a404c8cf3001504a617b80c5211218ec0f840f981f2048e07189870022004c2d780c5211208cc0a2812302523fa45574129818a42243d0870303b6429c5b1412385e200444c380130b7606da07cc0c521121e6411985f128a2004407c8e83140103e60089451018a42243cc85f11d063fa42648aa881eb08cc30982ad05b628441678e351b1d03be417807881c7001c077897101c600440408799000e44542f884af01ea142433340f5818a19cc4f540ef818a001c07780f521121e5c3a481a501f228b40a68011171a347405c40f9899203ba07ac007175903be309804b01c7004400380b90862076c25585c6813b184c04e81cc81470924298409d8b5e009c4dc4079804e008e2d78613274a283409880c504ee163c16d84408027184c0138184800f001c2d480d71cb208ca003c007166e1804003851d1ed22cbc283822501ad001e00380e301de04c40408797018a033c28e85f10b8e4774a67877e800f07fc17780ef0b66001c09480a501e9001e06b80810f2e07fc0038e21252e072c110821b0abd001e0ff82ef0fde035c04087970b66001c0e5855f02222bdc2258e4d085a028c346400783fe16cc177902701c61fbc07781310a3a184c13386d10146027411187df0026111c03c8555027e008c24a840d136a001c0ca40e383fe0bbc07780d7018a16cc31d85cf0396048c07180f91c42099c36880a30446004c2aa81ff0b660bbc13380a30da2088c009809d0fde1f7c22380791c4204cc0988613027e008c24a840d09de00442578cc1098e25da07cc0e301ae031431d85cf039607fc3f780ef01f203d62d982ef0252091407a412987ae0f641f893c902522ba207cc5b305de0eec1118f83262a04a407c872881c707fc503812301ae031431d85cf03961fbc077813101021e5c39b81ad01c63884008894f08d9038e0ff822105de16cc12283d90252103420a80e32106374c5ac8bbb08f20d2c56141ad8b66281c0a281f68247035c062863b0b9e072c9aa81ff01021e5c3bd81230c76141c158890e824702043cb877b0c76141c0ff80d7018a173c0e582b10b6604cc17787ef01de184c09181ad07ae028c11382230fbe111c27c8494844f1f44a2493cf069e19720d6c5b307420f2ca0a91a2824707fc17785b307a20e848d1821501eb1b0c7f993cf1f22112a009cb81002503be01381ff0b66089c052898d05ee009c93880a501021e8438187970e9216cc0bb814d02aa004409180f501de08dc18081ad2342103414a412382aa048c94b4237852603bc18b8aae844f009c2a680d701021e5c274855e843f0a4c38041ff861602043cb8763018a2ac49978a3683b712ac0ca401f93f2007a0ecc029002507262b1855c820b17dc3d340b98172002c5a981c9026204145c68467151617dc5d68ee100222e3421484a91142127c5c686090b261a6a082c1c90262076c5d0835b03fe041424381d883ff0bbc2d9939f0b12000c2e086931ee9076e177861103b616cc9cf810b17562eb40628011098e4d0417c890a83b700445938a8b085217dc5928bac839318cc0138f69164e07240ed8bab01021e5c3a48bad130600420edc027164e1ecc5c68ee1151612cc47c85f714e507260138b2717422a2c5d685f7039104165d08f69175602043cb87950ef63e540d38bac801702e4005810503fe2d2c8a381db16be03145b08f4b1ca5076e005914716ae07fc0f68b3316c206ac4c381da83ff002c0328b5f015e002c5ab82ef16be031404087970f2a2d847a5877b1f2a1e6c40a82f91c323f3c5f3821503330e842cf41058172002c2d882ef026204140cc8b570a164e7c5af8f4b1ad9076e58381c98ae600420ccc5b105de02bc9cf8b5e820b02e400581050b6218cc0cc901f169604c45ab8b611e96181c46f847f0d3600420ccca0705de2d7c06289d10f1219743718e18820b04c400581ed16be02bc5ab8f4b0a1635b2005c5b10fde0bbc059800b03fe023c3e881ed145a143c10a858f029a2dcc7a481050faa0662047c0b30b620bbc0e4939f05b64bf42c7808e839304c405981db0fde2fd426882a5043e072420c92fd198107fe3f787db19be07fc10fc65d209206aa0ffc7ef19be1f6c01380b305de1f445168215029a066600882a503322cd443584a283330a9400880810f2e1e543cc87491f2a22c40cc942107462cb20ccc011054a22c4a228b96801702cc177800b0fa20c1492481b90bce15da047c131011e201c0948494801716c405981db05de08cc537800b04ce)) (q (ReplayFast.packedGroup 6 0x4421482f105c603a4001801102aa05345bb82b70002085406785070ce2048c3c0874f1f4203b2001d2bf01d2000c02284f7019901160748003013e0adc00080cf0a0e12f40088b77008a3fcc10a822302461f7c3c080a30e9e1454076404581d2000c04f82b70002033c283812900222ddc022826f01f2109c10a81230eee18d405184ab0209027e17886bd09e213d40f94045856e000c25e82f900020bc4067817b1fe6056410a86550165000e0748b77056e000404f80ef238e087c07c802f005a01140678003048a03b2001c0e9013e03bc5bb82f1238e0adc07c802f005a01140008ff3042a05ec0ac80031a3d03e609281d881df03a417881a305f2004431a80e9034a0adc00085f30322066c07780f913822aba077c0e9056e06440088635034a00042f9834d095603ba0cdc0e9034a089415b82f9002200047f98215019e141c091877d0f061ce4381819b0892028a0cdc42702360c54557412386ba03b204fc30f1fe608542f585e905f200440748b77056e0004091819b013e10ac0d081ad0b6e03b40518561069a089a0d6c001019e073410a81d51a3e0b0c0e441a18252033c00081ff02b2182c10d87bd0ec207dc2b2409f802203a40d28b770246066c17882b71fe6088c0d6809f049a1f7c06c84fd09fe06840db8395223e26920d6c1770d2a3f6a0d0c2db03a9066e19d83b0824719c47f940e980220adc00080cf0a0e03a40d680e3033617cc07683a328ba3fca074c19b0292197409180e8833702dc15b8001033606840598631095217cca4041a1833612a405987c1019d066e045819b01da0adc0008149004e19743e88a49216d066e05980ed014612a422f81b081d302940cd85b301d2068498a883915590ade00884270bee033c3198987010203b41d184ad0f5a1d3c9da80b2854750e40594273820608ca10fc2f7034716cc06f931482ff261c05282f70b6608cc09181370cba109c151821f0dfa1bac16081111f5e068c27e80df212a089416d8e4b04e61c040bf8e692251087e09b865d022a029417b89870b663ebc06f8317043e392a152c24f0c6a17cc1d18fab054906e67a481b8855f20bc0c6c2b7021626540ff800102de063415742b78002064411981ff02de165c21342b5857e028a157c505055d0ac61278720855f01e42738426855318d437642a7896e167411a844282df06942a69211034a05ba152cf8b016d0a8e00081d3084d015e2b180571329063e908818e853f0a2411940af898e12fc05740e3895212b4071429586c20d52036c36100d90a4e1b0835e82630da4098429186de04c2147c37b02610a262b78130850f15d4098428186ce04c213ec385026109ee237813084ef0d6c098427188ce04c2137c2f113a909ae52a813083cf3ddc0f340eb896203aa05dc4ab0175098622f893a84bf12ac008425b8d6a03f41d24259823a523a129c4af0021002e28e800a849f004425780d68107009c09885af0a6e1f5404182ea848b0d2409842418cc2000211bc39506da04c2113c2c303a903be85680ee800300045d542258002240210dc0010e150016000800483ff00045d941f7800229720f8c00126a107ae0008dd883b7000452b41cd80022df20dbc00104a506b60008b54832b0004a54419180022a220c6c0010acd06160008fc882eb000444d416f8002100a0acc00110d5055e0009380827f0004a564129800241f2093c0011fc5048e0008882823f000443e411580022b1a07cc001161103d60008a0281df000455540ed80022cd2071c0011641035e0008978819f00045dc40c58002290205bc001173502ce0008bbe8163000459c40af80022e7a051c00116bd0276000882f20f902660008d9a811f00040b7933117550206000824e80f3000451e40238d262e8200fd2051f8e0ad2006c0270b1e284a003ca3505322afa000c01f001a10c400080070172026a006c023001a038c3e882ed145a0c143da902d271a0b5c2f380b705a1008e00f8431000e02e200fc0e304ee00343e887eb05da007c07182330c264924096854d0f8a01e40e680230b5e179c28985c5250a163c3718127027e19ac3628d3c80f3184c2a680810f2e1bac26a40238c26028c0e6401f81c6000400682f501021e5c3bd8749140e026c5168987015e00440a680232152007a011c1b701010036309800101c6197400680138b6204ca006c61300020034213801308ea53448d8809b07ba2472009c00d00265142006c0c5001a00044f583570002281c009c07901c5003600080810f2e1bac07182330be2126400680b10efe01e4503400d893202043cb85f1001a072c58c81908003038c01185af00260f6c0488099011e0004119861301021e5c36c8427013a0694192409d893228fc0e782408027184c06280e304ee008c2c780cf0132004c0d281588133023c01180e30c26026404e802701da203413b804f156a163c3f440998002023c24c82330be2026404087970dd61dfc058c5d70c6628ec24d92c88133166c31c849912f63d845b0408f80460004071898701de033c3098b6112f646c4213402381c600340e580010c262cdc213801121922e0c25682d88003031431886010132000401194511291008e00080e3013216bc058802314720f6a011c0e3011e008a058c0e30c2640cc000809901c607342d783db0d8a386c16880f5011f) (q (ReplayFast.packedGroup 6 0x121c22381f30bca37e2000c09d002204fc0008151084e000400184c70165000e31a81052012033c6c580ec8003023c00180450b5e0004015804b0ac6384473c810f198e0eca015c045000616bc0138001143206140158a0d055a09ac05a83d707e20eca025c0450006009c2c780828087131c0084003813a000a01fd3cf1f220ba2001c04b000300043088003017d00ee04f84568037134479740059a663c640988f20800317040008005055e006c022802703fe05640088099019e011430580af00760a2c1d082a28077026401f401b83fe163c14f80830145001602280b7000a158c19081ff000a000402280b70ac605642e08027032a182c02d85330a26010a002c1590b8202dc02281ff0c160004002801b004e1ab443b401b808a009c0ca8043008a009c00d828b0156030c1d74005800a00ec000852d028a016e0ff902f008a02dc01381950c16010e008803f819e0ec405784d101c63dec65b887b074602c201dc045016e009c0ff80cf0a1600ec06280f507d2004201dc1ff008a0004067850b016e009c0ca860b007616643be87830ede1b7c2a3803f0086109c097823a8087011406781ff016e009c0ca823101aa30dc74583c516f100fe0678045004e06542cc87830dbe367c11e8dab03fa017a01dc51d0862085410b803b1b3e36dc6df80430456016c19a82951b561c1c87190fd0a4e03ec26d8dcb08aa04ec6c9403b8a3a10c4117822d1d163a44739803f00b60cd487190fd052a1c1c29380fb00763a5c22784db1d3100ee24284d902763a6422a8e12800b011405b8027032a00040ff80cf0b8205642858cb9007600142998e9b0bd61ea4225824f015a383c03c822f1b9900ee0228027205e034478690fd04a20eb401d80ec81a33d64022802701a20eb47be80d500760edc8f38f8681ab011401380ec81a3011401380d50186034c8d68ee301a2479c58b803b1b9a08b407a40d1a1e20e6205bc1ff053e163c0008083016e08cc13b816f1c0241d46aa8103044902de0ff829f0b1e028e20c81db04ee3d9a041c04501fe251c04184948003028c1278995084e00041198a53019d028e0c680e8813f03448084081846a3a9a022c0b3013e023c02280b7140e028c2fa80810c621eb439e817510cd011604f80d70e5e011206bc09f084e011432d816f014617d40408001034a093c066807900220aa49f2409f8466027c0018044813f109c05180ed096e17d404080b30c6218f4379804500f2073c160817502de026a022c0e70102011405180d7084e033c3198079025e3b7a022c0450165023e047809e808b109c08a80a3010218c4022809f05e2023c07684b701f1027600180e68103027406785a70c7616840518079010202dc06b812702120454213817510ce083c1234109819e169c0018078813b033c2d38079013a039a048c5b123ad005e3458232801b258c0de8878800707b40068017000628b411481ed008a1ae411481ed008a005c006861105de00440ba84270fa20884516814d060a042408682d315b200040948fc50122042c089401783da08a4022800d0c220c14516801719ca1ae200bc2ef145a07b411480451596061c0ad801703b10246067809104ce16cc08f4091844a093c04880d7022e059a08fc2a501d90036006801b002e07b418287d102b208a402280cf042a093c1778acb03ce179c0dc8240801b07b418287d102b217041148045019e0854516814d05de004400682af023e079c26880af0bce128c07680270492284c34288c6823f05d4096811e801b07b40ac85c1045201140068175025a0abc08f400d8fa2092c00881ed060a05640678223042a28b40a682ef0a1e079c05781e30bce128c00680ec823f3d142488e088007039c3e8824b0446000c516861102ea04b408f81e30a2205f40a28f450922381c0578010823f072c001842703ba04a40ba81570561044e00080ed056a08ca073c0e70252055c06780010be6000c127822901ae047c08a80b30f1e199c3bc90070e72109c089817f03e2028c12d872127aa02dc0eb803d039a0d142d98411036a0f420bfc0030be6093c0bf84230022131c9d780fd0a0505fe274878481cf109c07780030bee093c06781570146039c3bf87a70f721ddc00180d701663b7c0d381cb1baa07fa073c0a30006035c0f880b301ce4afc7e7821502fe096405b417f884a02640678003049e05fc39f8783087a11849bf8be7033207fa0bfc14d0006035c35b88c281cf045400181f105f20c5405986fd0df61bac7ca80e7057a072c2e986511baa05620afcdad1c8e057c6f7417b8b4a2b02092cf171a6204c478f41238e060c5a077c51d086202e204fc0030992045404f80a3008a048c213409f884e027c0978044813f000c022812503d603bc04f4125800603bc09241618c6a17dc31e87730a050496008809f024a054625680ec813f01ec04f8b770cba009c3d488b50a6a44840a882db04a9054617880de824b01ec32e80110c6a04940888721084d049603d84fd0899027e074809f011e0494059409f82c2027a092c01101da033c1d184ad0002141c17893b50e9a1de41ae821502a1023e3208003011d048e1788011095618d404080f9811208ca077c161013503a6001809a813f000c025404580f2000e06782b70002168c00182f9002203a40d285f3016605fc46e80ec8007) (ReplayFast.packedGroup 6 0x2003c0ad000d01a6034800080e301c400041f5878e00020c7c18f000107c63ae800083db0cfc00041eb850a00020eec4b5000101fe03f800083b702b48a941d9815a44fa0ebc4bb000107560568b30839b174400041c9815a0c6a0e3c0ad064907161f38000838702b418341bd815a20a20dcc0ad1e8506de0568cfe836b02b436941b3815a38da0d8c0ad131d06b60568e68835702b470f41a9815a42920d3c1c3000106960568dd0834702b47d141a1815a2a9a0cdc1c5000106660568b62832b02b43e14191815a41520c6c0ad2135062e0568fae820f02b408341858fb600020bfc0ad1b3905f605688b282eb2fac0004171944200020b7c0ad0e2505b60568d7e82d702b48dc41699d9a00020b3c0ad23e5057e05686f882b740540004159936e00020abc0ad038d0546056929a828b50fc0004143a73e00020a0c0ad20f104fe05692b4827702b48b741399faa000209ac48b000104be31380008253188400041278cae0002092c61d0001047e30780008233183400041178912000208ac0ad1269044e0568aae821f02b4554410d815a24ca085c0ad1575042605682b2820302b444540ff815a230207dc0ad158103e60568abe81eb160400040f38b0a0002076c0ad055903a62c3800081bb189400040db8c5a000206bc62b0001032e05689ee815702b445440a9815a27c204ac0ad157102460568ac88117188c000406f890e000202bc4c7097e2e72019c001015a06a200dc0ad0151005e00d80331696005c02b806d8b462d6200dc01b00662d2c00b8057800202b45a9823311be0194081804d00a63b2c1568a0f1a4e073c97e8e6c80a737cc000401b809a02b400080331696005c3078233009e074c46f851d0cae2abc02b81032572006c13f8d0108ba283c09b897f01e614045838a5b00a5015e00087b316ae08e43b082f11f2a1ddc40a8b58809f00042b19015050d0136043895a806b021c4474033815a00cc26e8a07002e2abc2fb84eb27561d7c3818317046602b47658b590b4602e2019c46b11bd005e01988b708d602b400a8033006a0134027801709ba4ad417882e502aa004426084d31efd013e000801709ba117431182f102920b94528814d00222a5c26083aa809b22dc01984dd140e0b1c0568033116e11dc01a84dd140e013c2478057098619a4271891f0eae1d240264057809e0bf417d88b708ee13ac3ac87430eae1cdc00080150c4a11dc26e8609098624ec06584590732447c02b805b815a3d3202bc0ad1f0a372473285db01ba3c1a027c0ad116e11dc26e92b51fb2130c7bf404d910a053468e8010806b0be401984dd140e0b1c45b40339502000405888b70c1e195c01a848b0ba20f1c1198a671516015c026892b08ca00ca026c0011522195c28084bd1542279454b94210f7204dc3b1930d14b100d65338001015a02c445b80350466040c143804d15164ae46f982ad15da349a026c8b7025a24ac08c92b919ad00d645b859d257209cc00dc00100360052019c00102ba046409682a11c09006e6b186251abd005e0438922802b000400a8033003639ec01a8587002d00d67988233015a006c73d820b041a08047758d31233e002200dc035000200cc2c28553000200cc2c281f912fe418c1198f310c1a006c04580090aba081c2f581351a6100d60008033006a3cc42c380010c1e418c54c40358002006c00a85630c1e08cc01a917d0d2e0b3c0488050806302b40fa401b800200cc00a88b7046600d411482ef0036161c02d81d31cf63fec0f18049006201340278d311b5a057c06d8095215601b202dc01511f1006e00d8f3104660bbc7f99249001208141008eeb1d9e39ea00dc00100661ecc00d401f803e078202ac023007a3d2a01ac01501ad006e008801500b6006a00ac015006701bc0924015800202b400a818900de34c48be90c1027637bc0a18f2d091606ac5988e651dd63c7c00080ad00de34c46f781431e5a122c01a803313ba01c2019c00101f600a40378d3100aa16142c380ab03f6418c19a800928c639ec13681b30afd0056056800100de34c430780551c4e0ea40a08f2d091612240d58b311cca1f1c0b581711dd6391c6d6810100663c7c00a85850b0e02ac0fd8335001205a4a31826d0afe04e40d98e7a802b0004056806f1a62389c0a08f2d0916399477580151e6101be00092b900de039e05680012572428c88f81ab16621be48f98dd1031601c42c281c481c737b400040d7815a0c1c75040d585122ed2068c447000202b424381aa819f02b41928636818b3a5468282e11d1d030e0a690a9002102fe05681e102f20c941568e6e816b09ec13888f4816302b45214087846600040568253155e02fc5a58657025a299c2a68b610c62021c5a980b1008e42140668a0e810f000405688df16c2299c599865700ca021c08180b4817f137405940b7815a3b2a05ac23f019a3b2c1568cce810f02b4557800b160e283c0e78086816702b40d540b183a6153439040af807a14fa056c1ed000102ae000845d071a2412051c28102da3812039c073150100e601c8da8813b052420c409983a61462041c0010c1e020a047c11b08361a72041c51916c208748fc407996a62a2c4be8bac80bf407c000405b898e12fc47a404b84ee3daa022cf651efe0b846b0400385de000a015d2a50001000e00086572422)))) (q (q (ReplayFast.packedGroup 6 0x42b407e88b8807f049c2d08132806f006c043812d180e00fc01b8127062e1bf40668e571ec100de04384b9006d00fe0968087097207846ed889f006f0c5c37e873724dd00b6002812d037208a42a68029005a02cc0768085046600c40f0803b1bb500c611481f50206333c902807700fa4bf40e887f2805b22dc114854d046600a414c812d01da301c44c8087039e08a410c8ede805303fc119854d0162073c16086f10e7a044c947810c804300140f980dd04ad005600281f301ba0e62002c015000a04d495c8015000a04d401440158166001400a80208053072412a4015802a03cc0388643005206240d040298052047c169402981ce005401480f307320014187814080530014010c1c901ce095200ac11f03aa008416a8015000a045c16781fb005200b421780508043047c00a800503aa05b40b390bf031200a40308195073214ac11981fb1421005600a851d0042163495c819e80430014247841f002a147408f845d017a163416780710c82190c0a282d5032649240188021007d00560028083091e01ac01b801500ba02cc97e8f96806f00dc0418079098608cc081805b01ce34d201bc08300f223ec01b8902810701e40358005022e281c059808320ba237c48188fd04c203ac1ff8219262a3d7a041cb8301d201c43218005022e11740468a9f16c22eec04193ed03961694297408d823e001422e91f905f22fa203cc06b172201e413b85c11daa3c9a03cc8f11502001408b80e904ea01c40e5937080130024119406b971a01ac002811700f223e201bc277098600da02dc05b000901ae268806b1dc209dc791406b800a2a1c5c58ba311ee25f42618b51022e271c08180e700b634d202ec1b304a900e64428011029a1d5200acb9d083227cc00a401fa62a0782006d11f21460692004d2ab0a32023c39f820902450016071801f007200340048005040203a41c881e1046600ec73b8453089e338c5468e7e80771fd43744039801203b2003c007046500360068119027203cc05380d6801b007c004811f01b603a42b180e301da0054006803900760484777403b81c6027c07840398012078400284df1322113c73b400d823e036c074856301c60024076808d0c1219cc00683a10076009c00884c7007100362e0800d07f900e631888d9140e21ec33391030046285c80385dc801b038c26840098012034c08f80db003e03a402e800d02c60b52004c009001a02fc0f9813b05060562004c0bf001a002401c8ee7035e34ba01cc00d0012038c002801f00ba02fc0f9806b0142113c7918f3b1a6a3c6c77783351bd6038401c406b803e01740b5806a817f007c08f805d001a02fc1678cbf00a102fe07181668143038c006866c80d7047c06d801f01d2017406b86430c8200348a1912324f6060200fc0e3003d0036035800d035206b46be400d817e047c06b86430c82036c07180a1001902fe08f80db01c602fa035c11f01c6035c06d80050c82190c03580bfa49203cc00f406b83220994131902b035206b40359247002a03cc0fe40b59a8a1dd42828a90811b080405a805d176a02d407180e90ac6033c1198a9f175a2e740e9845f16c2009c04684e5017e016205ac0b5019f038c00240b581c602d2053c127003d0286074801e811b08cc00a818d083235c402e85c901ca033c046800904020e440538bb50142150c96640e581d20802067c1e102f2033a05fc4e1000901265978b370b722cb201cc53d0a863ce414983910e3234d478d867d040600e201dc01f00ba02fc02480e5161a07fc01d8f2a81cb170479d4049800a007c02e8049017e03941198109029e00240cb808d0256001a0cbc09f051a3c420a7c543172211ac47d4109803e017411982f90256001c08481588257007c29d85430012042426881219e7203a40f081b7156239fa084c01f00ba075404640f1829e065c26c40e59dd20fdc77740bf8092113c002408da49248e408f887901ad012602481b50029017607981388093001402484df006d012600f82331dce03945ce809510d20a5c01b83e1099a0234347403789a23c8a00fc005003e0dac01b8fbd002900de19e844f1e35007e00f80051e2600dc9be8014803f04ac002c049023204e406b80f30c82017400f801523da001200fc11901ae190c320813901e6069c0fb8eed240a007c73e8267156206da02ec049027203cc08c80d7035a068c00a81f901e23f1c90281bc809301747998b0d013e07fc0848f370466012476b80bf07ee3ca42ca8bba817f01747998b0d013e04240ff8f37033608cc0248ed7002a31ec1fb8f291daa285c2ca8205023e3cd406b80bf0c820f4459740bf82420e9c074802280933bb49248009017e29fc6ff853d009206fc79a80e903c5081e2dc80fa83372c3404f93931f6a0f240cbc1970335017602e82cc817f29fc8908dfe80bb170425e8f2100ba02fc52782cb08aa38a205fc2051e6a081c05f8641041502fe05f820b823e035a103c0e904ed02fe3219249017e00c4923800c840b158c100c11f01b507fe04f91ee83f307f40fbcf19051e34ca095c1f71a5e04ac78941f7867a0b8469641d783ee07e40eb81ea83fb09f41b58d2e83af04c40eb41f9867a04ac69241f79a463bdc1708efa808b01140fb8d5306d635920fbc27d05223daa0bdc08712ad02b6056824280cb02b40bd400180ca) (ReplayFast.packedGroup 6 0xb448e404ba5724cc402e81e103c90126a28802e808700ac08f815b0b3a040c09380cd05de050c49485a1004612dc59392b9050e00f46a540358972023a017c25f004500ae00a80271696049c08f815b025e11741198103005600545ac8233024e033405c871f050e36ea015c0150466047c0388a0f039e0b0437786f10dd61b3434f86fd0422051c18981e9143d009e0048027001211dc9814027802a13745038687004e1d2402691f90186024a013c01509ba281c3ab935e804b0a1c0574009802a2d840488009024e1094232811f02b604bc119810300d203341198a3f038e073c16082690dde00f43668bad042616bc02f80d480130054503846500122e72011c30d0baa175c9354021802a00d200cc04d002b008c00c8025002a01bc08b809d0041005600a8446804b00540684019863a005600a80230bd205a40978117088a02cc0a8809d02aa057c05040158056011422690a3002a01140158447085610b42f5844d00ae009c0c2802301ee041c0218019004a00bc2da807b02c9010e022844d01ee041c223804303b605bc761404396ee1a52015c045088e011403c802300063ee407b80330056076c0b7817d262607ec00c89de805700cc00180450046010c029802a808701e4019819d02e200447dc8003008a03b404181c70386001c263827b009500ce0d980788047016c09386410086008c01382bb03660df2011c127027e190c02d812700863f6477a80b30022027c1ce803280272bb40584005800a015c2dc853900260124074823301f6008c5508055146d012682d85b9152e012400280450ac614e407d8233146e040c14c81cf04261b2c37582c10222046c2268f4a809314e482e8539000a004c03b82330206012203bc05b008a01dc03e911f25fa21cc00c80c104ba4b0416f89290055012613b8005008a09ec6a840138b72001411982f9152e17dc02d85630a7218c407d801301d2008c2ad8a3705de028c5ac8853019a0122051c0050b72016c0138cc9165e2374008401391fa03ec02d80450ac614e401581030a3a004c21880b90ada03b451b827b053207aa009c8fd152e03ec17c8b590236004c51b8fa52001004e022805b0a72004c015405585de079a002c0050466031414480bf040e02f406780550a9a028c081811b01922d4c38f827f0316283a051c8f911be074c01e8e8880ab08cc14480cf04660a2429c80a301a6150406b80551a95035e08181310a4a23e2069cd551d1e040c14d40a3a0ea028c70040cf9516299c01e8233116e040c064d2b91a9502f600280c5017e11c411982890b7214e402a8b59142e070447e40058466031414480bf0b7214e45ac8a1711fa046c081859d017a072c97e82c1000a336c37881830e7a0a9c59740bd96b223f42ce82330206046c14480bd014634140e792d1146d03162dc80c9018a2a5a064c0bf0a723d1a062c0c5000214e482e8207017e281c29c8ed508ee01d420d864d242501d623b80752601031605f8233040e16e429c802316b2047c50b815b11fa074c08d8ed50abe11dc37e87572602193418a40bf846616e429c8631031e03140c28027142e008c76a80bf165d03162dc80c504660a2429c8a1711fa008c081827b04ee074c06440c581de081c31880cf0a7208cc14480c508ba063c2dc8011146e3b5425484c705320ca2062c18f046615b41be8419128e078401d80c4819f063c1198185004e045c4fe80cf151628bc58d85f71415033e119803b03c215a40d88e95035611ac30f40a3a0ea4df40518dfa817b02f483a8e00819302f497e8e8e817f15a41d3400583da001205ec1dd000901fe03f8004814f2da4002408b8586001202dc1290009015e0928004808b0374002404381160012019c17500ae0112006c0871231000e0028003001a03cc95c80dd03e5000e0028033001a037402d80f31f964ae40948563089a43040018137245e075c0e381c304f6010c1fc8f6b02623d4a001c0050066003407981b301ba113486080f71f964ae42b1811903b6006c16b81d70006153c0e381c304f6010c1fc8ac302623daa02dc005001a03cc01980dd1f9604a420c913308b64854064817f027a2f1c7b881ef0d2a1132019c005001a03d407980330ac6037495c81df03ae029c89983f10832116c7e5805b017a01c417b80df0466237c5338b53160e2d6408181bb0496346a05ec00501e603d406e8563017a08cc05f859d1cae148c4818631002212ac7f540bf800a351c081820312063b041618ac2817b001407980f501ba08cc47c80b7820616746a340a78e3e2c9c11a8b5281073cfc711845110fd00ce002800d01e6016c041922f1f964ae4008800501e604a406e856303ae071c0e1803300e209ec01e84c71ea5020e002800d025204da02dc005001a03cc0d980f71f964ae409480dd02fe05f401681db030e016c95f88ae801b0014006808309f6022c0ec8149001a020c27d81b48107020c05382f10165029e04180b3013e02861cc8020813f447c851815f030e05da046c11300e2524a041c11902b601e695c802080e3044c035c085141d005e00b88e2801b01ac08c812f024e02cc006839a80d7047c0978127036608da030c10319b2333c2ce80b680bb0014178902c80b703cc02d8fb904f609cc1fc405b81e60082028ccd91bce080c6f1403fa22a06dc25c8a8b007e)) (q (ReplayFast.packedGroup 6 0x54009800f046605740968011010e04742fb803f006d004600a815d010e047401180110016240a008c0230002011429c800508c200362e08e08801308cc00a8009005a002448e80150022008c004800d00020114076800f023a04b400e84391bcd007601181ab001711940054011802a0024006800f0026246c08e80cb036e00dc059400b820600d2004c009147e003c00980090466071c0e780150002158c00e8bad12060b0401186ef0206419a004c2330082009c00286310a72003c014802b0002008c2b180450012002c99882f1002225a42558089115d002e2ce80488013000402280230a7206ac00484650206002a015c029004e004c00781b70076046c015403b802623e2015c00f00763d3a014c029004e0014007802b0063046c07f402b802a0004022856301da008c29c800f0056072c0e780ab0b3a040c023800900c235a46a187c7145500ae07f8015000201142b180ed004614e42ce8103008e00240308d030f8e2ad49328b3a8053004c08540278466009c02080150226001400985392662078450480ed00d62d32013c00f004e00a400a94e0805300540898631141e0bc40144027802a2c1a009c015001e004c01582330ad2074c58385a9004e0162015c0410026054c00c40138082003c009811b00622274015815311ad00ae007823303a615a425b802a806301040078013023608cc2b486310062054c42988d48083016c0004031801e004c08e811b113100ae2d480588027003c1198013005615a40e9855f0a0a0b04378873d12061ee43b68607000a193c2a2842523f5004e0078233002600ae0e984a08027074c3ee400f8466003c000803101ea2a42007c01f0056003c0118a8a801f003c0028a9e801f0054020853900562a2c5338013001e22da020c2890a72010454f8005116e01260818047808e05ac4398d68808f3c2c4c581ea808716340004041800200c400a80e9116e16745334031951600ae54f802b006203b428e81e10162031c000805b008a00ec7378041039a1a22020c001008a02c401880c701da14740f0803b1cde18c4015895f0ac602d42198e668063005454f8a6700620014548825f002a299c000804500b6073401e85631cba2a5a018ca9f002a299c318800100b6158c0188a9110a6033452c4031802a299c000805b008a158c0e6803d152e3974492801514ce000402d815314b20d342b1829d002100ae00a8a66804b03cc000402381d2000200fc0450001003e1778001008a03a42d881030b3a025c005c5c11ad1002684a92b9038e000c0e1800101d20024003801500e200141198001008a119401d8e968013000c2e04001803e002c0158015001222bc481863111be007c093800f001622dc000823301da00b402582f112d2235425b8088803f0054004801f115e026c016401f802a002c004890311e2237c47e801f130e3d7c075401f802a002447888df12061534a47400f801203fa005c015001222dc48188df11f2148c00588d51eb612dc033400b801223e429182330016070c0d880030d2d002e00a800911f222dc00589030a4618c42d981f1140e003c08882790e41003e2d980a505ee05dc0ea813f204629b2005c009116e008400584b9023a23e40048021116e047c119802502b602ca005c8990013005408f800b024e04bc00780090046046c2a6803116b2007c58380411c3218c408290090f82004200fc987031613ec00f4041802a1cea018c015023e002c0ad823300121534093800f0c62008c08d811301da283c17881f10096168458380298112009e25680108017005400786310046002408d85f7140e002ca68808c80170054004854d0046046c039800f004e002c5a94027802a08cc5038631022617dc0e98027215a0be44428011029a13040b04027802a01b2007c0150046003c0044023802a047c01182f9001215341788028804700540118a0715022a7c533847723f1008e0118a9f01621824063947d000a000c5484023953e00545338a970c12008c328800326e9008e23280090f721cdc011811f02b6296425b8080804700543dc854d0e921cdc05d80108013005408f800914ce2a7c011802702b647d45404027802a008c00480b114ce08cc081859d02961a7c80c402380460bbc08f82f90aee008c1778026805315dc013c003014d008e0048023002608ca011c015004603b411980271bd20efc01d8e70804f08cc0118009004e005450389e5153e02c45458631008d009e11980230012047c0278a8a80470054004802315022a7ca478a6680470054004811f13ca008c01682f928d9008e00a8009153e182405889e5023e03b4119808528fa00c400287c70f1607145484009802a009c0898009024e1094232811f02b608cc01180a90052073c1348235007a043c998810a8047005411980270012047c0ad811308ca1094011810b005716c409381328047005408981d3007a09a2004c015004e044c01582330012042c0e98246801300540138113005611dc503802300820024032810f130e19a40864041802a009c089802b08ee281c0cc802280570254013c0150086281c01582ab008600ac0138009008200542d08a0708ca182413a841b03961ee4177804926564282024c11f03ce3b549c34043846600ac08f815b0b3a040c01a8043009a03b4093811f02b6012c024404d802a) (q (ReplayFast.packedGroup 4 0x8e001800b0466008400780050046074c0068d0311f6009c8c740238006002c0108ba08017008c001c003000203d400288fb0066000c00080f50ac6003c1198005020600342ce800b12e64ae4029800701da07aa00ac0150d0d009e00a8470804301040e6401d802a2d2a00cc015140d005e00a817a80270054096401180820362006c01516ad000e00180428013003c08580090466003400080150082044c2b180f3007a15240a9810c801b001407c4009802a042c089800f021e08cc01882be800b004c008810b002a00440898233004600240028987021e08d4000804501fe4ae405b4005800a004c008810a800b005c00a800f0022044c08e8001008a008c29c812d003200340028090803300540ab4017802a08cc0008045004600440898539020202b40968115020616740028cd913163822008c0170022003c004801312e20bdc00e801917590076020813680333da400c9433002a2d4a00cd1150bee1dfc0828ba50f72289a00bc015002200240118019003a009c010898711e6106400b845f11e1008601084731125009e011805308c2008200ec019004609ea00cc01504660004022800900460044007801d0206009c95c8053025a336408d8018804f00240598023000201144c392b9083207ca00ec0410c322262008c15d0166) (ReplayFast.packedGroup 3 0x240018025000a00840058011000e000c007800111f6158c1198ba1001a09fc08d8035146a0afc4b98ba716590046031800780060094002800d11f61194007811b0026003c0038173002216840174007800e03b48ab82f700fd001e0018015046604d40028de700a2001c924808b1f9d004e001800f0236119400a8233026a007c009801b02de379c02882092472377200ac005004600640138015002e002c5c580150032003c04c89be802f130c03a800e802b005400c8017003a47e417c8038804f001447d4023800a2ed200fc01f0043000c002845d004223ec001845d00421194006401f803e008a004c00b0011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32393 : (runProg 6 (evenMask 217) (s32393,get4 s32393 0) p32393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4214,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,(R (R Z5265 u56 56) u120 120),Z974,Z974⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,⟨(R u57 Z3019 57),(R Z7156 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,(R Z6566 u28 28),Z2261,Z2261⟩,⟨Z3373,(R Z7529 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1578 u27 27),Z5710,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2501 u110 110),Z6801,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3618,(R Z7715 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z722 7),(R Z5063 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R (R Z5833 u109 109) u117 117),Z1834,Z1834⟩,⟨Z2694,(R Z6893 u98 98),Z2694,Z2694⟩,⟨Z3808,Z7844,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1051 93),(R (R Z5291 u109 109) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2082 u120 120),Z6350,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,Z7244,Z3115,Z3115⟩⟩,⟨⟨Z291,(R (R (R Z4752 u76 76) u84 84) u90 90),Z291,Z291⟩,⟨(R Z1205 u56 56),(R (R Z5417 u90 90) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2318,(R Z6646 u99 99),Z2318,Z2318⟩,⟨Z3439,Z7577,Z3439,Z3439⟩⟩,⟨⟨Z462,(R Z4941 u90 90),Z462,Z462⟩,⟨Z1639,Z5736,Z1639,Z1639⟩,⟨Z2581,(R Z6829 u28 28),Z2581,Z2581⟩,⟨Z3663,(R (R Z7750 u28 28) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z798 80),(R Z5141 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1871,(R (R Z5854 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2772,(R Z6961 u28 28),Z2772,Z2772⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4523 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R Z5312 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2161,Z6414,Z2161,Z2161⟩,⟨(R u126 Z3201 126),Z7338,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,Z6718,Z2404,Z2404⟩,⟨Z3501,(R Z7608 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z555,(R Z5004 u109 109),Z555,Z555⟩,⟨Z1715,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1715,Z1715⟩,⟨Z2625,(R (R Z6856 u98 98) u99 99),Z2625,Z2625⟩,⟨Z3716,(R Z7772 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5174 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1935,Z5875,Z1935,Z1935⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7022,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4646 u109 109) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z5375 u90 90),Z1125,Z1125⟩,⟨(R u43 Z2244 43),Z6498,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3318,Z7510,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4866 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1487 93),(R Z5680 u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2465,Z6751,Z2465,Z2465⟩,⟨Z3545,(R Z7672 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5030 u109 109),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1818,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1818,Z1818⟩,⟨(R Z2665 u99 99),Z6875,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3775,(R Z7822 u99 99),Z3775,Z3775⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5201 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6018,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7097 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4230,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z982,Z5271,Z982,Z982⟩,⟨(R Z2055 u56 56),(R Z6130 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7169,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,Z6586,Z2282,Z2282⟩,⟨Z3382,(R Z7544 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4905 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1584 91),Z5715,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2515 57),Z6807,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1838,(R (R Z5837 u109 109) u127 127),Z1838,Z1838⟩,⟨(R Z2713 u120 120),Z6897,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3823,Z7849,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4458 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5295 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6366,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3119,(R Z7253 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z295,(R Z4771 u76 76),Z295,Z295⟩,⟨Z1222,(R (R Z5605 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u62 Z2351 62),Z6674,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7584,Z3446,Z3446⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4946 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1644 80),Z5741,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2586,Z6835,Z2586,Z2586⟩,⟨Z3670,(R Z7755 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5149 u84 84) u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1897,(R (R Z5859 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6990,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4559 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5355 u90 90) u109 109),Z1108,Z1108⟩,⟨(R Z2186 u98 98),Z6434,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3208 126),(R Z7358 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4845 u76 76) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1375 91),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,Z6726,Z2415,Z2415⟩,⟨Z3508,(R Z7616 u99 99),Z3508,Z3508⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5008 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1724,Z5769,Z1724,Z1724⟩,⟨Z2640,(R Z6860 u98 98),Z2640,Z2640⟩,⟨Z3735,(R (R Z7800 u98 98) u99 99),Z3735,Z3735⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1953,Z5962,Z1953,Z1953⟩,⟨(R (R Z2876 u120 120) u127 127),Z7028,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z4661 u56 56) u120 120),Z161,Z161⟩,⟨Z1129,(R Z5380 u90 90),Z1129,Z1129⟩,⟨(R u43 Z2248 43),Z6518,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3322,(R Z7515 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z5691,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6757 u99 99),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3551,(R Z7691 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5036,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1822,(R (R Z5819 u109 109) u117 117),Z1822,Z1822⟩,⟨Z2670,Z6880,Z2670,Z2670⟩,⟨Z3782,(R Z7826 u99 99),Z3782,Z3782⟩⟩,⟨⟨Z917,(R (R Z5207 u90 90) u127 127),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6030,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7126,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4242 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z991 u28 28),Z5275,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2067,Z6182,Z2067,Z2067⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7205 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z247,(R (R Z4743 u76 76) u109 109),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6610 u98 98),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3388,(R Z7551 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4914 u84 84),Z440,Z440⟩,⟨Z1606,(R Z5727 u109 109),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6813,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7738 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1863,(R (R Z5844 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R Z2718 u84 84) u120 120),Z6911,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨Z35,Z4475,Z35,Z35⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨Z2136,Z6386,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7268 u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4787 u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1232 u120 120),(R (R Z5628 u109 109) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2360 62),Z6694,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3452,(R (R Z7590 u28 28) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R Z491 u90 90),Z4981,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u80 Z1652 80),(R Z5748 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2608,(R Z6843 u28 28),Z2608,Z2608⟩,⟨Z3691,(R Z7761 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z811,(R Z5155 u84 84),Z811,Z811⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5865 u117 117) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z7003,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3878⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4579 u56 56) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1114,(R Z5363 u90 90),Z1114,Z1114⟩,⟨(R u43 Z2196 43),Z6450,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R Z3233 u64 64),(R Z7491 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4852 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5656,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6738 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3519,Z7627,Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z5013 u109 109),Z621,Z621⟩,⟨Z1734,Z5774,Z1734,Z1734⟩,⟨Z2648,(R Z6865 u99 99),Z2648,Z2648⟩,⟨Z3754,(R Z7810 u98 98),Z3754,Z3754⟩⟩,⟨⟨Z877,(R (R Z5186 u84 84) u127 127),Z877,Z877⟩,⟨(R (R Z1971 u98 98) u110 110),Z5986,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z165,(R (R Z4683 u56 56) u120 120),Z165,Z165⟩,⟨(R u7 Z1139 7),(R (R Z5392 u90 90) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2252 43),(R (R Z6538 u28 28) u98 98),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5696,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u80 Z2487 80),Z6761,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3569,(R Z7695 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5044 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1826,(R Z5823 u109 109),Z1826,Z1826⟩,⟨Z2680,Z6884,Z2680,Z2680⟩,⟨Z3789,(R Z7830 u99 99),Z3789,Z3789⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5244 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2007 71),Z6058,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),(R Z5287 u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2077 u120 120),(R Z6206 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7220 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z270,(R (R (R Z4748 u56 56) u76 76) u120 120),Z270,Z270⟩,⟨Z1193,(R (R Z5413 u90 90) u117 117),Z1193,Z1193⟩,⟨Z2297,(R Z6626 u98 98),Z2297,Z2297⟩,⟨Z3422,Z7565,Z3422,Z3422⟩⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨Z1633,(R (R Z5731 u109 109) u127 127),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R (R Z7744 u28 28) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z5849 u117 117) u127 127),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2741,Z6948,Z2741,Z2741⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4502 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R Z5308 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2154,Z6398,Z2154,Z2154⟩,⟨(R u62 Z3182 62),(R Z7322 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4797 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R (R Z5635 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2367 62),Z6709,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z514 u27 27),(R Z4994 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1672 1),(R Z5752 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6847 u28 28),Z2613,Z2613⟩,⟨Z3710,(R Z7766 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1926,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1926,Z1926⟩,⟨Z2836,(R Z7016 u99 99),Z2836,Z2836⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1119,Z1119⟩,⟨(R u43 Z2210 43),Z6482,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3303 126),Z7499,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R (R Z4860 u76 76) u109 109),Z334,Z334⟩,⟨(R u91 Z1427 91),Z5665,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6744,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3528,(R (R Z7660 u98 98) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z637 93),(R Z5017 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u43 Z1767 43),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2661,Z6869,Z2661,Z2661⟩,⟨Z3760,(R Z7817 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z887,(R (R (R Z5190 u56 56) u84 84) u120 120),Z887,Z887⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z6002 u99 99),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z2945 57),Z7083,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z6554 u28 28),Z2256,Z2256⟩,⟨Z3353,(R Z7525 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R (R Z5705 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2497,Z6795,Z2497,Z2497⟩,⟨Z3613,(R Z7707 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z705,(R (R Z5054 u56 56) u120 120),Z705,Z705⟩,⟨Z1830,(R (R Z5828 u109 109) u117 117),Z1830,Z1830⟩,⟨(R Z2687 u56 56),Z6889,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3801,Z7839,Z3801,Z3801⟩⟩,⟨⟨(R u91 Z961 91),(R Z5260 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2019 71),(R Z6074 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7148 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4215,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z5266,Z976,Z976⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨(R u57 Z3020 57),Z7163,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5401 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R Z6570 u98 98),Z2262,Z2262⟩,⟨Z3375,(R Z7530 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5712,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,⟨Z3619,(R Z7716 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1835,Z1835⟩,⟨Z2695,(R Z6894 u99 99),Z2695,Z2695⟩,⟨Z3809,Z7845,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),Z5292,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,Z6354,Z2083,Z2083⟩,⟨Z3116,Z7245,Z3116,Z3116⟩⟩,⟨⟨Z292,(R (R Z4758 u76 76) u84 84),Z292,Z292⟩,⟨(R Z1206 u56 56),Z5588,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2319,(R Z6650 u99 99),Z2319,Z2319⟩,⟨Z3441,(R Z7578 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z464,(R Z4942 u90 90),Z464,Z464⟩,⟨(R u80 Z1640 80),(R Z5737 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2582,(R Z6831 u98 98),Z2582,Z2582⟩,⟨Z3665,(R (R Z7751 u28 28) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u80 Z799 80),(R Z5142 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1879,(R Z5856 u127 127),Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R Z6964 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4539 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1103,Z1103⟩,⟨Z2162,(R Z6418 u98 98),Z2162,Z2162⟩,⟨(R u126 Z3203 126),Z7339,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4839 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1372 91),(R Z5648 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u43 Z2407 43),(R Z6723 u98 98),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3503,(R Z7612 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z561,Z5005,Z561,Z561⟩,⟨Z1718,(R Z5766 u109 109),Z1718,Z1718⟩,⟨Z2632,(R Z6857 u98 98),Z2632,Z2632⟩,⟨Z3719,(R Z7778 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z5899,Z1937,Z1937⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7023,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4647 u109 109) u127 127),Z141,Z141⟩,⟨Z1126,(R Z5376 u90 90),Z1126,Z1126⟩,⟨(R u43 Z2245 43),(R Z6502 u98 98),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3319,(R Z7512 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4867 u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R (R Z5684 u56 56) u109 109) u120 120),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R Z2475 u64 64),Z6753,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,Z7687,Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5032 u109 109) u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1819,(R Z5788 u127 127),Z1819,Z1819⟩,⟨Z2666,Z6876,Z2666,Z2666⟩,⟨Z3776,(R Z7823 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6022,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7103,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4231,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z983,Z5272,Z983,Z983⟩,⟨Z2057,(R Z6138 u98 98),Z2057,Z2057⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7176,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2285,Z6594,Z2285,Z2285⟩,⟨Z3384,(R Z7545 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R Z4910 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1585 91),(R Z5716 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7729,Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1844,Z5838,Z1844,Z1844⟩,⟨(R (R Z2714 u84 84) u120 120),Z6898,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4459 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5297 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z6370 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3120,(R Z7254 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z296,(R Z4772 u76 76),Z296,Z296⟩,⟨(R Z1229 u84 84),Z5606,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2354 62),Z6682,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,Z7586,Z3447,Z3447⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u80 Z1646 80),(R Z5742 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2590,Z6837,Z2590,Z2590⟩,⟨Z3675,(R Z7758 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5150 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1898,(R (R Z5860 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6991,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4567,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1109,(R (R Z5359 u90 90) u117 117),Z1109,Z1109⟩,⟨(R (R Z2187 u98 98) u110 110),Z6438,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7379 u99 99),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1384 91),(R Z5652 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u43 Z2418 43),Z6734,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3509,(R Z7617 u99 99),Z3509,Z3509⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5009 u56 56) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1726,(R (R Z5771 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2643,(R Z6861 u98 98),Z2643,Z2643⟩,⟨Z3737,(R (R Z7801 u98 98) u99 99),Z3737,Z3737⟩⟩,⟨⟨Z864,(R Z5181 u84 84),Z864,Z864⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R (R Z2877 u117 117) u127 127),Z7035,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4662 u56 56) u120 120),Z162,Z162⟩,⟨(R u7 Z1132 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2249 43),Z6522,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3324,Z7516,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5692 u127 127),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6758,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3564,(R Z7692 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z679 80),(R Z5038 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1823,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1823,Z1823⟩,⟨Z2674,Z6881,Z2674,Z2674⟩,⟨Z3783,(R Z7827 u99 99),Z3783,Z3783⟩⟩,⟨⟨Z921,Z5235,Z921,Z921⟩,⟨(R u7 Z1995 7),Z6031,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R (R Z7129 u28 28) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4243 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z996 u28 28),(R Z5276 u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2069,Z6190,Z2069,Z2069⟩,⟨Z3071,Z7214,Z3071,Z3071⟩⟩,⟨⟨Z267,(R Z4744 u76 76),Z267,Z267⟩,⟨Z1182,(R Z5410 u90 90),Z1182,Z1182⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6614 u98 98),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3390,Z7561,Z3390,Z3390⟩⟩,⟨⟨Z446,(R Z4915 u84 84),Z446,Z446⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5728 u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6814,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1864,(R Z5846 u127 127),Z1864,Z1864⟩,⟨Z2722,Z6916,Z2722,Z2722⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4483 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,(R Z5302 u127 127),Z1089,Z1089⟩,⟨Z2147,Z6390,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7273 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5629 u56 56) u109 109) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),Z6698,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,(R Z7591 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4988 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1659,(R (R Z5749 u117 117) u127 127),Z1659,Z1659⟩,⟨(R Z2610 u98 98),(R Z6844 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3696,(R Z7763 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5156 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5866 u56 56) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R (R Z7009 u98 98) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4586 u127 127),Z88,Z88⟩,⟨Z1115,(R (R Z5365 u90 90) u109 109),Z1115,Z1115⟩,⟨(R u43 Z2198 43),(R Z6462 u98 98),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R Z3234 u64 64),(R Z7494 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4855 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5660 u56 56) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6740 u98 98),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3521,Z7632,Z3521,Z3521⟩⟩,⟨⟨(R Z625 u29 29),Z5014,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1735,(R (R Z5776 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2652,(R Z6866 u99 99),Z2652,Z2652⟩,⟨Z3756,(R Z7812 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z879,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z879,Z879⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5990 u28 28),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4017 u76 76) u109 109)⟩⟩,⟨⟨⟨Z166,(R (R Z4684 u56 56) u120 120),Z166,Z166⟩,⟨(R u7 Z1141 7),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R (R Z6542 u28 28) u99 99),Z2253,Z2253⟩,⟨Z3341,Z7521,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z367 71),(R Z4887 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R (R Z5699 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,Z6766,Z2488,Z2488⟩,⟨Z3570,(R Z7696 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5048 u56 56) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1827,(R (R Z5824 u109 109) u117 117),Z1827,Z1827⟩,⟨Z2681,Z6885,Z2681,Z2681⟩,⟨Z3794,(R Z7831 u99 99),Z3794,Z3794⟩⟩,⟨⟨(R Z943 u27 27),(R Z5254 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2012 71),(R Z6062 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4274 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5288 u109 109) u117 117),Z1046,Z1046⟩,⟨(R Z2079 u120 120),Z6214,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7237,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z288,(R Z4749 u76 76),Z288,Z288⟩,⟨Z1196,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1196,Z1196⟩,⟨Z2304,(R Z6634 u99 99),Z2304,Z2304⟩,⟨Z3427,Z7566,Z3427,Z3427⟩⟩,⟨⟨Z456,Z4931,Z456,Z456⟩,⟨(R u80 Z1635 80),Z5732,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2556 u117 117),(R Z6821 u98 98),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3653,(R (R Z7745 u28 28) u98 98),Z3653,Z3653⟩⟩,⟨⟨(R u80 Z787 80),(R Z5128 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R Z5850 u56 56) u120 120),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨Z2743,(R Z6949 u28 28),Z2743,Z2743⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4503 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R (R Z5309 u117 117) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,Z6402,Z2157,Z2157⟩,⟨(R u62 Z3191 62),(R Z7335 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5640 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),Z6710,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3495,(R Z7595 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4999 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R Z5761 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6848 u98 98),Z2619,Z2619⟩,⟨Z3712,(R Z7767 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1928,Z1928⟩,⟨Z2839,(R Z7017 u99 99),Z2839,Z2839⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4638 u56 56) u109 109) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5371 u90 90),Z1121,Z1121⟩,⟨(R u43 Z2212 43),Z6486,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3306 126),Z7500,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4862 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5669 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6746,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3530,(R Z7668 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5018 u56 56) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u43 Z1773 43),(R Z5784 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2662 u99 99),Z6870,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3762,(R Z7818 u99 99),Z3762,Z3762⟩⟩,⟨⟨Z897,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z897,Z897⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7084,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5397 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R Z6555 u28 28),Z2257,Z2257⟩,⟨Z3357,(R Z7526 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R (R Z4895 u56 56) u76 76) u120 120),Z387,Z387⟩,⟨Z1562,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1562,Z1562⟩,⟨(R u80 Z2498 80),(R Z6796 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3614,(R Z7708 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1831,Z1831⟩,⟨(R Z2689 u56 56),Z6890,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3803,Z7841,Z3803,Z3803⟩⟩,⟨⟨(R Z966 u84 84),Z5261,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z6094,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7150 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4223 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,(R Z5267 u127 127),Z977,Z977⟩,⟨(R Z2053 u56 56),Z6126,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7165,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,(R Z6574 u99 99),Z2279,Z2279⟩,⟨Z3378,(R (R Z7539 u98 98) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4903 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5713 u117 117),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u57 Z2509 57),Z6804,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7723,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1836,Z1836⟩,⟨Z2700,Z6895,Z2700,Z2700⟩,⟨Z3818,Z7846,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),Z5293,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6358,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3117,(R (R Z7250 u28 28) u99 99),Z3117,Z3117⟩⟩,⟨⟨Z293,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z293,Z293⟩,⟨(R Z1207 u56 56),(R (R Z5595 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2320,Z6666,Z2320,Z2320⟩,⟨Z3443,(R Z7581 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z473,(R (R Z4944 u90 90) u109 109),Z473,Z473⟩,⟨(R u80 Z1642 80),(R Z5739 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2584,(R Z6832 u99 99),Z2584,Z2584⟩,⟨Z3666,(R (R Z7752 u28 28) u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5144 u84 84) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1893,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1893,Z1893⟩,⟨(R u62 Z2780 62),Z6976,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4543 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5350 u90 90),Z1105,Z1105⟩,⟨Z2166,(R Z6422 u99 99),Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R (R Z7354 u28 28) u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4841 u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1373 91),(R (R Z5649 u117 117) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2411,(R Z6724 u99 99),Z2411,Z2411⟩,⟨Z3505,(R Z7613 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5006,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1720,(R (R Z5767 u109 109) u127 127),Z1720,Z1720⟩,⟨Z2634,(R Z6858 u98 98),Z2634,Z2634⟩,⟨Z3722,(R (R Z7798 u98 98) u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z853 65),(R Z5176 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1942,Z5954,Z1942,Z1942⟩,⟨(R (R Z2874 u117 117) u120 120),Z7024,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z156,Z4651,Z156,Z156⟩,⟨Z1127,(R Z5377 u90 90),Z1127,Z1127⟩,⟨(R u43 Z2246 43),(R Z6506 u99 99),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3320,Z7513,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4876 u76 76) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z5686 u109 109) u127 127),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6754 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3547,(R (R Z7689 u28 28) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1820,(R Z5817 u109 109),Z1820,Z1820⟩,⟨Z2668,Z6878,Z2668,Z2668⟩,⟨Z3778,(R Z7824 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),Z6026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7107,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4232,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z986,(R Z5273 u117 117),Z986,Z986⟩,⟨Z2058,Z6162,Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z7202,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5406 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u107 107),(R (R Z6602 u98 98) u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,(R Z7547 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4911 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5725 u109 109),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u57 Z2521 57),(R Z6810 u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3641,Z7732,Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5072 u84 84) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1861,(R (R Z5840 u56 56) u120 120),Z1861,Z1861⟩,⟨(R (R Z2715 u84 84) u120 120),Z6899,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z6374 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3121,(R (R Z7265 u98 98) u99 99),Z3121,Z3121⟩⟩,⟨⟨Z298,(R Z4774 u76 76),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5607 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6686,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3449,(R Z7588 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4950 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u80 Z1649 80),(R (R Z5744 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2599,(R (R Z6840 u28 28) u98 98),Z2599,Z2599⟩,⟨Z3689,(R Z7759 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5151 u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1920 u117 117),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6996 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4575 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1112,Z1112⟩,⟨(R (R Z2188 u98 98) u110 110),Z6442,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3231,Z7396,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z328 71),(R Z4847 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1387 91),Z5653,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2420 43),Z6735,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3512,Z7622,Z3512,Z3512⟩⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨Z1729,Z5772,Z1729,Z1729⟩,⟨Z2644,(R Z6862 u98 98),Z2644,Z2644⟩,⟨Z3738,(R Z7808 u98 98),Z3738,Z3738⟩⟩,⟨⟨Z873,(R (R Z5182 u84 84) u127 127),Z873,Z873⟩,⟨Z1960,Z5978,Z1960,Z1960⟩,⟨(R u57 Z2938 57),Z7036,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4003 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4663 u56 56) u120 120),Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R Z5390 u90 90) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2250 43),Z6526,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,Z7517,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4881 u76 76) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5693,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2485,Z6759,Z2485,Z2485⟩,⟨Z3566,(R Z7693 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5039 u56 56) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1824,(R Z5821 u109 109),Z1824,Z1824⟩,⟨Z2675,Z6882,Z2675,Z2675⟩,⟨Z3786,(R Z7828 u99 99),Z3786,Z3786⟩⟩,⟨⟨(R Z938 u27 27),(R Z5239 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1996 7),Z6034,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z7130 u28 28) u99 99),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,(R (R Z4159 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4244 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5285 u109 109),Z1023,Z1023⟩,⟨Z2071,(R Z6194 u28 28),Z2071,Z2071⟩,⟨(R Z3092 u64 64),Z7216,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z268,(R Z4745 u76 76),Z268,Z268⟩,⟨Z1184,(R (R Z5411 u90 90) u127 127),Z1184,Z1184⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6618 u98 98),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3413,Z7562,Z3413,Z3413⟩⟩,⟨⟨Z450,(R (R (R Z4918 u56 56) u84 84) u120 120),Z450,Z450⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5729 u56 56) u109 109) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6815,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R (R Z7742 u28 28) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5086 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1092,(R (R Z5304 u56 56) u120 120),Z1092,Z1092⟩,⟨Z2149,Z6394,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7274 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4793 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5630 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),Z6702,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,(R Z7592 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z493,(R Z4990 u127 127),Z493,Z493⟩,⟨(R u1 Z1663 1),(R (R Z5750 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u98 98),(R Z6845 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3707,(R Z7764 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5165 u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1924,Z1924⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7010 u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4627 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z5366 u90 90),Z1116,Z1116⟩,⟨(R u43 Z2207 43),(R Z6466 u99 99),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R Z3235 u64 64),Z7496,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5661,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6741 u99 99),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3524,Z7641,Z3524,Z3524⟩⟩,⟨⟨(R u93 Z628 93),Z5015,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1736,Z5777,Z1736,Z1736⟩,⟨Z2657,(R Z6867 u99 99),Z2657,Z2657⟩,⟨Z3758,(R Z7813 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z882,(R (R Z5188 u84 84) u117 117),Z882,Z882⟩,⟨(R Z1974 u110 110),Z5994,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2943 57),(R Z7046 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4699 u56 56) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z6546 u28 28),Z2254,Z2254⟩,⟨Z3351,(R (R Z7523 u28 28) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4888 u76 76) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2489 80),Z6767,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3610,(R Z7698 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1828,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1828,Z1828⟩,⟨Z2682,Z6887,Z2682,Z2682⟩,⟨Z3799,(R Z7832 u99 99),Z3799,Z3799⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5255 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2013 71),(R Z6063 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4292 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2080 u120 120),Z6218,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3106,(R Z7238 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z289,(R (R Z4750 u76 76) u127 127),Z289,Z289⟩,⟨Z1199,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1199,Z1199⟩,⟨Z2310,(R Z6638 u99 99),Z2310,Z2310⟩,⟨Z3433,(R Z7568 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z459,(R (R Z4934 u56 56) u120 120),Z459,Z459⟩,⟨Z1637,(R Z5734 u117 117),Z1637,Z1637⟩,⟨Z2560,(R Z6822 u99 99),Z2560,Z2560⟩,⟨Z3658,(R (R Z7746 u28 28) u98 98),Z3658,Z3658⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1869 u99 99),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2744,Z6957,Z2744,Z2744⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4504 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R (R Z5310 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2159,Z6406,Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7336 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4826 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5642 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z548,(R Z5001 u127 127),Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z5763 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6849 u99 99),Z2620,Z2620⟩,⟨Z3713,(R Z7768 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R Z5172 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1929,(R (R Z5871 u117 117) u127 127),Z1929,Z1929⟩,⟨(R Z2848 u56 56),(R Z7018 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R Z5372 u90 90) u127 127),Z1123,Z1123⟩,⟨Z2242,Z6490,Z2242,Z2242⟩,⟨(R (R Z3315 u120 120) u127 127),Z7501,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4864 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1476 93),Z5670,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2454,Z6748,Z2454,Z2454⟩,⟨Z3531,(R Z7669 u99 99),Z3531,Z3531⟩⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨(R u43 Z1779 43),(R (R Z5785 u117 117) u127 127),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2663 u99 99),Z6871,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3763,(R Z7819 u99 99),Z3763,Z3763⟩⟩,⟨⟨Z909,(R Z5197 u90 90),Z909,Z909⟩,⟨(R u7 Z1981 7),Z6010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7091,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4054⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4721 u56 56) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5398 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R Z6558 u28 28),Z2258,Z2258⟩,⟨Z3359,(R Z7527 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1563,(R Z5707 u127 127),Z1563,Z1563⟩,⟨(R u80 Z2499 80),(R Z6798 u98 98),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3615,(R Z7713 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z719 7),(R Z5060 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,(R (R Z5831 u109 109) u127 127),Z1832,Z1832⟩,⟨Z2690,(R Z6891 u28 28),Z2690,Z2690⟩,⟨Z3805,Z7842,Z3805,Z3805⟩⟩,⟨⟨Z971,Z5262,Z971,Z971⟩,⟨(R Z2024 u99 99),Z6098,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7153 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4227,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,(R Z5269 u109 109),Z980,Z980⟩,⟨(R Z2054 u56 56),Z6127,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),Z7167,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5403 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,Z6582,Z2280,Z2280⟩,⟨Z3380,(R Z7542 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R Z4904 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1581 93),(R (R Z5714 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2512 57),Z6805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7724,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5067 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1837,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1837,Z1837⟩,⟨Z2706,Z6896,Z2706,Z2706⟩,⟨Z3821,Z7848,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z6362 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,(R Z7252 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z294,(R (R Z4768 u76 76) u90 90),Z294,Z294⟩,⟨Z1210,(R Z5604 u117 117),Z1210,Z1210⟩,⟨Z2321,Z6669,Z2321,Z2321⟩,⟨Z3445,Z7583,Z3445,Z3445⟩⟩,⟨⟨Z484,(R Z4945 u90 90),Z484,Z484⟩,⟨Z1643,(R (R Z5740 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2585,Z6834,Z2585,Z2585⟩,⟨Z3668,(R (R Z7753 u28 28) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1894,(R Z5858 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2781 62),Z6980,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4544 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,(R Z5352 u90 90),Z1106,Z1106⟩,⟨(R (R Z2183 u98 98) u110 110),Z6430,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u126 Z3206 126),(R Z7357 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4842 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1374 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u43 Z2413 43),Z6725,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3506,(R Z7614 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z570 u28 28),Z5007,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨Z2635,(R Z6859 u98 98),Z2635,Z2635⟩,⟨Z3733,(R (R Z7799 u98 98) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),(R Z5178 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7026,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4659 u117 117),Z159,Z159⟩,⟨Z1128,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1128,Z1128⟩,⟨(R u43 Z2247 43),Z6514,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3321,(R Z7514 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4877 u76 76) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5690 u56 56) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6756 u98 98),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3550,(R (R Z7690 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z677 u30 30),(R Z5034 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1821,(R Z5818 u109 109),Z1821,Z1821⟩,⟨Z2669,Z6879,Z2669,Z2669⟩,⟨Z3780,(R Z7825 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5206 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6029,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7124,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R (R Z5274 u56 56) u120 120),Z989,Z989⟩,⟨Z2061,Z6178,Z2061,Z2061⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7204,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6606 u98 98),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3386,(R Z7550 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4913 u84 84) u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5726 u109 109),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u57 Z2522 57),(R Z6811 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,(R Z7737 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5078 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1862,Z5841,Z1862,Z1862⟩,⟨(R (R Z2717 u84 84) u120 120),Z6900,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4474,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5300 u56 56) u120 120),Z1082,Z1082⟩,⟨(R (R Z2131 u107 107) u109 109),Z6378,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3123,(R Z7267 u98 98),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5614 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),Z6690,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,(R (R Z7589 u28 28) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4951 u90 90) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1650,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1650,Z1650⟩,⟨(R Z2607 u98 98),(R (R Z6841 u28 28) u99 99),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3690,(R Z7760 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),(R Z6998 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4578 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R (R Z5362 u90 90) u127 127),Z1113,Z1113⟩,⟨(R u43 Z2194 43),Z6446,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R Z3232 u64 64),Z7490,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4851 u76 76) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5655 u109 109),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2425,Z6737,Z2425,Z2425⟩,⟨Z3517,Z7623,Z3517,Z3517⟩⟩,⟨⟨(R Z620 u29 29),(R Z5011 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1732,(R Z5773 u127 127),Z1732,Z1732⟩,⟨Z2646,(R Z6864 u99 99),Z2646,Z2646⟩,⟨Z3739,(R Z7809 u98 98),Z3739,Z3739⟩⟩,⟨⟨Z875,(R (R (R Z5184 u56 56) u84 84) u120 120),Z875,Z875⟩,⟨Z1966,Z5982,Z1966,Z1966⟩,⟨(R u57 Z2939 57),Z7039,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨Z164,Z4676,Z164,Z164⟩,⟨(R u7 Z1137 7),(R (R Z5391 u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2251 43),Z6530,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,Z7518,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5695 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2486,Z6760,Z2486,Z2486⟩,⟨Z3568,(R Z7694 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z683,Z5040,Z683,Z683⟩,⟨Z1825,(R (R Z5822 u109 109) u127 127),Z1825,Z1825⟩,⟨Z2676,Z6883,Z2676,Z2676⟩,⟨Z3787,(R Z7829 u99 99),Z3787,Z3787⟩⟩,⟨⟨Z940,Z5241,Z940,Z940⟩,⟨(R u7 Z1997 7),Z6050,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2965,(R Z7132 u28 28),Z2965,Z2965⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R Z5286 u109 109),Z1030,Z1030⟩,⟨Z2074,(R Z6202 u98 98),Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4747 u76 76) u117 117),Z269,Z269⟩,⟨Z1187,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1187,Z1187⟩,⟨(R Z2294 u76 76),(R Z6622 u98 98),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3420,Z7563,Z3420,Z3420⟩⟩,⟨⟨Z452,(R Z4921 u90 90),Z452,Z452⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5730 u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6816,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R (R Z7743 u28 28) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5848 u117 117),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2740,Z6926,Z2740,Z2740⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1095,Z1095⟩,⟨Z2151,Z6397,Z2151,Z2151⟩,⟨(R u62 Z3181 62),Z7309,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R (R Z5631 u109 109) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2365 62),Z6705,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,(R Z7593 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u43 Z500 43),Z4991,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u1 Z1666 1),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u98 98),(R Z6846 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3708,(R Z7765 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5167 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5868 u127 127),Z1925,Z1925⟩,⟨Z2825,(R Z7015 u98 98),Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R Z5369 u90 90) u117 117),Z1118,Z1118⟩,⟨(R u43 Z2209 43),Z6470,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u126 Z3302 126),Z7497,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4858 u76 76) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5664 u109 109),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6743,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3527,(R Z7648 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z631 93),Z5016,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1738,(R (R Z5780 u56 56) u120 120),Z1738,Z1738⟩,⟨(R Z2660 u99 99),(R Z6868 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3759,(R Z7814 u98 98),Z3759,Z3759⟩⟩,⟨⟨Z884,(R (R (R Z5189 u84 84) u117 117) u127 127),Z884,Z884⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5998 u98 98),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2944 57),Z7082,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4700 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R (R Z5395 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z6550 u28 28),Z2255,Z2255⟩,⟨Z3352,(R (R Z7524 u28 28) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4889 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1546 126),(R (R Z5704 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2490 80),Z6793,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3611,(R (R Z7705 u98 98) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5053 u117 117) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1829,(R (R Z5827 u109 109) u127 127),Z1829,Z1829⟩,⟨Z2686,Z6888,Z2686,Z2686⟩,⟨Z3800,Z7834,Z3800,Z3800⟩⟩,⟨⟨(R u91 Z958 91),Z5258,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2018 71),Z6066,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7145 u98 98) u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4296 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u29 29),(R Z5290 u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2081 u120 120),Z6226,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3114,(R Z7241 u99 99),Z3114,Z3114⟩⟩,⟨⟨Z290,(R (R Z4751 u76 76) u84 84),Z290,Z290⟩,⟨Z1203,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1203,Z1203⟩,⟨Z2316,(R Z6642 u99 99),Z2316,Z2316⟩,⟨Z3437,(R Z7571 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z460,(R Z4939 u90 90),Z460,Z460⟩,⟨(R u80 Z1638 80),(R (R Z5735 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2576,Z6826,Z2576,Z2576⟩,⟨Z3661,(R (R Z7749 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5140 u84 84) u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1870 u98 98),(R Z5852 u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2745,Z6958,Z2745,Z2745⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4515,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2160,(R Z6410 u28 28),Z2160,Z2160⟩,⟨(R u126 Z3200 126),Z7337,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4828 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u28 28),(R (R Z5644 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2402 43),Z6714,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3500,(R (R Z7605 u98 98) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z550,Z5002,Z550,Z550⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5764 u109 109) u117 117),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2623,Z6852,Z2623,Z2623⟩,⟨Z3715,(R (R Z7769 u98 98) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z843 65),(R Z5173 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1931,Z1931⟩,⟨(R Z2850 u56 56),(R Z7021 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5374 u90 90) u109 109),Z1124,Z1124⟩,⟨(R u43 Z2243 43),(R Z6494 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3317,(R Z7502 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1481 93),(R Z5671 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2459,Z6750,Z2459,Z2459⟩,⟨Z3534,(R Z7671 u99 99),Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z5020 u127 127),Z657,Z657⟩,⟨Z1788,(R (R Z5786 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2664 u99 99),Z6874,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3764,(R Z7820 u99 99),Z3764,Z3764⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5198 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6014,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),Z7096,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4722 u56 56) u120 120),Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,(R Z6562 u28 28),Z2260,Z2260⟩,⟨Z3372,(R Z7528 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5709 u109 109),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u80 Z2500 80),(R Z6799 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3616,(R Z7714 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z720 7),(R Z5062 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1833,Z1833⟩,⟨(R Z2691 u56 56),Z6892,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3806,Z7843,Z3806,Z3806⟩⟩,⟨⟨Z973,(R Z5264 u117 117),Z973,Z973⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨Z3018,(R Z7154 u99 99),Z3018,Z3018⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32393 ok32393)
