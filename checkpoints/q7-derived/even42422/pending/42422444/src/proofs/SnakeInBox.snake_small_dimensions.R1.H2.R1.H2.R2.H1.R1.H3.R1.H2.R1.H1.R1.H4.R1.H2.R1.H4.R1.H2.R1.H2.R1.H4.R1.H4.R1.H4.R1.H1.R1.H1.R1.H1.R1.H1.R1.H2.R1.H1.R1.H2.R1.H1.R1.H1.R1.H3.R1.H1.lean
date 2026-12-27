import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s23150 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130507971080994852) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 909834889216999492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16644776136) (lf 3350935)) (node (node (lf 3288604689) (lf 1044916484389896200) (lf 3288604689) (lf 3288604689)) (lf 105015911211163) (lf 61029808136231) (lf 9150359765465805717532)) (node (node (lf 88521223397525) (lf 8559955859918876213260) (lf 88521223397525) (lf 88521223397525)) (lf 15235342531) (lf 909417) (lf 139653412798566)) (node (node (lf 8338730055520019054755) (lf 101165807943712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 981897982156300482) (lf 9445858999802391134396) (lf 1130491476795719692))) (node (node (node (lf 4630585349) (lf 1130534359494672422) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 7969885260326791331908) (lf 12819243183) (lf 12819243183)) (lf 14832738461) (lf 3277151)) (node (node (lf 10403111059) (lf 90166262005768) (lf 10403111059) (lf 10403111059)) (lf 11732417495893935505438) (lf 9076870067985174806694) (lf 8043618180232095678508)) (node (node (lf 2214846491) (lf 6125057704176870785044) (lf 2214846491) (lf 2214846491)) (lf 918844288368394372) (lf 2056371) (lf 9150620994035402981440)) (node (node (lf 126455515504802) (lf 855785095276511268) (lf 126455515504802) (lf 126455515504802)) (lf 1062962225558880396) (lf 17249067201) (lf 1130500273425743892))) (node (node (node (lf 9887797121270329483268) (lf 1130534360165761072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 532529) (lf 123709823844512) (lf 109962706092076)) (node (node (lf 152834129715218) (lf 1071953475719790600) (lf 152834129715218) (lf 152834129715218)) (lf 1144019321196232862) (lf 136904835899593) (lf 9372062976718496792620)) (node (node (lf 855771900802187414) (lf 8560081965106489327636) (lf 855771900802187414) (lf 855771900802187414)) (lf 126457663250626) (lf 17114783975) (lf 9150593986731289870426)) (node (node (lf 3959791659) (lf 8560081975002093977638) (lf 3959791659) (lf 3959791659)) (lf 16040714443) (lf 3326217) (lf 1130512368188047382))) (node (node (node (lf 1216014783430770704) (lf 138001997611078) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 294932) (lf 57181383442468) (lf 112163608428616)) (node (node (lf 120407060603027) (lf 127550328913928) (lf 120407060603027) (lf 120407060603027)) (lf 141300197630113) (lf 909415) (lf 139651399532616)) (node (node (lf 1008911880453079196) (lf 828753600967917590) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 119310502125765) (lf 9445854496202495295672) (lf 137999849668616)) (node (node (lf 26391299309604) (lf 882806693846089776) (lf 26391299309604) (lf 26391299309604)) (lf 6376071239) (lf 3195163) (lf 1130534358689366042)))) (node (node (node (node (lf 548899) (lf 137999715909668) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 1071964475802632260) (lf 3288719403) (lf 3288719403)) (lf 6308978762) (lf 3162439)) (node (node (lf 11879456909) (lf 792716001010696200) (lf 11879456909) (lf 11879456909)) (lf 9224227824150619963546) (lf 135805726957799) (lf 9150449837458353291292)) (node (node (lf 103914386186381) (lf 828752500785184780) (lf 103914386186381) (lf 103914386186381)) (lf 5167947843) (lf 7382827056) (lf 9371864826031473524794)) (node (node (lf 6778363941) (lf 828753601907441700) (lf 6778363941) (lf 6778363941)) (lf 119860593516738) (lf 69826908110942) (lf 1130500272888872972))) (node (node (node (lf 10000375941) (lf 1130511270018580522) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 8560262136579375169606) (lf 16040452267) (lf 16040452267)) (lf 6510338079) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 101166210138120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691405487) (lf 7047274569) (lf 9150449846254446313516)) (node (node (lf 2080595991) (lf 7969732111551181389844) (lf 2080595991) (lf 2080595991)) (lf 1026932878649892996) (lf 9224480056518695862450) (lf 8265123239698251857992)) (node (node (lf 3288653861) (lf 101166076379172) (lf 3288653861) (lf 3288653861)) (lf 1695823) (lf 1157564758855778496) (lf 1130514567077117972))) (node (node (node (lf 112711552868493) (lf 16845832286) (lf 112711552868493) (lf 112711552868493)) (lf 105564995961004) (lf 1859683) (lf 1523770)) (node (node (lf 1294487) (lf 111063023042568) (lf 1294487) (lf 1294487)) (lf 4362584096) (lf 7449894987) (lf 126456320278586)) (node (node (lf 10625756950164884652048) (lf 909828289731313684) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5973286983) (lf 8121139288) (lf 9371981937213971415130)) (node (node (lf 102815948431523) (lf 909828290939273254) (lf 102815948431523) (lf 102815948431523)) (lf 6510190665) (lf 3260685) (lf 1130534358420930582))) (node (node (node (lf 1433759) (lf 1130534362850115672) (lf 1433759) (lf 1433759)) (lf 2031801) (lf 130307766132933) (lf 123158993305676)) (node (node (lf 120409073868947) (lf 5903624713299868942348) (lf 120409073868947) (lf 120409073868947)) (lf 9445602263833815416992) (lf 8523735087) (lf 136353133035596)) (node (node (lf 2617548835) (lf 972878684648833046) (lf 2617548835) (lf 2617548835)) (lf 118760746303684) (lf 2105595) (lf 138001460477960)) (node (node (lf 97318390292621) (lf 101166881685552) (lf 97318390292621) (lf 97318390292621)) (lf 6375923735) (lf 3244321) (lf 1130500274231050272)))) (node (node (node (node (lf 1597573) (lf 134702523793446) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 1044943977549987910) (lf 3154468903) (lf 3154468903)) (lf 1126020867820241098) (lf 3162443)) (node (node (lf 1543675923) (lf 747685501624123400) (lf 1543675923) (lf 1543675923)) (lf 12685107357) (lf 135805324288167) (lf 102266124582956)) (node (node (lf 103914386137229) (lf 882806691430170636) (lf 103914386137229) (lf 103914386137229)) (lf 97926681079912863791333380) (lf 2007267) (lf 9371954898024021098554)) (node (node (lf 125905692565637) (lf 8560036937906308562980) (lf 125905692565637) (lf 125905692565637)) (lf 42336231399437) (lf 141304358887615) (lf 1130512367516958732))) (node (node (node (lf 13221666949) (lf 138000118562858) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 6510338137) (lf 109961632350236)) (node (node (lf 172037) (lf 91265773649928) (lf 172037) (lf 172037)) (lf 140200686117023) (lf 860261) (lf 9371846803936382615596)) (node (node (lf 6375596055) (lf 828753600833699860) (lf 6375596055) (lf 6375596055)) (lf 12027736546106405347394) (lf 8523817079) (lf 8486484170782192386124)) (node (node (lf 7046832167) (lf 7969885242734605287460) (lf 7046832167) (lf 7046832167)) (lf 909391) (lf 3227907) (lf 1130491477466808342))) (node (node (node (lf 918820095555379332) (lf 1130514569895690302) (lf 918820095555379332) (lf 918820095555379332)) (lf 105564995944592) (lf 15504023779) (lf 1785946)) (node (node (lf 50029725442067) (lf 130854232637448) (lf 50029725442067) (lf 50029725442067)) (lf 106115691421857) (lf 7382777930) (lf 112163071557696)) (node (node (lf 123705863954589) (lf 7453367392674450538516) (lf 123705863954589) (lf 123705863954589)) (lf 5973286981) (lf 136905775456441) (lf 9371981942711529554020)) (node (node (lf 102266259734699) (lf 1071957877524906022) (lf 102266259734699) (lf 102266259734699)) (lf 12396644405983100600336) (lf 3244303) (lf 1130496975293464602))) (node (node (node (lf 1187857) (lf 738671705165299720) (lf 1187857) (lf 1187857)) (lf 34638576115739) (lf 9003074085041039229092) (lf 123159932829786)) (node (node (lf 981886983818403986) (lf 6493920523659648335884) (lf 981886983818403986) (lf 981886983818403986)) (lf 5033746499) (lf 140203773452495) (lf 136354072559706)) (node (node (lf 11476967587) (lf 828750302701420570) (lf 11476967587) (lf 11476967587)) (lf 1663051) (lf 2105581) (lf 138003205521416)) (node (node (lf 130304007577765) (lf 8781541988576371720240) (lf 130304007577765) (lf 130304007577765)) (lf 729161) (lf 3260711) (lf 1130512368859136032)))) (node (node (node (node (lf 106663500726404) (lf 1130512369261789222) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468967) (lf 1044953873154637912) (lf 7449468967) (lf 7449468967)) (lf 14832853197) (lf 3244369)) (node (node (lf 10134659219) (lf 792723697592205320) (lf 10134659219) (lf 10134659219)) (lf 864795044787617948) (lf 131407143297191) (lf 125355869110316)) (node (node (lf 8117414157133615939724) (lf 8560181039900245147660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 112713432342661) (lf 2023635) (lf 8486484164185122619456)) (node (node (lf 1026915284114751620) (lf 7305703376888051138596) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 121509793800333) (lf 1153061709118619838) (lf 1130485979774369812))) (node (node (node (lf 1155085) (lf 1130512369932877872) (lf 1155085) (lf 1155085)) (lf 4362477615) (lf 53332622901280) (lf 136349911810076)) (node (node (lf 10000416900) (lf 882802288551657480) (lf 10000416900) (lf 10000416900)) (lf 1144019871287689390) (lf 860233) (lf 9371954890327439704108)) (node (node (lf 12819112095) (lf 828755799856988180) (lf 12819112095) (lf 12819112095)) (lf 113263121064130) (lf 1040503) (lf 9371954907919625748556)) (node (node (lf 7046733833) (lf 828755801064947750) (lf 7046733833) (lf 7046733833)) (lf 6375989319) (lf 3178761) (lf 1130500273559961622))) (node (node (node (lf 647185) (lf 1130512371275055172) (lf 647185) (lf 647185)) (lf 12550824083) (lf 15504007331) (lf 2031736)) (node (node (lf 10404369013426501156891) (lf 972886377069330440) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 141300197744817) (lf 15906676909) (lf 136352327729216)) (node (node (lf 123708011454621) (lf 972858889681436692) (lf 123708011454621) (lf 123708011454621)) (lf 57729259970569) (lf 9445854497302812360920) (lf 137998775795720)) (node (node (lf 26941055131685) (lf 1044926379995152422) (lf 26941055131685) (lf 26941055131685)) (lf 5973254165) (lf 3162391) (lf 1130511268944838682))) (node (node (node (lf 139277) (lf 882786895388639240) (lf 139277) (lf 139277)) (lf 105016045559979) (lf 1892455) (lf 136354475212896)) (node (node (lf 18143888236557) (lf 7305577262904345001996) (lf 18143888236557) (lf 18143888236557)) (lf 14161584323) (lf 131407076245678) (lf 139653010145376)) (node (node (lf 12013854883) (lf 6125057710773940551712) (lf 12013854883) (lf 12013854883)) (lf 6107521091) (lf 2007229) (lf 1103463281961631756)) (node (node (lf 130303739076749) (lf 882809992917844030) (lf 130303739076749) (lf 130303739076749)) (lf 8120967257) (lf 3162431) (lf 1130494776941264932))))) (node (node (node (node (node (lf 548869) (lf 1130511269615927332) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 972885284000301124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136354476007624) (lf 3195205)) (node (node (lf 270353) (lf 1071938082556772360) (lf 270353) (lf 270353)) (lf 102816351084699) (lf 4353927054535982596166) (lf 105563585773596)) (node (node (lf 88521223397517) (lf 8781316788803793485836) (lf 88521223397517) (lf 88521223397517)) (lf 14161633475) (lf 7449944113) (lf 139654620758136)) (node (node (lf 1351717) (lf 8560181050895361425440) (lf 1351717) (lf 1351717)) (lf 113263389532354) (lf 2089087) (lf 1130493675819008012))) (node (node (node (lf 1409392645) (lf 1130500274902138922) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 8560181070686570725444) (lf 16040468655) (lf 16040468655)) (lf 6510338139) (lf 3318163)) (node (node (lf 12013723795) (lf 1044925280483049480) (lf 12013723795) (lf 12013723795)) (lf 96114251527134608856825886) (lf 1908841) (lf 8412553061706957799468)) (node (node (lf 2214846487) (lf 6272631656766815633428) (lf 2214846487) (lf 2214846487)) (lf 8412634141899923931268) (lf 1859795) (lf 9371981922920320254016)) (node (node (lf 15436406946) (lf 882806693040783396) (lf 15436406946) (lf 15436406946)) (lf 1062970472097464460) (lf 17249018081) (lf 134702523645972))) (node (node (node (lf 9887797121271134814221) (lf 138001461477438) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751783085) (lf 140752589652128) (lf 112161729380396)) (node (node (lf 10604437650) (lf 104465953177608) (lf 10604437650) (lf 10604437650)) (lf 1581121) (lf 128108541542600) (lf 109963645616186)) (node (node (lf 1318945) (lf 855785094202769428) (lf 1318945) (lf 1318945)) (lf 1646665) (lf 139654621749478) (lf 9371954915616207143002)) (node (node (lf 3959808043) (lf 855785095410728998) (lf 3959808043) (lf 3959808043)) (lf 16040714439) (lf 3178765) (lf 1130514567211335702))) (node (node (node (lf 1302673) (lf 1130534361642156102) (lf 1302673) (lf 1302673)) (lf 1573049) (lf 55531914428452) (lf 123158724870216)) (node (node (lf 120409073885339) (lf 1071984262045827080) (lf 120409073885339) (lf 120409073885339)) (lf 9445602264933595545776) (lf 1040495) (lf 119860458373196)) (node (node (lf 1008911880453079184) (lf 828759098526138390) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 128106595147973) (lf 2089211) (lf 138000118136840)) (node (node (lf 24741830492172) (lf 891813893100847152) (lf 24741830492172) (lf 24741830492172)) (lf 6376071191) (lf 3244315) (lf 1130493677161185312)))) (node (node (node (node (lf 1161964990027153412) (lf 1130534359360454692) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288719399) (lf 909835988728627270) (lf 3288719399) (lf 3288719399)) (lf 6308978714) (lf 3211591)) (node (node (lf 11879587985) (lf 101165136265224) (lf 11879587985) (lf 11879587985)) (lf 9224218816401005428890) (lf 131407277777095) (lf 9371954881531346681884)) (node (node (lf 121506572230797) (lf 828753600296828940) (lf 121506572230797) (lf 121506572230797)) (lf 5167980613) (lf 974947) (lf 8265123232001670463546)) (node (node (lf 827429) (lf 7305658340891777351716) (lf 827429) (lf 827429)) (lf 1679437) (lf 69826908110910) (lf 138001058463756))) (node (node (node (lf 11074117765) (lf 1130512369530224682) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1044953867785846872) (lf 12819226791) (lf 12819226791)) (lf 8523604059) (lf 3219847)) (node (node (lf 1220629) (lf 882796790993436680) (lf 1220629) (lf 1220629)) (lf 106115691405471) (lf 860263) (lf 9371810775139363586092)) (node (node (lf 4228112411) (lf 738671709057744916) (lf 4228112411) (lf 4228112411)) (lf 1630279) (lf 2040053) (lf 9371927884122838220872)) (node (node (lf 2617548809) (lf 1044936279626416164) (lf 2617548809) (lf 2617548809)) (lf 647243) (lf 3187075) (lf 137998642167828))) (node (node (node (lf 112710479093893) (lf 138004682702958) (lf 112710479093893) (lf 112710479093893)) (lf 97318457409680) (lf 6913040483) (lf 1572928)) (node (node (lf 10604437650) (lf 118759604551688) (lf 10604437650) (lf 10604437650)) (lf 35738289045536) (lf 7449894955) (lf 136351925076026)) (node (node (lf 87046201075363972919820304) (lf 101165002637332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7047028807) (lf 8121024600) (lf 9372063002007264231514)) (node (node (lf 102816082649251) (lf 972878685722574886) (lf 102816082649251) (lf 102816082649251)) (lf 630857) (lf 3326221) (lf 1130491477735243802))) (node (node (node (lf 1695903) (lf 138004682096734) (lf 1695903) (lf 1695903)) (lf 16644571321) (lf 130307766132901) (lf 125358016593996)) (node (node (lf 837756402579759250) (lf 6051198665889813790732) (lf 837756402579759250) (lf 837756402579759250)) (lf 1597507) (lf 8523735143) (lf 139651667968076)) (node (node (lf 2885984291) (lf 1071957876451164182) (lf 2885984291) (lf 2885984291)) (lf 127556839325892) (lf 2056429) (lf 138001863180296)) (node (node (lf 95119232770189) (lf 1044936280431722544) (lf 95119232770189) (lf 95119232770189)) (lf 7986733079) (lf 3277089) (lf 138001058627616)))) (node (node (node (node (lf 1335443) (lf 138001058676774) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 1071965575314260038) (lf 4228243499) (lf 4228243499)) (lf 1126020867820241050) (lf 3195211)) (node (node (lf 1812111379) (lf 891800691847462920) (lf 1812111379) (lf 1812111379)) (lf 12953559213) (lf 128108608413863) (lf 105564659515436)) (node (node (lf 6936696433977169445004) (lf 891813890684928012) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 125907571876035) (lf 2007251) (lf 9371981919621785370682)) (node (node (lf 94569074278532) (lf 8781397866791225835556) (lf 94569074278532) (lf 94569074278532)) (lf 5167947789) (lf 140204310388927) (lf 1130514566540247052))) (node (node (node (lf 13221798021) (lf 1130534359763107882) (lf 13221798021) (lf 13221798021)) (lf 3288719405) (lf 53332690018337) (lf 112160655638556)) (node (node (lf 85771907383428) (lf 1044926379994693640) (lf 85771907383428) (lf 85771907383428)) (lf 140200551866543) (lf 8121032805) (lf 9150566939844758159404)) (node (node (lf 6375858207) (lf 747678908312502292) (lf 6375858207) (lf 6375858207)) (lf 113812943986883) (lf 8121147495) (lf 9150566957436944203852)) (node (node (lf 7046750217) (lf 972867685774458916) (lf 7046750217) (lf 7046750217)) (lf 5302214727) (lf 3252619) (lf 1130493676490096662))) (node (node (node (lf 918828891648401540) (lf 138001460740158) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 15369789635) (lf 1835104)) (node (node (lf 50031738724379) (lf 891820483057057800) (lf 50031738724379) (lf 50031738724379)) (lf 106115691389105) (lf 7382777898) (lf 119859653066816)) (node (node (lf 123708011454623) (lf 7969876226739257507860) (lf 123708011454623) (lf 123708011454623)) (lf 7047028805) (lf 136905775325369) (lf 9372063008604333998182)) (node (node (lf 102266125508770) (lf 7969876236634862157862) (lf 102266125508770) (lf 102266125508770)) (lf 14698569923) (lf 3260687) (lf 1130500273828397082))) (node (node (node (lf 1140957193) (lf 747678904554258440) (lf 1140957193) (lf 1140957193)) (lf 34638576050203) (lf 9003056068993060733092) (lf 136354072559706)) (node (node (lf 981886983952621714) (lf 828743704692031500) (lf 981886983952621714) (lf 981886983952621714)) (lf 6644359235) (lf 140203773452463) (lf 139652607492186)) (node (node (lf 12013838499) (lf 828753601236353050) (lf 12013838499) (lf 12013838499)) (lf 50032947060803) (lf 2105565) (lf 16845094920)) (node (node (lf 103915728511117) (lf 8560262124484747264048) (lf 103915728511117) (lf 103915728511117)) (lf 991321) (lf 3309863) (lf 1130514567882424352)))) (node (node (node (node (lf 872488965) (lf 1130514568285077542) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 1071975470918910040) (lf 7449600047) (lf 7449600047)) (lf 14832853149) (lf 3342673)) (node (node (lf 10403094675) (lf 101166075904008) (lf 10403094675) (lf 10403094675)) (lf 1564735) (lf 9076870068535266394310) (lf 136350985551916)) (node (node (lf 8117414155484147122316) (lf 828744804740546580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907571875973) (lf 2023603) (lf 9371927879724791709760)) (node (node (lf 125355869642884) (lf 7969786163542802956324) (lf 125355869642884) (lf 125355869642884)) (lf 130305886822541) (lf 1153061709118554302) (lf 1130491477332590612))) (node (node (node (lf 42334217805837) (lf 1130514568956166192) (lf 42334217805837) (lf 42334217805837)) (lf 4362477613) (lf 123709890961569) (lf 139648446742556)) (node (node (lf 85771907383428) (lf 891809487940616200) (lf 85771907383428) (lf 85771907383428)) (lf 1144019871287689374) (lf 136904835916005) (lf 8486529189186280128556)) (node (node (lf 10671579287) (lf 828759098391920660) (lf 10671579287) (lf 10671579287)) (lf 1035941177416278210) (lf 974951) (lf 9372062994310682837068)) (node (node (lf 7046832137) (lf 828759099599880230) (lf 7046832137) (lf 7046832137)) (lf 7449731143) (lf 3211529) (lf 138001058545686))) (node (node (node (lf 385055) (lf 138001863393348) (lf 385055) (lf 385055)) (lf 102266595197074) (lf 1035953273856082082) (lf 2080894)) (node (node (lf 10404369013426501148690) (lf 1044943972181000200) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 141300197744801) (lf 15906480301) (lf 139650862661696)) (node (node (lf 123708011454609) (lf 6125057705276382412822) (lf 123708011454609) (lf 123708011454609)) (lf 7047159881) (lf 9445854497302812360888) (lf 137999044263944)) (node (node (lf 26941055131661) (lf 8781695105466144456742) (lf 26941055131661) (lf 26941055131661)) (lf 720964) (lf 3227927) (lf 1130512368456482842))) (node (node (node (lf 2214731785) (lf 891794094777597960) (lf 2214731785) (lf 2214731785)) (lf 105016045559963) (lf 61029942616135) (lf 139653010145376)) (node (node (lf 15944730714125) (lf 7453151215494289850380) (lf 15944730714125) (lf 15944730714125)) (lf 15235326147) (lf 139654017433774) (lf 136354743648356)) (node (node (lf 15235080355) (lf 8560027928508030550048) (lf 15235080355) (lf 15235080355)) (lf 12175256455500821782594) (lf 1941725) (lf 1130484879725854732)) (node (node (lf 6936768500368374268044) (lf 891817192172601406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 136904298930377) (lf 3244351) (lf 1130496975964553252))))) (node (node (node (node (node (lf 286739) (lf 1130512369127571492) (lf 286739) (lf 286739)) (node (lf 8707709976289488437388) (lf 107764488323140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1794139) (lf 3227973)) (node (node (lf 401425) (lf 738672804676943880) (lf 401425) (lf 401425)) (lf 9224227824150620029098) (lf 131407277777123) (lf 139648446742556)) (node (node (lf 121506840682651) (lf 828747003226963980) (lf 121506840682651) (lf 121506840682651)) (lf 15235375299) (lf 909361) (lf 8265006138411358617658)) (node (node (lf 3020202019) (lf 8560262115688654241824) (lf 3020202019) (lf 3020202019)) (lf 119860593524939) (lf 69826975096895) (lf 1130494775330652172))) (node (node (node (lf 2483134469) (lf 138001058709546) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 8560262135479863541828) (lf 11745452199) (lf 11745452199)) (lf 69825498701915) (lf 3285391)) (node (node (lf 12013756563) (lf 1071946878649925640) (lf 12013756563) (lf 12013756563)) (lf 11732696719620923834398) (lf 7047274597) (lf 8412580083304722071596)) (node (node (lf 4228128799) (lf 6493992585651732906004) (lf 4228128799) (lf 4228128799)) (lf 1026930679425286276) (lf 1859763) (lf 9372062987713613070400)) (node (node (lf 15436464295) (lf 891813892295540772) (lf 15436464295) (lf 15436464295)) (lf 8707854107422429315212) (lf 17249018049) (lf 1130507970007253012))) (node (node (node (lf 95118293082253) (lf 138001998348358) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 140752589619360) (lf 123156845821996)) (node (node (lf 10604437650) (lf 107764488110088) (lf 10604437650) (lf 10604437650)) (lf 35738356162593) (lf 136355080093896) (lf 112162668904506)) (node (node (lf 53330676293661) (lf 882806691967041556) (lf 53330676293661) (lf 53330676293661)) (lf 4899528773) (lf 66528373178456) (lf 9371972930014716657754)) (node (node (lf 10994520702001000833058) (lf 882806693175001126) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 130855776895174) (lf 3195149) (lf 137998776385558))) (node (node (node (lf 1433745) (lf 138002266046538) (lf 1433745) (lf 1433745)) (lf 16644571321) (lf 128108474425541) (lf 136352864600136)) (node (node (lf 102815008776339) (lf 5534689831825006821388) (lf 102815008776339) (lf 102815008776339)) (lf 9445602264933595545760) (lf 8523735143) (lf 125358016593996)) (node (node (lf 1008911880453062800) (lf 855785094336987158) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 128107668906183) (lf 2056411) (lf 138000520839176)) (node (node (lf 26391299260428) (lf 909828291610361904) (lf 26391299260428) (lf 26391299260428)) (lf 5973270551) (lf 3277083) (lf 1130494776672829472)))) (node (node (node (node (lf 1204357) (lf 1130496976098770982) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 972886383511928902) (lf 4228259887) (lf 4228259887)) (lf 6107512858) (lf 3227975)) (node (node (lf 96767761850508) (lf 101165404733448) (lf 96767761850508) (lf 96767761850508)) (lf 12953559227) (lf 131407277777063) (lf 9150611967044938924060)) (node (node (lf 88521223348365) (lf 828755799320117260) (lf 88521223348365) (lf 88521223348365)) (lf 6778593349) (lf 7919648818) (lf 8486484160886587736122)) (node (node (lf 6778363941) (lf 7969741127546529169444) (lf 6778363941) (lf 6778363941)) (lf 5167996997) (lf 69826907979838) (lf 1130507969470382092))) (node (node (node (lf 13221601413) (lf 1130514568553513002) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 8781695132953935151192) (lf 16040452263) (lf 16040452263)) (lf 105785658228184424664121374) (lf 94568469331996)) (node (node (lf 172051) (lf 891803990382395400) (lf 172051) (lf 172051)) (lf 140200686117051) (lf 8121032805) (lf 7527172396562072010796)) (node (node (lf 6375596059) (lf 8560027921910960783380) (lf 6375596059) (lf 6375596059)) (lf 6912811079) (lf 2007269) (lf 9371954905720602493000)) (node (node (lf 7046750245) (lf 1071957877390688292) (lf 7046750245) (lf 7046750245)) (lf 647239) (lf 3195139) (lf 1130534358286712852))) (node (node (node (lf 112711552966797) (lf 1130511271360757822) (lf 112711552966797) (lf 112711552966797)) (lf 864788446912544912) (lf 827491) (lf 1638472)) (node (node (lf 1269787) (lf 12348801032) (lf 1269787) (lf 1269787)) (lf 4362469408) (lf 7449698347) (lf 139650460008506)) (node (node (lf 10625756967207516225552) (lf 1044936278552674324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 4899528713) (lf 141303956300009) (lf 9371972933313251541088)) (node (node (lf 837765199746654370) (lf 101166210596902) (lf 837765199746654370) (lf 837765199746654370)) (lf 794701) (lf 3162383) (lf 1130493676758532122))) (node (node (node (lf 1695919) (lf 1130534363923857512) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 128108474179749) (lf 126457528238156)) (node (node (lf 981871590655615122) (lf 6124985642184786214924) (lf 981871590655615122) (lf 981871590655615122)) (lf 4765294659) (lf 7449927759) (lf 123159932829786)) (node (node (lf 2886000675) (lf 7969885235038023893014) (lf 2886000675) (lf 2886000675)) (lf 127557845983430) (lf 2056413) (lf 138001997414408)) (node (node (lf 103915460059277) (lf 1071957878195994672) (lf 103915460059277) (lf 103915460059277)) (lf 1777753) (lf 3326241) (lf 1130507970812559392)))) (node (node (node (node (lf 1597587) (lf 1130507971215212582) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 111063023206474) (lf 7449468971) (lf 7449468971)) (lf 1126020867820175514) (lf 3178833)) (node (node (lf 1812127763) (lf 1044923081459761160) (lf 1812127763) (lf 1812127763)) (lf 12953559197) (lf 131407143526599) (lf 119858310889516)) (node (node (lf 8117288054694580748428) (lf 909828289194442764) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125907840311491) (lf 2056439) (lf 7527172407557188288576)) (node (node (lf 125355869642914) (lf 828755800930730020) (lf 125355869642914) (lf 125355869642914)) (lf 130305886871749) (lf 1153061709118619886) (lf 137998105296908))) (node (node (node (lf 882795696851353733) (lf 1130507971886301232) (lf 882795696851353733) (lf 882795696851353733)) (lf 4362477615) (lf 6510338081) (lf 125354795368476)) (node (node (lf 85771907383428) (lf 1071947978161569800) (lf 85771907383428) (lf 85771907383428)) (lf 140200551866527) (lf 7047258185) (lf 8412724198492798189612)) (node (node (lf 10805829787) (lf 8560036929110215540756) (lf 10805829787) (lf 10805829787)) (lf 127007486189767) (lf 991351) (lf 9371927886321861476428)) (node (node (lf 3288637449) (lf 1044925280483524644) (lf 3288637449) (lf 3288637449)) (lf 6375989323) (lf 3318163) (lf 1130494776001740822))) (node (node (node (lf 918828892453732493) (lf 1130531062570352702) (lf 918828892453732493) (lf 918828892453732493)) (lf 483379) (lf 15369789603) (lf 1867876)) (node (node (lf 10404224882845128286226) (lf 972885277557686280) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691389089) (lf 6577274922) (lf 123158187999296)) (node (node (lf 106113677893777) (lf 8560172037099036901396) (lf 106113677893777) (lf 106113677893777)) (lf 4899512329) (lf 141303956185305) (lf 137998104625160)) (node (node (lf 102266259726498) (lf 7969885243834116915238) (lf 102266259726498) (lf 102266259726498)) (lf 14698569875) (lf 3293455) (lf 138001058578458))) (node (node (node (lf 2214731789) (lf 792714901499052040) (lf 2214731789) (lf 2214731789)) (lf 32439015923739) (lf 9003074083391570215076) (lf 139652607492186)) (node (node (lf 1286173) (lf 7010429357724455305228) (lf 1286173) (lf 1286173)) (lf 13356277955) (lf 139654017630414) (lf 125359358771296)) (node (node (lf 15235063971) (lf 828759098794573850) (lf 15235063971) (lf 15235063971)) (lf 5167996995) (lf 2105533) (lf 138004279394312)) (node (node (lf 130304007577741) (lf 8781623053369664536624) (lf 130304007577741) (lf 130304007577741)) (lf 8120901705) (lf 3195179) (lf 137999447474208)))) (node (node (node (node (lf 1409359877) (lf 137999850127398) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 130854232637534) (lf 11879702699) (lf 11879702699)) (lf 15101305037) (lf 3162463)) (node (node (lf 12013707411) (lf 891802890870751240) (lf 12013707411) (lf 12013707411)) (lf 69823350956091) (lf 9076870068535266394278) (lf 139649520484396)) (node (node (lf 8117414157133615890572) (lf 828747003763834900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125907840311429) (lf 2056419) (lf 8486511185782886891584)) (node (node (lf 1324114368627269666) (lf 8560081973902582349860) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1062970472097464516) (lf 17249067257) (lf 1130494775867523092))) (node (node (node (lf 9887652997286160605188) (lf 138000521216048) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 401453) (lf 141302345441441) (lf 1409068)) (node (node (lf 10470203524) (lf 972874282441244680) (lf 10470203524) (lf 10470203524)) (lf 9371810785588751483038) (lf 128108608659657) (lf 9150611975841031946284)) (node (node (lf 12819095707) (lf 7969786154746709934100) (lf 12819095707) (lf 12819095707)) (lf 126457260597442) (lf 17114800375) (lf 8412724223781565628506)) (node (node (lf 1400875) (lf 7305703377987562766374) (lf 1400875) (lf 1400875)) (lf 7449862223) (lf 3227913) (lf 1130507970141470742))) (node (node (node (lf 647199) (lf 1130534361507938372) (lf 647199) (lf 647199)) (lf 409636) (lf 1876069) (lf 139650460008506)) (node (node (lf 102815008792731) (lf 118753564753928) (lf 102815008792731) (lf 102815008792731)) (lf 106115557105825) (lf 130307430383788) (lf 112163608428616)) (node (node (lf 864779649745649808) (lf 6493992586751244533782) (lf 864779649745649808) (lf 864779649745649808)) (lf 5973286921) (lf 9445854497302812229816) (lf 137999446966280)) (node (node (lf 24741897609229) (lf 828759099868315690) (lf 24741897609229) (lf 24741897609229)) (lf 720916) (lf 3277079) (lf 1130514567479771162))) (node (node (node (lf 3288473609) (lf 972858889278226440) (lf 3288473609) (lf 3288473609)) (lf 105015911276715) (lf 61029942616103) (lf 139653412798566)) (node (node (lf 18143888187405) (lf 7969660049559096819724) (lf 18143888187405) (lf 18143888187405)) (lf 13624729795) (lf 1144045712428351662) (lf 139653278580836)) (node (node (lf 12013887651) (lf 828753601639006240) (lf 12013887651) (lf 12013887651)) (lf 120410416455883) (lf 1941693) (lf 1130485979237498892)) (node (node (lf 8707709976289488486564) (lf 972881985465417790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 136354476007624) (lf 3277119) (lf 1130500274499485732))))) (node (node (node (node (node (lf 548883) (lf 1130514568150859812) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 1044942878038360132) (lf 1433647) (lf 1433647)) (lf 52232909840411) (lf 3342661)) (node (node (lf 10805715085) (lf 747680004065902600) (lf 10805715085) (lf 10805715085)) (lf 9224227824150620029082) (lf 128108608643271) (lf 9150422815860589019164)) (node (node (lf 86322065875085) (lf 828750301761896460) (lf 86322065875085) (lf 86322065875085)) (lf 1613893) (lf 860209) (lf 8043681238323460374586)) (node (node (lf 368677) (lf 6494001601647080685604) (lf 368677) (lf 368677)) (lf 119860459299010) (lf 69826438225983) (lf 1130496974353940492))) (node (node (node (lf 4630618117) (lf 1130507971483648042) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 8781695121958818873412) (lf 12819226795) (lf 12819226795)) (lf 8523620447) (lf 3252619)) (node (node (lf 14161240211) (lf 792724797103849480) (lf 14161240211) (lf 14161240211)) (lf 11732696719070832476190) (lf 8121032807) (lf 8486367059599694495788)) (node (node (lf 6375612447) (lf 828752501322055700) (lf 6375612447) (lf 6375612447)) (lf 1026932878448541828) (lf 1728691) (lf 8486421118188385828936)) (node (node (lf 126455515504802) (lf 972878685588357156) (lf 126455515504802) (lf 126455515504802)) (lf 1062970472097415308) (lf 17248821441) (lf 1130512368053829652))) (node (node (node (lf 112710479126669) (lf 138002266783818) (lf 112710479126669) (lf 112710479126669)) (lf 864788446912544912) (lf 1153045214430691488) (lf 136350985551916)) (node (node (lf 1237138) (lf 108863999754248) (lf 1237138) (lf 1237138)) (lf 4362584112) (lf 136355080077512) (lf 119859250413626)) (node (node (lf 10625612834976808796176) (lf 891813891221798932) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 40136939708425) (lf 8121139304) (lf 9150621008329054142554)) (node (node (lf 102816082665643) (lf 891813892429758502) (lf 102816082665643) (lf 102816082665643)) (lf 794703) (lf 3244301) (lf 1130531059885998102))) (node (node (node (lf 1695889) (lf 1130534361910591562) (lf 1695889) (lf 1695889)) (lf 16644571321) (lf 125909316706469) (lf 139651399532616)) (node (node (lf 120409073901723) (lf 5682263784414951669772) (lf 120409073901723) (lf 120409073901723)) (lf 9445602264933595480224) (lf 7449927727) (lf 126457528238156)) (node (node (lf 1335331) (lf 891813891356016662) (lf 1335331) (lf 1335331)) (lf 128107668906181) (lf 2056379) (lf 16845832200)) (node (node (lf 97318390292645) (lf 972878686393663536) (lf 97318390292645) (lf 97318390292645)) (lf 7986733127) (lf 3178785) (lf 1130496975696117792)))) (node (node (node (node (lf 1335429) (lf 1130500274633703462) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 108863999950918) (lf 7449485359) (lf 7449485359)) (lf 120410684874907) (lf 3342663)) (node (node (lf 1204243) (lf 738678302235164680) (lf 1204243) (lf 1204243)) (lf 12685107373) (lf 135805324288199) (lf 9371981903129110954012)) (node (node (lf 121506840682645) (lf 828759097855049740) (lf 121506840682645) (lf 121506840682645)) (lf 6778626117) (lf 2023669) (lf 9371927876426256826426)) (node (node (lf 125905692565667) (lf 747687704405524516) (lf 125905692565667) (lf 125905692565667)) (lf 5167996941) (lf 141304358953151) (lf 1130511268005314572))) (node (node (node (lf 11074183301) (lf 1130522265135022122) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 1843297) (lf 1277980)) (node (node (lf 237589) (lf 972868784883023880) (lf 237589) (lf 237589)) (lf 140200686117039) (lf 7047258185) (lf 8043681230626878980140)) (node (node (lf 4228112407) (lf 6494001592850987663380) (lf 4228112407) (lf 4228112407)) (lf 6912794691) (lf 2023543) (lf 9371981927318366765128)) (node (node (lf 3288653833) (lf 8560172045895129923620) (lf 3288653833) (lf 3288653833)) (lf 778319) (lf 3219847) (lf 1130488178931875862))) (node (node (node (lf 774704907479523460) (lf 1130512370872401982) (lf 774704907479523460) (lf 774704907479523460)) (lf 105564995960976) (lf 843875) (lf 1671244)) (node (node (lf 32437539397651) (lf 127555697704968) (lf 32437539397651) (lf 32437539397651)) (lf 106115691421873) (lf 6644391979) (lf 109964048269376)) (node (node (lf 106113677910173) (lf 1071957876316946452) (lf 106113677910173) (lf 106113677910173)) (lf 57729259986953) (lf 136905775456473) (lf 9371981940512506298464)) (node (node (lf 95669055742114) (lf 1044936279760633894) (lf 95669055742114) (lf 95669055742114)) (lf 794697) (lf 3211535) (lf 1130494776270176282))) (node (node (node (lf 113261375897744) (lf 666609712007053320) (lf 113261375897744) (lf 113261375897744)) (lf 34638576115755) (lf 9003074085041039229124) (lf 139651667968076)) (node (node (lf 981886983952629915) (lf 6272559594774731063308) (lf 981886983952629915) (lf 981886983952629915)) (lf 5033730115) (lf 69826438291535) (lf 126458467762266)) (node (node (lf 11208532131) (lf 8560181045397803286550) (lf 11208532131) (lf 11208532131)) (lf 127557845983428) (lf 2056381) (lf 138002265882632)) (node (node (lf 97318390243469) (lf 7969876242132420296752) (lf 97318390243469) (lf 97318390243469)) (lf 794713) (lf 3227943) (lf 1130511269347491872)))) (node (node (node (node (lf 1597603) (lf 1130511269750145062) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 118759604600920) (lf 4228243495) (lf 4228243495)) (lf 15101305051) (lf 3211601)) (node (node (lf 3422773267) (lf 747687700647411720) (lf 3422773267) (lf 3422773267)) (lf 12684992669) (lf 135805726941383) (lf 123156845821996)) (node (node (lf 8117414157133615939732) (lf 101164465766412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125907840344261) (lf 2023651) (lf 9371846814931498893376)) (node (node (lf 125355399856260) (lf 828759099465662500) (lf 125355399856260) (lf 125355399856260)) (lf 112713566560397) (lf 9445881521099734106302) (lf 1130534357749841932))) (node (node (node (lf 1188989885118226436) (lf 1130511270421233712) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 401455) (lf 6510288929) (lf 126454307012636)) (node (node (lf 10470203538) (lf 101166881308680) (lf 10470203538) (lf 10470203538)) (lf 864796144299262110) (lf 991337) (lf 9150593961442522431532)) (node (node (lf 10805829783) (lf 6494019607249497178132) (lf 10805829783) (lf 10805829783)) (lf 127007486173379) (lf 8523800679) (lf 9150593979034708475980)) (node (node (lf 7046832165) (lf 8781695104366632828964) (lf 7046832165) (lf 7046832165)) (lf 7449731147) (lf 3350935) (lf 1130496975025029142))) (node (node (node (lf 918828892453707908) (lf 1130534361105285182) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824099) (lf 15504007363) (lf 1884262)) (node (node (lf 10404368998033204142098) (lf 1044942872669356040) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691323553) (lf 15906676941) (lf 126456722931776)) (node (node (lf 123705863938193) (lf 8560181044298291658772) (lf 123705863938193) (lf 123705863938193)) (lf 48933166948361) (lf 136904835801273) (lf 137998641561608)) (node (node (lf 1417261) (lf 972868785286086694) (lf 1417261) (lf 1417261)) (lf 119860928987282) (lf 3326223) (lf 1130507970409906202))) (node (node (node (lf 3288473613) (lf 101165002031112) (lf 3288473613) (lf 3288473613)) (lf 34088820293658) (lf 9003074085041038983332) (lf 126458870415456)) (node (node (lf 18143888236565) (lf 7231790286609372577804) (lf 18143888236565) (lf 18143888236565)) (lf 13624713411) (lf 139654017630382) (lf 136354475212896)) (node (node (lf 11476983971) (lf 891813891624452122) (lf 11476983971) (lf 11476983971)) (lf 6107537483) (lf 2007277) (lf 138004682096648)) (node (node (lf 103915460010125) (lf 8781695110963702595632) (lf 103915460010125) (lf 103915460010125)) (lf 6510288969) (lf 3309867) (lf 1130534359092019232)))) (node (node (node (node (lf 2483101701) (lf 1130531060959739942) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 1071984267011932264) (lf 11879702695) (lf 11879702695)) (lf 15101304989) (lf 3244383)) (node (node (lf 14161191059) (lf 972867685371379720) (lf 14161191059) (lf 14161191059)) (lf 69823216705583) (lf 9076843046387410583718) (lf 7084387488397454164012)) (node (node (lf 1302559) (lf 828750302298767380) (lf 1302559) (lf 1302559)) (lf 1026932878649893058) (lf 2056403) (lf 9371954901322555981888)) (node (node (lf 11678310562) (lf 8781442902787499622436) (lf 11678310562) (lf 11678310562)) (lf 990904631520952460) (lf 17249067233) (lf 1130496974890811412))) (node (node (node (lf 9887797112474236461060) (lf 1130531061630828592) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362477613) (lf 140752589652184) (lf 105564659515436)) (node (node (lf 1237015) (lf 1044931877552914440) (lf 1237015) (lf 1237015)) (lf 1144019871287591070) (lf 136904835915977) (lf 9371972904725949218860)) (node (node (lf 12819095703) (lf 792714904586289172) (lf 12819095703) (lf 12819095703)) (lf 126457663258823) (lf 16712130791) (lf 8486511200076538052698)) (node (node (lf 3154485291) (lf 7969786164642314584102) (lf 3154485291) (lf 3154485291)) (lf 13893198023) (lf 3260681) (lf 1130511268676403222))) (node (node (node (lf 647215) (lf 1130514570432561222) (lf 647215) (lf 647215)) (lf 409620) (lf 57181383442500) (lf 126456722931776)) (node (node (lf 102814874558611) (lf 1044953867785797640) (lf 102814874558611) (lf 102814874558611)) (lf 106115288670369) (lf 1957999) (lf 119860189937736)) (node (node (lf 1008894837821505680) (lf 6494001593950499291158) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 7047028745) (lf 9187586568371679461560) (lf 137999715434504)) (node (node (lf 26941055082509) (lf 855785096081817648) (lf 26941055082509) (lf 26941055082509)) (lf 557076) (lf 3162395) (lf 137999044821018))) (node (node (node (lf 139273) (lf 81370168852488) (lf 139273) (lf 139273)) (lf 105015911276699) (lf 57731273252903) (lf 8043555121041219354652)) (node (node (lf 17594132414484) (lf 666609716973174796) (lf 17594132414484) (lf 17594132414484)) (lf 14161600707) (lf 1144045712428351662) (lf 136354877866086)) (node (node (lf 15235113123) (lf 8560036935707285307424) (lf 15235113123) (lf 15235113123)) (lf 120410282221763) (lf 1810621) (lf 1130488178260787212)) (node (node (lf 8707655931444491223180) (lf 891820490707484740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15034163400) (lf 3309887) (lf 138001058660388))))))
set_option maxRecDepth 524288 in
private def p23150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291c54b4b9397261f825bcc17116f12e561c48806972709cc4194b91871220ea5c7c099171918163138604971b04dc0624b8b840e02245c3880d042620545c4c2d3049d2e1e2b381e903a12e1604c80b89707088c27d4b818c1e01825bfc17103252cc603d80730fca2cc43c24b7d812602443e78a9f0f692dee411827310692de62b381e703a52dde039803d006e2dd62de85c696e702540604b718846102a5b7c4230e992db627d884096bb01a45ae4b6b8576026c08e4b6984760b325b3c56f0ada15942b3800d005e00ac0788b6581e604d408e4b63843a07525b0c567169d2d7e3fa858709f61fda571c07b0246051c0608ae30bd12d76031824e96b702245a54b598116093a5abc61b0c02172a5aac02f01712d4e3e68b51811207bc1234af9811207bc57c4b4f82ee08940ea4b4d8f8a161c3e44b4b83de092a5a4c21f033d2d1e1a68a9d80c22a7401b4b458c4a174a5a1c4fb0f912d0610f8a8e967f15bc2b6806900c604d412381ef02392cf6584880e967709041634b398baa018259bc7d7153e1ef212fc25504bd2cd61c488509667159c0e981d1002601a415d4b31826a2b0254fc13b153d2cbe2b28567165d1e962b28567003600743c687a5165f026c08380f095a7021c5694b2d8fa213343ee4a4394861d6a58ecb1d05812c1e1dc83b5160d2cae09e82c0965306d43fc4b278ac613ea592c09b15412a660318a989647159c1604b2180ce13ea58fcb09045e158c2b382c1045e158c58e40c3827e030a58ec06b09f52c6e12a825c95af2b5c277c5d30be20184277819c963315944168a6110552c5e0b6848103392c5631385ee962703043db407780fa01dc3aa4b11835206bc3af4b0f827e0322586c5e90b7b189c2de4b0b8aca1dbc530876c961314145494b079036298440c4b0587d22072581c08500c10206040807d0eb92c0607a80d695ff206c240885e95fb18ac2e24afb8aca1f3c3ee848114c21f6a57cc02b009d2bde31585f48c1f173431485c28baf0edc1dd885e8b6f183c03085b70bad16ce2d98af58ba20182579c06106621744578c6270c192bbe240833095db004c0ea4aeb95821fa2574c565076e0eec56dc83b14c220e255eca6110c119fe2ed80c08b5f2a4c2d7867f15d12aa62b3856302720b0233fcabd033608ac2b7856d0ace15942b18aa90582067c035813d002e05bc08c838915b61fa43e987890ffa208c41e883b01f2101c0ee867e95b72bac2668adb100d2bae2b7856d023215943c387fb0fa21f9c416883103be03e4203867e8b5f08ac54785ae95d315bc2b485670ac62b6409c82e905712b9e570806095cb2b7c0304ae38c4e176a570c5db0c4e174256fc5d315af29640604ad3821a2a62568c6290bb12a7654e85b88b5f16bc115819e8b5f15bc2b5822b15a207f45498565001e004c00b8aa115b2018c035811f0272013c1c480f50b5e04fc56945af80262a8410a8ad70b5e2b6c56ec4cd1075179631285e495b706d4266876e8b5f1ff43e687e31012201c04a80810b5d2b661158aa495af08ac2b385630582005c2b2806b027e0e2456ac4cd0f852b4e56987b69007200c3af834710092b4e3f388230fa220c44168081041e02542d7c3bd080e16ba568c56702ee0752567c2c3028d2b362b3856305a60ae2565c22705812b261108aa4958f0b0c15c4ac584560b02561c12901812b060818aaa957f18ac2f04abd8ade15ac2b38201040a089c55c4abb840a2ae60b881d4956f0e2c2b28a61072e218c42e834510d62ad61d6812d0b5701842e685ab0c2a108c1e845af81ae17842d78ab38b9e0182558c1390ace158c11082d705792abe2f38148955b2a742f34aab8ace15940774aa98ace158c09c82d505792a9e04a80610b9a173c2d585af0bce17840a4842301ad2a962b38aa38ac60b02550c13d057517ce2ec86290b71066e2b3819a8b6b17cc03085b50ba92a7e2b38565153d066e11381d0832b0654007819a953f02840794a9d8c52173254dc0f501ee03e43d68797153300a40274a978aca0ee41da8a9590c629844334a93952608ac1108821108206bc3bb4a938ace158c15c877710960b4c42081af036a2084547880a952308ac547c16f033d2a360d78840951714c42c54a8985ea0cf2543c011150b005c0c94a838a6e162a15dc5670aca03ca15cc2bb00d20ae2540c17902f614a2539c295084229ca53fc175003129f62b1853d0b2d29ee0ac844694f3159c143828904ae073a53bc421008e055c08c4a7582fe08a40e74a7382aa011c08c4a3f8a3a144451f4a71852a1602537c227039929b62ce855a94d7003400a832094d305cc0b8828a94cf0a1c145817114cb089c0e74a63855a0a1a522c2fd148929861df82fd0711297e52d834b11b115862d185608517159c14545f98c5217e252ec5630b420a4c2c04a5b86b60d2446d4a598c4a1772243c487091e14a20bac17302ea14a252bc3bf0671295620e83a294a714fc2af4a51802a02ea30ec6290c39293e04c80b482cb10741d3416182ca018c0b04a4d8a561582525c52b0a7a1572524c2df049d18261e886090c521852523c22309f929161df838094871dbc20387729483108414b8580947f0a5451ec4210b0128ee1bb84089473147c28984db146f10742c04a3586ee1032519c09f014e045a518c22d033d28be0bb8225034d) (q (ReplayFast.packedGroup 6 0x47c0318069034e2a143e78b730bb2177431486250b86174c55c8061046a1fe400f81b5101e204c1238b8b03ae1e743c2423581021f3c161807b00c601a411a880f15f2091c3c281d715cf006c3ce4ab9960e2072542c08100c601a40d78a85049e1f4a542c11f035e01ec5b985dd0c4a174c2f88b5d035619fa401c47909fd1e7607c803c8f0320cc5bc880a8cff047c03580690ac61ff40b6821100c206745748479054b13fc42041a78586069c2b7856d0286020408c811f0baa2dcc0d581af0bb6189c2f1809501ea0a9406b8407107a01a45a888088bab020403481af035619fa152c081023e159415286250bba2dcc3ee8a610fb60fa43ef42a5828601ec2df85d5054919fe5a987d28bab174c2b7856d0286020408c807b023e01ac03485650ace00842ea8a61070a0e5c026885903a20eb4414821100c1175600f8069100e06bc2ea42a58ade15b40408119022e01a401b81af03560a9440385d596a220ea152c02900d61594530838507120e5c401804d1509069e2b7856d0286020408c80f500f6047c03585650f9e02545b985d90bb618a431385b90bc6035c0d3881b14c20e141cb8819102e0d340dfc021006d069e203881c8103047c03485650ace04f409a82a5034e02045988815103a1f945d98bb1101a2ccc0ea81d7002603c407a81bf058a2d7c40785d5170e18943c285c9007906fe5d98b31028e2b8c2f58b7d0c4a1e742e48b2f007a1e12040c06b00d2158c5df8bad16c2069c09a813d023e020441387e700f61e0403085d1037e189c000867e8f032d8403580690ac6086c27d8832837f069c09a8b610fce01ec09e8827177e047c03180690aca159c2e685d10c52189c2e185e70bb6030459f808f05860b14078882301ea091c3c081d70079020603f81a7027a047c04080010f4a03041098ae6810301fc5df81a7027a047c03485650ace02040788013011e03042ee86250ba6018410982150342215c24c87c6810304d40df8081027a06fc3cd80f5177e04d408f80610b9a174c3c086290c4a2f042f385fd03b607043f488350292109c153479b8426082441a41bf81ea2efc09e811f00d601a42b181bf00fe1e040308213042a13ec42b4781834e04d408f85650ac617342e885d30c52189c31285e70bb6030404887810baa052421386f28f031e04597879a837f03d45b08135023e00e40398bc103ae06fc0ee80610b9a18a42f38ab902de2d9c0c94bc180e62efc0d3813d023e01ac01e8b770b8a0d0c31585cf00c20fa41098215109e215c24c833e977f2d840d38135027a047c03180690aca159c42987f5106201ec1098bbf00c217342e886290c4e170c2f385db167e030416182c5011e0004048883d01e21eac12380f5165e075c01e8794977f01ac03485650ac62ef44328a6110c20eec27d886a977b01ac034856307660edc430886b1777126427f4bb9899a21925dbc1b5101d2ec6152806b00d2158c5d8881b099a2ed627d88209767006c00e8785165e1e721acc02106b200da5d8c2a5034e15945d7ca6107d22062583c565160d2eb61de84fb152d2eae10d8832975315944038a6107d220125d3cb6106ea1fea5d2c56510a229843e3c3e9109d0dd60348a8e834f0a9409a813d153e047c3da87b10f7a1f145b0807b17321edc10980610ba2189c30681a70f8613343e484ed0f8e0dd40dd87b8834f01ac034856514c20e243e0801705d60bdc0d387bf08f22e8e1a38330974311e40d04acf8586093a276c06b00d2158c24684fe86eb2a7c15287b516c21edc03580690aca2d045a481a50f66005c0dc83890f8e1f0c24684cd0f910a9609a813d153e047c03580690aca158c2b382a50f621ef43e2807b042e2e642768acf00c21df42e685cf0ba2006c314862b0c4e170c2d685ef03561ecc5bc87b702da0dd40ce80f108f203d427f803d0f9207042c386cc89db2a7c15281af0f710a9609a82a509da020603d80810fd113b6152813d026a047c0358069035e06ac41a883d0fd21ff427686250bba17ac2ea8b5f167d2e6e1de8a9696bf15942b185670de60a7436345d58bd6177408f85650ace0304047842301e203d40a442a580d2018c127813503562d2c08f806b00d2158c2b382c31736085c5af8ba10ff620240ea816709f61754405858705492e865bc883116f2047c03580690ac613ec41983bd0b0e2e7e03082a50ba62e7631285fc8fc71f9c5bc87e29697018c034807b00e61f8c5a5878096bf085c09a811f00d601a42b184ed0c4a17742f585fd054a2d7c59fc11f0aca159c59f4b9b826a04f408f806b00d215942b387ed100201ec5bc882709da18942ee85eb167f03040a3808f167d2ab60308aad02990dd654f81350f6201ac2b28015011e026c1c4800b0f321f0c1ba80fd007d2b3e54f87c5173204f43de8217026a1ec403d811f00c2173431485e7165e06ac3d98acf15f12e662b283b507721f0c53087c0967f03d40784acf81ea04d454f811f0f661ec45678b3e9573047c03180690ade15ac10187e3159e091a276c21102da158c2e985f100c2067423c84ed09fe2ae25cbc07100f601cc3e5877f05be07bc1284ab9952e21aa311c5630ace088459545f78c4617da3fec5670ffa2ae441145ff8ac605b42ea82a1054a09cc2c38b830fc117562b185fb0bfe189c31185ef0baa06740308479077a) (ReplayFast.packedGroup 6 0x1c6e19882f10e351f2e42981390fe91ebe566884886eb16f430c42a5817e01ac0348375054a20d409f85af0f7220f426483e910710a961ba806b00d2158c1528ae916d90a9605f8b6106ea208c03580690aca0a9441c8a6110761324276c4cd108113262b18bba86f309cc003837901b50a9605f8b6106ea208c109811f00c21744313860d00d61594264883f069e0a9419882eb05e22e42152c06b00d2158c23c847b0549132604083750fa602fc035806909da210441e8b61104609cc2b285630ace161c387840710760ef61c48017033d0dd603580690ac613ec05f8b610b5e1ff41ba8081023e159442d83bd0fc21fdc5c981370f9221ac04a8a9700c2173c31585e101b6101c4338a6107d2218a1dec081017e0dd42d78b610ffa216c08f8565099213341de80610ba2189c30687e3157a1f2c3ef87dd026e29843d783e90fb51f8e1de858709d61c6e035856510ca29841c4886105d60bdc38d43bd8aca0ef43f14abd84e6047c03085d30c4a17f415344c9823e1f9c3e883b1026e01843db88310b9e18ac2f083eb07d22c621f5c095080e132406d827107d6143255cca6110c9216e5b087ed10ae209c42981370f7a13345d2469f817e2d84413806b0aca007c0b5800b05d6133459a4375817e01ac2b1806909f616bc2b4856f02860b9c11e8b61010215ac2b3837510b61f84419869f03fa05bc05f8a8580d2067a42dc0bf00d601a42b281b5033e2e9c00b816f099a2e521bac0bf036a0dd22ebc5d710c60ecc43347ff8b9a018234fc2c504e61a7a1bac37510011ff63cd820d104d02fe03580690ac613ec05f470584e610d438247e5907e122c41c45d984e61c2a05fc0bf027e176436ac6d50432086c40a46d59042085c42b45d980fe02fc09b813f00d2159c2ec88210fee215c43586d5106607540b881ab10151b5604087e1023e2a5c03085cf0c5617d42f0806b00c61594139816d038a075c54d80d9080e219c53083850712218c1c582f710ba0d1c55a45d980fe15942ec881d0daa0edc3f1c3bb0f7f2af443246d58daa20c408f806b0aca01842e886270c1a13344328a610712218417582f709021c6e5d1885a8dab01a42b381d50d0705c40d588088bb301fc05f8137027e047c2b785650ac615a41de86d505ce17643df80610ba2189c30686830fc61f9440a881b101e161c38d47e380d206bc3eac1ab0ff91c6e16284070e351efe04087b08bb31b5404085d90f631f3c0d787d28dab0ef403f8081023e01ac2b286d50f9e1ec43e88b2d00c2133453083890ba22bec3ed82eb05ee189c3ec860d17451ec6040878396f206ac3e646d5817e04dc2ec86d50fca06ac3f146d5877a01fc08f80610ba2189c30685d90d06174c31286210b9a18a42e180bf027e01a42b387830b0e1b54203882d03a22e1c0eb8ae70f251e0e0348567104e07445c381d715ce1e3236ac11f0da710d421646cd83561e0a1f3c3e70a191a0e03580690aca159c1b88389002e0bac17b81d5105220342fd8b188bb301fc2ec45fb89022e8a2ecc06b0aca02fc09f8137077a047c03085d30c4a17f42ec838905d629842e886270c1a17ec3f287f1069a2bba2fdc0bf026e15a42b684430aca01ac09f83bd023e01842e986250bfa17641c2838b14c2173431486150ac6159c2fd858704e617fe21a87108bf7213c21a834d07a1176608f84ef0bab133442844ef8b0e0a8613982a6834f13343f940bf817e01a42b387b5034e1edc0ea817103561eca0d3c0bf00d601a42b18b43017e1ed410887c517322b540d380810f5e047c035856514c20e243e0801500220bac17b84810f7e00841a383310c16183431586270b5a17440058061012601ec03987990f621df408680b4834f01a42b3816702da07543db40bf834e176405f85d5042e020408f806b035e06ac15087df0faa1f4c3e68b79172e17fc3e842a1835606bc10b811f00d601a42b185670d061fa45a587e302da09cc36682a10bf617f431386250bde13bc0ce88030fed1a0e0d581af0d062a1442482df10791a0e03485630da609cc3fe87ff05be19fc36d80d3084a1a0c0a886d48fff20945bc87fe8da715942b386d30d8d17562ec81a70baa1fb40d78843106a0b7c55c4aa980d213ea2eac069034e1764554806300d206bc3f58b890fd102fe05f82c30bb2069c0318069035e2ae455485d49573018c034824f106902fe16185d9017e2a160318069035e093c41e47f982da09cc342c1d70389175612787e8817f2d7c16180bf085602042b285630ad60fa421187db0df229843ee83770dd6175452a40bf853602fc040814116be158c369829d01a61a140a8879d88461be2369c5630ace10ac36645d9834e020403485650f9e1f945548815103a17645af8407175e206a2ecc06900d6158c2ec8bb48cff159436945d9834e1f9440e80691552205404087cf0ac6159c2c385d9101a09cc36645d9834e1f9440e8069155220542c380810f9e01ac2b285630ace075400b817107121fe440d84070e36204c16f8bb6834f069c2ec867f0f3a2b34409479d8bb2069c33f806b00d2158c40784fb16111e2e17a83208cff02040d7867f0fa61f541698a848cff047c0d7807b012a2dcc57185dd01ea03e43128a850ba617c40d5867f05a61e2c57c87fe8bb3050c05f8081028108d60358069164d069e161807b0102))) (q (ReplayFast.packedGroup 6 0x1f2c0b58b61045207540b880cf0fc7159c11481d5002e15941e08388819f033c40d47cb84e6175620380810ada15942b583bd07820e141c4838b002e0bdc1d385d50da701fc1a68ab48bab159c103820d00de07540448822877b159c4168b6104520a960ea881b02e2033e0d58806810301fc04040bf90d60fa43e44081817e020403580690aca033c15287db14c2132457142a5819e02fc5b0811f00d601a41de82a5026e04e43be87cb00c2173c31585e10da613242b286d314c21f8c3428ad5012a036c13985d48d0b1f2434288568fc7209c58c87b710620fac41946d38f8220ac4278685812a09cc06d42a5817e2d84342823500d201ac067877d152608541528acd10491a1611a80bf054a033c3e583bd16c2047c0308685159a2a4c3f186d30aca298426688468fc7033c42246d3817e2d8441246858b9e18ac2fa85e1023e159434280d90da609cc3d3c84f0fe6215a369c5d30c4a188441387e710621b4c4194685823e018c2b287a70fc61a1442787f394c21752342c5650ac6159c13986850e1e29843f5c58717711f8e3fb8857153609cc0eb80db000a07123d3c5650ac6209c41888330cbb161c33a43bd819e02fc5b0811f00d601a42b2865d0272069c3be816b0f9601842e986250bfa08d41de8a610f4e09cc26688650b0e0a9a3ddc7c5080e1f0a3d3c86b080e1a7a1dec56510c2101c1de885e8efb1df41098215109e132442b477d96c2209c41584c9107d1c4641f87e28d0b03d43f880f701f21e9c3c88af915321a14402465d819e020405f8b61023e158c2b3816b0f9619740a087eb1526085403085cd0c52179c388877d0f761fd23bec711017e2d84067816b010219740a087eb152608543e5811f0aca101c3be8a610fe62a9c3e1477d819e047c3f88aa70f811c4604080bf16c2033c0b5865d02821fac54985650e221df4430471181a615b42b185690ace108c21584430e211fae15280bf0102050456680cf00d601a426488448f9701ac0348565164e2e6c4308bbd1571197605f8b61019e05ac09f8565046a197443087ab90d61df65308bb88cbb069c13984070d3e161c2b185670cb91a7e2b28a94834f1594427885314c2101c428416b9632101c41840cf810202fc5b0811f046a0eb406787e10fa22c1c10a8060819f15940b580cf0ace069c2b1870f0f5608d4040814109c62a4a0d3c16b0f560eb411a811f0d3e069c0b587ca834f05ac06881a682d71eac0b581430ef9033e06787ab075a08d408f87cb0d3f1a7c03047e3904e085442b469f817e2d8404081410d3e2a4a3e5c5cd0c52179c3d582a50102047c2b1856702822b343f587bb958e051a3d5c16b046a02fc5b0813f104e215c2ea80bf16c20eb408f816b046a215c413821500c201ac03485650f330e243f182f71099033e0b580cf034e050c09b877d82721f2c38dc3e90f791a7e10a8a96834f069c09f82a5159a1eec1f48848834f03d40b583ad046a0a9405f8b61023e209c42b87ed042a03e4030878d0b9e2be431588010b5a1a7a0b5c3ad046a0a9405f8b61023e20fc03085cf0c5617842fa8b07034e04dc3c7816b0e36035454b8005012602540e2879903ae2d0456987b303ba1df238dc137017e2d8438d478f8aca158c2b3871b0e1e036c04a8b4c8e3709cc54b416b81ea02fc5b083ad023e08d441f8061160e069c09b85cf0c5617d42f082a501a62a5c38d878f16821eac57381d7038a20240b587b295cf01ac031856d0aca15ac0278055002200b43f7c38907391eae57383e90ef91e3e01c80fb15ce0fa43cc471b80d2047c05f8b61054a0eb411a883f00c22c1c0d38137152e2cbc2e7862b0bea01ac2b685650ad62d0438d87ef0f562cd440481d715321e3c598cb31074520260e2816b101620242668ba88e3701a405f82a5046a2d841d6811f107e018458381a71682018c2b7856b0072080c38d8153048d1c6e1a680bf16c20eb408f8235107e018458381a70ba618942fe85d10c4e18340348161034a0b0c23c82a308561c6a583c3ad046a02fc040806b00d2159457183890fc60bdc3ec41a7817e2d841d6811f046a20fc03085d30c4a18840d388330fce2c1c41886d38b0e1b4a0d3c1a7017e2d841d6811f046a20fc03085cf0c5617d42f082a500c601a413980d5000a07140eb824a960f02fc5b083ad023e08d441f80610b9a18a430a806b0aca1f9c1a68831080e10d441683d107160e123fdc02d009d069e0d380bf16c20eb408f8235107e01842e7862b0bc21fec13980db000e0d3458347fb81ea02fc5b083ad023e08d441f80610b9a18a42dc82a50fce0d3407c878715f21fec59fc01f006d069e2b685690886069a527c38b07a11eae3db877d0f662a64342c16b0d09069e11a808101a603d414d8141034e03dc07c87ab0fde293a3d5c5630ace1eb43d584350b0e1c4259ac06b00c615941c280510f26101c3ca47ef817e2d8411a883f075a047c034803100522cbc3c741a7817e2d8411a883f075a047c03580690aca1fdc3f38b2f034e1fbc598c2f707112c1e05f8b61075a047c11a883f00c21744313860d00d22c1a597c0610ba2189c306834705da2c1e1988aef88f20692573c7c50f561e5404a80fb01a92b8e05f8b6101022af659687e0952f1edc42dc3e9106120fe1098baa8fc71744313860d05d6005c1a38ba10661) (q (ReplayFast.packedGroup 6 0x8745c340d18076015443280d110a60a8c15ec81d0f5e16ba151c055034f034c04085630ace088442382bc81a300ec02a886b01a22d840b540d18076015443580d102d7133441840d180aa207401d886b076e04ac10d806101a2034e0d7883c81a3173c31585ad0b9a18a42e180550ace08745c381d103aa1e540eb8167003620b401e837301a2002a02ac07f02d600ec02a81a705461e4c06985af0a0a20d2069c03b173604b40b58055034e0a8c3c9821500c21744313860d0b9a18a430a80d30aca29842b685630ad2159c21585ff09c209d61a685650bf5034e096821501a609d410f80610b9a18a42f3856514c2020455284e100c21744313860d05e50a8e096827300fe0ee410f82131736018415185cd0ba218a431386150c1a1a3a1dcc07f042606f45cd80610b9a174431486270c2a18341dc82a30d1f15945308b9b09c2141441c834d0bf721241758423149e0e1a151cb9b042601842e986250bfa2104215824105450ee65cd80610ba618942fe83b90b0e0a8c161856f0ad6093c0448b41040609221dccb9b00c2174c31285fd0aca2984431842b05460b0c57780610ba2189c306856510920bac2778388834f01fc01d805502d61b3434787930aca01b41c482f705d6081c5308b9b025a01842e886270c1a069c11087090772120459e41a780761e4c0d388150bf62132347c207173604b4139868f0da701fc030468f840e04b434746cd80fe05ac01d86d30a2a159402a8a610a3a1284366870908562e6c0968793042a01842e886270c1a158c2b387f109021c4c13a82f28fe32cf440a46cd80762e6c0b586d30f2614542b2805514c2147425085630ace10ac3668a9a8bff213c55887f1088617fa366c12d042a018406982750d9a173431485e701022a9c552c84f154a2ac421a87f08d9b02042b18567102a1b3415e4aa78ba2189c306848105e52a962b18567109e0af455882c302961fc2369c03b02d604b413986d2951b0bdc04483a68da701fc1098b9b00c21a3e2e986250bfa10ac153416b8102158c2b3816b0d1e2d8456288268d1f05ac369868f044e087442bc815108b06bc41a468f8da600ec0b5879300aa02042b1856700fe1a3c36a820f04320af440786cd85a6204a347c5650ace075400b8387071605c40e881d70a2a298428e84a1173604b403085cd0c52170c41686cd072e138c34747939526215a369c16b104e21140b588270442201a0b5c0550aca1e4c0368207070a0e2c3698b6102d51b4e02a85650f2601b41c480170ace1b4c10e81d3007614542b2805514c21474250838905ee0e143f985870d1f15b42b1856b0ace0e9c0268aa50ac61a3a3f9ca8d10411b4e02a85650f2601b41c2838b040e05ae369816a8f27015401d807f0fe62d840b58b61107e159413880670f2509c65b08b9b025a20fc03085d30c4a17f4419858704e2202c40bcb61107e2b3c151427196c22e6c096883f00c21744313860d04e22bbc179480b8a0a208a3f9c03b05361b5428a856500aa298428e84a1173604b42b1856700c2173431485c30fe6161c40581d103aa005c0b88387102e2a960698a9b89c21c4a416c01b0081205e1c581d700c2173431485c30a2a1474250856300861b34026868f89c21a3a366c6cd0f09202e2c3803b173604b414d86d500c21744313860d0a2a159402a8a610a3a12842b1856702d62034240871304e20bce42482f307cd1fce2b28567106607440ea81d7002e05c41c3880b07162adc00f80410f2d13be033824e80ab00ec2038b9b025a01fc02a820700c2174c31285fd0fe620b42778851045608842ea44ef880e13bc43347f390ce08743f94055880e01fc01d8867173604b4152882d042a01842e986250bfa01523f9c5051075015604085630ace13bc02a42a58ace0a92277c12d042a13ba01dc03b102e2a6c3f948178076205c54dc223045a20f454cc1af1039205e2b1881709f52a561d582f110930d3419848178076219440b884510a5211e1698848908b0204552481780760f0c430834d05e20eac03f8563025616cc418821300c21744313860d06621a0e23c84f68b67159c5b0868287730ee42d988168f1301f40398788902f18341988347102e06bc41b480790461eee0d7880c8f270e141c586d2807700ec1168223040e01b420385650baa29841c2838b0da61c2640c81af1071175641d80cf835e206a01dc56309f600ec20380810ac6159c1e080558582214201dc5630fea17541098709080e04b406785630f76025403f83af00c217342e785d10c5218ac31386150bc217d430680d509f60ebc03f80670786217c1a6805500760712384c0cf0ac6175410987f50ac613ec203807f025a0ebc03085d10c4e18342e7862b0bea17842e686290c2a020403383c310be0d3402a81c50076035404780c480ab059c004816d06622e8440d403b81ea15b42b581d70076013c02a802d073900ee1d7856d0ac615ac2b383a30f2600ec384842507a1175620388070fc6175458c48078ace20b4152cb610549033e0678845045e201c42948458102158c2b388070582214a067c0cf0aca21141e083850716211c103822f0da6069a423c7f3108b033c20380810ac6159c4288809845e0b02403c56704e620c45b082290d070754341881c8feb0f0427d47f387822c9a3e5c22f09f5033e203856704e6) (ReplayFast.packedGroup 6 0xa7c003800916c2070c2b280b504e31e9c41340b580122d840e1871100c2174c31286210b9e18ac2f0800700ce00ec04085650ac6159c1bc80b5106209cc06cc4e30e1d02d65b085650ac6159c2c3870f085a09cc217843516320fac3f387b7018a057c0478b00800f00240408007025604a426787bc800f00245b081c30e2202d4429800916c2070c38880610ba2189c30685cf0c56178405a821f0076036413980db000e0ee206ccb61106102d60e18009010202d4267871a816b01842e7862b0bc2019c004821f007615942b1856704e209cc3878b2f01b2036c2c3885d01ea023c04987ad006202d2138c009043e09c2267c8471691070e0048b61007615942b1856707820f0c14f81c3109e20ac430885f04e6084c04bc70f00c2133c2c285cf0c56178404b80da853f04ac096885283870a7c03081c30c16084c421460b80122d840e18824853f0f0430541c38782019c004821f16c2070c305806114921fb410987e6838700245b0803b0ada15a40a184430c1601840e1843510a6084c41841c38aca158c2b3870b0e86070c14f88268c17002410f85630bff1a0c1dec5d10c4e18342e7862b0bc22a5442483bd10a10026004832381022b2204bc0970a1905ae2b1868281a718ac30940cb843a01ba004c03b0aca032c00483c901a6214c40a884f025a298442885ff0daa1e4c03085cf0c561784309816b06450f262b283af07561efa069c009019600ec2ff86d501a6182a152c08b00dd034e2b28a610256018401d85630ace0a9438380d304e61c3c3f5812b0076173c31585e104e6036c0478081018a1a12069c5d30c4a18842e7862b0c2604ac01d83c901a51c1e1a182eb06710a962b28a610b9e18ac2f0812b0076158c2b3878f054a09cc38780d901ea1fac04085d90e0e212a152c56514c2174c31286210b9e18ac309812b0076158c06987950b0e10b439584310f1a087415283cd06f51e3658c882f06f60d841c688288e0f022c383460b8aca147428a856310c2218c250858710090cbe045815e8013032c01d856500da0ea40048853109e04b453083c310a21b543c980610b9a173c314862b0b86184c1918003065e1334413432f8ace0a8c0e8878d03ae0e3c0204323899a0dec413838f05461e320b5c56514c2214401d856d0ad60bac00382ef01ae21340d981ab01ea2154400836308da00cc57c83a3064500261d480cb007615942b185670256182c36a80610b9e174c31586250c2618841978a6102d60de400483c904e61334387858710c90f262b685650ac615ac3ca8587085a0f241bd873516320a8c1d1479590ca20c41bd82a3071e1e52004c0cb0076182c1d4812b0daa018419780810b9e18ac2f0856514c221640b583430ba2189c2f782eb00120cf423c819c86f3173c31585e102561a7c06983790ff12166095881d103620841f580c90f6905ae2b28a610076158c3c787f902d6161c3958335100b13843a4416b80da05aa3fcc5cf0c56184c2f0812b0752019c01d869f01a60dec139838b071a0e3c06c885d0f2e1e4607a85b3805a01420b5c5b302d621923c7c5cd0c5216e43d9470785be0572197c03b0aca158c2b388611032218c2c3870f04e60cba305c12b075201b42b383c10786217c40c821700c217342e786290c56170c2f085f50c26182c1bd800306f220ac15181d10f22075c020460b842e019c1c5838d071e21643c882a3005a20ac3fc8052865f20ac0d58b791009032e01d85650a3a14542b1832b0c1617fc25080cb102a1fc43c940cb8c1617fc36a83ad007602042b2812b00c2173c31585e1149e022c1978389002a01bc10e80cb0f1d0cbe2e886270c1a173c31586130a2a0cac28e84a1075a00ec19788490e0e2bfc240837b099a0e3c40682a30f091c1e2e886270c1a0eb401d851506561474250832f1092173c3158613069a15942b3886b10ce208406983e106f611fc1398869071a21b4383836710b90cbe2b2856305e20cbc43288671537161c3a44a4f8bfe1744313860d0b9a18a42dc85d9069a0eb43d984e1109117662b4856d088600ec2b2856710d61fdc06984350bb11ece00180368c170cac01d85650a3a14542b187b310a62054096860b0f2612843f8c48109c61d22305c06d075a00ec2b183c110a20bc430586831529182e305860d0c56189c30985d106f601841c782110f1a0a8c41347b3875a02043f886d5019204ac03085cf0c561784036803b0f1e16cc5bc83e90f6606ac3da47f1825601b41d680810ace1fc40308213042e207440683e903aa1ed4423c01301891fc61e0806d075a158c2e785d10c56189c2f0860d077a1a0c42443bd825600ec00382f101b609cc1de47e58ac6159c09082c10fd91ebe04486cc8f0315941c447138a0a20e2384c20f0432203a366c21f00dd1a3e1aa83d0899308b426445ff8ac62e0a0d3c563034d17ee10f8b2686e706bc0d987e4857b019c036824a834f08b427d40d390662d8441081ab0f0103461d683ab10bd01561068217101d00ee01d805501a2034c1798853034e0af2179c07f025609cc43582f30a0a20f2179c56514c221ac43083bb042a01842e886270c1a17bc17985d30c4a17f410f837307732bbc4244373843e1594175838900ce138c40b42f390d608544308b171039034e02a883116c22074069821d0b65034603f80d08547)))) (q (q (ReplayFast.packedGroup 6 0xfac36a826f010215942b3807f0c262a7c079860f011e087413a85ab00c2174431385db09960fa456a461380fe0cac2eb80070fc21f3c3ee848105e5183e2b7856d0aca159c30943e7800e2af213ac5150a3a0cac250883107ce09d22ffc0070fc21f3c3c18b2c84df0de400380810aca159c13783eb0c1e2d8441f860b0bfd183e003826f07d60de436a807f075201b404085650ace17fc54f80f30026023c0ea860f14c22b943e0460f8752183c03085d10c4e176c26584cd01821f0a307c3a900c22b8458945ff80fe0ea403680070aca159c3ed87e114c22cb43ee8b79054607443e6877f03ae018400f838f0c1e01022fec34d00fe0ea417987a9003a2a72137c37904de010c2b285670102182a2fdc12f0f921f0c2dbc4cd0f6d132e06087c880872a7c28a832b0a3a12842b3806d0aca0204079801303aa20fc0478015155603d41a6807f0752001c1f583c5070e0e2c2d584cb152e01842e686290b8618541e8842f086a02d40e080430b6e13842ecc7f715821e5a2dbc5650ac6109c3a445ab800e0fac19585150a3a128441f856310d620c440e87c5090205b456b8700899720fc1a6807f0b550f9e4198481101909d62b188330b0e1c02137c07f0752019c03680070fc2086c13a8b610fa2132c1f587df00c2161c2e986250bfa205c13783e684eb001c3f0832b0aca147428a856309421f3c24087df1536001c3f087cf09020cac10d807f07520fac1e287df00c217342e886290c4e1854306827486f3001c040856f0ada15942b3822306f21f5c55580f3013617ec0038b3707861f1c42943798ac6088c27d8379000e0fac1e183a900fe088c04085650ace16dc3ed8213153e03cc03087c1011e2b7a1bcc007078217641bc8b61000e0fac1d4807f044602042b285670bfe2a7c0798013034211e41798213152d17fe1bc8b61000e0fac1d4807f04461f4410983c886f3001c1e083790bb31f742ff886486f3001c1f583a9044602042b2856706f203cc00981d50bb2084c10b880c8bb301fc2ec4379800e0fac1d4807f0446158c3e7821706f1184e55580f3013617ee2fd806e8c1703cc0098b488bff2a7c1f487c28bf70224045811c8b0b001c04085650ace1f5c2c288268bb3088c1e445b7800e02042b285670fb620ac2c2caed01e50fae09781330f8a2a7c3ef43c98ac60de634182f38b6e2a52003c07f000d09c65af867e838720cc5b0858481b32ba442040d38ac60362003c1c3000d00ee13986c68013159456d4007801200ec549850501a6001c004803b15261c4c04085630ace09c4565882284e315945308adc807700ec282800904e22d84388803b077204ac03085cf0c5617d42f080cd05e509c601d800904e10bce4198b9306f100ee003800901a6159441a88391082298441d883d0256086c03085d30c4a18842e7862b0c26173431485b90076161c21683cf079a1ecc1bd40098102158c2b3880901a6001c01d85650ac6159c17983c916c2069c3fe83c107860a7c42f8861109e002441543c9853e034c17983c9000e158c1f580d910290fae06982f3041a01842e7862b0bea17841f5827306f10fae2b180d305e60f2427d82290f750f261e183bd835e2062179c0070ac620e41e184c9101e03661b984f481a7001c01d85650a3a14542b1832b01a603642d78a93094214143f8880e81b30a7c06980d916c200ec00383c881b3001c069803b01b209c6282858481b30cac28a851d094215942b18835101e210441e858709021d22069c0d30ac61f2c06981a7053e001c06c879b00c2173c31585e10bea09c41bc8273035e2052138c0070f3601842e7862b0bc206f401d808116f6036c0478095018a1ee206cc00701b209c402a820b102909c606c80d30ac601843dd87e30452200c1de40d9800e20d441187e304520bca069c0070076034c5b082710b5e03641f5812b07710fae01d800701a62d8413885af0793036438880610b9e18ac2f085f507d60de413983b98a0a1e4a1bcc03b01b6001411e81c481b315942b1856716f60364420427180da02042b18567077201b404085630ace0b0413842a5907a0fa43dc4271878201b40038563054a0f040698b6100da001c2b188271046083413840d380da02042b185670582001c1bc83c9037a00ec0698a990656145428e84a10aca159c4078b7b1082120438640d3800e00ec2ec81af102a034c41045d9906a034c42044cf8daa1c2454943c9800e01b41bc84cf079116160d78820899f14143f943eb901620ca1e4c7d5101d0de603680810ac6159c1bc83b985820a7a1bcc06d0102158c2b382c1078201b4003885705e7001c2b1805504e10a963cd82718bfe0182003c00703870eb41e440d38aca158c2b382730b0e1c3a04bc06101a6173a004c273012d001e004821f0102001c09587e515620a7a003c007001202042b1821f1645001e0038009038609c40d38b610aca21843d5883084e3001c004821f03861df40308b610aca0de415282708387001c1dc81c310a600245b0886b10620bcc5dc43b9800e002410f8b610aca0de43888061054a209c3c984cd0f322142152c0070012087c04082a50ba61894310800916c200ec2b285630ace17642c3870f085a09cc21a87e686f3001c0e1c5fb0011001e004821f0102158c2b382c1000d02d62b285630ace1c3c213870a800f) (q (ReplayFast.packedGroup 6 0x2b0402a80cf800e1d9a02ac2df04e2001c2b6856b0ede0ddc1d1805480c309d4030803a80ab01543684061800e15942b187610ede1d7410b812500c21ddc1db84cd0ec62ccc5bc82a303ae1d7c3aa8075004a09bc1bb832280c3001c2b3822300860eac03085d10c4e17bc067819d02ce05b40ea8762819f088c0b5403b877a09d42768273019e00ec1dc45ad82de28c201dc03b16c2001c3b2856f0aca15ac2b38a3102de1d7c0fe81d914861a82276c03b16c20202067c0cf0076022c10f84ed049d16ae09b806e8b0b005c19344ed800e0b7c3b344cb843e158c24684f68993001c3b743eb800e1d8c021876d0eea084c1d582f106962bca067c0070ed200ec5b080ce87cf0f0c26440cf800e033c3b1403b80760ef6003875a807700ec13a429f845213fa02ac563053e0a74375403b807601541dcc0d1075314141bc414b886a052a0e8c56f0ad6159c55d81d086e710b40308b450c41015601d805506f2159c11481d502e20dca1bcc0070ec90dce0038b110ec10a960358aa880ab001c02a876e846b174c03040558076015206cc3ab1605015602a812b000e1d843b18765010a0eac139816d00c2173c31585e10bea07140eb81db03b21d543af802b019e2b4c0438757009e024c07a80d4819f09cc152403b800e1da4003876f0ace00ec03480cf03a2075c1518b79046a047c06c40cf846a033a191c65d0ee508d611a803a854b15a42b68443000e15942b38a430ee61d7421a870a853f15942b386c706ee1b1213ac0070ed1033e00380cf0ec5034600387768077001c3ad80070ed203442b3803b043a07440eb82a316f204ac003876f01b3001c3bb83b704e9034601d80d90786159c10e81d501a2214c42788470e35036610e8b2681a3036401d821d0ace07440eb82a316f20344003876f04eb001c3b0875f0eaa085c012838f00f209be5c0804081b30a7c1f587d6819f001c05fc4cd0eed00ee003875b0102001c2b285670ed2290c01d4081800e1d8a021c00701061d72004c223049d001e003800901022b62004c009010215942b3804301e600541c4806d017d002600380810ac6159c5628009000e02fc113822f06e62a4c40384cd019d02fe2b380811546001a021c37900130c8c003c007010215942b3826f00121f5c41a80f3002a010c428838907820ee2021c00700121f5c2b28567010203cc0098043102a2d8441384cd14621e4a021c26f108a00261378007017e010c5b083c901a60fac1b880d90d3e141400440d98aca02042b3827501b203cc2eb801501360e241d482a50a0a13b43d64275953e036600387e10a0a1f4a069c3c1034d010e1378565017e29841b88043077a0022021c26f017e034c2b280810ace0de4079801500860e22069c00701020f043c0801505761ec205fc0d301b22d841f38a9f0bf6034c06c8b6107ce15942b3808101e6026c00a801304de175c41f80bf04ea217c3d4801d099601845cd88648997173431485b9099509d606980d916c20f9c2b28567010203cc04d8015002609bc2eb8373107e02fc13a8061076a0edc435427596c2173431485b904ea1334415879f003a132e01b8343033e01b419c42758b9a18a42dc87ad10c6007401b81bb068621b40e1c4930679036600383eb04de02fc06c80cf0011036606986d504de0de413a81bd099603641db81c289972ccc0eb85650ace0204079808f155603d42eb8a9f00c217342e886290c4e170c2ed84cb035e2ecc01e878503d62ca2265c0c10f7109d62d584ca817f034c13a8b61017d13b600e8b46817f0f9c54f84ed0b0a216c26680be8b0b16dc3e444ed8f860fa44324373907613b4411427584de0de454f85d904de0de454f81af0549034e13a81a704de09d42c280d3010215942b380f3002a0dcc40788190682122c0dd881e86e709bc13a858501a602042b2856701e600540d7826f10720dcc1a040d3800e034c3e7458584ea069c13a85850bba09bc2eb8b27045216b42ea45dd800e0faa2ebc08100f601f457587888b5b0bc41d98055153e01842e7862b0b5a201c2eb85d9960a1ed22ebc5650ace0204079809b011e05b4005801d035e1e822c2c275034e09bc1bcc0070f6109d613780810aca159c03683c304ea03cc0098379107206bc0cf881886f309bc2b3806d0aca020413a80f3002607541e4809b000e0fac1bc81a108f217f21e4c79b0ffa208a1bcc26f0baa0ea41378055000e0fac03f806d079109d600383eb00fe0f0c1d4806d0fa61f743ed820d079109be00380810aca159c1bc826f0fae2cdc3c980f30f4a005413a8215099a21445308389109e0ea403f8853069a04c454e427584de161410e882684df0de4040856d0aca15ac137827516c2087c30783e7070a0e2454686cc84eb09bc00380810aca159c13a85d714c20e243ed801501e5175e13a83790daa09bc04085ff0c1e08742b28567010203cc0478a9f000e0fac26585ab1632206c3e1816d0182177431285f109c206722d5c5650ace0204079808f153e0edc26687b70182177431285d300c201ec03987e715821e1a265c00707d615942b3808101e6023c54f886b09962e6c2ee86250ba616ac030427586f21b541378007010215941f5827506e20e2400a82eb05ee0aec3ec87e115f60d1c1dd83310c1a189c2e886d28b5701ec03985d884eb0de419585d7000e) (ReplayFast.packedGroup 6 0xd14462485d88a211ba42dc1af036a248242cc1ab1249215e43b834d128d21560d789e690a706ac4cc4851835222ea427c53d0ab101de03b84c8909b0d741af8a2890971144238482b905622ca424c4db009a0e9a423c18b1635211642188c68b9b14f42e645b1804200dc18885b10b75210e1a6835513fd21061a68a0e907f13642c0483d87ca256a41dc98b036a26f241ac1a9035622f2419c8af131a06d44df4831941e120450e482f89ca1622415c1a9117d1e5614b87949053106c2c04827928221d40d9892e904b06bc0d589969047114424f4821835e278a40fc5230a4e060240ec28f050d206e1e1833a903301ac0338162902f0bdc1c048159502067a406c2911479036e20380da90170c14294480984220672403c3c1060a0e0a402c7750ffd18d605786349007159c1468580900315042ca445f889a117a3ffc41f08851ff609c87ac8ff3158c549822f09ed12f622884bc8813109420447f789c2134622784d086370a5c26d804d04010c4e189831b00311fce17182310a111fc64dc89c9099a27423f6c53f0fd716942ad44bd897a11ba3f3c1df12191f9605c811a8fc710841d147e1923e247407c88f28fbf113423047dd89621182242c4850a511f6e212840a8be7006c01b8b7510590d661ac85f301811f662758a828faf05f40bf85288fab082459c471385ea1c4a3e8c1bb139d1f3e04481e900a51f3604587c9827201ba1cac41d072a16023e3c35512891f161e1833e8f87087412547c18272088416b82b68f7f113423147bd871e0e3447b47bb847e0b1a3dbc2630ab91ed600d838f007d1ece203837a8f6312640d047ad844e01ba3d5c091012a239a3d4c0a501e51e9e17a802d0736014c26c83268f4b00cc23681968f43167c2ca405788ea135c26c80568f3f04ec05080c486530efc194479b827a0a0411382b68f33134c14d81bd05091e5e0fa82518112014a124c25100ca09223cac421009a04723b7c29b0edd1e4e2258460817b16942c040b7817a003405b478f844e0afa194c2fd06750c7e18f801106511e36016839705ee0c823c4c5590a2e11c23c3c5a7087d1e1620d878381c6104a3bfc45500311df622a845300311dde14785808eeb055c0a8806e8ee70fcc2a4477182e2073a3b7c14305c9135622684d48edb089c1408b2a8ed7021c0374769801a064a3b3c2f506c20ce23b2c38507120bdc0b24763805e065a05fc02300ea1d8c05f8ad10b851d8e07e803c8ec302845c6475f82760284075444589b60e92220c4450ae611023aec22104951d6e04d8135020203aa3acc079004e0e4c020475781d603bc0538410892f00a405c4495892a125c294475588b614a2180c22104990bfe18082ff0a511d0e17c832085bb0b8416e85808e3729a40cb46cd81161b32389c36306751c461d785da8e1f04fc03744c788da131a386c01b06aa0e4c01b870b96ea00fa123c223048d1c26111824a8e0f01a40ae46d585ae1b4e1108b588d9b0b5c12746c785a61b16110824e8d4300cc190469f86ea0f42347c01301711a161c9803e8d07019403182b68cff005c0cb465d86c60ce2301c46d0c0518ae2368557098d18a60fc81f70b01189e17a83388c4b155c20046238bb62aba310c22f09f9186e5348192817703d405d460b8c160ada309c2f50681184623c83408c1f09b406a460d85ea0cea305c22f0b29181e176833083ff0f0c03741fb83fe15f40fd460385ea0d8c19246018c2a0f4217dc31709ae28fc23742f985f60be429445ff805607e41cd80528bfb04b42ed4591845e164415f45fb8b3a292a1d9c01114a10bce1d982f28beb01fc34745f18946297a2f7c56714cd02fe09180be8bd70eb442445e1805e064a2efc35d14b517762b38a628017189c00545db8c521ffa2ecc6290c21175e300861a8bab180430345d38c4a18822e8c6250bd516c63158602801716c400545cf812a2b0a2e6c52b14d9158629585608b8b14ac52944718a5a11c22cdc5630b35165e2b18596850f159c14345958ac616522ccc5630b31156629585588827159420944158aca1052208c565082111be296846e88ef14b423b44738a5a11ca23ac52d08e9156e295855a8abf14ac2af455d8a561572144c56705110a162b3828480ef0dc403b4007800e2c2a2dbc2fd14ad13ee003877289db001c3b844cb800e1db21f5c0070ed50f9e0038760876f001c3af4323800e1d72160c0070eb10a8e003875684e3001c3aa41a7800e1dd20cdc59f0b0105ae26b8580822b04dc0644113822a15fc08940d989b607f2059c029016501de01d862300762ac411085630ace0b0408f813f01b22de4151819b03ae001c03b875881b300ec56682210ac6159c160806b104a133427d8a9280ef001c3ad875d14861d7c3aa8095004a03e403a803d01ae170c02ac6290bbd00ee06780550076001c0b5876f0ed204d4555810101ea2b0454f80070eca1d6403b87550eae08340978023034e00f42e2862b0b9e03620d3c00703ae076c599876282d715a42b7805505ce098a05fc0910181015602a803b0aca159c05f81350c1502fe02a803b017e21445b08827169213340098793057601ac0d340bf80aa2d8401d80070ede1d8c05f80070eba049410f8b610aca158c2b383e709960fac23c84ff034201ac00980f280c3159c5b14055807601840038769026a))) (q (ReplayFast.packedGroup 6 0xf7405580ad01622c0c18380f504da1cdc35b8741061228ec066812d0bde0354129825d030a178a38cc7990e311f5622884728bdf0a442f747738a6a1dca3ccc7d909d6113c3cc4185830a002a36ec3cf0db917be2a185ef14ca11d4007857b00a51d0639b8a350e81014e08b811b010e014a33cc00f002e0c82339c5430bde11c2332c45508a62c422d4c9e10a0a28222c7c2910a86135c2378471062a29a4588404b8842135c0258a668a8b2dfc0c982570509150e292845514c9123e2968567160e14a2232c0b9162d011e02381cb89ae2b6c511404783962b7c02385a104c9072e023867305220c5418e8adf062e0fd41fe8b110026072c2a0858f067a29e44b48a1707d22832023c673008e0c741488465091e299406f80b8891f096405c4465863a1a3a023c5a90ce60c7418a8adf09ae0a440238543091e0b6c4de8464891f19cc02384d7062e0ff418e831508ca0fd428d8517091e11c22a1c17f1621123e148831d062e0c545888171050a0a6c53e848f096e12e4332448f930a10d451540478ce6128c14885a9062e0c7418a8adf07ea011c16d84650a3614bc14380cd02061512232cb110397004c1eb8aea83032c1c1424047862e11b4232829108420c7418a81171466047406e80df008e1e342a186790a3612242478491078a2c440c081cb00dd19e629688528a87150c33c43f587de0fd22a2c42109ae15141d145a98b522b7a339c4d70faa19ca42ac9cb10aa232a3eac7d5151529e63cf80c500d229e2545cadf0842135c14883a71656012c28d858f15160a12595c42109ae0e9c595804b0cf32bac58846738ce6135c3ea46738cf20fbc26b8421074e012c588845508de128c5458291160e0a2c0668b2b15d614bc1ce854586e2151420686728cf3135c3ea842109ae0a441d3804b15162cb458843f587ea19e2596c257050a0a6c53ec6f914fa19e2545ca8b03962c42595c2910a46149c1eb847501be17ba3eac0170022114c3ea4a3394660f5a594c53d15dd2c9e1c283c114792c8e22784e109a52c6603482b514f12c5e1488b05050e04e408b4b13960e0a1a588c291160e0064585c0df14c90fd61fa8662960f095c12c8018960b045c08d808702c52c0e37886e91603108c51d4aff8b3a1eda57dc2290b2d29d61428a750a512bbe2d082ad0b312bb617b838295d714b42b3825708aa14a2574c53909c6162250ac4bb0abd0e4650a8a050722245a573c0cd050d262e215898a95b311bc56c847695c7127c24e8ae187860ce225ec4d709792b7e29684d710190b2e14d814305951f963f2806e95bb02ac4ffc143022d1e0e20d89ff0f06135c56d48538ace006412b885295830bdc1c34a3d8b3a28f252dc28d14b616845604a65851629941434a8b9516073a085c10b04052a2e22a8a8a901b159c4064a2980660c9250ec18d0fbd074e2bd8a1d03a60f045144ac1855a2b02073c0e7056a104c28c85988eff11dc238831d0efd2b6e1488419158e0df407189ff0826148c29385ef050e11d41cb831d02321f943fe4ad98a4a17ba56bc3ff0ab12b562078528947f159c14880e315a91f9602387e4947b14f42ca49ff88360a444ff480b8606202a3c1ca3d147e1e0c14880e30fc92b5620985130b012b4e1e0806e959f14642094a3d8026005451e4acb80560142564c18304b92b1e1ea80e908252b16213843895870bf41df8382958326f42cc47778ace1dda55ec5390856163255dc06b057d02f614980bc957316745294ab7802600540ea806d07112a8e034806b15452abe00a801101712aae29585a30b012aa62cf8800954f16842ca4aa5878208a4551417f82fe05c42384aa383aa005c1c444bd862e12f254ec13b014203b252dc2ad14b52a6e256854a953312ec22887c690bb12ec42e482f8a6e20ba54bc44d0fb91f1e29f849a8c771f1c43b45f1815e18ea2efc5f10bbd2a562598546951b00440cb4a5b8b42296a05ec52b0179120e1968482951705c423a4a8387f610fa53ec4e31515253e18e819108e9250e4a1894f0b0e252a536c13500dd299e18e83a694c7062c3df4a5f843a093a52dc59b0b3215044864a5780ca018c0ea801301d5294e29e85988a9314c42a44a5180f60522150c21305410bce03f82f281b704b406d468580f21a123e6c2210f991c3603c870c949f006c5bb4a238836288a525c17903450dee1d5837a8ff702243fd4849884221223c9c4a50f25292611687b0905b01cc41645dd851a1772078c5650ace03c400a80ef00d60e2409e803a909f16744274a438b3a29f23c1c9bf147e014a0e9c3850706005c181878303a528fe0078011147b073c0368382945315ec2b885950b36146414084129447038c20a4a1d8afa15ec4ffc0e30826149c14549bf80ca019c0e78017070526f628d8284931b05643ff47dd83161f724c5c5390b11256e10f81a49283004c0068196924305bc0d1491d8a4a127a486c3c1045213e2404c16d101122ee2cf859891670c3c3df486d869a218a426c4e309c21cba2f8c84d0be121ae14581e70bdd177e42685df11bd21361a6884c90d301e41d8826e90a714a417c845988b200621bdc2ef071a0dea41dc48b103513de41d81af10a513d627a806d09ed1fee0f487fa90cf040c0284865848205323eac19308e917de0e285f70fa9218e1aa835f144521861a288d690bf) (q (ReplayFast.packedGroup 6 0xa440718a65008e107c029411783a60aa408b80470593169c4c64117822e0a4429c84e30b160a6c14281bd09a5045e3608725008e107c11f84d50e960f740558117019a0b2a15ac53f05690aa602382a9059a056420f82c90b120fdc33342cd8552011c1fb83030a7e162420f869d084a1cbc39182c9047e050c1664303880a14ac023841f0522125c06684090b120fdc18186b08813168c20f8a8286070fdc2d18a8306050fde1868305895e117a181c717059710340c685ee856b168c1fd82ab897e1562154c2ab05520ad2164c5a307f6111a154c29101c60aa2155c2ab056b1a542fb86f2855719cc023841f0522038c12b81510811074e0e981e308ca1ba2143c4650e65078e1488047083e159c26e8aaa83a7011c2cf829103c614f40e98159055a09a417241d38a7a1a6c0e98459008e0a1c066840d06e20aac1ed42878a7a1504023859f05220a1c14d82c883c70b2c182864703a6011c2cf8673031a078c066840d06e20ad42bb841f0ffe040c1d142b58ace0c0c294844908c60aae18382aa83c7074c023859f05220a1c1458a77092e0ad40de87ad0aee078c01c859507822952182c5670522011c295867303a6125c18185290b3e0fdc1598305095a116c00780cd0b3e107c206837115060c9415542cb83a61bc40e980470d2a2874251884f07f612bc36f411785220a1c1658116895b011c2cf85950ffe13c43ba42c98592050c3ff42c9859212b2182c2f9060a0aaa256c4250e410fde1fb859688b314f42a086b30e8e109625284e10a110c0e2b3851907ae0be418182aa88170acc57d82848557167c20f839f02061ffa0e9c0470b3e0a4420f80e3050e039c5118a3f0566074c53b858f00dd0376215840a808f011c21280dd07e60aac2a486fc88af115c22c440b957a0a6c573840a8873063421c442581ba10942988a94884b037415584ad0d39037606e80470df6037437b842501ba1a6a212c42504a614da212c2ab09aa037438182910a8606f421286f089ab0a44071828b037a13541b88a228bef138c258850885571dcc155804701ba1bea2c8cb5707a114263ef850903b2134a1fcc16d06ef08242fb42ab85561dcc06e86b709622872155c2ab07f22a6a155c37707de0aaa21cc7bf07b20982155c0dd05221bc41ee80ab05562c0c21180cd084227fc21c437781ba0ddc0c6869a86ef037445983770dd112b62568a1c86ef1514071859085572dc437840dd81ba0ddc02386f481bb0ddc06e82ab16521992155c3770556037433246738522004c58546658dda1be42c4c4e313150aae1bb8697143a128c0c240dd8836038c2958047052203742d288030f0a137429382a994e60a1c15582a90cca01ba1bbc58906ee196a332c37d1445186e539824a884b109414580cd081517be1b8823f03ca00e43df8307073d16262138ae889a711342694543889a138c269437796520ddc2ce853d07fe1eda1bbc37701ba150c0668b710ca1150e14884210a8609642c445918842163c1488a6505160a1c0078013044e0ad43f2458f86fa10522c4cb1908421024582816301720434033801106320e241cf45458a4e1e122a1c2910b1e299229bc18d04b913ae29e8afe86ef13ac2ce80470522159c1bb40dd81ba1e121bbc52b09ba160420d837689d72c0432744978ace29941458013002e0f5c3eb4465861e0f6a029c00f0026014a204c117092e04621fbc56714e90c261f88662847708f428440ad87fe2932023c0ad008d0356007868e80a702e40294047808e0f343294047808e035411d86531652169456f830907ee033437584e30812123c39844098522150c21284650a5e1622184c5a515be114429f86e306120334232866e87ef1b8c184c7db0dd508ee02380d50ca6169456f84c103970f3436e40dd81c6106c148830881ab011c06e859d15be194c06a818584c6173206ac4a3098212ec06a83cd030a0f3c3564185847e14241e784e10e4d037605681cb0ca6011c0c284510a7e037411d86f308a214fc11d8b010dd508ee11d8377879a1b8a11dc7db019a11920c2c653030a0ddc1fb870104761baa1bbc29106ee1bbc29b84eb089e162c269829b037a0a24066854486270c4c2374377881210941bb882f0dcd0fde1e68734830b072c32984d70096061418b8590830b061406685ef060e0fdc30d83cf0e55186e0258185019a17bc18383f7062a2c1c14887990ddd0fde3ed83db07ee1b822f7c04b09ae1646332846e8a8b1f6c377848f884e20ba232c291084a11942b8857b0ab20fb41ee8add08711196339847104a62b2206ec0470a7e114414884d715be012c0c2847108de037418a8b110a8a05bc2c8849c8397011c0e584bb0982128c32983cd079e1c542f786ac84770ddc3fb41cb839608ea12bc28b0f1e0a1a11dc0470982135c02582910ca6128c25d8465019a08ec2928257032611d418a8b0688cb012c0238adf0a9a135c14885430c3611d418a84650a4e123a232c42105221194532423b84761abc1e786b08d5f1f6c1e786ae847708ec2f783cf0e2d17be11f8509079e213211dc7db0e32138c11d458f801e11960098464863b004c00b83d68613149c1ea8a65001e119211dc23b0a11061626b829115b20c742c74047815a011a06ac3cd0da102b6071841b0f061052023c0470ee61bc405686f70dd210c451d40ad87b6) (ReplayFast.packedGroup 6 0x11fc27e89010b060d9c47b8863121a0a82198c33103660bb4480836711ed261e437834d12d223b448288e5026e23a404183ad023e04fc47a821715ea16f45788481006e000c198462b92d223b448288e5027e23d410b811f026e23a4041886f069a0eb457a8af1130e18ac240898b120518ae19881ab03660bb447588f3120218ac47b498b920a23944b488ed027e01ac034847908fe13f44808ab90989261e47f83e111f926163b388f68faf1f5c0ea407d80fa21ba4b4c86f00c601a40cf816f11d606d4478824f10de23cc0da88f105be0b4c4b488e892f3067c47642a1854223ba4b4c969120221bc03d88f5023e01a45478225034a23ac4778493091a23e448183bb114e16f41a68b3e92d325a4437497183ce092a4b4ca85037205bc475494f920a2392492cb4111d516ae04585aa923b08b444749078a022402482c3e911fd22ce0f38248914f084c57a4899875e23fa381c131025a1c0a44bc2d311e5224616f88f2911f141448147e1824a04bc09588e911ca1d8447347038e062392392c1b511d51c0e3cf88e6890b122424246d786c620ea364c297008a047234ec345069a2352349c7250fc10a7636b829d0d91151634985450d39192e325865a85970b2c381462d815e18b2431c393071a23ea24cc3c31492126400b8340864f00cc19345f380e617ca430c52b04d709ac3d1485387860d02333c6671356273c0d588ce8ccf199c0d981ad1135199e4c481b9115110e60e984388c97199c325482b835a06cc452482792f206cc44747e7837206b444841b1904e06c444081af12691efe05280ea83631f9c0d888728f031e0442987bf10561e0442987bf1131214e3c081b7037206b4453482b8362225a412c34d10c11ba619280170dd1200e0078017064900c60188b848fe7107c0cd47e7836606ec49747e583ba076c49247db89b629023ecc19f09390d3e251834f10c51efe0d981bb0372261a3dbc51b12391dfe26b877e8f5b0ca41d1425b802e005412d479989ae11ba259c20301960812230c4b308c1066e2b1819a81d30a3c07481c9030103a600c80e916251ad6101808900a118be057862e8cff00cc33f83248cf7062c0c386b4881b01fc0df4409881a102433d478f826a0cba230c18b08c11e1626c84708f070d544f741178952045a3c0c7811056228a3c0c781035e06ac4ce4781932206d44e04769875a0ec44f8476380fa082411a474b8af615f408c4747802e003c14881808e83105c20f80ec8e6b15ec2bf82008d47062c35144d389a60bdc01d472f8ace2b5414547258e6a1c94397473789ae11da39ac0fd0e5d1cce2cc84f48e6308a40ea46918b421a442cc472f920e03dc4824727802a0312392c0fb12e11c860c581870d31035e0ba8762812b025406b4719852a046238bc7d703991c561a689568def083455646f581e20ef22eac01b006d0c0e00b80150605172e2ea85ca8de7114425d8470844b05dc112819e8de3069403480c88ddf0efc17e83408ddb088c2778a468dd7105c209450b845a0692230c5470a1611822c2c0330b0a0662374c03303311b9e14d87f28dc700cc27f46df890211f450846dd826a03aa36cc4db04911b4654081a28d97124c38945bb803a024c07b807b01ae16ec01b46c18682005c0d144338866049c52846b785b60b442c0427794b6104212ac25504ed051e03d8147161a00da359c8a90902231a150c12b0541094e02682528d37136c4a746658b3a1a6a0f1c41b03c5135626c86648743159c26a439f874215ec1cf41bf86aa06fa358c245048601ba357c59f0d5b105c221469b8a7a16541178a528d2f15042798596881700c419042898b2e08a42058289014a03b234ac15b0d210df61be84108d230ac4157806e8d1f0814101824303a91a160328b208ceb0ca41ce40a98a32146c054467388ee11c422983208ce32ac401d45bb957e16ea333c29d0c91199622a818f08e105fe0bf81d48c83047408c809b16a917de4e181ab118517be00c80df162507060e081e08b1f2c7c1bc45898b0e26822bbc9dd0fce26522a4c9f9140a161c5044545853a1a422a1c379163e00ea0f1c0e103c514de2c08b6b0231009e01386848a6304f4079450d80261da2284c119023a135404d8b25006200ec27fc2f70031137611381d489ab005c009856501e62a8403584d38f0200ea256c22b0341125e4fe8483942e161c50d42cb85961b62231c29d0d85116e00e803687ef0fdc44d882513111116032806709fd0fde22283f688b308b40d0444d9396269c0d588ca889327344f481af119911160da81a9115110e646789eb035e273a212c04d0fc51036213842b0ce11026211867487ef26ec41288b68607096c17c42cd806202e2165c29d0d950aa620f8aaa84af098c2ad41d383a626ec0d988b684a7108422241e387aa104a0e9c1b1037622a206ec3d30705014e02980dd008e107c1f685a714f5037606e83f300a5037602981d305520fb412b844d05221bc40f1825301ba1c0a12bc29101c60b2c2a282568597011c0a8844085530b3402982cb05510b3621c80528597102402341d380a60fb40e9804685530fc4320428793ce141450d425d80ca018c15f41d38b3e107c21f40539536074c02941e38a1a14e438141d384a6062c12e411789c2120a029c1d3022e078c1488053050e119406e873a80a7))))) (q (q (q (ReplayFast.packedGroup 6 0xb642c0469d84521dc209fc13f06921a7209fc13f06a20d74469413f827e2882108c5170a4a1474108422b8456069239fc0470e4b136c40645ad8a7e2a6441185ad10951c461b7861306d91c2625f87ec888f169c20f84468e0f136c3bb47038a5a20fa374c0330dd103fe05780fe874b13843a9437f8832135c1bf831507490c261f783088daf022c0b146cb84b60bfa22cca8108b11b1e0c587de8cbb0fbc232462b82460522312c48d0a1518862a084f10b29184601c81db0aed182e17f83388b6b019438344918026005c33c877f06491096057863686af15042cc43338c161662198ca4506d10ca61ab8433161a1a7a17cc3b50f650a7e14f862105090a2e04d80ec842f00a4028421185fe0cf20e1c1c313b626dc0d588e2838720ac45a81b9132506b60e181ad104e10d44c781b3114106b63f381b9035a10d445841c3838625ec21a89b48387070c0d5897f086a27620e1c895086a23820dfc4db03f608142bf828f154a0e8a0cecb31074d05e61168ad282d3109c39f413f8d3a0d5446c412989b211d206fc29701be0a2c0f58112820b053c08280c90151030626d842480fb0ebc09985da80bf08bc3e4405d872e2b0200fc0830e2100261cf84db14c210641d34005811207a43e14001800221bc00288ed0416085c10881ab11e223d447788eb11e60b4c45940058002017c00488f5041a007c47840019132001400088ed001305a4004806510de069454888eb03722404249894f11f100060b488e5001201c443781af11e2022c47481230bb616e402e800115c90176004807100ce21bc0df803711ee0d741a688fd0ece23e2002c16911ca0024038806710de23d4097805d11da06cc002890080bb017447888f5003f21bc5a088eb003e00244ad816911ca04bc03881b916920894480817911de124445385bd0385017643781b5035e0174475816f11d90176004806510de06bc4bc40058bb62bd457285b9162a000400281bf006e067447b834d08f21c4c47c4035868616da004c00900fa002448e8009018221ba004c8f10c22240401a800911da124c4ad400991e204fc17c8009076204a2004c8f100120ca447782110662017447988f10d8e1f8217cc32911de00d41df83c305f223ea194c86f035616d217cc4cd120504a6481822300dd00d632e88f8801708945a082028013002c52f800b0012240c31288ed090223e423c803506520be447d40358c4a23b430889010016002448182190069002e31288ed08f21844480886f00161c24125890300da081c110848111f21c4c47b802102521314521886f06aa2132094c86f06860cc41d889690d3e04a2005c62511da11e430889010c56197447c800b11de084401ac8ff06c623dc43787030f55002e308890106c6002c09f81e7019600d419989870031197632e88fe8c57184431288ed048611e448084c50c5623e42408903112e2ae427a462b88f21894476813f065201bc31583c3120518ae47f88fb07560cc41618219112e23d42c38133173d189623c895a83ff088c0ff461190de06cc0dc892511d9181e54081a08b6b23c4475821d12e10cd61d683450c0d09e617a86d6839f136c1254129912223a2060ca8f0e49002e00588fe80fb073c476405d8b6a202202cc79b0eda1684400400b82d2239400583e911f1002e0b488e5002a002c1e188ff12060f8c47e8059067a0d944834059801623fc0b488e507c623f41e18903066a23cc28086251201002e00a833900ba29642df886f00b223b400588f100fa06fc0dd88f70d962402005c0130016087c308405990de017452c85bf035e03044788059001503060d9890106c618aa02ec16911ca030402e812911ce0294053800b11e200543bd87790682125444740c182d2239404780c0801705a4472800b002a1ec410f8221043a23b447a88ef025e09e41988af48f6305a4472800b011e04fc0378071011623a40918ae48c230ec43d8890284f32c54308880881b709b406d41cf835e21ba0b4c13f0191002e1038013033e005400688ed042e082c10888f511e223bc437800b160e0a0413c886b035623aa005c8ed041623c409f82070016085c47a806f042223bc0098a6f048a0ada005c8ed0432240c1e088fb078623e417888ff042223bc10588f1042e23d4103808f0026073c0ea81e704da0a0447588e702d2036c2f1800b003e21ba3d5c3af06621eaa4c3c0170dde214c47d8903130e23b40bb82f8930f21bc0d588eb02e20be626688ee83870cc43bd8779037e23dc17c803706860d341af88f9038624024c2c3b104362bd24b4c5b90bb61f863f088f4920b122c377469f80f600da32ec13f07d2032447242a1844613e209fc86f054204fc47c806b06ba0d544c288fc85432264150462b837e23da150c86f12d223b4150862b11d20cc409f88f912d223b4035865d1206122c38988f7120a0844477890d11fe06fc43184350d3d2416035813f11f21974481848b0e2623dc198811f0f572bd42de81be8cbb0cc409f88f912d223b408f806b04322bd42de81bf11ee0bd432e462b866225a4476811f026e04d409c88e50f5623d410b8ae4866301fc43742a18366240209fc96911da047c0358069075a2414472813f027604dc47a88e711fe23a410b843501062bd411a85db15e22e7430a886f069a0f4431583e111fa261c481833108f2) (q (ReplayFast.packedGroup 6 0x15f4174437d86fa01ba08cc04d052e10843ca895f023125e64ef89a1036a230a4afc09b0599254616683a68feb1fd4060492f802e2a32491c59f08851ee62d387b89203169c480471796661c5a483cacf154d237e14b8978911f13fc483407980f2223a46bc4f70eaa227245cc52d08e214742c0446388c60cb414e4219843221a2457c57f040917de2fb89a086d7158c2428495069e0dac32648ad881e0302428c31d15011d5627b88511159115e2b184568d530904354469782ea1d52128c02b04a10abe2d082af0d2d1aa611e86a885630ac407543018602166a455c66509f10c2e185866a90cf0f042ca4597834212b42cb482986661d2609c85988cd32c3c2cc46618cd219823a2c7e512451c5638a88808cbb193c32a865d0ca51cf60368aba8d6b159441443858022005c43383848cbf1ad40fe4145828a197a396cb6f0e891296270895e82d31cb40b484a5084e24ba0b4c16908461d22396c72d094a1cf2396c1690e9d134e2b685650ad600ec269872c90e722ac45747838f060d741a888b88f071e0c45e41238242048c1de8a9f0581218e42684f5038520d61a6898286b7235c1ad88348f7b218c3de895090e321c40d4887291af20d41a8835d11ad0c9600a8324906b20d41a9835511bd198e1e18aa68cc319841e686628cd30f3c1e58668913f227c454486d8b4a21b246ac8d508fa11fc50948d5938e11ec4e848ab86ba0d44455489f869a271a41aca2506be2352419c833106a227c0d7899a9327227c1a689b0932311b409f498d863e210a457c98d115d263e1a689a4931b0d544e9498b9312242c0ee89b8930f0d741a488ac92ff22bc1a689d48e5b0e9c1c24729845e2c72370c6e10e52108c39647ab803a006c00043eb80f605321a7c34f0f550d161f58345099525ee4bd835f06a623124bdc8cf06aa281a422c8d106aa2822421c8431089226644c8a2d0a0a27ca42fc7c51479037620b80dc9087210c42f49798aca106c38146e391b20c6c42480c102e200cc17b86e30bde078c55b4597845a165a4b8c46d1091113e46c844f11cd25a61018b630409253e28c88ba91a706bc4ef47d3909213fc06045b58b6a1daa3dcc417129d014e21080528297020c0a5477f8c221dfa3ccc51b11a503be09e80ee8a1315b4284461188a61e62087c10f016d16b609087d302462a7c3dc40618ade15ac102806104050416087810484af168c12b428980d20a2212cc4bb0b59037e12c80de8a7708c43084491801e124200fc127003d052e093814a822f14ec08b48d38a4e234c37547cb8b3e1abc3e588ba855b0ab439949678ae215d40fe48058ef2167c55484f3100909460f7825092c70324587813705c9257e27187508fa3149c28d88150fa1071e213873c81cb0a3c00a800d03022c4c0e380e500dd0a7614e870082d310ac0b4494f82a6110a3d8c4170f6123fe47f81fc8f63145c3d848d38f7e22ea1a7c34f06960d4c469492f88461d12492c3030641247605b80008f63148c3d887a0922b0a5c3814799862a1e62481ca2f1205208e228882305ea2b8a488c41f0b4e29c2483c83f08210c4e26c83129207068410f81fc92030b74221467780ca014231bc6ef073d051631b81450ced23fe56582008fcf02bc1ee473d8fce1cf22c7c0770b1d23f617a8ae091f707f4404820091f3105c41244f189e613c403746e188561ca2367c04d08420462223c159088d118e36784630dc11cce399859688af150422b852891ef166c09c82b691eb019c035815c8ebb1d7417248f38a0a23423eec5a105ae1662225c44b0fb923c6478838f071a2442478ca0107262452477c8d10a0a22da476cb650235239e14b88e684b7096c3054631815e18c2187c30f14c5014e383805281bb1bac06e841491d71d5c20a48e989b6297205ec4db0179089e0ea8731044e165a473c4db009a080a472c4c30b9909de5778519082e09da0b2c4d702c903be14080ee889f022c52f4117889e045a470ca0d1396120450d48dd936623740d589d690b324bc42c88748a6706ac4af42a985520572253c4a70a65236e20283808a6714cc2a348d9852e013426d820485530a5c26c82a8916b049c0a4486d8a7e157238bc52905061c5a3d5c86d0f56236a459c9970aae266a458cb0f1571228618b879888ab11540b78470905b0e3c41648998a02141c4fa4897882e0f5a448c079010a243a0ecc1d912110eee1a283ba850b0a3c142473b89c61cea447c3ab071e0f445ab804087770bb41dd8af290df0f844b348678aca14a441fc3d507a60062415c9e307ca258a413c2f7062e0e0a412c59f087d20361cc85b2901300ac0cb480187820e0a3dfc13d04fe1efa3f3c42b0e990a36156828d05091b7e50f86df139d1f963f280008fc3082457a43a589c60e923e8c51b0a4a12720cec57f0afa06723e5c13906651f260d08a2f043e07ea189c4d50625180e01986028f67021c0ae4639815e18e23d8c8070821030e05180c28b7704842dd432980420ca23d5c34b104914262b3850880a711740294511835e1f42108c51104210df620b837c8ef701cc2ea47798b3e1882395c5630a2a147427a849f0786159453087cb00750a2615982888bdf0a442f7468f85261a3a284c56f0a111ca639584270e511dde2db83a28edb06540cb81710e691d4e043886685b300bc53f42cf859e) (ReplayFast.packedGroup 6 0x1672021c4d909aa0094025852d0f0a212c39b851700ba010c2c08903073225a402b82ad09ea24dc0e1406183861b143c040438f0a145c14984d91096148c012852d0085017602580b70f0a145c39b84d910961354012852d00ae0a4c2c0890307321a3c1568863097224b444081ab1269015e29684d9004a1e1442585170a46010e36882630ccd009628e84d9004a184423783170aca147428a8563034e010c1b88a610712001c1e0834b0936213406840438b1e00ea012c56d09b2010c012846d03d60e9a012c56700862d3c025856f0aca148428e85150a3e0e2c26c81d708ea0c5c18a86f5076e0f9c02b820504e201dc0128aa509f60344096821880af159c5a783e70aca0e2c02e81e909920de41d5808504161414068883b099613ec17882f9025a025a021c51d0d3615bc2b2804b09b2010c101805701b2017403b40438ada136423683a7008601240258af909b215b423681d7073a018406083710dea02041bc8007010a0f9c06883ad02da0f0402f827504e604ac1bb4061809602d2021c09b00962be426c80610092075c03e856d08da0e741b880b501820de437a808104ea010c00383e704e60eb41fc40c181a6034205acaf9075101f62b2856d08da0e745308af900fa2a4c2d784cf161220e43f485ad106e203c24080830775026e091832280fb08bc569406189b215b4236856500d6018400a87ee80c311b4251804b0ade158c44a806115f201f404d82e7045a12f426087f9074a14d42a3409b88da2be403e806b00c601a42b3809b016a1c3c37a808106f209d427d8323058a1c1205ac0f10ace158c15c8140813715b4221407d871604e401d83c905fa026c0b0842f06f209d427d8345075e021403e8600813704e401d83710792054c00386f501020de413a84fb068a02141398ab501690186236856d09b20e9a025c52d052e013406087950d9e026c02587250fb6237c29b853100d6134a025c0c10f2a0a5c367809b00962d54473404b81c215a40608795052e1b3c04d804d0a5a012c44a831506fe094c405828315461ea2025c0c10f2a0a5c367809b00c2236408c804b0efa04a418a8019039203ca08cc8d9043a0a5c06086cf01c215a429680e3115a1f5a070c56901821e5414b86cf0136018429685190a36145c34d80e102321dfc094854d062e0c5400c81c902ee131422b848500b21dcc16582650bed03ce5ae80f2823303840608795052e1b3c04d804d112a0c541bf825302322a8c079411981821e5414b86cf01362664070c5170d3603043ca82970d9e026c473818f0fa503060608017002a00443e940c1809a13643f180c101c201b40a8852d052e1fcc03084ef057e1b8a070c15702a20a5c26c876503c6225425940c18182046430880e100c220640f18388823301844b8844e81c3018444a844e80c303844b88421009a23640308795052e1b3c04d804d084213644a84061852e136429682dd0a3e145428e852100c20e8423a8013059a046a070c04d08420a5c26c84d50c221b5c070800d0d1e11dc45c85ef05b60462070c611052e1b5c070879501361b3a070c4210a5a23a426c814f01c20c6c12182dd05c20b7c35887f50a2a14740d380d10ce2156c1df849b0771038602686110dae064426a842109b2079c0bf806d01820e2441f80e1132905fe29681d102fe1adc2f745798536060223ac52d08ea15ac294450f8c6a118431c44ff88da0c7a0d4c1a91065104e1fd882486fb136c20e859f0a2615e428784130f42166409e822f06fa012452b86af01160802266c96f0aae25b2250c7e50e89127641a834b06be224a1dec98712fd0ee625b83a48577169c2bf82d108850a960c581870d7908b611680110aca005400b82bb054a01da15dc22d0a8615940088015002e0a9653084ff068908b600b822d054a18945a483b8854b158c2b38015002e12743948731054a09d404082bb077a09cc361449d8a3a14542b18567002e034442684a106560bf4003803b09ba1334040422d8a3a14542b181a7045a1cac068849d109908b65a4819f06f208b428180d0935714fc50a49998392012c3e948ab8a7e22aa4c9c451097614fc5718a8f00da08b419c8a988d8b13bc150425d84ba1b12352c2410d4922764c9835d06922272352c23d0d4922560c8818f003120d641a889492bb15d42b8824916ba032c10148cd89761e12446c6251479221e019802d12d1221646488cd080e223241ec18716351d560d588c68e5b169c304425b84b60ce2304c52d13550cd61c98609066918fe24587c48a670eac1c685f482eb0c740ba41c7838e1cb227bc23d048218fa0d4c53309ee20f40d4875507ca221a41ec89d07ca221227bc4f7036a06bc41e488982722ae2299c99907ca2574299888893671b7437544ef80da13ba303c11d0c0e046a4d8c22512b607ea192c00d064926ae26b8a369343088452149998eaa26624cec22b0a16290a4bbc88d069a25da4cdc627141916563e285949083210446649958836104a49bc5f109ca1092455c4bb0ab51dbe4558a3c865f0cbc17246d789aa00640c8877e8833159420c80bc8c0f04d436b459d89ea22622c6c52b0ac616743ed421184222a2423745378842135c29b416b884205aa0d0c1a1063a181a1d1c4ff07450cbe19782e28a73109c29c8ac50ede16323f2c0010fca077c49b49838ae2))) (q (ReplayFast.packedGroup 6 0x242c04489bb139a00bc4be8127086a0ebc024807100ca05f40e6827d13860b1437b401b939a00bc4be8435075e03c4038808707a2185c57e803d007e006c454403d808224c4017897d007a018c07a80f90231021e1c980d3138901064e6802f12fa10d41d780f100e2008c07e8027138a034c2c8803e805f2734024806700c601943b5808b121626ec0178931010e178c02081d703b605444dc8973025a05f40e680fb0126183a020c0870b8e018c03280670ed6242c454801b007a01c43ac882d008227144e4838b102d021e031806500ce1dac48580f3115100be031806500ce1dac48588a90036022c024851b0a4e03c44088813013a00bc043817305b20bac21c81970326117423681d7138a0e4c3ac85cb0621021e04583f6805f022c017403d880a00f404a8973010e242c07c80fb12fa24c404580a5005f00bc1fb40a58092101401e809512e6021c48580fb1262027405d40878092101404a8973007a03d4043897d01ee24c404e80b2812b00f407a89cd075e012403180a50f7e03ac4e18283026626e404a890b0112021c45489bb12fa1d8c21a82c50ba20faa04ac049007a03d43df89c3014a018c07582831372273409983af00e222a407988a6807b27341d7804900e204a448580c312fa022c45489bb016a046c4b0803d012a052c4b9403d803617942e48235046600f20a5c08b137622a40788151149d046e0518b8c816b273409681310169030e094890b139a0ebc02480f100e210d40a589c30186258401389c5139a019c1f483e30236271a013c3930b22009a0a5c9cd024e10d40388149139a049c21a83af0bce187421685830b0e1a144e84129939a0ebc02480710112021c4dd897d029e030c4e182c5041a052c09485e6829f2734043897d086a02244dd88a900e2019c4b0862b0bd216f41f4840d029e271c28289c50e26122c4e841638b7625ca0a8c0490a4a146c29380651022075c0ed87171371053e45480f10ef6242c044843882570eac4e44119851625ca060c5071375012602489cd079a018c0328067086a25f43b5890b011626ec06081d703be076c4c489b90d3a0462060c06300ca019c21a897d0ed6242c454801b011626ec1d78071046e10a4137405b86ce130a024c9cd00b6271c02480c11215048e5c78960818322a406083af01e201c4079861907a20e2c1c783931392271417b880081830ebc0788071115203044e4838f07a203cc30c40c193a214144dd808b018214144dd808b12fa049c45483af01e201c403384e709d20cd44e280f30c32187c1e8842d0716101440b40f381e216f43bd40c181e625f2024c05b138e273404489bb0092030408cc50513a103064e689c9010e25f40938089137622a40338065018226e410482f308f213e2060c08900ca0fdc0f587708093021c4be8127011226ec1d780f100e2019c408804907a2141c282838b139e274409189b90fc2046457880c08247201c400890d09120e1208cc06705da2bb44e240c181e202244dd850513a20ebc03883d10716021c4be81271152019c03185eb07d211e44b0890d088a26e42c187630ba610b4202872707010126043897d0c322bc40a78089137622a40338811041a083c10489c313a226e40248383137e201c00b82eb070a07b439885eb0b2611e414f4049811226ec10489b9041e01244e8405b939a046406089c900b6242c044812b13750126024869d07ed016e4e68119115203044e4812b1376022c06089c900b60ebc078807100ce2044409897d024616e42df85c10c3a17442eb83d107160e4c52289c5080a10b427486ef0ece274424a89cb081e10cc07c8972824703c43bd40c1875e03c409186190b7a18140a889bb011203044854151841e08c4454843913a203c42518279138a00841c682ef062206d43ef412381e201c41e8838f071a242c4e280891376083c0914119939a04644858089010e22a44dd81510a0a141c09589d1139e272413c8533138905464be814f803e1852095c5050a0e274448289ce823327341d780f100e2019c08c89610262176c30a83d1072627141f1811b8ece272a08cc9cd075e01c40338065023225f42d588a91376046c094c5fd0f3e25ca091c50713a209e44e7411b81e201c430a83d10a0a14441c989d104f2271208cc9cd01e7007c07880710b72175445440f180ce0d0c07889cb06a20d244e28627138d03c644f806701e21d9c4e240f186aa22a2070c5051375034e033838b071e2bb44e440d188da19fa060c77b115102d64b9809b8f3e258204bc45514610216296816a8103169426082fa80fb13d450f40779112058a02bc53f0801010e0128609009618c430884d50086114402b8ae107fe177a02bc05709c617c42a082af0fb1015e31883ff00ae12dc31c805d8a7e156202bc8e306ba28b2021c04b0c62184421284e10956010c1a7881b11c60d5451340438096109427084d90a5a00942c086090c221b5c021819109aa119c1cc805700ba01f427a8ad700ed01f621282270e6a1ccc16987eb094e18e202ec52d0096009426c85810c120e6402e842509c201f427a8593054214f40358269065d01f62128077015a154c18484ab145901de1fa84030c7212dc5164057884a138458380570a5e01740f3828d030217c414d858a80bb1cd40de8b230849015e5838529014e0ffc18485dd10d6) (q (ReplayFast.packedGroup 6 0x16f402a898513860b5c02c82b701b625ca014c9cd12c204c4454807f004224c400e800312fa116c01489c304360f2c15e800503ae21a4485402980da1b3200fc00312fa045400dc09f12c1000e4e684350106008c4e483b5024e00844988003003e2bd455986230bce2bdc07a80f7029a25cc03d8039121601044e2801b101a00b40278023139a0bd4014896107c600d44e589d10ece141403589bb058e1d5c3fd81f30af100a600d8039121601044e2802d009e075c0508a9d0ebe0064074826d0502059c0e289b8800701044e2800300522584039807b11fa27441078071137501ee44f85bd01060084498845b115101ce01c890b0082271401689cd086a020c0938023004224c400d85e90292053407a80f70472013c4068973137607a40f780a1153a223c40f8410805300a44dd807113a200d602089c5000600d44e64071840e00e44858041138a00b400d88111026086c10a89c313721f3c0f4839b07320b3c12640298a0a00a44e8403587d223f44e34029808227144e68507139e09e41f489c68007273421a80231392000c01a89c48007000c4e383430072242c4e68435024e0084498801b115201c401487908007273402089c500060f844e54041804627244e684350069000e1a180391216273421a8083024e006c1b380030bd21864020814880e3007434f8b0d14a1010607a80410b6500d604e88a8805f12c42d84023805e25f40418021126227341d78127086a00d40a480f712e622a4011809b138d008e01180b5138900d6011807b138900be01189c5006a006c454807f007a01c44e383bf0b6e0d944e7811512c200bc037811f06b100be01a8071138e0efc2db8365022a258401189c5115210342de8069115201fc00d8073138604bc04c802f0196229c4dc4073939e08bc043403d804224c404780910079008e01a8021126201cc48580c1138e008c07e80fb12fa25cc3b080a480e701cc01a878d06ce273c1e0808680e70e5c5764035939a0dc4454807f006900e6010893101fa008a01ac9cb1392008449888a9003a0d7421883af006e17042eb83d107160f8456189c6806322a44e5835d07c62584018803507c2271a01ac0c3012500c60108931026e04ec0b1897c804702540108931004601cc4e580bb05ee00d44548031149e0e2c0eb80b3007200cc2c2832108da0db2059c0211262008c03989cb017600d445480b3006100e60eb803900360fdc3e1898a806b0d2401a89c6817701cc4e580211262008c4e4838f11520d740184073812a00844988023115201cc4e4838f00620d0c44f835f05ea273c4e682790176180c19e833907fa26241fb8a3d0976062c15e84ef038e106418f40739152025406089c7113e01cc4be8071939a0fa4038407380e6273204ac095138903061b085b680e7008449880fd086a01ca04dc3e9013502ee05d82f501820ce403580d30186273a069c0bb05ea03042db89c901a62b844e88a8906721de4036801b1022204c28289bb01e203cc18f877309761cea079c41d039e1dda078c2f5005a1e9c190841d1202093a069c38b071e0c84016890a81830d8c1b089cf0182030e00d85070a0226ec0ff89d08183272c4e6844107c604dc4b040bb938a10bc4e683af115202d6206809d0b8227242eb85f501670e2c561409d881a0dd429940998182273a014c39713920eac1a183631152273c03f80410c2a176c10380b303a5008605b8021085e03d404c890b021a041c4be8973024200a44e28083029201ee2f485bd081a22a2014c099121604344be810712e6048407a8021085e020c0a485e90bda16f42eb8029138e0eb431188a9113e2cfc0208237131209444dd402991520264485810d12fa041c4b98121004210bc07a8083029217b42eb85e90b7a044420f801b102600a459f89890bfe2aac020825108720d8c263404187160e5c09583d080530bd404c890b021a25f408389730242008421780f5010605242e8811100520d0c1af89cf0816180c02086cf00f6006204cc021083e03d4217803901322714454809d12fa01cc1a187ff113e15c417a8777081501ce039877b0b7e27342e888b4813b03d408089730246027445480730b8616e43da877b13920d0c2db889e813b2b442e7409981ea025638688a880631dec039870a804327340108961013200c416689c4804300841f189ca81270d8c4e740318042272c4e68431075e024c4be88a9081a0ca42e080f50bae00c42fa4093939a00844e5809307c62582049c01b026e22a404a815e8007273c19588a915e216f43bd80371216000c21c86670bd623541118b5a804302744548021016d00c600d838b0726085c4854021806227144be8093068603d4386890b020e25cc0908020806302d40188960816b024c1b0809f813e271a059cb5b0ccd0276049809d138a0d844e38031014b258404fc3e91399027645480b7012b03d4086870d12150086041801b1152008420681470b7216fc16185d102920f1c2ed82070472093c4dd409387fe0c244e54041813e027417a88111026010203dc07b0036262424881b504f226ec4e8824b0762081c11a40878a022742038c11512c1012623683f68083121c19e403d971a2582017c3af1399006e00d890b115202244dd89cd005e25f40388041137200f40f583f68083049c21a83af0ec61744432403d8036) (ReplayFast.packedGroup 6 0x177c544835a817724bc193836e807b03042fd80bb007a112c37e403d8b4a17ec05d80c110da2934260864d065a0fc450687c5007a286a05dc5a5149a034c26080bb0c99034e06084e50b4a293425180dd01a60a4c06d40dd8182034c14987210f25036e11d869881a7030427285a5149a128c2ae852f01b502ee05d80d281b71b9c2c540d387e20f72061c22b12b60b8a05dc62f088e030405d848f0ca503064368656817717ec32d40b589c62822059c59f0e92248a052c85910b621c2050c2231341027e26085cc8137217c4214099852e15ec08540978c2224ba018c53f0555009e22884bb055e00c423980270922067a04ac30d0c69024e20f89148123145c450407d8c4a025a03cc9211361019622888cc80bf10f4414405987f617ea027c4bb0fa900c625d89930c2200c454340258ad20092014c98f1135009e29f84bb104611ca011c5cd00f900861aa8954802722dc2ab88be801b1dcc02c80230042167c0068565004e1bac06686af028618e401480130532182407f805e8027003401080131552167c1ab80590dd6105c20880230f32013c2b2827b04ce1e8c1ca836a8053008c010859f00b218e4006804f082e00a413587068053009c2cf801306ae1bac09e800d0a820cca013c0270b3e105c02c85130e0e004c2a0800d0f95009e0148023009e00840098aa909e6167c3bc800d082e0194073806f004e0242032c0230042003402c859f11f20fb42b282990c121f9c02fc6870d121a34340823f031a070202cc05f00261de455484f30b3e0d5c06e813d00de009c00680230ee61e6c027802111f210bc357876b0c72099c02c8401129221dc49c893b06861eac0ed807880bf004c3bc859f01ba0d5c2a08023001a04f4199827b0ee61e6c3d88799009e0084397863910c1013e05b8023900a004a010c01311f2167c0068aa907f61de4279802100de009c357854100461e6429585650c16098c29585650b9a22ac24684850c9a0f4c4218a2907ed00a60068262804f022c35740218b3e222435640138d5e167c20b80130042040437584150a32219c0114021816e004e009802900be2ae445d85190ee61bfc20b84110dde0084013864d022e1bfa013c59f082e166c45d851908220f040278207001a1bac09a877302f21e7c55c842f080a0d0c0ae809b04ce03d4448800300ca245c507847f075a1bec013845e80cb22442c1842f00ca25941d7813306e50196448842f07d2244c4f183af004e1bec283845e80bf00a445d85190b3e166c20b84110782019427c4029801a105c09c802900ca019c0ab8683158e03143b7800d082e099c27c87a10a3210443778773012500a609c800d0052017c11783c1056e288c0ae40298272004c010800d082e1e8428c84110dd61e6c04a806d02ba026c014831b03f624bc1c14029801a28f401440958f421464375800d0b3e02640374021801a1b4c045859f082e22ec2cd8519044610441e0804e802700342cf84170aca004c04580210e060a3c3e0859b0446245447a804e8043091c1804013801a167c20b8013082a104409a8519066600843d080e311ea13e2009c00d0b3e004c2cd81390f4214643758099012a026e08185b4812b004c51e84170b3e00343d085190dd6099c3b9879f0dde159404a89150125026603688f501c623da04ac00d002628f413388910b3e105c21f87a10a321bac3b9879f0dde10bc2008343012603d407188f700da209c35489e1121e1da401340938c72246c4a583e9128d004e1e0801309f1024631c86a91275013e536805f129e1baa009c66509be0dc43b984d10dfd00362cf841704ee024404986af02b2054c34a807102b623ac0378ab91176166c1b8822304521464375875b0dba004c0068015009e0e0c21f8401012a0c5c0b240958332143c250864708c21fdc35d40938d5e167c310806b012209dc20b815911d60f04433859b0a3226cc16a82d7002612b428683f6812309dc2cf84170aca0a4c38180910592024c04c8411012a01ac1e080eb0d5e166c009800d0ea60b5c26e894103f502561648095013309dc20b837d11d1025620b859f04ee02440498411070600543dc80ea812714641ea82b10b310246149859f082e1bac20a890707a628e4400405d89760172047c41d0e0d021e318832d0849020e2c489a880ff234c461407b91aa1b7a039c18b030e1afa038c15b02a60abc3bc806e80b318e448e405586a621e2020c92b126606ac43f403d89c21c0201cc41d155500de46881af13d900d635988d08063136442e86f304b200cc3c5402f86c62a22014c02f07e600a2017c0290a9612dc014c2490d5206541528265132d008e3ba80218f4208bc45d401f8f02116400f802111c606d44db4021837606dc452401f93ee23040dc899e803b15f42b8875d1305000e4e6802f138a00a401189c9003a0e3c485802d0716000c4be875312e6007c2038030803b22a40148343004224c400e807f006e17042eb802313920eac00f89cb07a210c44e6402f803e272c01083d91261007e01483431152007c01189c906ca0d844e789c500fe0e34177802e8053008c4e48029138a22a4206809d0b7217641bd8423139900a600f82f506722b84544800312fa00f408a89d1006a00a4070403580461fc2014c9cd12c204c4454807f13a201ac036800312fa008c4e480290b72)))) (q (q (ReplayFast.packedGroup 6 0x122c24c8780827301643d9404587f6158c2d18093008a163418f83fb0c9a14f42b185a3016604e43bc84f100de290c15782b304c604c442141398c9a130c2ca834e826f0a3c14440fb8af622ba060c0fb018103a607d80e8817b03ec05e413581f61b2a00fc0fb003d04ce07d8174826303ec12d412f81f60682096c0fb0d2d04ae07d87d080a703ec029412981f623a2093c0fb0e7d048e07d860a824303ec0cd40d781f6035a08fc0fb0605046e07d87da823303ec3a1411781f6205208ac0fb05fd044607d8628821f03ec2c0405d81f624440ac805c821b28440d988c68217210c326410789521932082c3cb0c99040e186864c82030fb41ee408f81f6023a07fc3510c9903f6497833881f714ac05d40e1883e038203bc56311120aa403b40e18ace0382041c083135903e614a808481cf1c541a580e681ef09244cb40f3816e268c04a892681e31a4c47886328183158c4288596814b029457740598a7a2bbc02c409b863e016e060834e80b303c455c82d500b603cc04d80590cb9026e55c82d501361932079c0f115720b5404f85cd000219940d287c105a214ac2d0856301e6160423583f681e710ec330405b95720b542e6800101e219940d287c10092016a078c5a1147a2ae416a85cd0e1222ac245898d0c9902a62bb80a903b2243a075c19507ed03a62b1892481cf21ec1af895681c30a4455540db897614fc12b40d9847a090435540d392ea277413989de8187248407540c18aae210a05ec7d7063a0752056c00109d5004e00988bc815315dc29d81dd132d008e2e687ed004602a414985a505d2256c00181b309ea140446840a98fda169414980c30872008c3f685cd09ea0a4c2d280c3000602a423e81b311a102a62d287ed00021fac28a80c103e2173429582dd087602b438082930b4a1fac0008023018207c428a852b05ba10ec4b185170fda173427a82d7017a034c189810f020a1e3c05440d3800210ec2d2852b052624bc0878943084a1ad43ed8169070e0c9c1c8864e81830a4c2d287ed0186199a05ec7ed0b4a0a4c061866703de10e2011c7ed0b9a02f432d84e5004502f63f685cd0cfa138c01140bb8ee61962052c7730a7a196202ec57d07361d2c4af811c807b136442e4031852e080c1008b550c0d00960068b2680330ffc000400982de2022000c5a5003200c400480010cc1006600086530032009426080090395009600480010cb900662d2803d0012000402e8019004a02ec3c082df035a194a012c31f004900664ad850b00320db4184889880bb1694021805d00320db202ec04300ba02f40528781150e0db442983ef113102f615e8710814b0004329405d89b216942ac851708de0c1c000865307de0f6a00cc0810a7e124c2ac4001888e002400080190b4a017418f80b70c9a18bc1f88953061a0c2a00cc0b70002002400c85b7067e2a2419e80670022014431780d28033195c01e80010012006433c81a30c9a030419684ff11ae0b7c220401981e2000622080010f0e105c20f856d056a00f429580190346292c040817b063a0db42a88528803300f416f80b70149000601e8787083e02dc20b82b50012248422082df000218bc0d84001816e15b41a1852b0aa213040ba892f032a2504193801903ae0cc4015836910a618bc00087bd0be6036a048c18b0ca902060d2806d0d81010631681890c690026004841d0f0d00262d280090082020404881948103169402080310012020439080e68103135c26087888083002404080e10612010405e80d90c5e24a206cc1870c5a24f40da887c817b0384040800900820c2405e84a301b212ec39089290fbe18d206cc0e100120c24040804112b6193415e833f113a0ef40c381ab0c5a21f205ec5a50ab214fc021c0c10c9901062d28a87032a017419e864d13220302004c0e1008202f400484190b4a156429f8097109e0c2414980251452010c06086e112b100961ad864c801302f4070804101021694012805d08da248406c81ef0012264432640d98612193406c8873035e1e0a012c041004a15b420c852b007a15440ba80bd125e28a40cb802b01d203c609f864c81b318bc43e40bd804a01042b68419007a14ac05e8551098212fc0ba81970f4a00ac31b8368817b00940208293007a16942ac80970a2e22841b7894107320c6400c876d02e20b4c0c08649108e1952020c4db083202040708293007a1694020805d0f1215442608309017a0364075c22512b607f206cc40911b902f601e85a50cd22ae442f899d05a606a2020c0eb0c5e14fc29e8293017a03640c5895b038e0102075c03d0b4a15640758ab9147a0b4c31280a58c5e0292075c62f017a062c0e3895910fe010418481b5097e256c49f40bd881224aa012c08101c202f401280eb05460edc0c5863481d7250406384fb09da0f8c160408181c200f42d2852b052a108439f808101d61e5420c804d05be23b44a088d881d714ac2d2873f0c7a20f432440e1807a02dc040852b0b4a03ac07880ab0e7e038458d864881e3169429587db009a236442482df0a1103860c3825f0d4502060708081061103ae05b8b550a1a250401287da81d316dc1cf40e78caa1e4c32b40e1852a1694276808481231304048855881bb062c33540db90ea141444140d9814a28bc0d181a500f20364007867681a71ef41cf864e8183) (q (ReplayFast.packedGroup 6 0xc33381ab06ce242438689a2803b02ec01184c10e12006400e8655017600041f68464803b19b433580dd0f25006e05d8709052a169417280010036159c022827f0502007c011854f0982007404c892f012a04b200ec0bb0002007c14a85a505d2008c1b282e5027a1ac400d80a5008a159c3848019003a13d408e83c5155e013a00fc0bb0036007c023401b817603342d2829505ca0a6c01d40198176169414a82e50536006400f81270036033401dc2550c91006e05d82950b4a0b9417482210042186a00cc0bb0036006201cc00105920ffa00dc0bb052a033c00d8038804302ec2d28021023500ce43b8065128d001e05d80070066158c00083fb016213ea003c077017614543f5832b000e0dc401d8acd0a8501860388a8900c101de03b81a680c3231c0388061142101f605d853f0ab615c42e2845110ba0d8424f807d0f8d02ce00188e110620f8c43740b188561e72056c58713d1029e44583e5118d02862fb897909262d24401810a80a302ec2fb89791692256c10f80170a7e014408b409b80e2284203ac00300e2043201fcb69030e2c6c092826103c20794058821300ea00fc15385f90b85025605380508127092427b80d30c91024647d816f12cd01c60388065119d023602d88c680930114020804880bf253402f8945151201c44a34087859218ba00ec2e9021e02240fa801c80ef01c426540578802015c2ad407186961932037c3490c99019e1a3864c80cb0d34326406386aa1932030c35f0c99017e1a9864c80bb0f3c326405b86ba193202ac32d0c99014620283d6809f10141c34049882a1942022c0e30ca1010620d8650807b105c32840338aca1942016c30707b500ae257864c8053090436d4027844a068c1158746804b08f412086a680370004326857b0ad6056402e801a80430b2427d85650ac6102200fc3fb0001006e02d801b0aae168c3ff800d068618fc05b801f097618ec49b8844803f0d0c31f80208037168c221856d004a0d3c00d8027069e0d0c19e8ae1003d009e09a834e804b153c2a9897a80370d0c2d184430af61ffc006801b067a2b8442e801f0aae008605b863b0be2025405a401f8b46110c2bd885d0ffe003405b80210be218d404a84af09c6289a00dc5a3088610742bf856d0af61ffc1d98115003609f43df8027076600442ab801f10ba24bc31d80f30cbe010200fc3b300220d0c2db833f00ce007a00dc5a30ffe0ecc221857b00360cdc01285570c5e18ea012c343042200ac010401b802a168c3ff83b30022110c20e857f0af60d0c19f885d00361d0401280278c5e0082012c5570e360244079401b8af6217400a80c7002215fc031814100a20a0c00d855709260b945ae876d07ed006e42e8011002e006c4978202803f0144078401b8036064c027401b832a02dc0108635008212d44518355135d00360568a3d0a7a0fec3268025005a0034374801b04ae098c31f87210051006e2d1802d015a0fec006831f083a110c29e88bb00e20b54472400d815a00b44588a3d09be14f445d83fb001a158c2d18027151203040198aef05920aec08f80b70e5a01643508a6b0886006c44b85cd05a6007a019c00d0b4614f401380c1005a009412b826304920122013c0ad07f6009a016c0ad147a0fec326802d0aae18fc421402d815a28f429e83fb0c9a158c12b8aef00b60f0c0984025804a02b2015c635012a0c12012c3fb0056217c3bc8627007a00941fd802b10be1de407e402b8a7a00ac45d802d05760a3c02f402d8056158c01285a308760444006853d02660fec3268703008900ae01285630b4600ac20f829702221902015c0250ac6168c01681f9022200ac0fb81ef03d6107447f80670a7a22ec1fd864d004a158c02d84ff02322a443db876e805b00942b1800d0a7a04cc1fd864d005a016c0198027804e036a016c0250ac6003429e813307f61934016804580b600ce18f8033064a107426d83a2805b02dc01283fb0c9a0fb40eb805b08da173424e80e7084a12a44588087099a02fc48c4025801a009401680670112011420e84db033a0482022c0ad07f600940168089011609140338063008a189c2db8339002a2abc02a841f0d91015600680ed030a155c0784045815a0fec3268025005a022412280630ac6168c02d831f0cf229ac166806501261f24062801b01ce10942708060803719342ab88570052006c0438754805b0094050802d0002093a016c0250a7a0fec326802d0af615fc20e8a3d008a0f0c277805b165203a433c8886808b028429e869116ba01ba016c53d1176168c36a8442804b003429e85630b4600b40fd80fb004a104c4128a3d0cca193402283c3017a110c0df8aef00ee026a022c02d01f614f40fd802511761ff44914025815a00b4006804507f6193401681fb001a194429e805500b2055c45d8a3d01de009413185cd0c7e21044bb840711920d345054055805a0232022c1bf147900b60568045083a15ec332805507f61934006853d0ac6168c2ca812f00b600b418f812b0ce5015602283fb083e107400685a30ef2019418f8122804300841af8054804300844404045815a14f4022812904ae155c44683f6808b02b4022853d0b4602cc09c84428257155c1fb41238c9a14f42b1805b024604dc09841238c9a016c42f85630a7a048c09d812b0aae124c1fb413b89f2) (ReplayFast.packedGroup 6 0x42c0068071019e0224043813502620cf403684930ffe02c400180cd00fd00060028001010a0294027804100960062000c0430002001c0558047001602242158020800f0024003804706d9001e0048007001700140ca804b001603b43908996801700140258001105e00940c5899680130014025808100120d0454383f680130f0c05e80dd010200140258009008e10e2004c005000206540114007800a065402a84310cf60f844d24005800e002c002800900d603ac06283f70872011c4a04009801e00143cf8007001202f406380c9002a028c03480e70682207427e800300fe00d4069400f961e00160058009000e02f400280dd0076000c42a80390682029c0d7882a800b00740058009000e02f40178037068200fc04480ab0082011c28d892f0bee033414283f7001e0014018403f805e002401b83410022005430980010a92015400080b907b2250a01cc43907ee011c4974037800e00040758497006e11242188652806f0224220843f083e0362017c007000600040178039092e029c0008037035e02b201cc0070012002c01c80030002039c075800f01960a1428d80410112015405380450356011c04181ef0061003e045844100aa003c329403181d6039c06780010196039414285270a3601042b88573011203bc06b8943006218ba01cc0bd005e02cc069402f92ca27ec1f289fc803b002407e400f886e10c44c0400b80860026052804f007203ac03780fb0c4e02ea003c007044a002c007808501c601040048966801f001c00581a304562484040850b0de2003c00e803f005e023201fc9e3134a06d4463402f800202f4017897909ca034a017c3e512d5002e07380eb0f5d001e1128079010a038c02085710aea002c0484001800202f400380ab07de1be2003c007008e02f454b86fc8003015400084a30155000600380bd143201dc3808001000e01dc05e895b017e03ac07f88e0800f001c055803f005d001e05e8006807f02f404280410112001e02e80068003000401cc085014a013c02080198112016a000c0bd000200fc00c824101ea279a00cc019094602f400080470d8e1d4200cc0bd000202ac3a783ef00a9000605e807300da000404a80450ae2145c00c846f08e2184c49084f500f5006600080950aea15c400c80c30871000601c80bd000213d401a4039813a011c000807300da00e41fb409d800201cc03680f710a90006039806d0002279c0d1801706821bc44154073834a03f442a83f7087200d400088b701ea011c1b1892f13c20d041df89e913ca10c404e4001817a000201ac003006e00d42408820803302f40ca8073003101de02780a480b7016c021c02f0085016e052805500ee122c07a805b11e501de05d805580ee0a1c02a80a5009e03ac037c06f133603ea03bc055014a013c245806f1419015650b805501fa023407580f900ee011c3884077817a040403b874f09062cea080c427152e1d4207cc0eb01f1023607e828680ab02f427a8101141a23840468a1900aa02f450d8921094a062c4d34055808e0152080c08d1432020407f80eb050d03fe19f8341008e24bc226408d811a03f450d847b08fa2834360800281fb02f427a408d817a03ac4f3850309ea286a017c0fb00de00bc0468a0c81f703ec07f805b118903ee5018063119501be0378065119503e607b88cb00c60194501860d141903de07f805b00de231430688c681eb016c45b40bb80b601bc463402989ae130a000c0010051024e0008092801b003405d402580020092079c00108c5038607080ba81e300040a240db8176000406d409f813e02ea009c013017500c6000803081df00044ae40ed80021a92075c00109dd03a62c680ba81cf00045ae40e3935602ea06fc8ab01750376000873c81b3000447a40d5916602ea069c00105390336000864a818300042a240bf80021bb205ec5fb017502d600086d8816300045ac40af8b9a02ea055c561017502962e280ba81330fec05d4095949a02ea044c5a30175021e2a780ba810b14fc05d407780021c72038c001057101660008160809f12fc05d404b80020922023c4c1017501162af80ba8083157405d403f80021c8a01ec555017500ee000825c807324bc1a0402d933a02ea015c00104c5008601e843e803b005c58381c90509006600080d901ed001e0038019003a041439c401d80021c7c02586b9047e0e2c07a803f0f7500663a681030056117a003c68b015e0f7407f83de8003007431780bb0042001c00e80ab00020fb401680bb09b2000400c855709aa11dc23781830322114c58d86490efa17bc16a80de800f001c327830f0ca90086003801d010e18bc01c883d004100e632283cd0c8500860238648800f02ec00c801d0002155c00385a5004200e407c862e807302ec04385a50e422c6c324812700710086010801c80732a5c31a4021804218ba00cc0190c5e007605d81010001006e01780631289006605d801900020fb41ed40198176006400e829500b214f43ee85a50ac602142c6801b0e122674075401b8176006400e853d02aa0c1c00d869080471c84041401f952e195200ec0bb0032056414a800107da169432d85390ca5006605d80190071006e331810a803302ec00e801b052a1c2400c85a505ca0ba411080f500020af412580890e32044c0208aaf01aa236c2f084ad110a))) (q (ReplayFast.packedGroup 4 0xe0038421019e00040388003145e256c0d2892103460c6c0368979002e0cec06980c10216041c054839b013600f408781090125000e21080cf0002000c08d804d09b600f43d680748007000c038800107da012c03f81d308720fdc06084c3005211b433a823d0026278c03389e08013001c21080af001200b4074802900960fdc23686750215001e002801f000e011c02c80b700fa18bc4a6891f095603c2004c4c3015d001e1ff8000800b022400280df003d00160008005016e0264317805f10ee006c00080050c5e02dc04c8032800b0014004800701c2000404c808907da0344234831f011e014c05a80ed0e420352004c00d000a038400080990112042c2db80090092002c14d800f06720cfc00880db00ae124c497863f07ee02d43cb88f10dca005403185490cdd0056000809902062312007c0010132042c03683c3016223bc000809900c616a2005c0010132003400580dd1186018c4fc400b8002033c04c808906720cfc00a80db00ae24bc24980510f9a0fda004c0890ffd0016006807100020264002800701a2002406d80cd014100260068071000202645448009118e03cc4614009801a01c4000809900ca03344fd400780020264044805700c1001600080990112042c0028057067e020403687ff016210e2002c0010132) (q (ReplayFast.packedGroup 1 0xc027807d003d000e00280030ca6001c2478656800f196c04f801e800700143308009000e00140008003024e009c01e866700ea10e404b80eb0675) (ReplayFast.packedGroup 0 0xac000800507fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23150 : (runProg 6 (evenMask 217) (s23150,get4 s23150 0) p23150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h90 h91 h104 h106 h107 h111 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3989 u12 12) u27 27) u76 76) u91 91)
  have u67 := (R (R (R (R Z3990 u12 12) u27 27) u76 76) u91 91)
  have u5 := (R (R (R (R Z3991 u12 12) u27 27) u76 76) u91 91)
  have u69 := (R (R (R (R Z3992 u12 12) u27 27) u76 76) u91 91)
  have u26 := (R (R (R (R (R Z4784 u12 12) u27 27) u76 76) u90 90) u91 91)
  have u42 := (R (R (R (R (R Z4803 u12 12) u27 27) u76 76) u91 91) u106 106)
  have u43 := (R (R (R (R (R Z4804 u12 12) u27 27) u76 76) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z4809 u12 12) u27 27) u76 76) u91 91) u117 117)
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23150 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6368,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1126,(R Z7742 u28 28),Z1126,Z1126⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3613⟩,⟨⟨(R u7 Z342 7),(R Z6746 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1487,Z2632,Z4935⟩,⟨⟨Z679,Z6899,Z679,Z679⟩,(R u65 Z1701 65),(R u56 (R u40 Z2884 40) 56),(R (R Z5502 u27 27) u91 91)⟩,⟨⟨Z859,(R (R Z7450 u28 28) u111 111),Z859,Z859⟩,(R Z1919 u69 69),(R u126 Z3210 126),Z6044⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6448,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z7799,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2394 126),Z3754⟩,⟨⟨(R u65 Z424 65),(R (R Z6803 u68 68) u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1574 u27 27),Z2665,Z5227⟩,⟨⟨(R u7 Z707 7),Z7082,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1760 u106 106),(R u121 Z2960 121),Z5645⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7522 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z1973 u104 104),(R u126 Z3294 126),Z6128⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6532,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 (R u20 Z1200 20) 56),(R (R Z2502 u104 104) u111 111),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z6838 u68 68),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,(R Z1605 u91 91),Z2706,Z5312⟩,⟨⟨(R Z754 u111 111),Z7126,(R Z754 u111 111),(R Z754 u111 111)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z3055 121),Z5821⟩,⟨⟨(R u53 Z1032 53),Z7586,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u71 Z2019 71),Z3359,Z6208⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6644 u111 111),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z632,(R (R Z6881 u68 68) u111 111),Z632,Z632⟩,Z1652,(R u56 (R u53 Z2826 53) 56),(R (R Z5453 u27 27) u91 91)⟩,⟨⟨(R Z807 u76 76),(R Z7217 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,Z1846,Z3123,(R Z5980 u68 68)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7689 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u43 Z2194 43),Z3443,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6392 u111 111),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R Z7747 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R (R Z2316 u41 41) u46 46) u61 61) u173 173),Z3642⟩,⟨⟨(R u71 Z363 71),(R Z6753 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1497,Z2644,Z4989⟩,⟨⟨Z686,(R Z6949 u28 28),Z686,Z686⟩,(R u42 Z1717 42),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z5541⟩,⟨⟨(R u20 Z877 20),(R Z7491 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z1923 u69 69) u117 117),(R (R (R Z3232 u61 61) u64 64) u191 191),Z6060⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z7828,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2408 43),Z3866⟩,⟨⟨Z436,(R (R Z6808 u28 28) u68 68),Z436,Z436⟩,Z1581,(R u56 Z2672 56),Z5245⟩,⟨⟨(R u7 Z716 7),Z7091,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1764 u106 106),(R u121 Z2964 121),Z5680⟩,⟨⟨(R u20 Z971 20),(R (R Z7528 u28 28) u111 111),(R u20 Z971 20),(R u20 Z971 20)⟩,Z1977,(R Z3315 u120 120),Z6148⟩⟩,⟨⟨⟨Z289,(R (R Z6560 u28 28) u111 111),Z289,Z289⟩,(R (R Z1230 u84 84) u120 120),Z2507,(R (R (R (R Z4799 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z6842 u28 28) u68 68),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u53 Z2731 53),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R Z780 u12 12),(R Z7131 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u40 Z1823 40),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5831⟩,⟨⟨Z1054,(R Z7591 u28 28),Z1054,Z1054⟩,(R u40 Z2041 40),Z3376,Z6232⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6700,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2598,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z644,Z6886,Z644,Z644⟩,Z1658,(R u56 Z2834 56),(R (R Z5462 u27 27) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z7253 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1866 u68 68) u104 104),(R u126 Z3195 126),(R Z5996 u68 68)⟩,⟨⟨Z1105,(R (R Z7694 u28 28) u111 111),Z1105,Z1105⟩,(R u43 Z2207 43),Z3471,Z6308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6410 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z7752 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2342 u111 111),Z3661⟩,⟨⟨(R u1 Z389 1),(R Z6780 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 Z1536 126),Z2648,(R (R Z5208 u27 27) u91 91)⟩,⟨⟨Z695,(R Z6993 u28 28),Z695,Z695⟩,Z1735,(R u121 Z2951 121),Z5571⟩,⟨⟨Z909,Z7499,Z909,Z909⟩,Z1931,Z3246,Z6076⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6484 u111 111),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u40 Z2459 40),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),(R (R Z6815 u68 68) u111 111),(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1589,(R u56 (R u20 Z2679 20) 56),Z5257⟩,⟨⟨(R u7 Z723 7),(R Z7097 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1788 u3 3),(R u57 Z3019 57),Z5727⟩,⟨⟨(R u20 Z977 20),Z7548,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u40 (R u7 Z1987 7) 40),Z3321,Z6176⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6580,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1234 u84 84) u120 120),(R u121 Z2535 121),(R (R (R (R Z4805 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z606,(R (R Z6847 u28 28) u68 68),Z606,Z606⟩,Z1635,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5432 u27 27) u91 91)⟩,⟨⟨Z788,Z7146,Z788,Z788⟩,(R u40 Z1829 40),Z3106,Z5856⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7596 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u40 Z2052 40),Z3385,Z6248⟩⟩,⟨⟨⟨Z334,(R Z6734 u68 68),Z334,Z334⟩,Z1459,Z2608,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R Z650 u69 69),Z6890,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u1 Z1672 1),Z2868,(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R Z7297 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1871,(R u126 Z3201 126),(R Z6016 u68 68)⟩,⟨⟨Z1115,Z7717,Z1115,Z1115⟩,(R u43 (R u42 Z2244 42) 43),Z3503,Z6324⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6424,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),(R Z7764 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2382 126),Z3691⟩,⟨⟨(R u65 Z415 65),(R Z6795 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1547 u90 90),Z2658,(R (R Z5216 u27 27) u91 91)⟩,⟨⟨Z702,Z7020,Z702,Z702⟩,Z1751,(R u121 Z2956 121),Z5627⟩,⟨⟨(R Z915 u90 90),Z7515,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1968,(R Z3260 u111 111),Z6104⟩⟩,⟨⟨⟨Z247,Z6508,Z247,Z247⟩,(R u56 Z1191 56),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z6831 u68 68),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R Z1601 u91 91),(R u56 (R u20 Z2685 20) 56),Z5297⟩,⟨⟨(R u71 Z739 71),(R Z7108 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1813 u67 67) u107 107),(R u57 (R u43 Z3030 43) 57),Z5737⟩,⟨⟨(R u20 Z986 20),(R Z7568 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u7 Z1995 7),Z3351,Z6192⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6604,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1280 121),(R u121 Z2548 121),(R (R (R (R Z4811 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z623 u5 5),(R Z6865 u68 68),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1641,(R u126 Z2816 126),(R (R Z5441 u27 27) u91 91)⟩,⟨⟨Z800,(R Z7167 u111 111),Z800,Z800⟩,Z1834,Z3118,(R Z5964 u68 68)⟩,⟨⟨Z1077,(R Z7630 u111 111),Z1077,Z1077⟩,(R u42 Z2151 42),Z3422,Z6264⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),(R Z6740 u68 68),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,Z1475,Z2613,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z654,Z6894,Z654,Z654⟩,(R u65 Z1694 65),(R (R Z2874 u117 117) u120 120),(R (R Z5493 u27 27) u91 91)⟩,⟨⟨(R u65 Z851 65),Z7398,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u53 Z1888 53),(R u126 Z3206 126),Z6030⟩,⟨⟨Z1121,(R Z7733 u28 28),Z1121,Z1121⟩,(R u42 Z2254 42),Z3606,Z6352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6372,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,(R Z7744 u28 28),Z1127,Z1127⟩,(R (R Z2294 u76 76) u106 106),Z3633⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z6747 u68 68),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,Z1490,(R Z2634 u179 179),(R (R Z4953 u27 27) u91 91)⟩,⟨⟨Z680,Z6900,Z680,Z680⟩,(R u65 Z1703 65),(R u56 Z2885 56),(R (R Z5508 u27 27) u91 91)⟩,⟨⟨Z864,Z7472,Z864,Z864⟩,(R (R Z1920 u69 69) u117 117),Z3211,Z6048⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z7801,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 Z2402 43),Z3756⟩,⟨⟨(R u65 Z427 65),(R Z6804 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1577,Z2666,Z5229⟩,⟨⟨(R u7 Z710 7),Z7083,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1761,(R u121 Z2961 121),Z5646⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z7523 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R Z1974 u104 104),(R u126 Z3302 126),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6536 u28 28),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1210,(R (R Z2504 u104 104) u111 111),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z6839 u28 28) u68 68),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,Z1606,(R (R Z2715 u84 84) u120 120),(R (R Z5419 u27 27) u91 91)⟩,⟨⟨Z758,(R Z7128 u28 28),Z758,Z758⟩,Z1818,(R (R Z3069 u91 91) u107 107),Z5822⟩,⟨⟨(R u53 Z1038 53),(R Z7588 u28 28),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u71 Z2022 71),Z3372,Z6212⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6652,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z635,(R Z6883 u68 68),Z635,Z635⟩,Z1654,(R u56 (R u53 Z2827 53) 56),(R (R Z5456 u27 27) u91 91)⟩,⟨⟨(R Z809 u76 76),(R Z7238 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1847,(R u126 (R u121 Z3151 121) 126),(R Z5984 u68 68)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7690 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u43 Z2196 43),Z3445,Z6296⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6400,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1135 7),(R Z7748 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R (R Z2318 u41 41) u46 46) u61 61) u173 173),Z3644⟩,⟨⟨(R u71 Z368 71),(R (R Z6754 u28 28) u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1498,Z2645,Z5041⟩,⟨⟨Z687,(R Z6961 u28 28),Z687,Z687⟩,(R u42 Z1723 42),(R u57 Z2939 57),Z5559⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7494,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z1924,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6468,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z7849 u111 111),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2413 43),Z3868⟩,⟨⟨Z440,(R Z6810 u68 68),Z440,Z440⟩,Z1582,(R u56 (R u20 Z2673 20) 56),Z5246⟩,⟨⟨(R u7 Z719 7),(R Z7092 u111 111),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1765,(R u126 (R u121 Z2992 121) 126),Z5686⟩,⟨⟨(R u20 Z973 20),(R Z7529 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u40 (R u7 Z1981 7) 40),Z3318,(R Z6160 u111 111)⟩⟩,⟨⟨⟨Z291,(R Z6568 u28 28),Z291,Z291⟩,(R (R Z1231 u84 84) u120 120),(R u57 Z2509 57),(R (R (R (R Z4800 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z6844 u28 28) u68 68),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u53 Z2732 53),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨Z782,(R (R Z7134 u28 28) u111 111),Z782,Z782⟩,(R u40 Z1824 40),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5837⟩,⟨⟨Z1060,(R Z7593 u28 28),Z1060,Z1060⟩,(R u56 (R u40 Z2042 40) 56),Z3380,Z6236⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6708 u111 111),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2599,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R Z646 u69 69),Z6887,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1659,(R u53 Z2836 53),(R (R Z5463 u27 27) u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z7256 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1867 u68 68) u104 104),(R u126 Z3197 126),(R Z6000 u68 68)⟩,⟨⟨Z1108,(R Z7695 u28 28),Z1108,Z1108⟩,(R u43 Z2208 43),Z3472,(R Z6312 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6412 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z7753 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2344 u111 111),Z3663⟩,⟨⟨(R u1 Z392 1),(R Z6786 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z1541 126),Z2649,(R (R Z5209 u27 27) u91 91)⟩,⟨⟨Z699,(R Z6994 u28 28),Z699,Z699⟩,Z1741,(R u121 Z2952 121),Z5580⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7500,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u40 Z1937 40),Z3255,Z6080⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6492,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1183 20),Z2461,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6816 u68 68),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1594,(R u20 Z2681 20),Z5290⟩,⟨⟨(R u7 Z725 7),(R Z7104 u111 111),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1792,(R u57 Z3020 57),Z5730⟩,⟨⟨(R u20 Z980 20),(R Z7561 u111 111),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u7 Z1990 7),Z3322,Z6180⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6592 u111 111),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R u121 Z2541 121),(R (R (R (R Z4806 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z609,(R Z6856 u68 68),Z609,Z609⟩,Z1637,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5435 u27 27) u91 91)⟩,⟨⟨Z794,Z7148,Z794,Z794⟩,(R u40 Z1830 40),Z3107,Z5868⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7608,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 Z2126 121),Z3386,Z6252⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6735 u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1461,Z2610,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z6891 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u1 Z1675 1),Z2869,(R (R Z5487 u27 27) u91 91)⟩,⟨⟨(R u65 Z845 65),(R Z7322 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1876,(R u126 Z3202 126),(R (R Z6020 u68 68) u111 111)⟩,⟨⟨Z1116,Z7728,Z1116,Z1116⟩,(R u43 (R u42 Z2245 42) 43),Z3505,Z6328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6428,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),(R Z7765 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2384 126),Z3696⟩,⟨⟨(R u65 Z418 65),(R (R Z6796 u28 28) u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1553,Z2660,(R (R Z5220 u27 27) u91 91)⟩,⟨⟨Z703,(R Z7043 u28 28),Z703,Z703⟩,Z1754,(R u121 Z2957 121),Z5631⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7518,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1969,(R Z3261 u111 111),Z6112⟩⟩,⟨⟨⟨Z267,Z6512,Z267,Z267⟩,(R u20 Z1193 20),Z2493,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z6832 u68 68),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1602 u91 91),Z2694,Z5298⟩,⟨⟨(R u71 Z742 71),(R Z7118 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1814 u67 67),(R u57 (R u43 Z3032 43) 57),Z5752⟩,⟨⟨(R u20 Z989 20),(R Z7578 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u7 Z1996 7),Z3352,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6620 u111 111),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1282 u90 90) u91 91),(R Z2556 u117 117),(R (R (R (R Z4812 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z625 u5 5),(R Z6867 u68 68),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1642,(R u126 Z2818 126),(R (R Z5442 u27 27) u91 91)⟩,⟨⟨Z804,Z7202,Z804,Z804⟩,(R u40 Z1835 40),Z3119,(R Z5968 u68 68)⟩,⟨⟨Z1079,Z7632,Z1079,Z1079⟩,(R (R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58) u170 170),Z3425,Z6268⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6741 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1476,Z2619,(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z657,Z6895,Z657,Z657⟩,(R u65 Z1695 65),(R (R Z2875 u117 117) u120 120),(R (R Z5497 u27 27) u91 91)⟩,⟨⟨(R u65 Z853 65),Z7409,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1893 u5 5),(R u126 Z3207 126),Z6032⟩,⟨⟨Z1123,(R Z7734 u28 28),Z1123,Z1123⟩,Z2285,Z3609,Z6356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1128,(R (R Z7745 u28 28) u111 111),Z1128,Z1128⟩,Z2295,Z3635⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z6750 u68 68),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,Z1495,Z2640,(R (R Z4965 u27 27) u91 91)⟩,⟨⟨Z682,(R Z6922 u28 28),Z682,Z682⟩,(R u65 Z1704 65),(R u56 (R u40 Z2888 40) 56),Z5514⟩,⟨⟨(R u26 Z869 26),Z7484,(R u26 Z869 26),(R u26 Z869 26)⟩,(R (R Z1921 u69 69) u117 117),Z3230,Z6052⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6456 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z7813,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2404,Z3823⟩,⟨⟨(R u65 Z430 65),(R Z6805 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1578 u27 27),(R u56 Z2667 56),Z5241⟩,⟨⟨(R u7 Z713 7),Z7084,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1762 u106 106),(R u121 Z2962 121),Z5652⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7524 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,Z1975,(R u126 Z3303 126),Z6136⟩⟩,⟨⟨⟨Z287,(R Z6544 u28 28),Z287,Z287⟩,Z1222,(R (R Z2505 u104 104) u111 111),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z6840 u28 28) u68 68),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1614,(R (R Z2717 u84 84) u120 120),(R (R Z5420 u27 27) u91 91)⟩,⟨⟨Z774,(R Z7129 u28 28),Z774,Z774⟩,(R u40 Z1819 40),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5827⟩,⟨⟨(R Z1044 u5 5),(R Z7589 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2024 u104 104) u111 111),Z3373,(R Z6224 u111 111)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6664 u111 111),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2589,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z637,Z6884,Z637,Z637⟩,Z1655,(R u56 Z2830 56),(R (R Z5458 u27 27) u91 91)⟩,⟨⟨(R Z810 u76 76),(R Z7248 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1852,(R u126 (R u121 Z3156 121) 126),(R Z5988 u68 68)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7691 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u43 Z2198 43),Z3446,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6404,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z7750 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R (R Z2320 u41 41) u46 46) u61 61) u173 173),Z3645⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z6769 u28 28) u68 68),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,(R u126 Z1530 126),Z2646,Z5045⟩,⟨⟨Z689,(R Z6972 u28 28),Z689,Z689⟩,(R u42 Z1726 42),(R (R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61) u185 185),Z5561⟩,⟨⟨(R u26 Z882 26),Z7497,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u40 Z1925 40),(R (R (R Z3234 u61 61) u64 64) u191 191),Z6068⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6472,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z7851,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2425,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R Z6811 u68 68),(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1583,(R u56 Z2677 56),Z5247⟩,⟨⟨(R u7 Z720 7),Z7093,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u43 Z1773 43),(R u126 (R u121 Z2996 121) 126),Z5692⟩,⟨⟨(R u20 Z974 20),(R Z7530 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u40 (R u7 Z1984 7) 40),Z3319,Z6168⟩⟩,⟨⟨⟨Z293,Z6572,Z293,Z293⟩,(R Z1232 u120 120),(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z4801 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z599,(R (R (R Z6845 u28 28) u68 68) u111 111),Z599,Z599⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u53 Z2735 53),(R (R Z5430 u27 27) u91 91)⟩,⟨⟨(R Z783 u12 12),(R Z7135 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u40 Z1825 40),Z3102,Z5842⟩,⟨⟨(R Z1070 u69 69),(R (R Z7594 u28 28) u111 111),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u56 (R u40 Z2044 40) 56),Z3382,Z6240⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6712,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,Z2602,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R Z647 u69 69),Z6888,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u1 Z1663 1),(R u53 Z2837 53),(R (R Z5481 u27 27) u91 91)⟩,⟨⟨(R u1 Z823 1),Z7274,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1869 u68 68) u104 104),(R u126 Z3198 126),(R Z6004 u68 68)⟩,⟨⟨Z1110,(R Z7696 u28 28),Z1110,Z1110⟩,Z2242,Z3475,Z6316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6416,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R Z7756 u28 28) u111 111),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2345 u111 111),Z3689⟩,⟨⟨(R u1 Z398 1),(R Z6791 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1542 126),Z2651,(R (R Z5214 u27 27) u91 91)⟩,⟨⟨Z700,(R Z6995 u28 28),Z700,Z700⟩,Z1744,(R u121 Z2954 121),Z5587⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7502 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1956,(R Z3258 u111 111),(R Z6092 u111 111)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6500,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u20 Z1187 20),(R u40 Z2463 40),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z6817 u68 68),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,Z1595,(R u20 Z2682 20),Z5292⟩,⟨⟨(R u71 Z733 71),Z7105,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1797,(R u57 (R u43 Z3021 43) 57),Z5731⟩,⟨⟨(R u20 Z982 20),(R Z7564 u111 111),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u7 Z1992 7),Z3326,Z6184⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6596,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 (R u26 Z1242 26) 57),(R u121 Z2542 121),(R (R (R (R Z4807 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z620 u5 5),(R Z6859 u68 68),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1638,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5436 u27 27) u91 91)⟩,⟨⟨Z798,Z7150,Z798,Z798⟩,(R u40 Z1831 40),Z3114,(R Z5956 u68 68)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7614,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u121 Z2128 121),Z3388,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6737 u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1464,Z2611,(R (R Z4882 u12 12) u76 76)⟩,⟨⟨Z652,Z6892,Z652,Z652⟩,(R u65 Z1689 65),(R (R Z2872 u117 117) u120 120),(R (R Z5488 u27 27) u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z7343 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u53 Z1877 53),(R u126 Z3203 126),(R Z6024 u68 68)⟩,⟨⟨Z1118,Z7729,Z1118,Z1118⟩,(R u43 Z2250 43),Z3519,(R Z6340 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6440 u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),(R (R Z7767 u28 28) u111 111),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2388 126),Z3750⟩,⟨⟨(R u65 Z421 65),(R Z6799 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1557,Z2661,(R (R Z5221 u27 27) u91 91)⟩,⟨⟨Z704,(R Z7058 u28 28),Z704,Z704⟩,Z1757,(R u121 Z2958 121),Z5633⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7520,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R Z1971 u104 104),(R u126 Z3291 126),Z6120⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6524 u111 111),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u56 (R u20 Z1195 20) 56),Z2499,(R (R (R (R Z4769 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z6835 u68 68),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,Z1603,Z2695,Z5301⟩,⟨⟨(R u71 Z745 71),Z7124,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z3045 121),Z5817⟩,⟨⟨Z1023,Z7581,Z1023,Z1023⟩,(R u7 Z1997 7),Z3353,Z6200⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6628,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2560,(R (R Z4825 u12 12) u76 76)⟩,⟨⟨Z628,(R (R Z6878 u68 68) u111 111),Z628,Z628⟩,Z1646,(R (R Z2821 u117 117) u120 120),(R (R Z5443 u27 27) u91 91)⟩,⟨⟨(R Z805 u76 76),Z7204,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u40 Z1836 40),Z3120,(R Z5972 u68 68)⟩,⟨⟨Z1082,(R Z7633 u28 28),Z1082,Z1082⟩,(R (R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58) u170 170),Z3427,Z6272⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6744 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1484,Z2620,(R (R Z4897 u12 12) u76 76)⟩,⟨⟨Z663,Z6897,Z663,Z663⟩,(R u65 Z1698 65),(R Z2876 u120 120),(R (R Z5498 u27 27) u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z7413 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1899,(R u126 Z3208 126),Z6036⟩,⟨⟨Z1124,(R Z7737 u28 28),Z1124,Z1124⟩,(R (R Z2289 u106 106) u107 107),Z3610,Z6360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6380,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R Z7746 u28 28),Z1129,Z1129⟩,Z2310,Z3641⟩,⟨⟨(R u71 Z362 71),(R Z6751 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1496,Z2642,Z4977⟩,⟨⟨Z683,(R Z6936 u28 28),Z683,Z683⟩,Z1712,(R u56 (R u40 Z2897 40) 56),Z5524⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7490,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R (R Z1922 u69 69) u117 117),Z3231,Z6056⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z7817,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2407 43),Z3854⟩,⟨⟨(R u65 Z431 65),(R Z6807 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1579 u27 27),(R u56 Z2671 56),Z5242⟩,⟨⟨(R u7 Z714 7),(R Z7085 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1763 u106 106),(R u121 Z2963 121),Z5658⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7527 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R Z1976 u104 104),(R u126 Z3306 126),Z6144⟩⟩,⟨⟨⟨Z288,(R Z6548 u28 28),Z288,Z288⟩,(R Z1229 u84 84),(R Z2506 u104 104),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z6841 u28 28) u68 68),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2718 u84 84) u120 120),(R (R Z5423 u27 27) u91 91)⟩,⟨⟨(R Z779 u12 12),(R Z7130 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1822,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5830⟩,⟨⟨Z1051,(R Z7590 u28 28),Z1051,Z1051⟩,(R u56 (R u40 Z2038 40) 56),Z3375,Z6228⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6672,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1443 u76 76) u90 90) u91 91),Z2596,(R (R Z4848 u12 12) u76 76)⟩,⟨⟨Z641,Z6885,Z641,Z641⟩,Z1656,(R u56 Z2832 56),(R (R Z5459 u27 27) u91 91)⟩,⟨⟨Z811,(R Z7250 u28 28),Z811,Z811⟩,Z1858,(R u126 (R u121 Z3157 121) 126),(R (R Z5992 u28 28) u68 68)⟩,⟨⟨Z1103,(R Z7693 u28 28),Z1103,Z1103⟩,(R u43 Z2206 43),Z3469,Z6304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R (R Z7751 u28 28) u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2339,Z3651⟩,⟨⟨Z387,(R Z6779 u68 68),Z387,Z387⟩,(R u126 Z1535 126),Z2647,Z5050⟩,⟨⟨Z691,(R Z6982 u28 28),Z691,Z691⟩,(R u42 Z1729 42),(R u121 Z2949 121),Z5565⟩,⟨⟨Z897,(R Z7498 u111 111),Z897,Z897⟩,(R u40 Z1928 40),Z3244,Z6072⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6480,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),Z2454,(R (R (R (R Z4736 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R Z6814 u68 68),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1588,(R u56 Z2678 56),Z5250⟩,⟨⟨(R u7 Z722 7),Z7096,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u43 Z1779 43),Z3018,Z5701⟩,⟨⟨(R u20 Z976 20),Z7544,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u40 (R u7 Z1986 7) 40),Z3320,Z6172⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6576,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1233 u84 84) u120 120),(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z4802 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z605,(R (R Z6846 u28 28) u68 68),Z605,Z605⟩,Z1634,(R u53 Z2738 53),(R (R Z5431 u27 27) u91 91)⟩,⟨⟨Z787,(R Z7136 u28 28),Z787,Z787⟩,Z1828,Z3105,Z5846⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7595 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u56 (R u40 Z2047 40) 56),Z3384,Z6244⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6713 u68 68),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1458,Z2607,(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R Z649 u69 69),Z6889,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u1 Z1666 1),Z2842,(R (R Z5483 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),Z7276,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1870 u68 68) u104 104),(R u126 Z3199 126),(R Z6008 u68 68)⟩,⟨⟨Z1114,Z7708,Z1114,Z1114⟩,(R u43 (R u42 Z2243 42) 43),Z3501,Z6320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6420,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z7763 u28 28) u111 111),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2377 126),Z3690⟩,⟨⟨(R u1 Z404 1),(R Z6793 u68 68),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u126 Z1546 126),Z2656,(R (R Z5215 u27 27) u91 91)⟩,⟨⟨Z701,(R (R Z6998 u28 28) u111 111),Z701,Z701⟩,Z1750,(R u121 Z2955 121),Z5597⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7512 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1957,Z3259,Z6100⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6504,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u56 (R u20 Z1189 20) 56),(R u40 Z2472 40),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z6829 u28 28) u68 68),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,(R Z1600 u91 91),(R u56 (R u20 Z2684 20) 56),Z5296⟩,⟨⟨(R u71 Z736 71),Z7107,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1803,(R u57 Z3029 57),Z5736⟩,⟨⟨(R u20 Z983 20),Z7566,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u7 Z1993 7),Z3328,Z6188⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6600,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1279 121),(R u121 Z2547 121),(R (R (R (R Z4808 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z621 u5 5),(R Z6861 u68 68),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1640,(R u126 Z2815 126),(R (R Z5438 u27 27) u91 91)⟩,⟨⟨Z799,Z7156,Z799,Z799⟩,Z1833,Z3117,(R Z5960 u68 68)⟩,⟨⟨Z1076,(R Z7627 u111 111),Z1076,Z1076⟩,(R (R Z2131 u106 106) u107 107),Z3390,Z6260⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6738 u28 28) u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2612,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z653,Z6893,Z653,Z653⟩,(R u65 Z1692 65),(R (R Z2873 u117 117) u120 120),(R (R Z5492 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z7355 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u53 Z1879 53),(R u126 Z3204 126),(R Z6028 u68 68)⟩,⟨⟨Z1119,Z7732,Z1119,Z1119⟩,(R u42 Z2253 42),Z3524,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6444,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),(R Z7768 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2390 126),Z3753⟩,⟨⟨(R u65 Z422 65),(R Z6802 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1568,Z2663,Z5222⟩,⟨⟨Z705,(R Z7072 u28 28),Z705,Z705⟩,(R Z1759 u106 106),(R u121 Z2959 121),Z5637⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7521,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R Z1972 u104 104),(R u126 Z3293 126),Z6124⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6528,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1197 56),(R (R Z2501 u104 104) u111 111),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z493,(R Z6837 u68 68),Z493,Z493⟩,(R Z1604 u91 91),Z2700,Z5302⟩,⟨⟨(R u71 Z748 71),(R Z7125 u111 111),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z3046 121),Z5818⟩,⟨⟨(R u53 Z1027 53),Z7584,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u71 Z2016 71),Z3355,Z6204⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6632,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z631,(R Z6879 u68 68),Z631,Z631⟩,Z1649,Z2825,(R (R Z5446 u27 27) u91 91)⟩,⟨⟨(R Z806 u76 76),Z7216,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u40 Z1837 40),Z3121,(R Z5976 u68 68)⟩,⟨⟨Z1088,(R Z7688 u28 28),Z1088,Z1088⟩,(R (R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58) u170 170),Z3441,(R Z6284 u111 111)⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z6745 u68 68) u111 111),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,Z1485,Z2623,Z4929⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6898 u111 111),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u65 Z1700 65),(R Z2877 u117 117),(R (R Z5501 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),Z7421,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1902,(R u126 Z3209 126),Z6040⟩,⟨⟨Z1125,(R Z7741 u28 28),Z1125,Z1125⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3611,(R Z6364 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23150 ok23150)
