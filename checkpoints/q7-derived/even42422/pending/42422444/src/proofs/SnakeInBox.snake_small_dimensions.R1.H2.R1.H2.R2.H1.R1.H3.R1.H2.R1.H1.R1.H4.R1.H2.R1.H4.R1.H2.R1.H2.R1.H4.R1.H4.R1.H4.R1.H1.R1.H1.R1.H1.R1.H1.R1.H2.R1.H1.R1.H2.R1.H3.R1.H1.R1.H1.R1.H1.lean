import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 139646433148952) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 112156897624140) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449747505) (lf 6125039685380314759180) (lf 7449747505) (lf 7449747505))) (node (node (lf 385041) (lf 11543863340) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 12482723894) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 118757323137046) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854496202495295672) (lf 6272613642368306118676) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85231410240267290920763402) (lf 9328836662) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 14630551642) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556703776) (lf 122055723565076) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277079) (lf 936849887898239002) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 126452897726550) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 8043699252721969889338) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 127555160834096) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178833) (lf 7453340386469849055280) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 9060401163) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 123155772080156) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1035947767908483158) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7305676342096147333132) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 94567328940076) (lf 3288473613) (lf 3288473613)) (node (lf 1573049) (lf 12482953274) (lf 1573049) (lf 1573049)) (node (lf 121510733373595) (lf 114361558327376) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153055660864929980) (lf 972891878654083092) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8043618172539877081226) (lf 981886979388424203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 102260353220662) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 87971265249306) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309863) (lf 8781442900588476366880) (lf 3309863) (lf 3309863))) (node (node (lf 105563922088092) (lf 1144037459983581280) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 114362363281476) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473755) (lf 1071965575314260038) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 119856096296984) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 11543167020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 1117015860944076896) (lf 5436448841) (lf 5436448841)) (node (lf 2040053) (lf 1044936278015803404) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 13691347020) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 999910175803162698) (lf 1826911) (lf 1826911)) (node (lf 1153061708849987774) (lf 882806692101259286) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 121506572230797) (lf 109960223162440) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602263833815416992) (lf 1117002666804314166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304034852) (lf 122056528871456) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473719) (lf 7674638258362913259556) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 13690830872) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296258756) (lf 8043699260418551283784) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130857723052202) (lf 127557308317776) (lf 130857723052202) (lf 130857723052202)) (node (lf 3457381) (lf 1044953873959944260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 864785693166534700) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 16443326538) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 8191291194421656813580) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10470203524) (lf 1138788) (lf 10470203524) (lf 10470203524)) (node (lf 35738356211759) (lf 136353133035596) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862815) (lf 111060070252556) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 6493992588950267789338) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 119852807913483) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 139646433263670) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 108862791794726) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 1044936279760633894) (lf 3506497) (lf 3506497))) (node (node (lf 95668720124038) (lf 139646432886808) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 1117002666804428872) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735119) (lf 7453160222693544607756) (lf 8523735119) (lf 8523735119)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 1144037459110920216) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1035940071327170636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479536) (lf 7453205258689818394636) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 688182) (lf 12550824099) (lf 12550824099)) (node (lf 16644776136) (lf 1103509462390210586) (lf 16644776136) (lf 16644776136)) (node (lf 1007725) (lf 972865490374623252) (lf 1007725) (lf 1007725))) (node (node (lf 87421711769747) (lf 9328951350) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019871287591070) (lf 15033204832) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025179345) (lf 87970996813846) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 8560181047596826542106) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 139646433148939) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 1144016568389894202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860263) (lf 13289062470) (lf 860263) (lf 860263)) (node (lf 3424597) (lf 999917876343980080) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 1105944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 139648446742556) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1117015860944044118) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 8781415867995595816972) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1105974) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 126456320278586) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 134705745166440) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 102263910334522) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 1035930175722176566) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746396616225063072) (lf 111061009776666) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195179) (lf 972891879459389472) (lf 3195179) (lf 3195179))) (node (node (lf 123158188531868) (lf 1117019160754192486) (lf 123158188531868) (lf 123158188531868)) (node (lf 1477237857751474246) (lf 918839882871832640) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 136355080093896) (lf 111063962566726) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 1044949475108126800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 9328951320) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 112161729380396) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1117019159478976612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 7674701295563557027852) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1106006) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 119860189937736) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701911) (lf 1071971068376105040) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067233) (lf 1044936278686892054) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914654638221) (lf 112159514869836) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570617411) (lf 112156897542198) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 12349374500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 882806693040783396) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 15033171992) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 9150503904843137646664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893029) (lf 127558247841886) (lf 893029) (lf 893029)) (node (lf 3408231) (lf 8781560015069509140550) (lf 3408231) (lf 3408231)))) (node (node (node (lf 81000834017446539126980612) (lf 918820090991050763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 119860928987282) (lf 936825696562053132) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303956300009) (lf 8781650055176219508748) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216672815) (lf 15033172052) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708908190) (lf 84672327663636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 9328951380) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 7379562422871689527354) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 122056931524646) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 8781587019075087368230) (lf 3211591) (lf 3211591))) (node (node (lf 1035923583015338118) (lf 900825483422728216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 6051225687487578062860) (lf 16040911055) (lf 16040911055)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 10469425180) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 136347495612500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007735) (lf 6272640659568023879692) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 94563637493771) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 819254) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 118757994225696) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105565) (lf 7453277320681902964756) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 139646432886795) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 15435874404) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490593) (lf 12349259798) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375389) (lf 8560226083593100328986) (lf 3375389) (lf 3375389))) (node (node (lf 35736342700049) (lf 119853479051275) (lf 35736342700049) (lf 35736342700049)) (node (lf 127007486189767) (lf 8486484160886587736122) (lf 127007486189767) (lf 127007486189767)) (node (lf 860261) (lf 14899675230) (lf 860261) (lf 860261)) (node (lf 3359063) (lf 118760007991358) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 102263909990424) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 900805693153017884) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1144040757645852758) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 8191147079233580695564) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 12482723851) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 112163071557696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 118760007491646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304358887615) (lf 6272631657866327261206) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279039888305635340) (lf 918839882200645643) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 105558888153142) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 96767761055776) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 1044953871544025120) (lf 3375405) (lf 3375405))) (node (node (lf 3422871587) (lf 85767544340504) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035271) (lf 1144019866924777536) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960171) (lf 127556637229126) (lf 16040960171) (lf 16040960171)) (node (lf 3440993) (lf 1044957171689521246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 139647037456408) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 123156845821996) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 16442884116) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190542357) (lf 14630838362) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 136352864600136) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451407) (lf 1103509466953613406) (lf 69825364451407) (lf 69825364451407)) (node (lf 17248821441) (lf 972891878788300822) (lf 17248821441) (lf 17248821441))) (node (node (lf 6936696433977169445004) (lf 1008918476045942860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 119852807929910) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 114360215797796) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211583) (lf 999917875538673700) (lf 3211583) (lf 3211583))) (node (node (lf 11544076450) (lf 17046683672) (lf 11544076450) (lf 11544076450)) (node (lf 120410282221763) (lf 1008916274136907848) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693613) (lf 6272559594774731063308) (lf 7315693613) (lf 7315693613)) (node (lf 3244399) (lf 1044953874765250640) (lf 3244399) (lf 3244399)))) (node (node (node (lf 112711552835717) (lf 85771235803164) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 8265060173910305767468) (lf 4362477613) (lf 4362477613)) (node (lf 12544308434414017740820) (lf 101165002874900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775325369) (lf 7453160227091591118868) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134634630) (lf 17046683659) (lf 10134634630) (lf 10134634630)) (node (lf 96114251522628260181950494) (lf 17046683732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915530023070) (lf 96766955749396) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 119852807929867) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 8486367067296275890234) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 108863060230186) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457353) (lf 8781695105466144456742) (lf 3457353) (lf 3457353))) (node (node (lf 7046832165) (lf 109956934729752) (lf 7046832165) (lf 7046832165)) (node (lf 12249124497688531337228) (lf 1035937872303915080) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203773452495) (lf 828747003226963980) (lf 140203773452495) (lf 140203773452495)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 112160655638556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6376005711) (lf 136347495727188) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 8191102043237306908684) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844702937114) (lf 1044926381270302758) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007229) (lf 1044936278552674324) (lf 2007229) (lf 2007229))) (node (node (lf 120409073868947) (lf 102260219002891) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 139653412798566) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441489) (lf 114359276273686) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 7453277327278972731424) (lf 3522845) (lf 3522845))) (node (node (lf 106113677910173) (lf 123152013983755) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177416278150) (lf 9371981919621785370682) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032777) (lf 111063425695806) (lf 8121032777) (lf 8121032777)) (node (lf 3539287) (lf 936856486981271620) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221601413) (lf 112159514787864) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 918820092602056732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1035947767908565082) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 882806691430170636) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 13422362631) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 123158187999296) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 936857581996605510) (lf 14832853149) (lf 14832853149)) (node (lf 140204310257855) (lf 972868789043773462) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506840682651) (lf 1008911876090232843) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595545776) (lf 918844280247222326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076773038304280644) (lf 108862389141536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 6494001601647080685604) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 442392) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906181) (lf 1144019866924908608) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040681643) (lf 122059347443786) (lf 16040681643) (lf 16040681643)) (node (lf 3539297) (lf 8560199085085080240196) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 139649520484396) (lf 12819243183) (lf 12819243183)) (node (lf 123159329734856) (lf 11141079078) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114800375) (lf 972888579582279692) (lf 17114800375) (lf 17114800375))) (node (node (lf 85771907383428) (lf 15033491552) (lf 85771907383428) (lf 85771907383428)) (node (lf 864795044787617948) (lf 119860458373196) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025195727) (lf 84671790792716) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293443) (lf 6272613645666841002010) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 1144026463994478603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 119853479051318) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 130852890460196) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375425) (lf 855785095410728998) (lf 3375425) (lf 3375425))) (node (node (lf 11544076420) (lf 112155286749208) (lf 11544076420) (lf 11544076420)) (node (lf 14698537163) (lf 1144024264971288648) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 6272568601973985820684) (lf 15906480301) (lf 15906480301)) (node (lf 3375473) (lf 1044957173837004894) (lf 3375473) (lf 3375473)))) (node (node (node (lf 918828891447050372) (lf 85771235917852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879694508) (lf 1035922479141011500) (lf 11879694508) (lf 11879694508)) (node (lf 65426780905495) (lf 134702523662358) (lf 65426780905495) (lf 65426780905495)) (node (lf 136904835801273) (lf 6272586620770541846548) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1261025489527685140) (lf 105557411676171) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200686117039) (lf 15435874390) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457250336) (lf 108861583835156) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 8781415875692177211418) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 123154631229526) (lf 12819095707) (lf 12819095707)) (node (lf 109964384813188) (lf 8486403096093294919738) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870067985174806694) (lf 108863462883376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 855785096081817648) (lf 3375437) (lf 3375437))) (node (node (lf 10994466657705893576714) (lf 112156897542168) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 112156897607756) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 972862191302819852) (lf 7449976913) (lf 7449976913)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 12550774955) (lf 1008926169741606936) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 1035940071327055948) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726417) (lf 6272613637970259607564) (lf 7315726417) (lf 7315726417))) (node (node (lf 90119) (lf 94561624227851) (lf 90119) (lf 90119)) (node (lf 3959873587) (lf 12885426230) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007624) (lf 765696606900404250) (lf 136354476007624) (lf 136354476007624)) (node (lf 1040507) (lf 828750302298767380) (lf 1040507) (lf 1040507))) (node (node (lf 85232590831888008332066826) (lf 123154362794038) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287689390) (lf 126458467762266) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025212121) (lf 127553281785876) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 999900282681540634) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 126453166162006) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 918836585276473402) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 130853695766576) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 972881984928333872) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 85771235328024) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 10469802012) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1117012562409111638) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 7453250294686092181516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1116987274648551468) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 119859250413626) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 16443441336) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 999917874464931860) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 981886982677020730) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 981886979388424246) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191840) (lf 12349292570) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424553) (lf 1044936279357980704) (lf 3424553) (lf 3424553))) (node (node (lf 123156108132508) (lf 136348502524004) (lf 123156108132508) (lf 123156108132508)) (node (lf 57729796874311) (lf 900825485301841984) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093896) (lf 14497120324) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490139) (lf 936859785516154954) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 123154362794008) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 1144037459110953056) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 7231979437793722482700) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1106004) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 112163608428616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034775) (lf 1103509465611436106) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061708313116862) (lf 909828289865531414) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88521223348365) (lf 109960223178824) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1144024264971190326) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 127554087092256) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 972874287541518372) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 688152) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766045382) (lf 8265060189303468556360) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 129757540335786) (lf 130855843250256) (lf 129757540335786) (lf 129757540335786)) (node (lf 3506533) (lf 1071975471724216388) (lf 3506533) (lf 3506533)))) (node (node (node (lf 42334217805837) (lf 864776894657298443) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 13556998218) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583272) (lf 8781587004781436207116) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30238650343447) (lf 15436144742) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356211743) (lf 139651667968076) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612367) (lf 114358605185036) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 7453223280784909303834) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 119856096297044) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1117019159478976566) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 111061815083046) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881))) (node (node (lf 1035923583015338118) (lf 864793387331960856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 8265123239698251857992) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 7674521151578461880332) (lf 8523735087) (lf 8523735087)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 126450683117592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 1117004865827799116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260282928) (lf 7674566187574735667212) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 704566) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 909815093511405600) (lf 136354476007624) (lf 136354476007624)) (node (lf 208915397509228) (lf 828752501322055700) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 102815008792731) (lf 126452897726518) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019321196232862) (lf 126458870415456) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 141302345490649) (lf 90170020102166) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 7674755346455666966554) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 139647305891926) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 102261292974138) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 13557497930) (lf 8121032807) (lf 8121032807)) (node (lf 3473749) (lf 1044953872617766960) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 1138712) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 85768618295324) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 126450683117654) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 7453277316283856453644) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 442379) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 136351925076026) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867210) (lf 127555697860712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093884496544902398014) (lf 828750302432985110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888187405) (lf 1035930178205564986) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 900825483422728246) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 14496776218) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 8560226086891635212320) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 1144050654123114616) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 918839883811356736) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644907208) (lf 114362497499206) (lf 16644907208) (lf 16644907208)) (node (lf 3342687) (lf 122060287705182) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 11543412780) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 16443179131) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 8191210129628363997196) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 704523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 123158724870216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001951) (lf 122060287205470) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249067201) (lf 7674728322658879438870) (lf 17249067201) (lf 17249067201))) (node (node (lf 121506840682637) (lf 981896874993221643) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644359235) (lf 1144026463994478646) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365639) (lf 104464611000356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473723) (lf 1044936279626416164) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 819224) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 9371864833728054919240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 893005) (lf 130857453863016) (lf 893005) (lf 893005)) (node (lf 3424615) (lf 8781587036667273412678) (lf 3424615) (lf 3424615)))) (node (node (node (lf 81000834017453136398098442) (lf 85771235786780) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477615) (lf 900814490185564204) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 999876090942701580) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956299993) (lf 8781695091172493295628) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 84023517546408279781031942) (lf 16643981323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672799) (lf 819284) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621479582) (lf 87970862596116) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293453) (lf 828755800259641370) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 126452897726548) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 864793388674187322) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 127554489745446) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 999917875672891430) (lf 3227975) (lf 3227975))) (node (node (lf 3288653861) (lf 1144019866924613656) (lf 3288653861) (lf 3288653861)) (node (lf 12249124497688531386436) (lf 1008916274405441608) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 6125012663782550487052) (lf 16040911023) (lf 16040911023)) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 102265050841116) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1035947767908483156) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 94567328809004) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 15435874358) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1044923082735419424) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105533) (lf 882806691967041556) (lf 2105533) (lf 2105533))) (node (node (lf 120409073885339) (lf 864793387331960843) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 16643981412) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 107762206408726) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 8781587012478017601562) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 1117012563684425818) (lf 53330676293657) (lf 53330676293657)) (node (lf 927851487757353094) (lf 9371927876426256826426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 15570763880) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 999903583229689918) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 105562176487448) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 8265042150715703230492) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1144050653250650198) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 12483387450) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751532957909018) (lf 12885590080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 936856482887630916) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304358756543) (lf 828752501456273430) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1279038238836817932) (lf 105562176667712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695649) (lf 105559827677238) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859779) (lf 12349341728) (lf 1859779) (lf 1859779)) (node (lf 3391789) (lf 1071975469308297248) (lf 3391789) (lf 3391789))) (node (node (lf 6644097059) (lf 85768618082328) (lf 6644097059) (lf 6644097059)) (node (lf 128107668906183) (lf 1144019866924793920) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906463915) (lf 130855172161606) (lf 15906463915) (lf 15906463915)) (node (lf 3473761) (lf 1071984267011932264) (lf 3473761) (lf 3473761)))) (node (node (node (lf 221195) (lf 139647305891864) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 11543543852) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199944) (lf 9933119508) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798679) (lf 8191246158425383026700) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074117) (lf 14630469643) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953559213) (lf 139651399532616) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 1071978764957499486) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1157564758855778496) (lf 999917874599149590) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 8117288054694580748428) (lf 112156897542155) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 6711590966) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 14496858148) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277119) (lf 1071975469576732708) (lf 3277119) (lf 3277119))) (node (node (lf 94569074278532) (lf 102258474139672) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980291) (lf 109957874352200) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 7010429357724455305228) (lf 7315497005) (lf 7315497005)) (node (lf 3285391) (lf 1071975472529522768) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552966797) (lf 981870486713761803) (lf 112711552966797) (lf 112711552966797)) (node (lf 532529) (lf 918828888695078956) (lf 532529) (lf 532529)) (node (lf 1531287650685190164) (lf 882786899080019988) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141303956185305) (lf 972859992816402452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10604437638) (lf 102258474139659) (lf 10604437638) (lf 10604437638)) (node (lf 106115691405487) (lf 14630469718) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 12349243412) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 7674611231267590848538) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 119856096297046) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 7527172404258653405242) (lf 112713432342661) (lf 112713432342661)) (node (lf 8781695141208057757862) (lf 111062083518506) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 7453277332776530870314) (lf 3195211) (lf 3195211))) (node (node (lf 1333122667527847972) (lf 109957874253848) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082885) (lf 1117002666804543560) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 7010456379322219577356) (lf 140203773452463) (lf 140203773452463)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292748) (lf 10469670940) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 1117019159478976596) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 8560036924712169029644) (lf 1007667) (lf 1007667))) (node (node (lf 1695919) (lf 981879286095626284) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 109963645616186) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696388194831515674) (lf 101166479269930) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1941725) (lf 7674737328758622568468) (lf 1941725) (lf 1941725))) (node (node (lf 6862900449933387776138) (lf 102263910203450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421881) (lf 139654620758136) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 14496743446) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 7674638256163890004000) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 123154631262304) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 7527172407557188288576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991337) (lf 14497071166) (lf 991337) (lf 991337)) (node (lf 3359067) (lf 118760410644548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 9328820248) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 85768618557468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1117012562409193562) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 909828289194442764) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 13422878792) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 12885721152) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 118760544362566) (lf 15101305037) (lf 15101305037)) (node (lf 140203773386943) (lf 8191120063133374562326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 105559827677195) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 109956800512054) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076773038304280612) (lf 111061412429856) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 828753601907441700) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 12482723864) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 9371981922920320254016) (lf 128107668971721) (lf 128107668971721)) (node (lf 15235375275) (lf 127556905664586) (lf 15235375275) (lf 15235375275)) (node (lf 3375461) (lf 972891881875308612) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 864785692227010604) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 2007224) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8191264172823892541452) (lf 16712130791) (lf 16712130791))) (node (node (lf 10470203538) (lf 15033171979) (lf 10470203538) (lf 10470203538)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 87970325725196) (lf 140202833862875) (lf 140202833862875)) (node (lf 3318163) (lf 828750302701420570) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 9060401236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 123152013983798) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 96768163708966) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408193) (lf 891813892429758502) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 5637586968) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 981894675970048072) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 828744804203675660) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 1071984269159415912) (lf 3408241) (lf 3408241)))) (node (node (node (lf 918828892453707914) (lf 1116978478823964700) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105564995961004) (lf 9371927868729675431980) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672326) (lf 101165137092630) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302812360920) (lf 828747003763834900) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 153933775577110) (lf 5637586955) (lf 153933775577110) (lf 153933775577110)) (node (lf 140200686117023) (lf 16643981398) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 111060607123476) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195157) (lf 7453277323980437848090) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 9060515926) (lf 14966579355) (lf 14966579355)) (node (lf 112163408068740) (lf 9150485882748046737466) (lf 112163408068740) (lf 112163408068740)) (node (lf 1908841) (lf 111062486171696) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 118759605272624) (lf 3391821) (lf 3391821))) (node (node (lf 10994520702000933650442) (lf 6711574552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 1035940071327039564) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449976881) (lf 8191048000041778364428) (lf 7449976881) (lf 7449976881)) (lf 3539321))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 119853479051288) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 1144026463994560588) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 6493974566855176880140) (lf 7047094321) (lf 7047094321))) (node (node (lf 253963) (lf 94567328563244) (lf 253963) (lf 253963)) (node (lf 3691405347) (lf 13422362678) (lf 3691405347) (lf 3691405347)) (node (lf 15034163400) (lf 101165405528090) (lf 15034163400) (lf 15034163400)) (node (lf 1007707) (lf 7010483405318030360596) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897477251082) (lf 123151745204235) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287689374) (lf 136354072559706) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123710025212113) (lf 130851816718356) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490073) (lf 7674701303260138422298) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 136348502523990) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 9371864826031473524794) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032807) (lf 12752191550) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 972885283463266352) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 94560952975371) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 126454307012636) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 123152013983830) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 8191120057635816423436) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 123157785346106) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 14497022075) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826438225983) (lf 5903651740395191353366) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 1008908580441292858) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 1008908577555300406) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 107762474844186) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457321) (lf 7453340377673756033056) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880453079196) (lf 136348770959460) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874309) (lf 9150485886046581620800) (lf 57729796874309) (lf 57729796874309)) (node (lf 16644907238) (lf 122058944790596) (lf 16644907238) (lf 16644907238)) (node (lf 3539291) (lf 118761215950928) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 123154631229464) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 5436448785) (lf 9371981940512506298464) (lf 5436448785) (lf 5436448785)) (node (lf 8523817079) (lf 7305766414088694906892) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 688139) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 13422461000) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034767) (lf 118761215451216) (lf 53332690034767) (lf 53332690034767)) (node (lf 1148553160883421374) (lf 118759605059606) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 103914654638229) (lf 1117002667811340360) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644342851) (lf 112155823800374) (lf 6644342851) (lf 6644342851)) (node (lf 61029942616135) (lf 91270471270436) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 8560081973902582349860) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 704536) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045380) (lf 918844281857867848) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 130857051963562) (lf 14899937374) (lf 130857051963562) (lf 130857051963562)) (node (lf 3539301) (lf 8560289157077627813956) (lf 3539301) (lf 3539301)))) (node (node (node (lf 80999653353768227677749252) (lf 900805696441352220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 7527172396562072010796) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 792710508485935116) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 1071975467966119948) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832447000599) (lf 15435874315) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956087) (lf 704596) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 14496661516) (lf 140202699612319) (lf 140202699612319)) (node (lf 3383707) (lf 6272640667264605274138) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 123154631229524) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1144040757645852726) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288167) (lf 114360350015526) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 8191246172719034187814) (lf 3547567) (lf 3547567))) (node (node (lf 126455045701766) (lf 1008908577555300376) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 981894676641169480) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 8191029985643268849676) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 136347495727128) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1144026463994675276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657384043480219696) (lf 8781370831999322030092) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 102266595197074) (lf 14630469686) (lf 102266595197074) (lf 102266595197074)) (node (lf 136354476007624) (lf 936836691275677728) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105589) (lf 972867689397911572) (lf 2105589) (lf 2105589))) (node (node (lf 120407194837147) (lf 136348502523958) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 91269531746326) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 972891879056736282) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777233) (lf 1008926169741606923) (lf 53328528777233) (lf 53328528777233)) (node (lf 113812943986883) (lf 1144016568389910586) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121032805) (lf 13960151120) (lf 8121032805) (lf 8121032805)) (node (lf 3490133) (lf 1071975470382039088) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 9060139032) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 7379562406379015110684) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 139646433263702) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1138742) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 130854232744046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 14093884496544365527102) (lf 972865490508840982) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10477894764999764770828) (lf 1116994971498381370) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557105825) (lf 918839882200645686) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 90170691190816) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 8781587015776552484896) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 10469212184) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 9371864829330008408128) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960227) (lf 14497136710) (lf 16040960227) (lf 16040960227)) (node (lf 3375457) (lf 127557845844072) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 136348502523928) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 11543429164) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 134705744666728) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 7453367388276404027404) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 1138774) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 13422592072) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 127557845344360) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249018081) (lf 972885281718435862) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386137229) (lf 981896878281670732) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 6711574582) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 107763145932836) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506491) (lf 972881984123027492) (lf 3506491) (lf 3506491))) (node (node (lf 6778363941) (lf 15435874328) (lf 6778363941) (lf 6778363941)) (node (lf 120410416455883) (lf 109956934828104) (lf 120410416455883) (lf 120410416455883)) (node (lf 892973) (lf 5534689831825006821388) (lf 892973) (lf 892973)) (node (lf 3457383) (lf 8560289158177139441734) (lf 3457383) (lf 3457383)))) (node (node (node (lf 95118293049477) (lf 85770967367708) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 9150485875051465343020) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304900) (lf 1071933684980760588) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956299961) (lf 5682272796012252938260) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 86871553228934) (lf 16644137080) (lf 86871553228934) (lf 86871553228934)) (node (lf 96111964126363120197550110) (lf 15435874388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 90169885884436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 7010528444612839030810) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 136348770959444) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 864793388808405050) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 130853024677926) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 8560289140584953397286) (lf 3342663) (lf 3342663))) (node (node (lf 7046750245) (lf 918844280247222296) (lf 7046750245) (lf 7046750245)) (node (lf 12249124497688531386380) (lf 8486511190180933402696) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718415) (lf 6272586616372495335436) (lf 17114718415) (lf 17114718415)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 11068262641749675245580) (lf 105563585773596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 1117012562409111636) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7305658327697637818380) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 94563771711499) (lf 1695879) (lf 1695879)) (node (lf 65424633159703) (lf 16643981366) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002698) (lf 1044925281758674980) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007277) (lf 891813891221798932) (lf 2007277) (lf 2007277))) (node (node (lf 120407194820755) (lf 900822189384204346) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047604256) (lf 17046683748) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 108861718052886) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473693) (lf 8781650062872800903194) (lf 3473693) (lf 3473693))) (node (node (lf 87046200935750735069642768) (lf 1144034160575987723) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 1008908577824047162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032805) (lf 15973417070) (lf 8121032805) (lf 8121032805)) (node (lf 3424599) (lf 1044939579503476798) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 105557411430411) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 900805694092541980) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1008926170010091610) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8781442889593360089100) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 12886007872) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957843482) (lf 12885606464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 118760410144836) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388959) (lf 972867689532129302) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397517) (lf 105558888153099) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197630113) (lf 1035933474257109046) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859747) (lf 104464342564896) (lf 1859747) (lf 1859747)) (node (lf 3440941) (lf 8781695102167609573408) (lf 3440941) (lf 3440941))) (node (node (lf 3422904355) (lf 1035913683047514136) (lf 3422904355) (lf 3422904355)) (node (lf 119311039013061) (lf 9150593972437638709312) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040878283) (lf 114362765934666) (lf 16040878283) (lf 16040878283)) (node (lf 3490145) (lf 999917877283504190) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 126455380754476) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 16442900502) (lf 123159329751244) (lf 123159329751244)) (node (lf 7986798647) (lf 8560181039900245147660) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 14630871130) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 13690896460) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 81373255860236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195139) (lf 8560289131788860375062) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939732) (lf 112159514984524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 136347495612470) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 122056797306916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309887) (lf 828759099599880230) (lf 3309887) (lf 3309887))) (node (node (lf 11074289796) (lf 105557411676184) (lf 11074289796) (lf 11074289796)) (node (lf 14698520779) (lf 1035937872303784008) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 7453151215494289850380) (lf 1941709) (lf 1941709)) (node (lf 3309935) (lf 8781650092559614853200) (lf 3309935) (lf 3309935)))) (node (node (node (lf 774704907278172292) (lf 1008892084880637963) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783085) (lf 9150503889449974857772) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 909808496441638932) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185273) (lf 8559964871516177481748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86871553228934) (lf 102263909990454) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 15033172054) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 104463537258516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 972870988335497242) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 123154362794070) (lf 14966595743) (lf 14966595743)) (node (lf 112163609419970) (lf 900822185693216826) (lf 112163609419970) (lf 112163609419970)) (node (lf 9076843046387410583718) (lf 14496907306) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260747) (lf 7453340383171314171946) (lf 3260747) (lf 3260747))) (node (node (lf 162734700625956) (lf 1117002666804314136) (lf 162734700625956) (lf 162734700625956)) (node (lf 114912724082829) (lf 1144024264971419720) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 7453178237092054122508) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 9059893259) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 10469687324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 1144050653250650196) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 8781397853597086302220) (lf 811091) (lf 811091))) (node (node (lf 927837191354269830) (lf 1008900880973791243) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11437512780695877238806) (lf 112162668904506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825607806998102042) (lf 101166881923120) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1941693) (lf 972886381095862292) (lf 1941693) (lf 1941693))) (node (node (lf 8043492070650799079562) (lf 102260353220619) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421857) (lf 900822184887795766) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345441441) (lf 122055857782806) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211553) (lf 972874287273082912) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454623) (lf 1117015862219309152) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 900825484228100160) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 108864805060676) (lf 860233) (lf 860233)) (node (lf 3391835) (lf 999907981276201030) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 9060401176) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 1035913683048103964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1144034160576069722) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 936849886958714892) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 13690830855) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 126456722931776) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 999907976779907142) (lf 15101304989) (lf 15101304989)) (node (lf 1153061708850118878) (lf 828759098526138390) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 103914386186389) (lf 1116998269764829248) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595480224) (lf 109956934729782) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678058756990325784612) (lf 114359947362336) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 7010528450110397169700) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 12885426200) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819716) (lf 918844280784126024) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857723248842) (lf 130855440597066) (lf 130857723248842) (lf 130857723248842)) (node (lf 3391845) (lf 8560226106682844512324) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1400971) (lf 85765531074571) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 8043645201829859950636) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 16443293766) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 8560199054298754662412) (lf 17114783975) (lf 17114783975))) (node (node (lf 10000416900) (lf 15033524320) (lf 10000416900) (lf 10000416900)) (node (lf 35738356244535) (lf 13691027532) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 12349177868) (lf 123710025195679) (lf 123710025195679)) (node (lf 3449251) (lf 7010483408616565243930) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 5772050443) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 126450683117622) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 12349390886) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440961) (lf 909828290939273254) (lf 3440961) (lf 3440961))) (node (node (lf 6912663591) (lf 119852807667736) (lf 6912663591) (lf 6912663591)) (node (lf 8043708269824413548682) (lf 1008916274136924232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 7010438364923710062604) (lf 8523735143) (lf 8523735143)) (node (lf 3441009) (lf 8781695136252470034526) (lf 3441009) (lf 3441009)))) (node (node (node (lf 139275) (lf 1144000075715018763) (lf 139275) (lf 139275)) (node (lf 12886352046) (lf 1008900881242652716) (lf 12886352046) (lf 12886352046)) (node (lf 12618104422856248672278) (lf 909809595953266710) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 7010456383720266088468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 9060401206) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 17046683734) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457250336) (lf 114359142055956) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211543) (lf 7674638252865355120666) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 6711590923) (lf 12819095703) (lf 12819095703)) (node (lf 112163609419908) (lf 9371846811632964010042) (lf 112163609419908) (lf 112163609419908)) (node (lf 7047274597) (lf 114361021104176) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 999900284157935664) (lf 3457357) (lf 3457357))) (node (node (lf 11745468587) (lf 119852807929880) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1117004865827668044) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 8559982881516640485388) (lf 7449944145) (lf 7449944145)) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 1144034160575987736) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1008918473428697164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479568) (lf 7010483400919983849484) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 3691405331) (lf 13690830902) (lf 3691405331) (lf 3691405331)) (node (lf 16644833497) (lf 936833392740794394) (lf 16644833497) (lf 16644833497)) (node (lf 1007675) (lf 7453205263087864905748) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 6711328779) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751483038) (lf 139652607492186) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025212065) (lf 84672461881366) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522841) (lf 8560172040397571784730) (lf 3522841) (lf 3522841))) (node (node (lf 53328528793629) (lf 139647037456470) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 981886979388637242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 13154844740) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 972891880533131312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 94567328481304) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1035951066443415638) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 8560054939110678544396) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1144008871808172043) (lf 5436088337) (lf 5436088337)) (node (lf 2031801) (lf 12483067962) (lf 2031801) (lf 2031801)) (node (lf 122610245001371) (lf 122058139721822) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 8559982887014198624278) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888236557) (lf 102261292744715) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 102261292744758) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397715736690848) (lf 108861986488346) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522857) (lf 972885282389524512) (lf 3522857) (lf 3522857))) (node (node (lf 123158188531870) (lf 139646433263627) (lf 123158188531870) (lf 123158188531870)) (node (lf 12101532530700077023300) (lf 9371846814931498893376) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638249672) (lf 127556503011396) (lf 15638249672) (lf 15638249672)) (node (lf 3244383) (lf 999913478834339920) (lf 3244383) (lf 3244383)))) (node (node (node (lf 581639) (lf 9060515864) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 9372063005305799114848) (lf 6510223433) (lf 6510223433)) (node (lf 8121147495) (lf 7453340366678639755276) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1138772) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 13422477384) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701915) (lf 999913474338046032) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067257) (lf 999900282413105174) (lf 17249067257) (lf 17249067257))) (node (node (lf 121506840682645) (lf 112155958018059) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 112155958018102) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 96768029491236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 855785095276511268) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 14630469656) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8486421118188385828936) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 15571026024) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 8191264204709729747014) (lf 3359079) (lf 3359079)))) (node (node (node (lf 81000833945388945089052676) (lf 900805696709787676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 900814489246040108) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 936825696159399948) (lf 14698569875) (lf 14698569875)) (node (lf 206716307144808) (lf 8560289126291302236172) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 14630469716) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479630) (lf 82473304375316) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 6711574539) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1144050653250650166) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 14496874534) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 972891879862042662) (lf 3195205) (lf 3195205))) (node (node (lf 126455515504774) (lf 1144016568389681176) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162629) (lf 8486484168583169130568) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 8781325796003048243212) (lf 17114718439) (lf 17114718439)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 94568469331996) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 6711590996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 7453223273088327909388) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 918828891312324652) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 15033172022) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 936836691678330912) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 972868788909555732) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 139647037456438) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 139653010145376) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 96767089967126) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 8191291202118238208026) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293661) (lf 1008926172627337306) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520195) (lf 981886980059775034) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047258185) (lf 1769656) (lf 7047258185) (lf 7047258185)) (node (lf 3539285) (lf 882809992917844030) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 102263641554968) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 900805693018800156) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 1117019159478976598) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 972874285930905612) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 109964048269376) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 936853183950094398) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141304358887647) (lf 8560009908611962896406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1279039888305635348) (lf 1144016568389681163) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 105558753935414) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 91270202834976) (lf 1892579) (lf 1892579)) (node (lf 3309867) (lf 999917875270238240) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 918820090991050776) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013063) (lf 1035933474257272896) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960203) (lf 122059079008326) (lf 16040960203) (lf 16040960203)) (node (lf 3408225) (lf 130856380727406) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 139646432641031) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 119858310889516) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 9933070356) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 8191237151226128269324) (lf 8523800663) (lf 8523800663))) (node (node (lf 46730922074131) (lf 14630469639) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685107373) (lf 126457259802696) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 130856380227694) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249018049) (lf 8560172038198548529174) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 1008918473160097803) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 139646433132598) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 111061680865316) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 8560172045895129923620) (lf 3522875) (lf 3522875))) (node (node (lf 94569074278532) (lf 16643981336) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 981894675970031688) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 6124985642184786214924) (lf 7315693645) (lf 7315693645)) (node (lf 3211631) (lf 8781650087062056714310) (lf 3211631) (lf 3211631)))) (node (node (node (lf 112710479093893) (lf 85767678558219) (lf 112710479093893) (lf 112710479093893)) (node (lf 401453) (lf 918828887621337132) (lf 401453) (lf 401453)) (node (lf 1531287650685304852) (lf 1071933685383413772) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905775456441) (lf 5903633724897170210836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86871553228934) (lf 17046757502) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251527134608856825886) (lf 16643981396) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 91269397528596) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162383) (lf 7305676349792728727578) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 139646433132555) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 864793389747929146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 12349423658) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408201) (lf 8781650069469870669862) (lf 3408201) (lf 3408201))) (node (node (lf 7046832167) (lf 109956800512024) (lf 7046832167) (lf 7046832167)) (node (lf 12249124496039062568972) (lf 9150593976835685220424) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 6493947545257412608012) (lf 17114718383) (lf 17114718383)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 109961632350236) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 126450683117652) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 7453232280287582666764) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 94567328825388) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 17046683702) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696389844703002650) (lf 118758396878886) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007261) (lf 936849887495585812) (lf 2007261) (lf 2007261))) (node (node (lf 120409073901723) (lf 918836583665713163) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047604256) (lf 136354877866086) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890896033) (lf 111060741341206) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 828752502127362080) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919787536) (lf 1144034161448697946) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035937878814244998) (lf 1144016568390025274) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258185) (lf 108864402407486) (lf 7047258185) (lf 7047258185)) (node (lf 3490135) (lf 909834889216999492) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 109960223064088) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 8486403079600620503068) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8486511200076538052698) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 855785093665898508) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 12885426187) (lf 5570256915) (lf 5570256915)) (node (lf 11585104749883086422042) (lf 119859653066816) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 1103509465208782916) (lf 14832853197) (lf 14832853197)) (node (lf 140204310388927) (lf 8560027923010472411158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914654638235) (lf 981890277923356683) (lf 103914654638235) (lf 103914654638235)) (node (lf 7121298999747529801888) (lf 1144019866924613686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731139018789) (lf 107762877497376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 6272640672762163413028) (lf 3457325) (lf 3457325))) (node (node (lf 6644129827) (lf 11543085080) (lf 6644129827) (lf 6644129827)) (node (lf 128107132035269) (lf 1035933474257403968) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040878251) (lf 14497169482) (lf 16040878251) (lf 16040878251)) (node (lf 3514795) (lf 972886384317087812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 10470088732) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 136350985551916) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751240) (lf 10067337238) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986667575) (lf 8781541968785162420236) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 15033171975) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 13690912844) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 82472767504396) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260675) (lf 6125039693076896153626) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 1117004867103031372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 139646433148982) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118569510) (lf 127554355527716) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 109955995058200) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198019) (lf 1117002666804412488) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 5682272791614206427148) (lf 1941677) (lf 1941677)) (node (lf 3342703) (lf 8781695128555888640080) (lf 3342703) (lf 3342703)))) (node (node (node (lf 918820095354028164) (lf 85768618082315) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995961004) (lf 94564711563308) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 936830094205911060) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956054201) (lf 6125012668180596998164) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619768341) (lf 105562176487478) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117051) (lf 819286) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556818512) (lf 107762072190996) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293455) (lf 8191120065332397817882) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 123151745466379) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 900822185827434554) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266164902) (lf 12349472816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 8191210146121038413866) (lf 3342667) (lf 3342667))) (node (node (lf 1400875) (lf 112155823800344) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 9150620998433449492552) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976937) (lf 7674539165976971395084) (lf 7449976937) (lf 7449976937)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 1105931) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 119857237147676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 119853479051350) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7010528436916257636364) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1008900883859898412) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 12482936890) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350219) (lf 108864000188486) (lf 122610379350219) (lf 122610379350219)) (node (lf 1810621) (lf 8191246162823429537812) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539944263818) (lf 102263910219834) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 102260219002934) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 127553416003606) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277089) (lf 8560081971703559094304) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454621) (lf 1144037459110920203) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 900825484362317888) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032777) (lf 111063828348996) (lf 8121032777) (lf 8121032777)) (node (lf 3440987) (lf 1044943977549987910) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 119855827861528) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 1144000075715608604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465229) (lf 9371981937213971415130) (lf 5436465229) (lf 5436465229)) (node (lf 958549) (lf 999900281742016524) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 13690830859) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 136352327729216) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 936859781019861066) (lf 14832738461) (lf 14832738461)) (node (lf 1153061708850118846) (lf 8560081966206000955414) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 103914386186381) (lf 1144019866924613643) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933327044768) (lf 981894675969933366) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598678076771388835266596) (lf 14496825376) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 13422362648) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747652) (lf 918844280918343752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130857723248810) (lf 14497218640) (lf 130857723248810) (lf 130857723248810)) (node (lf 3424613) (lf 999917877686157380) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1663115) (lf 837755296490422283) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 8265006130714777223212) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 13556949066) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 8781559983183671934988) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 819211) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 126457528238156) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 108861046964236) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 6272631660065350516762) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 9328836692) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 136347495727158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 104464745218086) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473729) (lf 999900283486847014) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952352403462) (lf 6711328792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 109957874368584) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7231799293808627335180) (lf 7449927727) (lf 7449927727)) (lf 3457393))) (node (node (node (lf 253969) (lf 11543085067) (lf 253969) (lf 253969)) (node (lf 12886352044) (lf 1116987273641754668) (lf 12886352044) (lf 12886352044)) (node (lf 12618104419007622332438) (lf 936831193717538838) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445854497302812229816) (lf 6125039689778361270292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 5771804683) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866527) (lf 123159932829786) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457250336) (lf 14496727060) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 8191147086930162090010) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 9328951382) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 918836584202731578) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 14496956464) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 1044936280431722544) (lf 3490125) (lf 3490125))) (node (node (lf 102815948431523) (lf 123151745466392) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 1144026463994544204) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 8781343810401557757964) (lf 7449944113) (lf 7449944113)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ea87bc0590e12048c03b8075034606842ec86d109760b4c876c6a10c4e170a86ec4cd1d0f05c4079c04901e5382602490f682a7014c05580b9020204a4748415182a61a7c0a84dd5815602e43848e09024e04946ea4e099c1204a4743400380aa0abc0fd872f0f521bac384800300c91c2602a8169055e4374080400580aa1c7c38e87d30ffe1cb438480048eab1764203472982d2011414990ec8e0714ac2e144cd899a3662083c053020d13363948d62867f133485b80eb09a21c0c19f82f0899b133c266910305e11ca63aa8d29049e014c0b48d73055e06bc0fd87290ffe1d448838d8b061a0a8288ec143006a03821cdc04d0735041e08390dd8e1a07ea7aed03509dd1c3686e870c8eab0a4c68b433f8f521d5219bc33f0d260cda761cf5d05263b0a3bbc7570eed039e05680f701cd446e012837aa233016c0bd9114a137012c84d511782e202723bac77503f51bd621b857881131bd4044470b808a1c2a88ac42d013942ae8558068a227096c13e5111824606823b9c7690ffe1dca851c05d04aa0272074c089214603a2887c09b04f1443621d84f0800b07ec0028100a20b441417741e78096079a37cc6f90111442e1068278a213025c13c46ef8dde0222881d10301111f9e40287e70c45441e15782eca20b0c3413e51038dea1d4e3e987528e37022438d81968e1702c40b38055055e0a4c08090ed0dfe1c2a880c7a90e5d03d605c804901e943fe0688a9ea1e305a402990f0a1fb012405c90f6a1f706ec11f50bd817242f287cc04901e143de0b880ee8edb1d5c3b650f5863e09f2879c65f054d43c617681010eaa1ea438750aba1560222877c037044e06ec0e746f18de20222876c0b101cd43ae23184c3092d43a62618c42a1cf025c13e50e583e61c943fb50cb8c76432a871c26d0631438616f8310a1bf204c3a3c8050e8d43763e9872ca1b719e415550d98076037286bc72f0f521baa86ac22d04ed434e3f9875c83c3095c0f046638cc6434634587f1100a200a392c7e10e49433e02490cd817203c2332c63b08be1992824d04909f5432e3228662a19308b40ad50c790261e76402879ca18b1bfc39550c384e60c423f9c7f50fe51bde37b80888f0f1e5c3db88188eb320143c3474586221d643a246ab8c9e13243554ffd8afe3ff2848c28305ce0aca407c811101e4242860c42f013942fe0bc830aa17b01240be80eca17707e43bac0890eea1ca285cc09901360c2a85bc0430112428c07550b590221d12374c7ff0dd14006311868b20021f92859c6e50d5542c67f787ba8db7188c36d87baa15f1ffc39450ad833e0d02855c6ef0ffa1b9a379c6f301111fb604483890de61dae3f6876aa15302c438050a780be4296214809c8e031c0404446ff8fda1bfa851c6ff0fda1bca380c6f50e02039a850c263213f012c0f0509d8fa61c323bac7ff0de11c8638687d30ee91c6e84e871a823f016c08f46fb8e3a1ffc37d46db90221f920ecc6db0e4107460e8801103b1048602d80c1024142763fe86eea13706e40f05099902e1f7e30486df8dbe1f7a84bc6450d5242567f886609fe71aa4372c80f0dca2006400868a8e87016c09043058c8a3fca181c305012e0c0a371c6e30e851b860e181c50c711996237878d0cca1b843fc5093831613ea097c0ff025d42463229072a0bf417c3a246dd8fe61b743ae8310a11f18fc22e846ea11b194c1c1847aa117026c27750778d1613f483b8802a11313ec843c7b50dc21d841895085837e00a23acc6e50eb1420e31f845d0f621e2423750818ca21aaa83fc7590e77204439d507d84e6404283dc4f720f31e1c83bc8050f5d41d60c78312a0e71a0c35550718c761992837c44709ed41b625b86a0a0d7117482a506981ca0a6a833c7130f131fd43c4479b8f36204438850658cb21afa382c6e10e09418e3d187b70e994186408879aa0bf20443f7505d833e14a282dc6dd0e7e0a6a3f4c4970c461e7c3fa87e8a0b311ec82bc7850f2320443c850558cae039423e50098c4e4022829c2d50d41414612f820aa09f175425b83d5080d413634186a70c0e203c40887d8a09713dc824c7f30fea1ec2823c6c70cf9411631f845d08d9410e007802506ed410617b82c48a0f0d54283503f81ae008c0ea503d859e0b2281dc43702fe13a281cc6cb206f0b4c35050358132068a1c9c04d07251c063e9870081eb05fc07a5033811e025401450318b9218f42a0902f8d161efc3fa8806837f06f40df8638a05b01342188392a05719642735029809a19ec32d839aa04f05c40d0502588760272811c0bf08d1408625d840ca03f05d4274501d89761042340c6410d01406e32086590cfd40662168456a02f0cbc13e50158cb219742d1501384b617d2283c05f08620f72275c1750342068c36885070d41139e275809909cd40463458311100620143ad500f8bb218a4806c4bf05ae1a82805c62920130b54803c4bf0d41401624a90038d161e6c800c81110013ffe0e0820a9ffb18ec331853b1ff71fc43dec8050f79085e10b8ff98d161cdc3f088089fef02fc06481549feb113c04e4ff38cc61aa47f8c7ef1fdf20444074fed8c7619243324feb819204727f4c63b0c9619927f3c5cd04e218327f2c68705060b7415841e9838209740f44fe38d0a130c23184949fc3172c1f54fdf83ba07ca330c63b0cc1) (ReplayFast.packedGroup 6 0x104c24784c51b7205fc81d809d1b52096c2128dbc846305a46b1824b035e00ac6cc8ce1055e1c2438581fb015e345c3968cfb02e21d4c0a18ec3034105a60158d63049606bc02a8045024644f40b48f2518c236646708d3b055e01648a0812503f608c41198cfb0e561cb485782c7006a1bfc3a986f100ee1ca42098d17009202740bf8db90832109c6da8dbd080244a435086a30d920bbc0c789e482d344f46b1824b035e01540228d9919c20abc0b4805903f61cac85786ff0de21ca42098d170092445a89ec1230056096c89e8ce1227e4502792c16902be3c928a0c12300ea34ec01a812519f544f6015913d012e068289fc2330b8144f61978d8aa27705cc0d04ec3861a0cbc17690fd1d8544e612c832504f944de0c08300a26b0c7c899c25904f944c617a809ca25709640c091149af706046bd51298bea449629785c2a0a30d0c1c350258bae0902078c17d009203c280dc0ef004a0e4a38ec6e90e393ffe1a88378815710ec0554dbb886e0e6a6bdc26720491bae21b8398842314bc2ba402b8056362a0d6c437072502ae35d912a805700ac6bd40a980460372035c211035900ae05480ab1ac63ffc6948d73203636ec8928dbb005606bc0af8053014a091c02280f719c233ec6db820f024e00c40fc8d9f215e440437886eb01ba01ac00e802507be0ddc1da90511b6936ee0d782471b75406e0d782471b7644940228247035e406a6ddcdbb19c144966708d17005a42f467d50cd9ca2152472e501b8162014c0528ce1041e049c89481f89b770294093820f203502a60548d7a8e1b009c0ea432388560e4a054cd730156358c02281af015207ac0f78d4f18c236ec01b8fff0e1a44943fa8db7029a19e41558323219908d611b82350d4144960a7840100ed1c3667d9125048a34a467d8125015e029402a91290e1944be19186a0a2430a0c15990b5100102a66b181af008a091402a8059015634a46da8fff02be02a48289120a25b19e4244512b84ce17d2828c4130832105c20d8db91b5236f40c0804d20a144a60af872d215e427438f86f102060654209848f098a13cc6dc9127830213a2892c0f7208e345a87bd0f706013ffe0558d3b1ffe362a891c34d0735448637b91010e19447e00c81ce8e1b09bc0fc410182021c340fd50cda19a1a8287bc2670d7943ae1a18388a1af10ac1cd50cd846e42ce2018078a157175c11d423d8ec61a2a11cc23d0d3a08e284bc5c90ef51e063c08448a123175435050818d76099c184505184ce0272823c17d01e540fe01180dea05b4184262849487ff0ffc03c50298bae08fa0d6c02f035a406e03290d703f13ffe19082a086a71a2c3b1831286a30d4c1a886389fd7099c35883089fc31b1c80d4f738dca1a9a7abc12910092046403880d8f6a13da405c77f100d202622f836508d91d460fd90af0ea120160578708867f05b419f4003849a000a401c05121551ffe34190b28e13093438443058d060c123fec64120511fd601d903e81cf058407347e18d0e42423ebc03b039d1f5634190968fa71a0c840449d8d0a127224cc6850931125634284948a7b18f429e453f8c7a14fa080c053020101a6028806883f301540fc410380a6040a1c4c047071101960288064870f011c1c3438b808e0e2a082c0530209077e02281de81d7010c07543c980ae0f22033c05100cd01ae028806a8f97110c7f044738c7e11ca238c63f08e111be31f846e83f701540fd43cb80ae0f2a353c6830d4d0ac634382b089371a1424d44978d0a125a15bc687056d0ad634382b485671a1c15946678c76199a236c63f08d91aa634186a88d5b1a0c35645418c7a150229cc63d0a7114ee31e853a8f7f1fd43e547958fea1e5239fc7f50e7d1c8e3fa87228f6f1fd43df477b900a200a3b2c8050ef51cce40287328ddf1ff437747638eca1d8a3a7c7650e9d1c9e3b287268e331d9438c47078eca1c1a3dac7b70f691e8e3db87a28f2f1edc3cb478d8f6e1e323bfc7b70efd1c5e3db87168f9b1f843e6477d8fc21df23b8c7e10ee11f063f087c08db3204436c47c790221f1a3abc7570fad1eae3ab87aa8f071d5c3c147a98f521f5238fc7d30e3d1b563ff86d48ecf1ffc3b3468b901a1a2a403c80b0d15200e401868a8fd7202434547e5900e1a2a311c7eb0c451b663f2862280131b6400446d78dae002236ac6d500110bb61578169049a0bb2076c15f01d9078602581e09d231a1487546ab8d061aaa704c05d20a13756320904687bb017c1ee407980b201e20f2c04b03c9078e02581e284170174105472f80ba3ffa33dc6410cf50e56026839480ef016403b407580b201d203dc05900f503be02480ee8cfb190433e467f8c8219fa387c05b1fd5047602d811c8237016c08d4397809a0e5a1ccc04d073113361aa902c83d3012c0f441538d921a82078c267218102ae6cc84cd015603c477d8f571ee638ac0298169049e0abc0d781fb0e5e1ea438781531c123a42078ce871a52358c6b98249009206bc6ea80f09e3333ec0948ce0815713348668efb1eae3dcc0298169055e093c0d781fb0e5e1ea438780ab1d233c6407690cf1d2103b602980af024a0402055c04902e203b400780ab21ed43368668d72a20f14cc01450dd87fe114a39bc7e10e6d433626690dd1ac634a40249107219a33ea883c249035e02bc3849103824a)) (q (ReplayFast.packedGroup 6 0x16402d8edb1be204ac73d49098ba224228cec4c7092d466e36f87ea9b6f36dc3f25199a20611b28cbc63b0cc21fc43de877b0c2e14ea73ece7d025637ca6e9c125024e374a8cac03900f1464e3469191838e072431c518f80f20b5c03b47738ee60f2a8c6c057083e1bba793cfbf09ea3c9a8c5c179057e046a8c4c64d0d51461e0b9809c87ef12ec1fb86a0a30b05d404e518388720e628c0c25504f145fe2158452a2fb095411081bb041545ee0b98259064a0c028bcc5c92291203e40787eea2ef117c24b4ffb8b1a15047fd8660a2eb458c04e805b059145ce3258660a2e309c4808516f8c1245b636f87f6a2d7431c24b51698b8a17541ee429f854219fa14bc2970c2a0a7a8b3c56d03c545963da8806a2c7017412f809ca2c317542df515f818e1d0a074c04301d1457636486bca2b705dc8acc0c101dd0e562188394a2af05e415f825f060145561198078a2a70b9c7f48ff120e5454625f807302b5453e2cd85911625452e8a58340a29b3fbc353514ba25614a28a4c52d0a75451e2aa91458f8e1eea8a1c52d0db14506355913f89f644f63da881881c31b3c35040db81c2003c06d51338b92200288bc2df22231a2c3a782b4a217080c6f6510784be0c221cac35507290df62eb86a086eb0dd4009837ca20b1fac36f860ca2071e3440350fd898e13ea869c6830ef543163ac87bd0a72187423650bf86d60fba24ec4cf093942f622e90af8eb211b281dc361209d40b616f82b4a04f172c3f2472d8b961cb27abc6d10a3d3c96101903c9b7336e42374f19833e0cea631c4b718c53b0e3d784f69b7b17f43534499898e12626dcc78d0ff241c26dbc78908dd0ade31082b69b6b19148384d9984be0c1a6c5c2730c190fb622185cb07d935ce237846d019a0d840ad8411030a358e21e85009a9f0b3c3504d3ba1a60c4a694c19b01393386138821a98c70f542554c6185b60c4a62fc2030b7d20163d1849a8f431a2c30890708eeb080c16147698efa1e82396c05700a21cb23a9c63d0fd508760e6821c8ea34344838472d88860fb2395c05300a21ca60c781308e3b1fcc838470f88be126a384c25f057e42fa37fc0590139149e34e869f080d148625b84b0869b0d341d68392898b00e403b43598076075219fc6e90ed10cb60ba911485e314bc2de42ef897a056a126ce5f0a9e39420c8c05b09be136c04e80170239057e2ec840e82bb129438741478a4e1a44290410184b209e2075c0650e3a0652034c0a300620fa403440b98236047c06484aa8007000c6b9407f84f2026c229406b806a0372015c17500d5001628e86a0800734a407580031ac60014015815f0202362c03f824b035e34ec04f819119c200d404081471a2e42f405c8d99055e07ec396875305de1a8c0778097013205fc6dc86a5225236f20a3c14702b9040612581af0201057e075800302be34ea075cd8b1a5203ac87e802b1ac606bc07584c50246411c40240eb800601fc6b1802b065e345c89980b1035e3664075870902ea44420afc0a71b6903ae12581af1b3236e4157829303f6041c395872d0dfe1d4c07584cf05e103d629a9106816f10b4277406b84b60272001cd63049606bc002802b016e34a469d81011b1634a40ae80f5049601ac0af81af008a0abc126814703f6345c39680b90ea60bb41968ce1024e442c001432d849602e4176804908260164040809d02fe36e42138dbd22521a8c88242ed812e03ba07acd8b1b6a03d40aed1351b3101ae01a803b19c201ac6a740f582be06bc022824d083236e40a380f51a2d051e0d7824b055e07ec396875301620a4c384818905d9040669d815f19f6317c07b8101100901ae093806a816f358c12581af005602dc1968d2918c20d640a3824b035e011402a815d02e605c40ba8d991a2e36e415780b105260cfc083432d835e34a43948123100a0c940b9832d034d1ca66c5832f03520cb628d8db6816f00ac6b1824b035e011405b8d2918c236d41968359028f06840d381230286051c0a28ce100d6353c6c582ab0d9a1a84117827e86b30c946cc82af0ea23b0a05bc02b1ac6362c694832f1b6a092c0d7804500aa0cb40d081a70246201412c90471a2e059c6db850d1b72106405b432d82ba05cc0ba8d99065a36e219ac35906ae18e2196c419049b015412682af0ee900160028d7282d30cd419686a0800b34a401581690009020611990b2800b318c6b180050102433c3944c639ac606bc00280810056318c402cd99100a33ea631cc5f0246362c2628729835e366468b82af0e5243140fd4c5fa20633ea4f2c45f092900160028d728e17143c0d346f186521a82262c171065e0682118c6e30535084e2ea85c283f341fc1884005805605a400241058bda1af2080cd171b1642f40828cfb055a02bc0804169a26a362a05bc0b70de104160be8259063e0c0205bc277215e08340fc40059a52358c12581af00aa0114015816904623c942628c5f18c6366469d82af0e12000c00281fb016e084c0ca872d215e42743788801205a0412262c1271a7508c60d782311b323d5c3858cfb21fa345a200c25b04f108c6030824b035e048c6cc8f19055e07ec395872d0dfe1d4c3948ec3204e345a0b4cd63049606bc02a8045005605a41188f251b32338469d82af0e16016400281fb1a2e065439690af009213cc84e86f1020a) (ReplayFast.packedGroup 6 0x1454257889a8007220436888c72352000c4388021001a21ec43c867f090221ac411886706f203941b48ec080072204368889f118e46a4381848f01fe000c41dc87b0cfd000e02d80591be2018c00e800d0902036473d85150a3614340018f029073017c02c8021001a20ea001c00d00be008402e805b1336000c1bc894910720394422470391021b4444f88c700be017402d800310f619fc24091a900b2008400683790e0612ec25a851312e6253442080e510a51c0e4cd870290f7023c046805f00ba18b432d865912111c0e8d48059003a003406c870312e6258c4a6884100c603440728dcc8e0746a4046808b00be016c6e884af061614346a5462381a2423a2acc491118e22b43818881114a21ec740805900b6255c03186230ab2264a311c9a512ae023404580590042003425a8dd112da0dec18589ab06d60b9c721455981fe37c2248c7030922229445682830d0e25b431f85590c46173402f805d0baa170c295852f200219544d4484985b61afa311c05f00b6116c22f852113251566047845511021c0c248899d12ae25b4010800d088626941bd836b1f31124636786230922156416a86410d0e225c4bc895f114218fc02c805b109246b422f818512e612e40ab48a18b8e401c45948498c7e016402d91ad100e06143c68151019a11ba2acc62311021562248c62311021304248898f0ab112463118881092215664b488968923212425f869b11021b3c311889f115a017c02e805b0b82170c00189510cfa156444b88b30921212616a86cf0c4625442608641115a1a842e3884911421af42f3849092ff1104303449185061a1c4b9898312fe124432a89658a5a18f480048a18d9e2204046808b1141254632c897312f2131c4c548a1861609e419c4849913e017c02e805b0005211602c805b10a625342498d068c472204367889f115a46a402f805900ba016c31188490982263c45088450cb2039433e867f090a0eec1dc800310a625944a8498f80be016c25c84ae90a7214c6f183e11bbd25464a884c31299214e1f183e51d95212631188810d9e227c45691a9011e022c42986590cfa19fc4c784e900b238fc2bd805f00ba016c001888f1092259625f896490931a1c413883910920f940e69030931f0b5402c801d001a016c25c8f3690a722048d4808f011a022c18584ef00ba016c7818f9305ce0abc42980e51d752286450898f0992265a450c4c3099e2682422c84109862112447c0e51d8d188e440862312d2223a44fc08d003e427a447c08f011613a402d889f10aa226c07f84c31e05188e36786871102017c02d91af0cfa19fc31184af098225944b4889f1126223c31f88a1088620424b4c01d001a007c0e980d910b63a94745496580be01644b283bb077210224b2c08f00be0164010800d08ae20ee1bc84088c4722b432b82830d0e1a6c25b883b12ca254431f845d0c4520ee25b88ad0d0e20ec42a8893111e18fc45088070f1a423c068882690771a6c8d786570506017c02e883b0c66170a41dc05b00be12cc26084b711661a1c8d8886b107618f44b4483ba35a062c41d51b1896e22cc320801d003e18fc22e90010a560a3431c51af811e022c02f805b0c5e196427784b2a35b459427d4e818976266a6e9c6871d01266e02f8059004200342ea8dd28c47017c02e85c3133614ac1b58623234b1e342364f3d80b20074006805b1e6f03740ac4edf8f1a188a758c4bf081922ce2e988b29d031dec3f88fe8921317d42e2488589d21b0a381c7030c761a1c442864b20e21fc42e6877a9203176c35448858c7624243bd87f120e219244804703910a224c141864b0d0e1c0a6ebc4b51ba11c0e31d805f00ba41c43f8877b0b8e22844478dd70e061f9a6ebc05f00b6116c22f85211135374e207840d08a20de2450c5cf1141352e6a58dd3055e375a73cc05900ba3a1411c48c785aa016402d88c69c07174449447a98f521bda6f4c63b05ce0c126ebc05900b6375c6e94dd180be016c26d84ae9a97017473c8d4b024e04a47404d4b9cf2016402e8dd1024a380a4aac63b0ea1231e25e819f02ad22ce2e88954910346a4046800d003e427c4638edf065e0c8445688b31bd2073c4408d4b1d4b07344704d4b80ba352a6f4c00d003e07547524d4b9bd23ac41578d4a9d633cf475882931e6d233622f846e918f216c46688ac90b7216c41580d1118d2336463885b1166007400680d72352469446651ab83163a22737ce6d1b9a049c73748cd9056016c46a88cd01fe039473650698cae41a28d2c01d001a035c046808b00be016c8d584af0962130422d91a509b60c2c8d6885305ce33d28d6cee11199469600e800d01ae022c0d191a5108a3b844bc51ab803a003406b808b096a068c46e91a59056062c6754ee18cae0394068847d20ae11ba76fc059003a003402d80dd02a137a602c805d00b637a476f820f1dc13a9616a805900ba016c11c8241065e1a6c0ab4dd7a34a0a4c7368ea50256375a8d4c08b003a03ba8d3c5590c71469602c805b1dae39dc0958deaa3471fac36f8606a3430b4c02c800d00ba007c8cfc1d504811f7e3ef87eaa0b71fac3e085389cf3016402e805b1bda3b640958e789d0b003400f81d49cfb1fac36f860a9c0f1a1c3bd4dd380b2016c73e8dd31d0a04a47034edda0b6205273ece7d1db93b6e2e588069cf7))) (q (q (ReplayFast.packedGroup 6 0x264c69a48f7812208bc0d38c9b012609f447b8d30993708bc42380930096005c00580f701ba340c67781ef04fa33c2642c091045e211c0d382111936266c6a080e51909350602680491a3e0e8c68a4c9b809a350c1d18d38933b19646ea49818036002c1bc4847845e211a4b5c2d11935211e4198093108e09f42c882731b0108be117882892c70de46c34903809a33e41cf8cf6845f08bc48188fd090a1684721490391fa08bc33c804b1ab920be2e491ac845f1b3c108843d009a258c1df8361105e08bc02580170016037402480191ad633bc68680f71a5e0cbc6ad81f103aa3512117c9630d9e0134108843d077e0d844178641120607bc0f680170016037400c822f03aa33b2117c96b0016006407b88a5045e07546a3422f812a02440058019065e350469684ef09d2073c25c822e92d7005c00580dd012a0244024801919ce34746878d0b114a13a4194832f039e12e486449038092347c481804b1ad5240e00b800b01ba00640ea8d031aae03dc0f58d43065e3602417c67d0c86196c118882f1206242c2a48fb09217242c4b5898108ba03944ce4e6f8b3a36c24b1c48511fb024c025800b003237146b388fd12c6012c6b380491a36002c00c81d51aa607ac6bf831f1b360a4c454496383aa354c0f589629cdb09cc18c48f784e623da721c8a9121f077447142118422243c4cbc0930016006413e81d5132e378e6a981eb1afd265e0258d66932742042bb496384fa35fa487c2110096243c6b34231812a0244118490f921e264c10880950122002c00c8dbf09de258c6bf81eb03aa354a4c9c2111b8920b64c9882c92db02440c981a71a81243e1088fab11fb025404888fd0d8e13ba47ec095012219fc118c65909dd084604a8091046213bc108488f9a6633cc024884b81ee344241fcd1901ee33f227fc01700160372108c21109fe19e44cb44ff92da084627f809104620254277884b009223f441f82111216223c4c0483f8462024404a84ef0092347433882310122025427784ff109623f441f80e51191240e0258d6891fb0254049804d0096150c2fa885190a23db47b285451edd21464288fcd0a8e3f3a428c5490a9e3f72425c67907763e9a27fc231012a024c04884ff1096150c47e83bb0bea13bc42885dd1fa923f627f823101220254277867912d9212e27f867904620254048884b0b42115c2778fa6907f0134025890311fa243c485864f0aee13dc2ed914d0f590846026804b0cb60842417c04d1f3913fe11880950122210c4288de3105a390c36781070c6220f427784ff05b620343e944ff908602447c982e7105e0b34162833b01fa06140d184ff02261ebc41f879d1d21390e416823110a20254049809110660c2417284ef1f2538fe40690729c0717743534de3846221444218671105a19446f1880d0d4d378e026804b0bb615dc2ee884a901b203440c4ddf85ca1f4c6e8c3110ec6206a6e6c1eb1b01352e16b9150993712e40898154990b240c0c988f692e725cc82a499b92ea064c4994997801600644b481d5132d264e0ee884a8463264c33c823089f3024c13e423193360a844b184f911b21b1c0c2823113570bdc4d4c2cd067908c60c286c71052062c45488c9118622bc42b80e50506195c22e82d520aa0cf43cc82db04612696452882892c71b1c32c80950122258c18f84e90d8113e646188d909f21ec43ca88a9105241ac46449a189721a824cec47d20ae11b24cdc983132f37046a8804b03da35924c9c6591baa12141dd8d8c845f08bc81c498b809a36224c1c00b003207524bcc8711d8525ce3c887ac92db3e9c4b4c09508ad258e3678641012a024c13c845505a61764836495f8d32467a4abc5b90b7615ba4a8d07f0625253606380bd02a9252629785c487f30fe4496c34f07b924ae252874292531b8484f492585a2401a491c13500e9247e1ae8638923700f41bd491585ae055c17780bb0e8523d6694887a916703f415948ad9396288c0688aea914b215c06888c28fd31fc43de85388f371a1414180ff0fd104c63cd813091430b34350489f8cba1af244dc6470cc1225e368903691270f0486b83c49113169c33d487b897a149243cc17322c521c62e4858f10d70da4862446b8c3a11ac29f48678fb61832430c15702aa00d403c485587aa103a429c77f0f852116348868f079e1032420c4c70929202e40587ca90770b5c2ec8073047d20c6007911a904f0b94189482380be0174892470384d218222acc7b70fb912460ee8f6083a7196c083c6cf0cf9007600182d300b2017474290248007000c00e892d110223d432591a903a60b6c838864b0c762224701805d00b61fc43f7873b0ef61a1430d8c9b18f6321414c824b035e059c058810683a7000c44088f5111246a4046801f04de427c13c8ebd1eaa0a4c7bc401d800623d444086cf113e007443d867d092224ac4948889011a003400f827903a609bc0e681dd1e7112464928889011e0234006801f0b42245413c84571252074c13781cd088e3d0206cc79108f9007647a91a900be016400e800d00b6231c430891f0922246c06c883108ba03440728ee11cda39c473784c109261454257892289232204367883a800722048d488ad09221b4446385590006225c41d885500be016400e800d00b60364449882708ba03440728ee11cda39c473784c10926) (ReplayFast.packedGroup 6 0x1c024804b1a1a3154182809301ae342c0f580a31a1d06ae1ce81b30de102861ce801b000e260448540078356028400283050036091c07b8231073a19e4003843d0a9a0a441d08d36848f028400d839d0696091c245434b83560284182801b0696213433c8007107a142423b8da5074237221a5c0a1073a197c244434988be11b2148cdc10a9a350a123c53d0421083e3538ff120e1065e8b2850081d3129c08e40a58a26146435040a18036083c05083811079028610780050692207469f804b1ace0c1400d839d01420a4c6cd80a500360e746df839f088e368c4218291069614a2052c1610096359c0568095008244d46bf8247014a0224074871f08ee371422b8093012213cc0cb8195061a048c0928309032234aa050c81d02c2012c6b380ad073a024c02080e70dfa0ea438080a7013e02946df8ce51afe092c6d18343006602846ba822304f10ea60258d67048e093c6bf83fd1b350d2600d83491b7e0e7c0d58da28693083c00d839d012a0d2422b438b8f6a1d821a4c50f0a7a3712107c01b000a0e7404880f71a7e06ac6d1839f1b7e083c0d3850f1b8a11dc464420f841e25a2182cd8f035600140668305111e006c1ce8d87073e15346c64305873a0c146c6882d00350c161ce809508ae0124688801b107a363c23b85091b21092e04a90dc84630e74244420f833e26920a4c1490d4106c62e4868a835f11743248661215e1fc20b5c4b708190516374806481bf024400b800b027e08c403a40d78016447a051c47904ed028602a81af0da9006e0268dad009a006c6c4839d091219e44c080a08037006c0268e6e8037013400d8dad0af6013421e8d89073a0ea43b887f70cce013433c8519012a114c25d80491a2a012c6b08c5d121a0a4c6cb91351af2028c2a886a08147024c048831b06020c1416788a280370e7404a8457009a36246d6839d0036002c051867906f20282051c04d036236b2002c39d012a001422b81ab009a028c05acd891b0e0e7c6c640a3835602d4050c04d00cf001c6ce8dab074a36c2003c9031b4e0e7c6e0400583560d240038093009a0124020814500ce037c37b80d70142367469c8d1519f2146c002816b1b56447420c8cdf0062028c1f490171af2091c4018601041e36cc2d88d7081430e7402480a11a2634dc23b851b12061bcc2d58da68143028428d84ff19d502861a1839f084613cc04a8093008220844858d3d02d611dc88e8ce3202e35f4050876d0f560e2c26b85430a9e1a8c2fa8dc28143014412380a10df1037e03381ab069201346c48d871a660e7c28d8d8c80cf051427981ab0692001c1ce804d02ca24cc62d8cf31b12361c211839f06863634289896d00ce33744b1814d01bd019e37680950082005c028809f00621be4127824b08a636146b783df00ce048c093918b1a4525b60268d890092344423b8423012a024c3b687ab0716135c2a1854f0d4617d46ca4933809a24cc27f8cf892c714644b186a08aa302542a84963812a24f620184529267001c1a481ab073a012427f8cf719ce0e8423b8d030de616aa06bc0170016144c25e80d71041242e0248d13073e3462481c3a3126520864818cfc8def005c00580dd18a11bce33c8da712b60da44bd46f1873a012468983a1225a347a0a2c04b09fe33ba002c145000915462ea84528a9b146c4b4453d88ee20f227cc04902ca05ac684447986621bc205ac3490cf202d21fec31f09f10fe62ee82e523110d2e04980910da21b24184434989fe33fa0d9c0950365037e00b800b01bd0c16138893c852b203c8654145802e002c0a280d68523006c00584bb06ed08c6167811a83bf196433d41d98bce1afa0d9c3fd08a5001e27f800683630e7424140b5873a16aa003c007009a02d474d890303570e744c040b5809a001c74f80b30a123a72059c39d12d1001e680890b073a001c108848b19fd001e0258cef0092339c67980950082258c675816119fe142467e89030462105c1d1839f014e19e4003838308ea11e405981ab016a014402b805319aa33ec67484a707f106ae0258cef0126093c1238cf521ea33c205ac16101121bdc38f81d9016902ce67f8cf30cf2314c0258cef189e06ac0d980b30f761fbc29e8661134502d60b081df01ca0aa41868196816706cc0d886d8800f314c0258cef0092339c6278041104226141488295049e0a4c37990b70ed6001c05980b5071615442a6896c852b341462783048523153c12886f30ed60e2c003834b069242dc14a829112db198436c87ee92c7143467f430599ea0c1435d8986921713cc485493387423682485c211088e0e7404a8457091636fa47ecdcd1ad515de29685388ae715dc316857291ef1914353483387aa16f2117c5d900e61042115c22b19d633540938ce8845708ac66d81291a4108ae095812519b1084610888fd045619e4117898b073a20b600d800b073e258a117c8fd045e08ac47b88370cf2024c02585a1106609f441682731ea923de47e822b0cf208bc04880170016069c423c0dd111d08c60268d03074633e2115c091045e211c0d380950126012c0248017001608c468f8d1d1a1a13a406e8ce703de07b44528d0f1a1612e413b822b21aa056a118cc85012208bc42381a7042210f4026804b11ee03944a1893312ea266c1df896d1a8634bc69c83610462152414982951216)) (q (ReplayFast.packedGroup 6 0x46c62648cde8fc71ed43f151af888632828d4c4c1234b0b6c698519f85b6430a8cec03902b1466623184c320a9463e88e91078592441c16244698046009c234518b8f8e1f628bcc26d0c11297e137827314bd377e1368ddea2d3110c8255167887a130427b51658bb61af236bd09d0dad412e8259070a007400c8bb515988be467236ec2710db902be32880aea2a709b41884fd988ba3a6a41bc005106d005602d801522593cc67e88f3109ea3f628a8d11d058545363229036a293110c2238ac2a28f10cc21a8e7aa287192c3248a8aa283450458384c315f9450626484c715e544d60b98154914b18ec452512d858a0b1c02e911ca24b016c02e82c6a23f13d47c3511d85120a2c0144dcd9b9a435288dc2f706751e863fd87a0a1eb1b1c14f50dd84c21afa86bc68f0d7d1bee16181958b6e18e206ac0d50df6065286ac6cb05ee1b02854c04321514326264880d11ed42de8b790caa15f03f424d4d6f88c635ba84ac2db0d85424e3428f38a103176c304507f899213da836c4c921253af63ca879e9cf71b1c73d4915859a24543658ebca0d7173c403506588c6125260fc4c7183d415e17286aaa08314c431c4c29899e131c6144dd58c8a375281bc6470c9230c2331c63b0cc5409631a82c2a02f4124838472980c61ca2803c4cd0ae53ff617290108dbb1b743304fdda096432a608c46318213f563e083fc9f9b17443bd4fa7a34a1f0a611c45d18453e7631f877a9edf173c1b58e9a9ecb18fc8014f41807e0de279cc45f1d353cde1b590c4984b133c6124ee183b615d2765c4c318593b0e06889d09d7b0bdc29e4ebb89921a9a752c11705fe12b431786c09d4314b43238ffc99371ed43cb878d0c9e11742648c9a9d3f1d8c8714e9d895218e274dc63f233139be16881131cdd3a2e072878f0e0e03e2744c18f0312272273dc6590d79214e1f788530a7d370e3238dc28de312e416886f0923f0d6c48f4e71859a0382737c4ad0c521a82721c03700ed38d60c783529c0709a411d4dd58c922eca08cc467023212b26e6c6310e41370e2bf8660800f173c0034db9a20611ca6d9c4c9235914f629e86c09b2f118c8004d7fa05e14ea6bec071047d35e67318e350c0a39aa6b9c42908ad35c632d85789adf133c24a4d6b898646b26b0c099061135062e48006983f132460f471d8c8a1c7269dc2d301c134d616e897a9a631b1c4864945800a2512695c25f1a4705e4183438b87160c62690c79d1d8533e62e48cf89a3b009400980dc9a33190436686a09a2f194417286a89a2b12fc3f887f90eb21ed46b94d0f8d92227a684c6cb0d79341e3c687c299f719742bc489b8b0a226a48ac2f7122933e62c688a499ef1fc43334ce98a5a15f42e4905a99cf1f6c3034ce38cf234ca66fc64d1c0533763b6860919b707ac2aa4cd98cb615ba66bcaaf05ca2a12651c0e51a35326e236847b073e13da613c4cf184d321600981d498bb1894350499388ba264a48ac6cb1229038632080e0847b08f418a480f901e41c262ac4c905be063c8a04c5386d24112628c5790ae216841c94c4f88a2120428f49a38ca6450a4cdc5a10ae1264e3248db8930f00fc208498186e610424bdcd3b1fd125d631d863f15dd25b62ee918892d31a0c3bd87f1219522ee00288ba92c71a0c322895492bf095413e49418fe21982432c00510c924ce00289409257064c4d649158b721b0a486c6590d81242e86f86a892073a2475084f51d4522968688666914713240d9488f8c921d4242ac6450c962a5a426c2a31945065e0c78196908712f448a483d8ca2454a41cc03f06f5028e2be80a2800f15fc003482d8d2a257a248c58b092120862168454832305ec0c840b38bae02ca40ec4bb1071200e25b88548fd309648c3477188ba3b8224ec46309391bce25c86f28387070c0f240eb82f603aa074c17b01d108be25f822e8edb15f48bc473584ca459a397c2e50fa5039e02180e68e430b34820423182f608c20efc6c703bd05760bd815c8e3f1b1c83246f784ba1cba379c113095d1bc608984ad0c6e0b22376c43b0dd3098404e46d5888613da2a8c6830d0a26522a6c6850fd514f631882c28a1f1fcc33044f9833e21ea26bcff90435086610c85d704de21fa245c77f0fc508662e385d70baa086443f88df117e1cd40e685910f6e122c2a042198b8e014402a821889170dac46242198bae21fc46f81cd0431106617b86be87fb160c0e685d122910f2612b81e68753008c00781d4837306e40f243818b9214e21a5d1690b7d0d0e306916d0ccd0c1636486c08523163c2c385991891092e2cd858917ed091e2ce859b17e508c6064892a8367191484a86a683570324254874282fb05e48ac40eb8866129c27640df8baa14cc1e985bc81af05f418440b3840608ea057c5dd0d52205439f87bf0532187c2aa40a38a5a45e42ee9146814300e403a402d8b9e14e2003c6470a5a1fa43304005800a001c0248d1a803712fc0ad4005800e01240028305073a02cc68c912d1a81001605085090a3601240038305003600141ce8c551a12347427c81ab014a028c0168cd68147108c024800b0496463c06f8d1307be0fd468383431a2e02bc092849307921c84081402d8092001c0508c5500360c140d580a50a36142468e84f91a12144c2798005005a027c09580a3041a0b5c45280ea8147) (ReplayFast.packedGroup 6 0x23a433c88c3208a45fc280527781ba48da477c52f18bd025604a88ef0cbe121a477c8c911b223a447784c9042149d63278edd0d5502564778095012213bc46488d909923712405c5cb101549ce31b82c4a4e3075413e8b2081b303649385075a0e21fec3b18e6c90af41d442b40d99192236406c8091034e20a432f82a51abd47d60898f6b85a20b126afc049116a47d44544c59878e16f2471c3d50a41155e07f8e908aab0a9c19d428f922a12aa06cc8c9051e036493884c10d96190c83887f70fde1f3439d85571ed622a432e88e30c860a7414b861f05b61b0c2ed858b0aa9155e321865d11c622a4260847703ba41c43f7873b0fee1f342ab82db05ee22bc36cc2830531155e36586c30bb6162c2ab428fa4e22324321828f1fda1fbc46187910a97117423d428fa4e203647b588a90cba238c464863b0c86012c83887ef0e761e44939847d18b235a435a86b91ada357c2a5828f0db149ce310847505393dae454865d121d036646c88c911de1324938865f01b2236446488ef0992012c04a809109de121c7b540d98c8622a406c845d11850366407829301b23fb2938c8d911d223241088659099223ba817d02f0059489e07b8d4281f7029c07d4cdd85060b7414c4775859e1dd23dfc52d0b92204c40a88170f7a1efc36f8cdca04b317c101902498bf175c62f517f86c210f41df4c4f8976313a051c64d0145446e365911a82bf01cc0af4fa589723e9227cc6d109f102ce16780b2900717544014b93876245fa486c6c7121920be25c92268e031a0c5c9440b8c7a20ba021c0430e011026205869b08113f3631e8fcc9b7318fc6dc526f84ea027292fc6c9096a497a936c5c70fc9467e8cf871e921b196435e82671219410e8218b6aa4d71be43ab85e4a4d319742f986bea2db45b483852678c7e41f2932c03d06ed498e2708524a4471afc13090dd058e031c08e431584e20c52833c585244504be22f80d108de419c097526185f60be404e525f89b6149288dc2cd223549760c784faa4b7131c3e95259a47e09e27a9c05900be103a00ac2d1011602341848014904f1d8c413456b8ad618e2177c2d5033e0bba4e9c2df13a53d460c083069e9b3d347a88f52a4af36640b9817902ad49560b78742a4a7056c0ab80bb21b149460b98150a49f00a4087912c9a671324408484b9a66212c6794b938d0a1a1c5c9524d839e2c82925c05b00ba0b22924c69302b548e602f9238a48f0604162524585be0aca7a8c6a51ea1490e05b84aea44f0444913524189de12ba91fc25504b616fa88fc25504153c7688f8f1ca47b025c13b523b82f21d0a91cc34f005125a631d8968a46f33fc68d80f71a7d0d6e1ad83dc82e3098c0f140cb821205540b880ca9f6b0b7c1894c239e5e3ed41878f88982b30446118c14a46b0434256514d88ee2f7258ec2df16392c865908d488ea318ec8a6875087ff00e41ff4b21964235da7f8c6451fe1083e322820ea4670444258507385be41cc86f82b4964307ac6ae4a0780e63ac2485c2df12160ad2501c2df05ca2c824ffc2df0561279e16e89e693fb27f450184cf13fd280650384c314010d46146835096d700f406e4b2f96d60b9c597523189720434258522f897a346205fc0bd017e18e2916c2a10cf948163229204a44348846bb415f897e057a915c4b9095548a633c8f98a44b1104912522788ce12b2912c5cb2209488e2e58662a06f19848659036a44307bc6ae521f95060b9c54c521d8b96255290dc44708862f028f7c2e523dd44c61799130a433175c25e8896a42f096c35f4faf886e0f0a3eac58d05ca1f527d2c11309613dee7bd8fa50c023eba90ac51f0a52137c694521384b20c22908c2e5062147f61b591fca41f1f042a0520d839a292a905c6791e9d46ce8d98800a413114424452078c9e1e1c35352058c9e19445aa52038cb61b3424092018b4219ea8b5c64f099e118c8b586a68dcb0b94372896ca3ff0b4417f810b058947f61b48bc89d9f0dac8fe4ec19d8219e476751fd86d22f02608c45f1821437617e90dd058547ee226809c911f18ec44751f989821b0a8fbc64f01ca1cbc3c3c78708f9203e322880e8e3b1aac38e881481b303643f75165898245928fac19301ca3aaa5a8c6490c962d428f9c7330eb547c613781f4a3df131c8ac90c70fa51b762c686dc99f318f467c4ebd88c63af25e1c36b17853af675e849697870da45e14fdf8f8a1c9c7ef51ed8f8a1ef43b187db062246ec30451eb8c9e118c267916b20e547a607b847ca3af1b1c48691d709d1479e3db876ca3cb03f40aa513fa27e41ca8f1c36917fd478613985910c11477e3278651151527f626384c913f947768e38310a3b71564306508184e245c43bd82db0fb6420438f4979888e25e218bd1c7062d339e4388ce6a3b307742aa51d78d8e1c7c21d890c815300440544ebd9d7a11f28eac43309d1474e225809ca1eb196487a51d1866a0e6a8e7cd070a81473622083eaa39705540358156a39300fc0e74ff1a0e23fc435451c78dbe1d7a13dc455013609ea8e2c5db098239ea442c6cb1109470e06290f8a37b09c48de51c192e613da8dfc65d0d7d46f673e90112377176c16d871ea3733af47f1516da2da18328dbc0f709f53a7e74f868aa36b09bc30443438886166c13783428fbf09c43ef4e7d84e239f28d9d061092d)))) (q (q (q (ReplayFast.packedGroup 6 0x2d946d652f98bb2114a97bc5c90afa14b430385590a71454e17291528e07175c956823b0bb61c0a97ac45d06d611b2979c18109dd4bc62eb82030b854bbe1ea8212a30f1a14801c63f2005281e2ec8a0693c7099c8c349e181b6212a4e9c9d313c20b9417389e2a5db0b5419e52498d224922928c17924a14bae2fa84350b854ba602c82d125d146061119180a5d301bc92752e7879e4b962ea82f0a1d71dac87546f988a61be422b918d8bb2225a110c255044143ae20b839f21d51be622984bb08ad15ae0b2918c87970d1c1e586f88ad315a42b541958d6e0652971c6bd0c5a16f2860c25b21814b861cf9050a34f14bc2dc85708443088413c4b9985720b5c7044b6f8abe469a5b2cda3073e36fa59acb3517320b745b24b2996c22ee416e8b9693d727ac59982e716dd27ae17282df164d279e59a82e505be2ca24f0c9d313ce27aa4e9c9d313c14b7e7f48b609d870b3c76152dd936e283c0688a4aa46b12e491a4735897e101a056c4390e6a15b4013839a808702b402152db802201da426c6411099490621c839aa44319041558c5aa07b364c6ae81ed1a913b0e81e81790585356e1ad83dd208218e24ead2211b25274e4e989d49a8f3b0c5144d4583da3562697cd2d176707b46974b2585be0b9459244ed89da490404e4bb1818e046a47ec8fd1ab635146ad8d46963b0b9458e4b8d969e2e2416e8bb096af2e345ab82dd1765356e47e81f103da356a6a2c1ef1a894b662e7877aa5af064c1c584faa5ab0b5406d51c986f2009c8e452d385be4042968c4430a010b2e02f805d00b60b1c165869f0c6e12c282fcfe920be3f92967c4bd02a54906047808b00be016c9205103a11e18fc88152cd859a492a965c5d7104540362ec900ca2e3418c24d494980be01744a451298b9a45c2700d1290b8104a60948e00a5930234045800306011dde17387fe87971ddc1e54909811e023402f805d12114b1e02e805b258b0b3416352978cba14bc94b5041804e00941464eaf8cba4102756cead1d5e3aaa75cc02508ca148475c84aaa5870b3c1118259059205e404e43cd8bb209d493791fb079a4082960c203059e4afe03b8240a57b099c2df482d905a2bba95dc4c118c54ae61e785bca56f16342c28b10905b0dac57046998c561a6400f805d001a0164925882d00053fee58981cd14ad1c3658481cd14a1122e01f870d06f110762e48ffa87e3122c1f843f587ea107295ac19f0a451b6e36d8538a5671724958c52d20b5306e2e485cb1801282660c857d183528062c2858d182d27f64fe8a0114114abe328868305ce3fca956c5d7255714bc2df51d98caa4762954cf611d920a4c7ca52a78a5e4a962f385be9c070b747f2831103ee380a951c2dd20231a1c80852a185ee0ce2424c3110bb6212294fcfbd245348a47dd4941a18a250294ed2950af14a6e2ed91a2a533176c30352978bce15ba94ac26312514a4e34287e4805710ec01552918bce39ea8edd1db0a814a3e1ea86f2a51b10ec21982f0a48f05ec923528b8cba179c2b846d983ba1b6247ec8fd1aad4a2616882c9250f0a2c06e52858d361a740ab5283804e007c00c801105a24542895ce7b22561c7a3c3c4c711ed058622e864f0d5613243c340d5815a058406a5281896a12f408e527f806e01e282cd04508ba4162826c2e705060ac274ece9d059103a62eb8203058e0b0c31a80c701d2170a6f5c63f13852eee2be85dd0c9a41325b8c05d04c24302095c12b024a37aa59acbbb16e20b9c59a4f5582c6029c37c4cdd8caa077466e47459fca0b743a24f3b9e763d2c7bf81eb1ec13cee79d81f103da3d5279dcf3f03de3cea73fc6cb24c21b0273bc3670059373e6e78e77024e39fa624c59b189149f60e68b12a4f72a440e68a40989316442c48c48840b17ac10285bea4f30b540ab51a5a322082a8cbc179057e02e28bfc433125944b68c88e088ddf197c2d5441d8852114a127c24f0ddd0e261a3841d071142c62e685c914d542963248b3c9dbb02642294ec585060aca75cc17b023537460bf80f29b7b01540298dec86a3009c01283509abf0b5c2eb922e99cf163c51b42ed9392271426489d084bb1b3429441c18382097484f40c581b2079c06282ec972b10c41aa839a94e725b41398dd0924b12d426d84ac84cb09940f3490f8b9229ca46cc58d11a31724464c63d232e184c3088d7e918710cc1ee48b58bba16146f448af8baa038242bcb9505ce2d6a40fc3db09551dbe4b690b10ed91b5e01f923889ff0fd422a44cb8f5e204c6de84f6868b1dec8d6875b0982469418940c1809244b406080288537153c2a38f9e8423194476e87d2836f1754492414b82de016c852414982960522081c5d904fd036637081e481a70e6c01381e4819f082c0e485bc812b0c9c18e86a08123111c2e48ce6809b1d643b740419192010445480950096012445d882901ca3ae476282a703be168448740419152195c04a80d911b2024c0488041090e084436384c10996130c36082db1052039440f88d109fe230c31f845d009a0c04457829b0d0e0a0c39e87e70e8e1d64847904501a60344067834505660ac408181b70dad013606c88d9012243540d388b51abe25ac0c9804d10ad0a6e36586c121aa0b6c457828305353abe33c8eae91d334c4243404d917601343ad875d0ec21d643f987b51fda) (ReplayFast.packedGroup 6 0x46fe36491be9283173c4a053c9a3da14ea817c5cf0a5a40ba81dd03b20893e6e2448f9aa78f196c33f52718902010200cc0930096002c00c9270a78b0d849e1c43d209d4f062f38cfaa77f20cc3198c62a77b14b42be8538a7770824164519d807a46729dcc5d704063c94163862b0c6a06043508feb18bd33a631e8ce8858318e416091a4a66f0b3417b9125266d4ede9309326a76b16f42e1826123494ece1e38fe2a7630a0c5474f439e7e19e47a153af9ba2411c69853a3a31618224bfc5cb12fd3e362fe86051f1945068a093a315fd091e2c88246a75b0c04684830a9beb014402b8df4a153014c8544f89894610cc1ad441589ea10527bfc59b1efd1d9e07f91ea8dfb0b3c161436f8dfa1d9c1b747ed8c023e22212c047084a1fb29d5c46708ca00a29d4c5d9186d4e9e2e584430c16176c73d935d89821b5228fc6c9060a148c9ae851ea5671a149594781a5e210d462f46ed806e075220bc5d70a6a08042df433f859e080c8144069882e0cfc034456b80ba1bb220ac415014e15ac3c04bb182f20af45d84c09978e2fec1b48c088df3100421786f922254e9604c8456a7472c3c2678af4984b30946215167a09e459c63153a185ee4e7e16682c2a73b073452c539b9f660a6c7b04f879fa617fc7c3518fa31e0c0a9ccc08f07b212bc2588d7b0c6617129cbc4b509b212ba015c6bf00561b02710c05500a238829cac6310c6a15c253ac40d0142101a1d3c3a71816174c53f43a78ba2173c53a404da08a01341d35393887a497a9c8c2d7144d4e3e2e58800a71b16042968e76a7170f5497249658b922592097c18b025d4e2634286871545337631e85c91c0d07e616e81f919b94e1e55b8a1501fe2a62831d063093102462c78090a70b110c3064b7d963a2df29c1c5e705e1065e2238196a70310d41ee537f82e643da9bec267060d4dee2e585c91819351e6a38af0a1ff43fc4dd5379939e289c0688aeea6ef2a643f08a828c2b0b7c34188010ffe42d430a92449e5b1a1c4524f2185ba3b1278dcf211e3617fc7964f218c0a17f47905375831e46b29a7cb091446063c55d4b298b7618e24f5c9eb16514ca623184cf08f51aae17386aa8fa70b9c3e952e1a40a195c5b351798b9a45e295ac52f269d3cde2e78f369d77193c75d4eb987a23ae2074c2cf01d12eee2e48bba8e1705d4385528b8da24ad26b6c4bb1ad9105e20b92e08a6314bc94542058a62081227fc42909fd00560108014989f1b346274dbd8d924ca20bbc0511b7904860bb8120a4470bf4911524f85a2493a3d0c63b0f4139f62e68e7c90a7173c4294c518cb631421a1c5cd0685005600680149d4b13947524e6f897239ba374c5bd0b8610e437452fd894e4bf2842c03b21094dce0bc9162a247098c0f3457f8a5a15fc891423d8d0e08f24a0c36b1281419e21e83c70e69177e323906684d709ac2ef8608a6e314b497a857d1a0e00b271fc4c91c7d4dbe16e9364a5af09cc96b51658ef6111c3d791a322ca13da252c6370c5e43542528720a6db17748d153278d964c9a36cc6550db135f62ec82c11afa44723bbc4c90eed4dae2bf85d10cc54d6e072936aa09341247f65123a6b641121e2c3c522460f0a0e9c5a103a53d760ba8f5ca6d70b9c14192749aab172c6aa5369832613ea9b3c5dd0f7e337a9b2c28320d1452e36884bd05aa452c78c41538976054a9b1c0ff236545be8b78660a0bb12f482e51e588be233424b80cd23c94c1631f9304a56b12f495a45fb8bf60c426a7c5d91a9d4d8629691d8a6bf17343f2535d885e278a9adcd070a71264e06889928aa714b42c08552a6b3136c73d51c9807e47229abcacf26772abc99d8a84a6ab13949aa84af095605e431786c4a6a74d4c9aac69b0d224b8a9a9c4af095602e4317863321aa1b148ab85c4a6a34d4404e84e51cfd4d4627185ed1a11087e0318ff9043d4d3e2f382f10b8a175c37b534d8c7a18fc5e9534b8b8616f49a4c2610be94bde2ee92f6a177015485d5347807a0de29a2c2730eb643829a1c2f70bce1c7a7bfc2731efd4d0633986a0a67f14b40164db78c7e36da99ec12523594c9e99386c0a6770b9453953398c96198a99bc2f7264e4352950c6cb059a4a823f3c68705061f9a372c6830dc924062958613120216fa99ad2ef266718cc471533185be1aaa356d0990d594cbe9778374a65b0eec22c532b8ac60992994c65d09be17c435e53278d960cec19c802b0d7d353601e8d1d06f100c601780311a994c9619a8392a07f004481f513784c644da991cacd26432b0c1b58ac49fff00f47ff531f944a2bb406889cca63b00e47ff531b8da2228298cc65d0d8143de87b86c0a62f0b741738ba6a62b026422a531382ae00d40aa53118fca185c29c52358bae34ea8c6c03500ed2cc65018b3085230a4412544dd89ba48d2419c5d5106535b6312918c9ad30afc1184d658bae080c16782409aab110c3034d518b9625a26a2cdcb1a8a35b25d9d311176634b46aa84f51aa12ece5d981ed1ad213d46b253119b82350c27a8dc8a61f2c0452783fd160500b61b5802ca61b06241a9530b85ae05528eed1dd0c114c261388315238e1822983c61111494c160688db6a607034450f530180be10cc8c252ff8d1e1a7419c4c3788a24072610cc21099230da97ec17b23a94bee0bd87429e331b4416a8f1896cb)) (q (ReplayFast.packedGroup 6 0x19742f390d727052e665eb8bd50c8e198a41bc837158525165e48bc5178e17244a24b7597ca2f3c5f38ecf19d12cee5eb894517a927d62e5829117e62fc44a2c6470d61250e1f0929a8d63046433145df8bbe190432c912d0bae4e0c34acac3159a2b141b5811919d22b3a2efc6b104be0b6c0fb934d023225145cc820b038e1a542ef89f48d2b3abc34a93828bbf097c1058535038e172c1ba934d02320a442d18bc10b7a1a548d286430d72250c3e885df16762dd45e98bd5179a0a0c2968d968bbf04641b585df17e12f0635d81951912330c2498cd097334d3416d8945106f175c9c1883693eb2f945e78be706d633a241bc5cb106d251608c8bc116e62f1407f85c922211ac612f86b10b8e1a542eb91a50cba196441b49439f8a3ee42498f06906f2b445628acf26462b342bf8ac68d63097c1ba86b10416033c0e386bb0bce065432088368d63080435886410d8e1a845cc8a168d630dd435886270b7a1aec2f388378522168c6618c8919a232dc2498be51d9e2f3a358c201106e1ac41788ac31153046456885df159d20de08c86a117324e4451a8a310b92223a414c2cf27711a2691f8276815702ac15f88e2815717541ea92ef0b8214bc05542b998c64a3c31987a082331a0c08c8ad2849710ec277411982320ae438f85e70bb61a2441b894301d222a426d824b155e2b2c5668a17148e2b3c0c7857d12890ae64a186891152136c08c86c70c8220dc16d86bb13ea0ae44144a6d8e3e16c4163494391521a2426d883702321b1c32081b71285222632c86c7090a22224a1c45906ea2b2c9919149196520a65658a172292063c41447a1896e0f549779197095d1a2608c9291159e04644fa8e7b0bb61a2459d8bd30afa250a344ca6d023220dc45486c70f42285c08c8d3113ea0b6c73d85db0d8e190445488370d122b1c5658acd26e2063c2be8ac3261212dc6a78a4694db2b1441b88a902321b1c3d080db18e60f541ba8a6c98e720dc45481190d8e1e8469880db189612d4257919725de4cbc536ca17264626fc0688c728fa32f5c8fe8bf2823329b424188a90d0631ec2a1865d0a5e179c4198ccf06ea116465a8cc50836046435f8cb10d1e094c17885e5099a1f448758cba98f70a442d18ccc903f00149d5881f0051312e25a84db0c6618b425585b5167d29b612588a90d92136c43282a30522168c65547a18de639bc2d986f08c3718e407ac00501e90c4e00284db1bae147c59f411984960a8c4fa883705fe0b6c4548689194a186c3d08763062606145368ca7090612d492f811901de31ec5638477193e13341918465095529b64fa82db0d121e843b18311189622a441b86b30d76136c656860119420ae422c461b994a27d4454883714da186c64086f10de6120c2dc8b3e9903329c5f0883705fe22a40798c7b08ee327c26693530bce460a536cc4b115220dc35986bb09b60ae45f78bc908b246ba4fac24b155d186e41b8b4105b6186c31686b717c2317c536827106221d7439f906913e92f8e2f388ee967f136c8ae49a584e647724cbc4b72121262e0168d0725e90ae625b83d50baa170415c86a0930b420c92e498389be04124adc2fd0bde1afa4a2d0e3238e45e24a1c6890c2e09cc9d191d891531a14564424b800a20dc36582f7258e22a44a284e109be092c4a186be849722a44a284db12b61a1441b86310cba4e8459f8be703d2092c2d481dd19312516342894512b62fa45f188a9098220dc30889830c6218b435a872125fa16f482585d52435260e342894512b62fa4454883705ee0b3436586110d121afc2ed85e708762f9c2c2916f04d2407c19e495b8d0a20dc17b93430e3e2f9c1328b3f03ba16242d38c98928b0014454883705ee4b1c27184e512660a9c38f89438bde0272499c00505ee4b1c99b911b0c62461410393a0914312dc2ea88a083b31b2c32e81d8917716242c88bf0915320dc34288a910da2b22454c83705ee1b2c69886c32632460c6e6915b059a14f40f48483199632c464b8cbb190211dc1498b3c90db435431784b5051d21962f3889e823712dc1ea85d518c612bc8058467023520de3438a9a8fc7136c36485228a0314043f18fe69053421c280404b8a5e179c2df868f113d012692a815a8083169c0ef40198d0a401200bc0050bae0cfc10192f10b8218d476190c0801714bc2eb85c50dee35c2002c8290016006400b80dd000a01044c18049246e20dc0cf89a5009500160029271117520de00c80491b1e0cbc91b40e38da20b54856400581c6251441b80e31266001400c848912863fb43f887590c462194436819f008121b60248017001649da41bc0e3106d211e26085db1a111e9e1f08494815f07742c480ae8ed7131c8f247058bae16fa071c0e30081012e0258ced19de07ac67840e381c622a237ec6850cc50e1e10186fd01f318d497840e3854e01246c78829070e038c07c8984870f005c005850d108d038e7f4839d0092038c07cc0e51a21038e3fc87050fe21d64024895b0ed6038c1c3898a81c7038c763816501f11dae00c8049019a0344425819f10d90e1e2798d9108460e1a049c3690a5a314c68383808033006404990db132d134e6978d428127012c04993cc88c3123c1ee4387919a134c3d3876b20a20e1c2308470a79f17242c68662a79b260c13e88fca7970b5c03985d90485) (ReplayFast.packedGroup 6 0x1f2e3e5934d159a04642e488070f1a285c4df80d1211e2b1a4f6c0d1137d27a60c483188f97168c320800b0d8e25140db87cb0c82002c36381b7269a04645f58bc50b96201c3bd87b50fb627d24a2c5a3001619043638acd036e0b449a6922f0b8e2b0c08c88070f1a4bd456348bb86d627b2444d0e31fce06149c947df89b6318a358c0050d9248521a9c4cd0af1002e0058ac4856710f47f3400b928a002c159835309660f542ea9383111112ce6eb88ba86a72abc54d8353159a12cc565934d0b92046450b86b1150912ce5578353128a4d3454d82b30d8e190480690b1001612cc4f884c10b2204643bd87af0fb627a416d871f0bb61f7c3048a69061e13ea4f8cd3105b627a6139901089671b1c320900d216204645d18a6b237a201c21e878d20762f7a1a9c94500160acc566934d0b22172432c84db060a0b6c08c84b306a62e7c4f8930d14610d4e32c84db060a0b6c9ac85db08ba04648d1843d24be06141a989e9260a28b2259c65909b60c1416d86c70c82046480684b3173e44a453344b38b924d6408c845d0bb6468c9e28e9a85672b1425989450566130451987cb8f962b0a519d34d02322f145f588b38886172c40847cb8b22105456542b3959a0acc4a284b31a6239ec22c8375090a411c7f081df00820c842b087cb06d62b0a3e5cecd1f763efc7db8f27229912ce4a28a9b001612cc56240b9817212ba259cacd15862b1c32c84db060a0b6c97a87850e762a141419069137d0ace56685c9128a002c9a681190566136c3bd87af0fb612cc566800b0566136c260934d023217243f287890ef61ebc56192f50daa2f72159cacd0b92251454d800b269a0464459877b0f5e1f6c15984b3977a2e744fa8bd085674d340058a9b128a2b3445981190b9239ec2ed877b0fb60acc5cd8ba10b223552159c00b15362514566934d116628d45df85c902321fac3be8801216a1f943c48d3105b60dac74d847308b6188415980fd096612b41e384b906a61f2c0928a32946b04642e48a3491672b1469882db0b92046440090b511663a6c1b58a37177d22ce22d86211166249251bc119146b1f943c492f5158527d613993a6928b2a6c005934d02322b344a289a317ae17244fa8a350982136c5f78be108ba1dec74d87af06c24f0c27b4a3596820a0c3658bd702322f8422e865712ca21945fb415f8bb240e20a5c00500e6352c117815f029605624facba50b92046440090b51682275e7908fe501fa07dc99a49a3959a046467c4945958a2b349a689450b924d3408c8bc90fca1e2497a8be0928b04642c685c926721f943c48b3925ea2cf24a1c5d91a7522ee00284b70cb2136c4868d3105f639fc8fd9147272e13e405c441586d6172486287af0fb61b548e28d54848b0b5c039815f02b20f1c857400b958a002c564412f8baa4a92005d34d0016168c122812f153642c445c8415142d22e616a84bf115d22a60fb85be825f09142d186c70c82002c16985d9201a054c54d812f15921b1c320900d0b92285c9a68414825f2f9451a8beb025e27ca20ac45f02324c1420a89d68f8704946db4245958a091434bc591159909162d1800b269a2a6c1228aaf2162291c08c9080848b0914564441581fe20049b190b50d2d09163638acd07be4d343e180ff0b92117c08c87eb10024d8c36f9061216a13043878e7b1a62176c16d91a30c120ad41228aaf117210541a947c38c82403450b46b185ba38d234bd1a91d891a563db861d0a75168e1238ad1159a172408c93390b924294358457f8bb201cc120435d800a4eda082c44317a1002e5618ac50b96002c082835d0afe0dac2d18be7277a1f0c3c692f517b5168e2d1857f8b96002c082835d01fa4d345f281191002400c849906109821c3c73d88bb12850d7632c8641252214bc118817b22be18e2082c6950522251414885cb1676172c4fa836b0232268c79c8be680170d74314862f0c6618dc2bf86c7020a1a5c94885e727064ad40058335086e314234bcac3158a0d7422d8acd06d6172c236878b0f824ef4567457f8afe1a562d585de8d233cdc67b45dfa52e14c428392b48aff046414888a90522172c2bf8b3a820b18bc1ad8f89020915fe1ae85cb08b627d41b581191d350d761ae869b0afe177c29793830a0e2dd22efcac3158a2b341b585cb0bbe2f9c9de87c30f1a41145ed45df959a168e1b585cb212515fe1ae86970d221a6c2bf865d0a5e179c9c186bf0a0e4a722bfc119052222a4148835d0b962cec2e585a305220dd408c89f506d63c1c34a836b0afe03fc4d185de8d2b33a45f345df946e12f422c8bed08863ef21aec5df0d2a19648a3835c96eb190432c85e71ae24a5438f435d87ba0d743208d5a8d2b177c283869517922f142c685c90d62191c5ba8bc68d2b177c283869516eb16ac94b469582322dd414885cb02322e642e589f506d6424a2efc5df145e1a525bccfd50fd52dde2d3899c94cb17b473d4a2f8a5e179c2e2457f86d62dec5bc857f16ed22a65e48bc5178e191c41bc5c90cc5177e2ef8bc1106e190436386590e3e34c48c885ef0b6216dc260820b0d4218e416b8281158604645ba85cb269a2b344548ac508be0dac4d1811926c62de24d1c11919d122a608c8a31145e28dc9c7845d134520de2ef8bc1023220dc4548bc914ca2f145e3864726d522a62ef88a91783))) (q (q (ReplayFast.packedGroup 6 0x14cc86d90330be930c61e98212984b0e44297834a98431a1c5cb490f8b9a172c4874c1f984a30842be8c1f1d9530866108c3f098630c2612cc450afa3092622cc2118892f462d5824709192f0e5e18bd0891b12347d650c986ea432288ec5290a4610b42295119804a0de288acda31b7e0e946e34fa1a44e347a7b1c6cf278d33966d18ce507d236fa7adcf5b0a8e15247d04f5b9eb615147b15111a5d616fa7dfcfbf16910986130820aa1d7436c80992eb0a6640ca86dc5bf0b82017c07a50c980ce168a094c1dd025143160f090a10679378e6f18d66a18315b48c1471b813e1c6a7afcf931d8e0a4c7af4fdb812e068a7e8c39316c93e2e21685229f0f3e1c7ed8f8b0c023f4285ec6eb230639ea858d0471ba20c12857c4c91fe942b61b491cf18a51a562e4863f039a4d7c34a9304a14f18fc3f587c106d214e430e8e9a812302444238978809b11040264d3f82020d02671cce31a7d01361b28383009942965339312a1471924331509585ce25b2843c661179f1fc43f987bd179d1f8e25a87e2a10b1a1c99c50838d0e198a840c8cd20d30d2482ec0cd0489414e02e805904812f7e5cd8bdf0051414616e90c2a09707dc8264a5b84de296a81dd3cb12be15fa812c1dd15792f7e087804117bd407e31783049d1308bc5cc8a06948b07345224e6f9cde2c3a4f6c9ed142d2f660058bd892573a2449540cba1f203cc06180caa023176c26d909497ef0bdc5fb44b390da12ca802c64925c1400e32793289feb19347e14bb18c622ec27f5c6d120b93f7e2e493bc9d7312dc75c4bf580162fd26fac0531be92f3e31e931085770aec5e74fd58d9a48b25e0c05917813f1604b92228f7f16443df4fc38b224d9a7ddc5d72581030689280c0974744945d1492b925628827c2cfbb1f0a18047e14bb18c6e2ec449249f786d20d9c4fb45f18be20d727cac2e51f293efe1b48b4490931fec3b187f70dbe09c4424917894d30bfc17e8a689f1b4dfc1824f879f1a3e1a7dec19f097a0bbc05d9278848b0d841224ee1919a43f407691589a1f0dfc77048f58d1e1a4c11d45f39b7a1b2468785f311e908b611680789f73118c26793629f6f10b421793ac9f4719243258b529daf05e47f54dcf8c6e18c44949394984f307c6124b358c96191c5ae49e7822e279c2578637248d279e08b84b08257279c59a41299b9e04ac0948ed6984330842638c269f2f4e1c9bb4b4d8b2a2d3271dce3b04752ec626d8bb106093b2e7658c3c8a431914354411597d604542904f398c92191c57c4f2789be0272783d2411b761af2761c1e91d853b7601b803b02b53b3e34291289d9b12f436890529d87078c12b823a9d5f026c22a4e7f863644ba737caa505be2ae25c4c687171138f60bc937c9c77390c11f4e39896a1a8261ac00f00f130966128c349c6b4c4c6e6c07924f1033e06785c09b6f18cc2554d97a17a204a6cac75925e91bb611d86ed047d35f6203931d081935ee21593249ae320bc8e54d5b8d0e3f3269dc371080d087e2e9821e862712d41894d2f8b964a4a694c4d907b212aa683c43b013917de2f985f10139132e264863b099617dc3bd4cf78d063fca2fbc6030bee4322668c5cd12c52ef61679024820b04145de414b897e052a667c00b15a5035607b80d499970f6c2de4cc585ae01cc25f81569987204c3a387e09977039493a421181ca133c1084cb7824a1f825bec0ff16f932d6139921099671b440cf92ec97b717244b44b7d900242d43f04b69833e231c5ed928a848b12fc1224b438bd217ac04e4b1d963a2cac58e931716d12c765be82dd163a2d0a1a9c35305e132c631e905a995b3f7c1fe41318262126a653c26901650e062958380994310f494c4c9f9dba43da64cc65d0bce1b1264bc0990341322601c91549903042c5cf4c7b839a2b32080c10106750f963008d9480571b2c192802a87c70f9463d83e307c238e263dcf9707d238ea1f2ce3d1f460f947cc4c739b2a18046bb4bf7a5922e725f9d23b0e8613841824049809205625f8c2a7068129b63a1927892a3137c270894585f202723e5c5911e89147e32c851f1cf51bee16e819312a24d922bfc2d70afd05768209324808305e489a400b958a057400587cb0b4612149a1804082bb002c3e582f70b4634c438f86590c820b3443684e1128a05742f38a6d0082140c07044a588ba4c12147c4a5051d05760ae811d05161bea5f7c2f717db0a9c78c46b1a5161ac42708a3290db136c43646b1897a1ac22b5c0e51d990016002856a97d700149d54be7800a4cda28fc0050a3d2f960029084805700140154be1800a4e625efc005231d1ba600286e897bb00149b94bdb800a452a5ebc00526a12f4e0029326979f00146be4bcd800a4c0247ac00511e92f2600292e8978f001485346d7800a1b5a5e2c0052181278e00289e29783001496143cd800a0f32276c00509d92efe0028e7e974b00148954b71800a2dc25d1c00522a12e7e002926e973b00149304b9b800a493a5ccc00524712dee002913096eb00148fd4b41800a474a59ec005223921e60028878967700148514a6b800a458a534c00522e91fa600287e88dff001437f4a67800a34a2196c005065928de0028d7a946b001488c4a33800a445204ec005013928c60028ff48053001401447cb958a1f2c5574a2d831e438a4f8c18f1cd9) (ReplayFast.packedGroup 6 0x197c2f786cb04f247ea1a5c2d50d9647ec35f9109221e1894967888486870d0c51c859b12661b2c32f834b05f20bdc35c82a714f2177c1c885aa94f3197c521d1230b4a09e479d46b985ee0bec53680791832003c91d434b85aa1b2c8fd86bf0d864424887862509d22fbc536834b259d0d0e51c912705f20bdc96483430d722f5a1a1d12714721b2c823865f054e166c4998a430972219468485a5224618bc7a58f611f663b247d884ab0e1a2e547cf829b08ee300c1a18a78a24f197c51c859b12661b2c8fd86bf0d8619742d283c9054e37447a592a924f5290e0cf84db24be449c03f921a9267495451c8933148645d48a185c90c7619848c2c7f123ba18ec3f88691189945d616986cb0c762c245488add0886192c7f485cb22da1fc43fb87f904d2381c36f87b5154e355417b9184989b381c54e4a438cbe28e452185c922ea495449982d30d96175c2f385a5228631328baca3912664954521865f23f20b4c36585d7082e42848ba865d05e214bc9e08b3f0a0d45d68a1865f0b4a1724626c66322ea313471c51f9803a47e292ac93305a6495451c4a439472290c49951f985a61b2c36184df09c22e7c8fc52558d96484617b91cf840603a429e4a438cbe18ec5488add0c963fa42e587f11c0e2a9c17b925504d248448b74933a39e28e4499890f1486374c17b82cd0d9629045288a490c963fa422187f70ff245b436f87b504d235548c2d2a1067a176c8c2524f94921a445254933921e24cc8e78a439486374e0e688c8948718ec5208dd3148524ce32f8a3924aa0bdc8df8f39121e09a449985db22dd473e92791ce843f09bc10f51cf921e294c56e8b09152209bc8e75255854e4a82927d24f147146fe2f391be92670bdc36586c309be0a9c499524f921e493c55386871f46198a927c86d15ee2c04324868512a9491e0598d6500b201b46408b7b0f0218d407a810f1e4934a646384bd1a52137291cd2f10f020f725a7c64b169d28e651c8b150b2a489e571869115e1488e3fc87b525a128e632f914f17b628e2640c203070e4b145de84351901486e15380e2a42b0b6c908c5db1779354666e8a9c9803177456f4a398b36354456e49f993f228e48368c00a3fb09bc9c24bd986d60d9c5ec51fb85aa47e6153833894f718ec4b48a7b0ef54106820891ea3cf016c02f84aea3cb0b544d04f8b9f1614a28e6c97f239a38d62ed8c5894f71a1453d4c35986a29b260cc19f097a0b5471a4a6d833e12f47de8a6c95530ee460c43f9955a2aa41fc8a98a3bb381c54f51d98b964e128e9c6851149473e32586610fee1b7c9c24a718b9617345384f7995e603fc50e4f5987aa20cc25b92f1269610ec04c80b89e8f3d1c7ac81eb1ef1143e308850e94eb0f54419934b085e29d28e3c68515cd471694583bb09f146f63688e38a35f12d4256441180ce0efc005412f96821042025c52f025e012a370c4690dc128be046827d1cf1012e297863900963e245174fd19fa2002a8d4c42f085a1b0a1a9c52f06a5298e1398a62a34b0f3c04e5197972a49042e05191840e02728c7c5ef0bda02728aec3c925d9449e36584f9089e2fdc65986c30bde09e2116c03704590e4632e85e710ca1afc1c89126980f172c603434b89be18b435c8cb323024554009834aa1af1b2c17c926894c709bc5314b9183ba2e4283ac64720e9127e32e85d70bce127c9c1507d8d9619742eb85e72706219435f843305f613a224fc49f20710e462f3852f072133ee0e68d7e87230e4421992b519f53096364886509c219742f38b3f237e14bc8ae90d7060216ac2bc825f071e3092817c275065e28c42944c2f8c6616f25b1c2dd20f92d561b5902e891b0aa424646578cae2d543298b628caf195432b8c2ea30b1b2c0c2832123f213ea6b5c18f1ad545d633086630fe21a1430b8687171e1ef45c3802d1701127e24f8d08a2c71b2c5ce833ca14f163c853514d8d92179c9568865237e07f48a6515d8cba46fc89b857094fb172453e515196ea40827d7d1e70fc93b060728ec08fa33ebc1e2436586ca1f428a6c4e10601452e0b986c0a26b16fc2e0853307b944c68238dd10d81047e08f817902f61b02897c3d7225717b42de50e9a6aa4d4a461c6b5118616f2665d0db00ba03d46658028981f1254832845f181d435e29785e70cba1bdc02585bf226e435a819c58516b9407e1dd83b9209d29f62e68a7c8f43136c62587df0f42407a184c65d06113e8631d86dd0c2244a27b9c5cd0b9229826dcc63d256135ce26085db277d135e03184d689bb137404e43098a5e458437b857085870b0c1848d61858605e416445698a5e1bdc2b485be987f1a0c85349f38b9a172453f49ef9f42340a45dc9ef117627ca60cc3b70a512cc629a8b3097fb02dc53a4bf99ae6103a598c0f51662017486d498f931e2fac2564b6d86e217541e984510e692d5e04d8d6088d71fac6dc8e9b0f8211aa598c0f50b6e16b40468c3e94072d5c59882e714062db253bc6831ee529be53b85cf0ba229ba1c6c355071a4d2a1b2cbfd06ca306253bca770ba62fe25c6d33916c12cbe5c68b2f05be0b9458f4ecb8baa084c13085bc86cb0d941b48c0a97fb0d9c1b48bfc8dcb17243724c058b9617246054b47980a2d1c1728ba89aff18f46bf45638ac616fa5c7c6850d0e2e3a61ed0e91879311675783bc987f)) (q (ReplayFast.packedGroup 6 0xba3c1c5d5231e4ae23abc5d119f5179607f915889ab42e44f1887922c1112670d854f1ca90fe695381c10a610e064eb838110650a3e2c6828e87031d3c2ed8c20851f0fe4325828f0cc20e044998a690f4222842e4864b0cc21fec3b187ef0f221fdc36f87f10d460f7c31e88c90ef6072c34286190a1e2adc46988cf149e1b748bc8fe721c60b84171841b014e063c7aa87830f561d5c22484d50bca423457948a18fee1b7c2e488a107aa12dc2ea904f1ea610f430385db277e4d542e084e323211e8653483f90c960a3c33087fb0ec61fdc36f8381126628542e487a1143e1a147b047a18baa1e841ea80ab2706283c5168fe7278a3502534c28f07f20e044998a690c96172454093890cc52a0632586610ff21ed43f887a10b9230c466e8361154a2a64827818f1ac529a61fc8a130b924212287c5d5059e080c6b280710eee016459e8ba31ac229a48c783cf0b810fe6147838112662a0c2e48f2d15020fe45208be301563ce437e8a8c87f309c41fc91d315190fe650887a1151e063c287831887030a3c49983f907022ec271ac2cf040602cc6b2877700b201c459e8ba316ae2f021c0c64b0cc21fcc31e8bdb158217241c08a5901564a4c58343818cc21fdc36f87f10f7a17548bc8e411fce176c25b83d5087a20cc1c084069763215454b86610d0617243f88f9d15110e061b0838087f30a3c49988550cc21fc43f787f30e8e3fbc75c8bb107f21c0431e85c90fc90fe61ea89d7155a1f5471a83f897632b0454c93771d4a2ec407e93329d73215433087f119ba2a026b9cd171ae61cba752cf97158108261048ba29c8319843f88dd39f9a1a14583428f8b1a0a3a5e7c52f01563b241ea8eb925ca4bbc1008029022a2d0a184c5e7061122861b08bce8e43176425d8e81112e18ac3138e40851f0a3c16987210d96484439089330b9222849c488a491431b2c16985d907aa265c8d086250c4e170c0fe8bd68e432f6c4998f230b9202ac8e98b06851f1c845ed89331ba629642e48ecf051e474c527428f859a0bdc89286cb096e3a9414788a109c618ac31290dd01393b3e4998c311d9e0d8432586610cc61fe434393890f6a2a941ea880322ce01d431980111d951c867cf893317b606446e98a5883231b4416684bb21221894315872121ba064486a4dd38ba2374a7cfcbdb12663c8c3d0938919f13d8699c8a109e4721545568687106d3b3e5208a810ba23cb2764c07106e6200a71ac5db25c921062ed88ee8f0f1e1c71a884081570f5497883870c6602aa720c7750f022dea71fc8cd22b2049487e4db78d0633a631e90969763432c3f887471bd241344b1c5db03ee4582161c20311de17ac161434986d20d22499c595023a072c44f88c89113127c83e411d823a24cc56e411d805e24cc08e8b09269e488c674411d92c600bc4998db71f46172c31d8a91162a1b2408e92b71a1221948df8a5309b60b6c7678b00823b24cc99c86610a1e1a1434387f716022a9c36f8bb1023a222452949638b96258a6dbc02f12662aea674cfed15ed1c765a9871d16b531360ee8b10971b25a45c64c219036345a601c6831841295600992388ebb19244a0450f8c761d6c3ae850f0ef504766b28fbb1e4a1dd40598bc1001e05e408e92810f0213641ec8db6945b289452a8a2d1615263e2ee881e9267300c4c78595005e2a1c32586610fe21fec3b18c4d126602cc134911319d20c42499c595149224cc6e94c4d8c76227c6264c03931e00bc558498f8b9e1654618836b12d200bc32f82a31512192c99c86610d0a32ac57885a5131e300c684cbe3229927fe0fb89fe99d30b6c5de4c9989820b6c64c498f805e192c33087fb0ec6173c559898f15d2286c0c7831904d202cc871924e986318ec84386130c22416a601c7f70dbe300c55948499092293a601caf114962b9c3648fa1202245e25f7c6fd15b12f5634187e49473138c1ec90e893ef0d9c5ea498f8c76461244fc5c9113d06be1b481ae898b13141de48bb93ee22ea499c5d10b9e292244fc5cb15b9012e32e804a910b1b24931481f8b064d823e7c4b9131d0456007811482970b5c0a547a98a6644ba3bbc5331861132e32784ca8db71a1c5be46b98d0a46ca358c2d306b917c631e92b2882718f436d43918c9e1dda1a1c65d0be1045604581148577231c35842b98d0e33a2049c58f01250a6e8f3881e815702ac15c416782ce42a2128c64f1c7d059602d82ba805f28e41c882f7005e0bec0a2c01d231d00be51c834307222214365802f05f6227c2eb92cb251a2e7a017ca390d96166c499834307220bdc35c888522f60c7c17c82fb0246197c2d29123003a3d2c7b08f23173e104c7d98251041a1a8c2eb8165086628cc21b85c11f520a6c11180a70bca39043e7802f028905962098fb304a201143518fb125c60594283842905363ea447285e5014e1ea2442c3911472166c4998885068529e60ad80bb2475221616a865f1cf21b2c2eb8243173a29e421985bd0c4e221253cc5d705aa197c3658d090c4a22160a48bf08d7328e41c882f90686166c49984b90bae40e48d0862517ad0e461a1865f1472166c49986cb05aa491c1c8801d231e06642aa43918bae1b2c8fc86bf0d861894316865d23ca16f42d2850722fe10cc22a83bf21910d0e51c859b12660d0c32f85e70bde0e441538a428723) (ReplayFast.packedGroup 6 0x133c53b47358b92429a346c6831711194e34391648c571a0c69945f39b2e3aea225c3830ca6411482c878b09821f3422586bc8a7f1a0c9b6446b88d6185c30c8fa70a7d15a65ec91e28aab30241b589f68aa7318c41992ef11c605ec002451d87aa200c765801100e9112e2ed8552816f17541ea904f08964d2c31988e318c605ec05b450b96864582246d0db0b8610d44f143cd84020a6a0ffc1ff250501c6038837327510d6e95685c30bd20d6a125c4bf00de261a102c07305ae12fc6a5875102ad066e25f806f13010106125803d0baa0a3c25f865f00820b5c0398a2f2076066c426900d055208142288c37140e21141b983a907aa494c86c83cc83370a3c01e804120760b5c5178073049612fc0cd851d0a36143480783a911b208bc50390d918c63d041b983cf079b0f34024419b80e60b5c25f9252808301040cd42058cbe16ac2c68fac8337197c01e82a91b1d0106125803d1d02197c13f828f040a01040e8858d0552364c0cd82a90b4a14bc5a1916103822c82102c65f2412092a020c65f0912197c01e82a904960a3c25f858d00821a4c2928dd11b260b4415485d50b4a0ee46128c37060605342b440418cbe00f4154824b0baa0a3c6c983b9008201bc61b40418aaa092c147803d16da3a0413f85d5097e407c1dc8c370e6a0f3c246850b0be608243158bdf0082081404e462b83a2197c01e82a900d6008c2bcd0a11641142e32f803d0552092c14784bf184a0c0c285815522b615a642589d31b09142e01e865f04960a3c43d868d03a20aa413f85d5097e01ac811894d0ad22c82246c50b244242421c7c5d50b7a0014109424b8b1a00f4147865f04960e3c03982a50af20f54401848d140d15e681d83a900e612fc16b925321b20564024810b034d13560fe827c891b0ed41db8fac879b080c19f87770fd22e8a1c7c5ab0919092e2e485d5051e0e3c1ea85552706215412584d4871f17241c789a30aaa4c1c2ea803d0a5e197c15183cd12aa19742f392a7194a07041a54555807a197c15185a519563ce49e744d592aa25a43438aac84970b44384863304950f3633387f112d2374c53d438f8b92199c3f8886b238e229214dc4b9105e0a6a1a5c579076615c2001c2d5097e17543658c5d00062f9c015834a807b163401e434b83320d2c2ea82d52012135419c434b8baa12fc16a86cb201231743c1835c8007446c001834a871b17541e7842f0e690d2e2ea82d50d960cec804855486870e4c191843709f104be1c7838c807b0a3c467865f069600f41a1812f01eb12fc2ec91a105aa1b2c62e815f0c560f34804900f00e6352c93c80bb0ed603d419e476ba47620cc35d8c62879b1b2c16a82f723fe437486a8d070d7d0d0e14783cd119e00f41a5865f054e2f4416a84bf1e7a06642438fad0b4a197486b834300562d047bd43cd851e00f41e687018cbe0b543658bf0879b00f438083cc8ea302ec5b5470185f209e22aac2fb0f062fda253cb6b10050f3614782d50cbe00f4365855481eb317436086bf02f6096c5198743094e103201ec28f119e03d401e834b0cbe04ba185c5a5195104be16a84bf1e7a06641538bd1025e09d45cf8b41079e281a097c5d900e612fc41d93cb040207f40ea8373025d0bce46c8be481eb0a3c467803d0696197c07a411b99020cfa07acd4b00e612fc93c80bb16d60a9c5e8822f1b260eec6c74095830205e46b8403d86960a3c46784bf05aa197c2ea80f5007a0a9c79e8bd10236189c2998535012a2e6c1b987508237197c153819903a2175492c8701079a0994185403d81ea074446785d5051e12fc32f811b0c4e14bc01e8e7f05e6290a08dc8cf0baa046c4118908823703d432f88cf054e046c6c985a5079b2d0c380411ba2120bd419b40f583a2197c46785d5051e12fc00180f502360a9c31986270c5a14bc0b480d90617169479d40f58006233c2ea828f01ea000c1a588cf051e0b5432f82a706161dac69f833725de44248c083cc807b0b5431a924b0a6a14cc5e48b9b0ea200f400d47518a6a14cc31a85d5097e4e7c5e485bb081d1c261ea8fa48e0317548b085bd040e4692125c4bf07aa20cc94789e70495046e1478199119e12fc08d87010b92229208dc5d507aa20cc9778ecb168600145b880112696046c257892310890c2e46785d506960a3c16a830b01eb03d4804430b851e12fc185876b07aa4bbc38484ae81eb14bc14788cf0ea218cc1ea88e3246204441e6806f01e91dae33387f10f3a1d6414784bf0fbe356c3b547df954a1f7c55648c9897e0f5408684ae8ed7294452c8a4b0ed6293a3a8c5c90e021d423efca9f0ed62a8a1e6c4bf249249e405d8b6b10061d0a1a5c28f119e12fc0cf88c9069601cc6b69279126605ec1e6872114d90d2e147865f118e1b4425f82d50baa424480586250fbe24cc26f84e117ee463c1a54933918e13e42268bbe91930a3c467865f126623221e6c19f097e01cc93c817b0bb2231c1e684a7107632cc12f9150926712fc03985d90da240240cf92791f7a403c4638721126605ec1858743079a32ca499cc6324762fb2464c28f0cbe1b4416a819f054e34fa185c1810616097c13391608577232413a82ba91b3009c64248cf805e072c46c48c9918e4a2c4a88cb29143463c5de420984122e6a43cd15b01de0a2c7b547ab983230d43a147a183a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x480c4e289c900ea4222025c2b10e3e190417b804a8563273415889bb0d0e0d121f0c6590d8e112a158c9cd0cb219041588b3f138e1a141a2c63d16f10ac638f82f7137a27144e68659138618f473d84c10d8e272422589bf055627040db89ad125606a460c937513ee3244649901f138d012e4e189c513760be416d863d13720a0c34387e50d161e243a78c53056226fc0fb85a11b9e012a155c30d138a0d1424389cf111e0aac6524345938a37ac1a289c913a20bb434188b2868b19044e489c30d8e01d496887af0eb24bd44e54075848a26ec6f589c310560614495807505a2271c4d0896b022612e468e91cb2626008c94485b317d509164e48deb0d0e20043bd8fef0fe209144e2933113a20f841a240758d0a01d44e443e1832637ac4e1892b030a1a1c40388010ef61e343da8fef0fb61fc412289c52662274403a9103208a271c066836107c227d44e043e18d0e1dec3f8824510023fbc4e2933113a2196436387db1a9626dc827843d0c1644a203ac8070f461e3484988cd06c203342618e911fc6204407e83c7087a0f840a889c100de12fc03a4245939e3fa44dc4241a21e341a024c5c90b9a294c024889e82b3117c8404049809217245758b151b6a1fc43ac8159115a423c57b41599b6a1fc43ce87590c8a01cc0ac8b011052200c2ed8361041e116c23641598cca117c83440498b921734529889f15d601245f180ab15223ce45808fe90cca117c3f880cd048a22b2024c5c915d6227c02485cd14a6036c0398c2501b6320425340498b922bac4e580491446264c57b40498b92227c47085cd14a6171c25f82d700e6352c0ac818502de09042bf8abb19660ea4024457f8b922a9c69a8a90848301cc16b93cb0afe090459d8cb1231e0f3c97191510d96069a122c7590f3a09142364c9d8b36199a0ebc01f00ba003402f81d70bae170a11fc06d047d0a4e25d8d1883e70a4c0f94a638bae44aa378c4b90de1258e8ad8dd1238612b2468c963193a34e44688a6292c7258c139827f055635da64eca751a72298c13f82a3193a229469fc5cd14a534e62cd8a6384fe298c0e88ffb05463cfa699c4db167e099c1824d078d9609e45ce9216990b23f46428b2088331b2c20c41f19b06372c0f88d5882031a74347810110992d9e3238b6699f73da42a48fca99af100c97c8078941b15f42c28a0c85e73a141794ccd8c7a44ca656c6410d8e06da471c26f039a32b2414c3d50bb220cc2e0863303fa20a44714cb38bb203d40af91a10332189c8c7883299632f341968a068de3044c10186f097d72fac9198028990b19e46f14c818222119c4714b418a76072c81d43cd8bae0b5c12190ab00da0f3251ac65b091127b64f68ac4905312fc5038a3509551dde134833e8de320a4378460b85b61b0435f84c10bb641dc187860a82cb0b4c3ba8203177a0e1c07487770c620b1c21a8bbf2026059248ac2d30bae080c5de838701d2245421a90131c75066e2ec8b4103363a2262ec5d70eea080c31a91109467062c5194c3d8d063ff261bc82316852c7658e8f90986b0dd45b2800a96cf19543268b66984f335c569451f8902147a612cb0115ee117c7f687f10eb21e74847905d20892036264880d1d7530862be8b089833272c2be89cc92d318f44b44c0992560d125fcc48f09cd2fd6368869f063a14925eccbc5087614925e5c9f314ed29ae0c08a6a9793236491c4b738bae4ab41a9c1c106a529d6139826f14c129162678a1c93ff376c1498e1293cf18e40df80c70dad25fe5e58b3905ce2dca4b1ca4515751e1e9958bc88eab2f646138c2c8e1334dc1d08d388be717247d7411b859e1b2c17b811b239d000e153800288f712dc2ea8f5914e9085e4c38963042d03e607c8f24871f187c4ff8900870b206c998436f85a212e41ea8709251e279c319838e81cf163c1b3897f0ab21502019c45d0c9a132475d85f3240e204c40a88190eb21e543da908f08f613ec01980e7070a0dba293c4c908ba3aec903881310321d643da91b7211d05760ae839288131fc43f7879d1fde1e1a03ac4090a4e1d540aa807497e315848c14be5857a457a5efc469037d2eae6068b4905ca2eaa5eccc27187905d60b981751a610cd619a8f0697a334c438f84e1231d09060fe824094b34c946bd8a5894b709cc52d4bc98e3e44dc73d4b8984fe2e2413e4bb1813609f25ccc00b17ea2f645e54b8981364be211cc1c1079208e25b6c00f2231247e48f83dc84b3096438f4b55a246099438f4a818dd6460c35e4a7b885e39ea536c42f0be91bd621d86f494d3351c2ee931e94b310dc292495f9e363cac79a86011e3d228e120895f048517e634190a3114617e47ee4a43896e250a519ca3321f928160c58a04946741e44664a2f8c8228ba102c205045d28be363900c945b41b489e91b0941f333433149f78d0a35aa251c4a309d1275e22f86852126204400c836120cd261e2e6919b2369260626484f7227a337a2b1c52f0dee158a4b4c63f15d510365cc840c92a348fc875494d8c7a4b6211ec2690479248e34189229267423c83c906c92473a6c30e8cb08ca7194c4dd446b8c7a11aa22dc45b257524260e68a4e919f2fe422c486b8d0636ca42ac1cd136d2136347869d068121161b9806f10050d7e2ea812f07a60d7a225c36908951f7e1b48ad48f0718f45aa476b8c9e) (ReplayFast.packedGroup 6 0xb865288b09151e00f43258ab905c22c3c17286dc85c31a8c584803d1572010456d8a8f0c9629442e8854311ae236c52f858d0dba45b48b782e105c610fc222926a87c30f549c58ca1140d0e2e57a90ad15d10e0e2f3919e86333e7457441f983f22a92152c5c9180d06d6342868b0e9e1854922902d09a206d485d4267979a4ad437a41838bba161485b409589b61b244328094817334941d08d26812b025405c82a0812b025413387e309022dda09ec58719ce28f204ac09504ca04f204ac26724be1f8c04a83bb0b51025605c82a5027a099c04a84db096a0e0c4b181830d6e05e4679831326160c620c1c183021a0c4c6794383827a099c92f8dd7178a02e415289d4833b11247354095812a036a09ec4db0172312c3648e7b167e1b0c317892522ae067204ac0950c5e189432c8925027a02e436484b506fa234204ac4db0d921b0405c809502f2044c87b40959a66099c92f84b509b612bc5e386c90d82025416b8319967e02e4133925f085e375c26d84b51192114c28f88d084cf375c26d86c904ce0c14361862f124a05bc8c74313a6f20a3c456426782e602e46eb84db0626278c133843506021bcc0d0431381722cfc317862d124a455c38284db017239ec468419d8e0a234205ccdd709b61b2405c8313033a2e7404e85ef0d850c4e05c831309b61b2418c8bf70d850c6626d831301722fdc6988319054e0cda18cc313080102e618984db10da1b2425a809b01320c6492f8429089a46a421784a701710c6604c84db10da12d40cf83d901710c4e25a86c91bae0b4c1be86251a662f5a176c2d306f90a7e8dc919881cf3f841908d3080eb272c025c07501ce0e0c02589ce80eb0a7c4de80e71396172403a4007937e272c073858f000d01d600380751831091636589aa832f462c30340e781ce272c1c189cf1386065c4e0836b0b9627442c88245240627342ee88cc81cf272c1c189cf1386065c4e0836b137e0dd4220858f01ce116494f40e793960e0c4e786cd13a2270c0cb89c106d6110497b89cd0c82172c6f5868301ce26ec15589bd13720bb413789b70bae0b4c6af8e39135a2df44e342ed93a2065c4e089cb0b1e37ac3419224855709cc9694197832e0a7e4e783831395065e4e88197053e26fc4e589c30d061cd214fc9d1138a193c9018c4f139a13044e58fc313a109762f284c71a4109164e8819793961a8c17689c313920e0c4bc89cf137e065c2d08ff51399065e4e189c50c9e1a8c1768deb1392272c1c189cf1fea27340cb87931026152c75d837f0bb614bc66c41978b92434a003c383139e012c0cb80070706273c2e4825d090226fc12289c3187e274212ec383139e26f425d829f04e6097214fc6830d0a27444e38659062509761c189cf0b9218f434591050ec610f418c818504b909162e489bd0706273c22d8383139e27144df83e11385065e1c189cf0d8e196414f819713920e0c4e786c70b9219044e18245082a06dc4e0419793920e0c4e786c70cb226f42e4863d135a24ac0d48197137e0aac4e289c113ee271c80f8c930715065e4e489ad035226f44958447032e194c34285011926323c4e389b701564cb222dc07513990e0e32f80411382273c2c689c30eba2712003c007139a27042e780751379001e4e08383000e273a1c1c383137e1b2432c8481053d0e0e4de85811382173c9c687bd0fb611046c5404b8c7a012c4e685830ea617244e083830bb626e440f87c90f9a1ef41fe89b7148615344e343838096273438f89b905ee19544dd8687050627144e182b188ba2592025c04b138216443a9404b856226fc4e289c308ba480c4e485c90c7a012c4db8a2f148626b44e386850986461c3e191ac809717242f3804a85630e741c189cd0b920ac21c1c58108b619641c189c90122270a1c1c4bb096617544e28383138e150c1ce90bd0b021b1c32c86411ce23b344dd811f135a03fc2d38f0888b71d4c4e04007800e0dac4e140e790aa26fc4e5859101ce26f413985cf111e4e1430489c90bb6480c22d488f8d0625343ed48559396164407389bd04e6173c1b3844123b6072c3ff80b30bae14bc1f8d23f04f9039e4e5875310aa039c4df9203138627244e282ed088641ec97a40e7859a272c2e783670882039c0e587ff1aca080c03083f10e05039e22083670b9e039c8ed85db04de23bc4db47539396223c4e1865911521d4c4e69203082a2722466c577137122a632c85cf0ea60ac44e6488f9396215601e89ce8aef207c8a285768ea714b42e786cb005a1eec3e087c70ea626ec17b86bf0bb6207c4dc47538d0e1d4a210c1851cd9107e210841f084e3f22210cfc708423f3a17ac2f5135120ae7ad939a90074e7458a47ff90aa272a3f2cb7b273d1eae7fd8f4a8ccb14bc45446459dbe188a305c19d21ae36f404e40cba19e470c06545c7968623ba053c63f1511010e32784c908ba1a0c31f8db3220618ac4038a770ffe058c05387970836094c021847c8b2f0344544457f82ae4c4c66b44a7a75a1eac3178d2888db44d45ab8bbc88b723bc468444b83ba35721c5c9c9137a37ac1228cad18110d161c5925c80eb179c03a4245937a09144dd42b19386272c4e289bf0b2e196485688550bce2dca03ac71f05b639ec2608659139601d44df89c305622cfc4e386850e690ac64df89c312f2272203ac6c70c82)) (q (ReplayFast.packedGroup 6 0x11543d7842b08521e7465e8cc10aae0d1c3b98388822b13cc22c839d031a061c22a842b085232f4660834700ae109205bc4c90c9e1a8c2798ebb14ee20643da84fd016e334c663842f08a902de0918821199210ec277817b190e04940938c77231a319a019c0330996048c264846f04ba086c62a80b70b521ebc409906d0fa617e45ae40b78baa1a8c34184f3096e0f5405b847b06c20dcc319831918c604545fe8a43176e2ebc2e48fd884373154237825d0b42196c26585d5104614bc09182ad0d060dfc1ea8bcf27164bbc37b851d0bb607dc2ba83ad07563aec33d816b10261b3c030873319d23dcc5308a7504350dfe237825d0b42196c297840b01fe155c8b5879f0bb61e542b7837f2005102e264864f08162d641738a05227d102e26486830c7a172420583910316277212ec46f0996175415684c90c9e154c12e852f08fe196c314863d0b92158c53b462988de154c12e865b099611fc29785d5055a2b34223880d0ac7176c06f91610b7a31441c9895716e6158a12ec033099216a43d7881320da1f4c2fc8c39159a305c223825c8bf3239431e85c9087e010c60945a980661a0c3ce8ce90aae30e22a9c46f0c82132c2ea81230d4613cc25b83d50aa611ec31986350c5a318c80c8d7c8aa70f5425b86410baa14bc23f865b0aa618dc22b8d7c88df132c2ea803308de2c5c29785a90bf212dc1ea938b0aa6176c314862f0c6e35f421e880c8bf311bc26485f90f5e204c3e98b5f0c7a172421f906f17d116a6265803308de2c5c09184c90c9e16a42fc88130fa62d7c31e85c9087e2c122fcc46f0d061e746748557187516a62ea882327162f3c2ed8975179500ce2ee91b1215e16a440988190e8e1d643da906d006627ea265c12309921a0c26587d31026206467487b513f1132e264868313b2062c2058b4888df132434184cb0bf100ce264845d006611bc65b84fa8c3302f422191c10c1e172c30c88108c43132458c461f8cb6480230ac4470b9221c4433461385ae0df2303c27323b117c6456836786ce1f7a2d4c4471301160623184cf1776337c40987bd0f3a1e9c7ef454d8e12350a2a5c68f1145147e96687e4847f0b5c11f450181a228ca11cc1b904710e0e04c838289b702545f944d1818643e2259cf390cad04560118114894f05e45f2447f8bd24b9a22dc331205d11363438b628893014438d44458c5a230a21fc6851f7110062be85f087f7172c8fe438b8b9a3382097c533025d0e0e04d8fb6863314bc598429d997618848fb41f9904e1e3a074c5c9159902f60fc80bd01d22c2c1c1864111120a745878a8f0ca207e405e80e916160e0c91a852f0632205c16988ef04064bc42ed86a90d4e0b6c16384a122810a765878a8f0ca203a4585852f0632205c3a580bd154a0b9c35485db20961c1208dc2db0db103a658488dd017a07e41c59235151e0fec32c80e9154a195418c93b103ba1d0414e807501ca2bd2074c2d30406435417b811b01d2050416343fb8a860c6440b80bd0bae07e41698b0f0bba42548c48aa505b6080c3ba8c5d051209d4376438b83f200f4586431986320e0a0b2c16512290e0e0fc8b0d007a2c2218cc6df06320e0c5478b0f03f202f445c8a4315fe0e2c5858b090a5e07e405e8ae90c7e290c57f86851172288491a85c90b222df455288ef25e2176c1fd87770c110e2e5878a2103f202f446e85430bba0e2c0b282db16121dbc2e48c210396329c304438b954a03fc661909487072c2405e81f9151e196418c8ae90c7e290c57f845f117228843e687c120fa2c2c296876d0396143c5528655103e211c3cd431996122b6c05e87c10bae164418c8acb151e0e0c0168ae8870714ac309861d0c3e14b458585a10cb62bd4574807501ca3cdc39e8793053a343c23f43198b961b7c3be87c11cee0d9c29591cc83f30b8456d85cb157207e458580bd0bae0c64552868707164a9c0fb8383161a18ec345874f1fca2a3a1c1c38b06322a9455c81f916160e0c5848cdd0eb50e2e18c8e6f154a1a1c1708adb0b962ae49338ae8870303fc8b8902c863307e458580bd15720b8456d85cb17c62c3c3418a8f07020c6440943819082345a171c7590f3a0562170c2e10b222c22170c2e1157207e458580bd04e617649538be303ee2a943a28a8e85c32c242e4863d15722c3c54782e50ca21a0c0fc8b0b017a0b8451082e3154a23bc2ed8ff285c707e4585852f0b9218f43418ab916fa0e0457f42e183f22c2c29785c9151e2c3c55c80bd05c207dc1018aa5209a0e043a7881b22821f4a170d2ad1076176c13490991a2d07e62c48ae903f22c3c55c8a8f161218fc37241f9961202f417181f9161a17246e18ea10fe2072c3de82e085c707e45868647154a1a1c41b8b0883f32c2455c8a8f04e607e405e82730b9247b43b681cb05c32ba499f850f15b507e60fc8ab8817b02f4585858914a22a3c4718b08817b0b8452f80bd161a09fc38681d11e86297c584827f0e1a07443e542e185c202f458686cf0cb619f40e98b090e1a29f42bd838b15950b86170870d03a2354a170ca8f00ea2bd40728a51017a2c34137867916121c340e885911d6e3d1488480f2817b02f41478b08817b0b84585864714a2161433087f10ff61d8c584803d1ab62ae455286dd1f9a438c16882db0d0a061457f896b0972044c8fa80bd2395) (ReplayFast.packedGroup 6 0x1b3c0188659008a0dec46c8e85107234c44868f0708160ef2022c6cf0062029c32c913124062d5404084bd013d00c60538081097a036c25a869f0d36480c07383470d9e190406c80311ba2141491b87d10cde147402284c5077a20c4023817b2501011e1158047135e26d49b889b0808b04bc6dd403181b2028c04084b5097a1a7c90184f3014e051c2278031063e448c6f1403181b6039c367830d067a0f24809803117260e6c26981f1004a004c53490f900ee33d4680923719aa1a941298163084e213c22440318d9e0cf480983c901b6039c1a3803103e209041e08a69038620c487c40318d9e0cf480980a7079210f406d857b0cde0edc01888ad07964c7c6a38a690b92065c4c740318d9e0cf407383470c8233d4680816d0386456c26880f300ca08ac48f910919aa37d4106803119d60114211841e838736b423b8e7281b3028c04084b5097a480c05386410a2e03640f281c301a60714234824f078503660538e87013d028e0538081097a480c07380d9065e145c0e580db11b220e41de9241084a22b41e5931f0146351a06cc6cf01ce02041bd869f01b2088419e437b8a0a236441c84cb0779088625a869b2406051c2278221202644d2120c0db10a24c7c68040d9810212f406d904707110206367864101020bb40e840818d9e03642918f8b014e165c901837b0cde02041d58de306520c7c1b9824109d6116c5cf817b24f2036a22dcd53068e17843ff43ab8d9e2d5422d84ea81031b3c06c920301ce02041d592db03c9020605386cf01b214a42cb86411bc611e4040803507110dee23d80d924060dec449445b875640fc0f2437b83be1b3c29184c10a5210f42cb80e706f6246c01c845a83e335141e481f088f71b3c06c8529014e004c901802703ca148c260843d0b2e190446c8de308f2020423d8aa903be347422d447b80261b3c06c8529014e11ec901802703ca23646f1864108f2020401083c10cde090468e84eb8d9e148c2608529087a165c22dd23705de13aa120c6cf01b2148c05384e108b60902275c6cf0c8218a42a98e8c88f71b3c06c85291f16029c90180e70c8213ac0698b93004a004c0ef80dd11b223f423c9013010235141778a691a0608e667781ed19d903660cf80a7065e0c8490180e70c82178c23d85630bf207040dc8b5503ca099400881c500ee08e43ff86470cde03642e28f890aed191e901837b112518a617687fe8bf3029c1978de3246a07422b1c02711b2158a275d2030d9e13aa2f1c19f014e0cbc901903f0fea158e0f28de289d7132c1cd844f1ead034e0f3809b01a511ee91a819f0d9e0d1c2cb81d108f63a341e580e51d6911ee18d847a81cf01d4367834701ce12ec2cb84eb03a2178a073c34701ce374427581d10bc601d218dd2dd039a22b2073c0e7096e258c05e86cf0c8222e406d9091068e029c03a831b065634c42b184c91a8e46ac51440e789d60d1c03a80e703a212fc16a80cb0bc7354c2f0cca324f5158e7518ed301ee3cba275ca430b52250c25f84eb01cf039c8238d3122823712073c0db068e01d491b80e70ac513ae4a184bf01b6176416980750c82374427592368b53176416982928b2f3a1c6e885228aef3a347a68d468aeb09bc96e456fa386134431c456389ce371467f8d1b13fa03941e54553915a351c5dd931e8a3b1b8486244fd83820f2411d44cb886e36ec2d087fc88f707447398e8d08df039493d4347868e036c67f8347143a01d40688ae4849f19bc31c409f81b601d491b832f1bc5019687c800f00ed011604f80651d1e1b9c022824e884b33c4682860119f9102e17d8a30815f0b9c05743cb9372165c50843ad81b633fa1c4d23700e90bd688482f4868f0d1c36783890c3e2be21c4c8b90d9e0eb425e819f1f160e221d6c459158e02f42238dbe8757448c8ae438988a63faa1bfc2db015d0dce892888086bf236441c8892868f0d1c0ef8afd0d9e19ec3188a8b03ba150c2c485dd015e0b6c1738aa1273e3dac8fa81e902163dc4886928b22823db21a3caf70af62a2c4718a4d0d9e19048068ad7068e177457e82bb017a105457243478b9215ec545857706d62b9210dc37106bd029e10d80a684b30ea486c421b843609647b18aec84b33d8c57c86cf1ec619fc31782591fc22c645498347144a2a4c03a80db01ca1dc473984c10992133c8ad80bd235e2c0a1a3c45d04b22da405e84c9211e1e143c8905500e909667b18fe1014e09641a38b1906e62da405e80750992186445c8ade86e709647b1931e868f3d8c12c8af881470774051425da2460f2419c4259814e086e36786811ec607746ae932b03d2448c0f283c90022008c97f90da814f3d8c367867f1526086c2ee8a8b0d061a042bd8643014e2a2454887bf130e4dc475d8a41150e35b405e421b9fc22a5a0c6cd1b1b8a11dc6d641878b1a161481980e5185505fe5008a0882cf283450581298b1a2c5a093c6c909c2452c442411584b6096205bc4432381011e50589b30252277a019c4c90d0600cc459803307be172c22180b70bc6178427986a3022a139c410848f024e062c0c68187008e4bcc2778caf02f605fc1738c8702ce31fa023c433086e32fc65c8057008e0f2a093c6a309e6045401983df1042110c0918f5d1919045601983df0b96110c05b85e30bc2177427984c9198e11641ce811509fa))) (q (q (ReplayFast.packedGroup 6 0x40418085010e014c02b8939129e267c4c68aa50b9606d431f8c8b18fa035463a40eb81020ae4363868f00da043c18c92f0818f014c02b8051132a26241f687691d210206040822705721b1c07584ff0d1e04d40368641018e0a7c4178113021a12a414d83db21b606fc61b86690cda19ac47291971e62161c1e18146853f031c15c86c70102072c039805700a215441a3829f12b2269c0f0c3ed0c7a078214fc053053e24ec493899112fa0b7c8f5429f8a0e089c27f868f0c82015414f88e50cb614bc1ad89e7065216841df429f839619340298055053e0a94264893120e6245a1a3c073009e042c2e388e5068e24ec49882a5127d0d1e4b48551068e17cc4d3434792d217cc029890712ce47bc4c842a580ae0144296885306d625742c08960818f0ae43638081044e03ac347806d00e60834320807d01060214043804f00a624e44a7899f054a266431e80c7131a06d4552810b0b8e23942c08976818f24e40298055105e044c254829b21b62a940df85db0c86242a040c2b90d8e1a3c039804f00a601540638081127204be4cf82a513322a94341863d222d031e03680730de2042c08782030166171c062831912a1020602782b90d8e03ac347806d00e6031c04086c709fe1a3c097834f077e19cc1de40c785721b1c07584ff0d1e04d416b80c7004e009429983db06aa1d0c1a385b906be3b0c2d38bb286bf336433a86731b1d0d1e87388f4818f013c15c86c701d61a3c03680730103031c47a808105362ec41ee408180e6020420b810d07b230dc80940c7826a050403682d70c82080411185bb00523fdc06386390cd2196c33681e91e750ca62428d748573050432086128567086435042419abe090214fc97d123a251c4ae836b05710a5e70c8e690a9e394a120c12d0481099635288a704e224fa12cc05100aa0e2a129c8830ca241ca127c91311e6377c497424184820b4446288b710fe22c4343863f00a201541c585cd1ff1090e3a58737071504ce1c591f321c504b609688eb118a190409982191d9a2162120c219245d04ce09987130f1201d431188ca8267014c0288133046f034403a41f19eca1c3a096c0bd025a07c44694221890a00c20f8c07500ae232c14f88aa825b23ac03a86cf0c82231410c91e5017a216402980510316034409687130f12423c465419d91ca014402a819d0442384470a85b90a8a38720cec8e503e2014402a8e270b720672110c0510a8e152472b85b91c4107c602b8051219a385a0f0c77f1db5077e10c89a083ab080c2eb838701f23b5c2e041c58b2a1a420e1c65f11a106362c6828f007a06340e185cf18620dac4528685038a292c3788ae6838b173c618836b2286420c54f41c38082199c3f88d51038601040c68a4900820a3c01e865f0de22f8c259889f17dd070e33387f1008236dc57141af882e0b5c25c83cd1dba0a6a0cbc593035d06362c685d1114a1a14308818d032e010456c419792822b9a0c6c5d1114a184461883610cce1fc46ad828f0fee1b7c01e818d032e2ac44a08ab2832f02f433387fb0ec6438c0c98074831b0dbc82782b3153105b625b815e809b2bdc575804d15b9058e25d88ae829f017402f808d011e38020a3c3031639050e06281d4820b11642ec88ce81cf20fc69e40a7801a029a06cc2a70d61034e87d8242818b009c04040a7803e027a051d2b70cc502062eb85350402020204fc69b03aa414a040c5bf2702170a03bc52d0b061d5a032c19925d900d69029005186500c603286cf0cb619ec03b855d0ace029c99581c1006a039c018861f08b20dd41a3864116ca30d403a8acd0ade48dc6df8321065e0cac0828d9b1f0a02041b58011004e2e8c4bf408186ea078484f8f85012e026c5cc8bc309de149c26487ec80ef019407386cf0cb6190404081d105a601dc11b822d21de1bb45ef91e51c8501de03a83470d9e019404083a921f2187c03b40818d9e019430f865b0cf619046428081238613440798b6f16e64422040c0a7190a0cbc1c480358d9e039c96a80db04b202040a1814f00d600d4070802322aa43146f1408180ea1b3c032861f068e433c03bc0e7006211641ba8ca319ca368c7df8b3880cb029c03b866f0062039c1a38641010202f403a80a300ca2a44588809f15b9028e03a8a8915da027c56a4065868e039c0328a8726e22a4a032c075068e039c01880770af602f40328adf082a188430c4065868e01d4072803101ce01dc2bd80bd0b4e1b3c29681dd1316028c3dd8fdf06c201946b340a383ba3fbc39d87c723620a5c40f91bb15c5027e07281dd08863b440628f6681030d1c0738031262a03cc03b85a707621154216818c80ef00c407383470d9e19ec0ef862f013e028c1af88fd00ee020413a80d3104211545368429085607c41e0883116d6371c6e281c3183e48ac53440d38d9e029c1a380e70062027c051835f11fa01dc18f832906e619ec31683c3078a2e5404c85d70dd1028e1ba8459222a2b342c88fc117862e648578554813f0f2413281e71d5e3e1a03bd10f00ed020601880e701e6026403bc455078901960328c4503cd0196069865b0ace19ea023c3bd1fa100c602384bd0d9e067c01880e72239011e01880e7008e03cc7438dd10132114c0a340478062039c1a3837500ea0eb44f683cb0be215aa022cb7b058900c6040920301ce) (ReplayFast.packedGroup 6 0x6427a844300fa013c49f8931098e20cc49b407d911a229c41984c71131013e02880550265006e029805502ee3bdc27f8ef3009e006c77a404f802e0004320801902ee014c02a84f51db208640a4401b80a6015433b8eea8033014c02880551272267c552889d048640b200bc001009e014c02a8017228e006400d8d311cf616d42dc8ef713c63b640bb805300aa16bc27f86891de63ba427a893904e2227200dc019002e00043638641003601f438f805500a63bb40bb85af0b6a05243448ed91dd20c3c45b407d802e000400c801b0d7601540298ef900fa08642df407d80a60154297853511ca2e54777854f02e23b9200dd1470cb219042dc871f0302128c8964019802e4bf4698890d02f20c0200bc6c70002190400b801900360004029805700aa3bc412f807d0432033a03ec05700a601547788001003638240dd8ee303921bdc77385b10d1201f200dc00100a6015c02a871f00363bc437b82610b6216dc77381bb0d123b8c03ec1eb1df5006e00080170d8e190400cc13f02820aca00bc6590c82015c02880551c4637d400b8d310e3e08c42d885b72769005e363865900a2015c02a8e231bea1904704912d038e35a472d9291066a05f4728827f1bc211dc52d8e2a8003190402b805100aa000403e8017018e00647118df5003634c473d923b094e03240ca401b8036000400c8df500a2015c02a8e2301062f74723408380ae006402880010106397c03e8017018e03e472d40838002014402b8019002e37d471e8e47003601f40908de1018e396c04084771ca239641a68e4d01aa020c3aa40d580a2015c02a93491c45020e028805700aa388c2b685611c2e397429b8e0f22fa07bc715403b81aa333200dc07d002e000400c80c714ca014402b809b1bea04846f08e5b1a46391c00d843901be394200dc05700a2396c07c8e5e8033031c00b807d000219040288019013602648a3843508620c1c01d801b0242457c0d585bb0c72196c08588e503d2043c14b4019818e005c03e80010c8200640bb803b010619645178d31094e247a041c2d702ee020c02880551c7a387c075827d107503ae02a805102ee04846ec8e250a0e388406fc4770101020e12d90288077031c00b8e7b0606014400080551c52031c73d8e25002e01f407c8e1e8033031c00b807d000201442dc8e7b0032196c18188e5172a07a400d82970242020a00cc0c7002e01f42dc8e7b0c8200646cc801b22be06ac594401b818e39ec00b807d0002014c0288dfb1bfe03e46f94019818e005c2dc8e7b00020b5c0298051003212fc92b801b1bf637fc6f986a511e1006e16b80df082e0004027816f0212006c014803b2075020e087810a8033031c73d801700fa00040288507125a0f740128105024248ec0858081021e31ac6f28e531c9e11d400c80831271006602b81470f5a13dc0758959132a0f9c00c410f8102014407c8e5708ee379a085c0511c9639146ee847712ee26242638970820b031c73d801700fa000402980511bf637fc07c83031be503e63528081133e130c4ca40c780fa0004029805100aa031c0bd81811bea37b42dc871f09cd031e03e80170002475481586411bea1d0c8af8231004618e4274805100ae026c21d84370a5e03e447240178002005c029805100aa042c88540178002014c02880552216031c6568017057e484c41d401783fe031c00b82071076096c5de4017821e000406382d70c8206dc2ea80171d12092c2a54017809e043c0cd8017097e0fcc08240178baa013c00b8eb0818f01f400086410222031c32c9147123e080c09782bd02ed031e0638001034e4944909833e834f000403e8111025f35945de85b517910446000805100ae01541018e2281f309340f18e16818f01f40008d65010f03141ac407d8de201f40008087021a176402b805100aa0f544148eb116e2388a043c3d51be901f616b864100fa021636381de80fb12e400082d700a6014402a88b7010a01f46f692571be60a6c6fa805300a2110c1ec84551bed02160298055025d020e592899e810324d44c482df123901f6088810d0972000416b81a702b643642eb88a280030b5c32080010d8e077c03988df118a234c02980570d0a1c3c31e87a320d622fa000c073041a01f40418085010e014c02b80550102031c00080eb1272253c4c68aa50b9640b40da874d0c1e2012075c05300ae014402a81470ef20fb40df8930818f267c063895880030b5c000806d017a013c02980551e4a175c07c82030c6a0a2c27f90db1de60b1c2468a371db213d477b4081800201cc25c808101d601cc02980550de222dc114829f1de63c14113822304be3d441e6429f80a601542218959122e40b43a7881b2662251a114c0730452110c14dc95905be245a114c2d70c82014c02b80551e163bcc11482230b72268477e8f130bfe3c0433a8f1081d713fc98a9242810300040368073129e172c378899f0d0624e40298055154a40b43a7881b01021f3c26087d31209020602980550402320c345400185721a3c363808100020434088806d063216f42e18201000a0a6a000c08105721b1c09a813b00e60834091805300ae014402a80eb024200040a3877907da24c44ac81bf922e252c831902c828f014c02a90b501aa24dc4ca902d1241035685a906100a6015c02a849909360adc497400180fa)) (q (ReplayFast.packedGroup 6 0x9bc10b405195c2289c0318a5680770c840d440178d3a1014942875102b5000600080170fe200ea027c50f1c69005e00b8c9d0001006e2ea83cf071a16f200bc017117e000402088de802f237c1ef87ef1fde1fcc3b287470e66005c000805100aa173c00d828f031a23ec0278fe51a2e1a8c48c85db00a608744484053802e0c342eb8203177a1bc403e404f800218ec4b780952526258201dd0710002192c32488fe8037015c02885cf217d005e45b8001007a237a000c03b002e000443f40198e2e1d8487140018002073446f4001800209b40288055042a1ce438b872b0e6e1d7c398906100a6015c05e88ab22a623c404a801b11a500060008858802f005c00c8001025a014c02b805111a622dc42c80bd118a117c0c78130802f006401d88d300a6015c00b801b8e1e126c231895c802f23143d2874f20c21a1400b821911d6190402a863f11563f9445882cf02a64e3c45f401791e2006c05e812d116e005c00c8551010a020c4ae80850106014c02b80550c7e1c3c22f90610702013c9c78080810b0064469408380a6015c24e87a31032133c231805507021cbc8f5916b05b6176c5de88f28103175c4758293117d013e167891c802f013c3d18016809f0064000804f10e5005e000885d0bae006c43a812d10c60064475874d1032005c68b82cf0406176c149846c80fb2d5c89a404f80a6015c24e886e80370064000812d009e218c43e887300362172027c12d0032014c02b8051009e265449f818f0262118c4c4404f8032014c02b803b0e561c44830849911a5006600c88f111d60004096809510b222dc05e872b031e1c5c3b08c610e561c643dc8d310982497200cc019007704b445b401980a6015400c803b0e561c4485a902d1fde1c543be87190d06015c02883ed009e254c0558d7311e5013e31e81b080770064341800100ae014401d80ab10d2078443b403b8002006442f801710de1d3c1c24019825a22dc2eb868311d6006416780ab0076253c4cc85cf0c7a015c02887eb0efa0fbc1b58ae8807712d468c40199162014c02a902d0e8e4d1200bc001025a014c02a885f205a218a000c8eb025a090400c88d3002e00ec65680010d0a014c02b887f117e23142e981f0807702f445b801911a622ac478801b85ca014c02b8499218e496a00cc01705a21904042801700020dbc45b801915d2267c44e89050c7e29c41388c3c803321fc02b805100aa0e2c39c877f07da22fa00bc019002e000402b80550606006c01d8887125e23cc1728f7504e2020c7c0403b8002005c00d805300a2015401d88a712220b741218ec48077000400b801b00a60154816874f103600ec482933111fd00ee0298055205a1d3c40d874b0e6e096444e90571129006e0298913127e24e447c87e10e9e206c35589348033014c00c84c1003600ec48988f90fc2437c3e9403b80020064260801b0076005c027824e8077014c02a8253110d006e00b88f08033005c47880550036006400b803b12260c0c47982e51eed00ee00c805500a600ec3279073116d00ee49a80170002006401d804f85be01f201dc05300aa222c4438253114d006600b8001009e00ec00c889d0992225200cc001002e013c01d8019154a132448e4019802e000400c8001002e013c01d84c700a6015415a874b0efa01f449b83d50e5a24c203ec05300aa0ad43a5873700a20e2a01dc05300a2015449f88a7007624ba027c0170002020447884c9003100ee12182b48037005c00d80010b721bdc2dd803b009e01f406380cf11ca2e5442840c7a00e23941ca885080fb04fc2d9864102821a842dd8689026a34ac3398c23116d013e00085b90076013c0288e691cc2180413f8e30809f00ec2dd85b30b7210a427f80511cd2000437b86891c6217fc733845700a2033c1d8829711c900ee2dd85b3000216e437b801b002e013c03e80c700761a24064403b8002005c00c810d274a154406788e50bba265401d89a6819f196c4cd40c9885216ec2dc86f70192196c2b885a108ad03262dd8d2b0b720324419812101f22e5408540c991ca06ac2dd8d2b0dee19040288eaf04160b0401180ef172a17740ce893f114e2444996866f04e227fc7c140c780fa013c2d98001003609fc0008017003234ac3208051018e032427a86010bfa38147198139026e4d02064c051018e180471740c780a238b41328e4880fb013c2dd85b3000216e400d80170c8204fc0a0813b026a13fc35080190d1201f409a80c70ce6257a063cf290c023c7203ec5b30b7616e434486f709ea456c0638f1d12063b4407b807c818f19cc33b866b234e23945ca882a80fb20941388834809f006c0288001002e00642d985b9009e31bc636807d087a031c26488951cfa24d2063c93f1cfa229a03ec5b90c82014473184f51cca383409c813702de1a840d586730cd6464c88f8d78809f000400b80190b7616cc2dc86f70c8204fc0a0813509fe1a84344804f09ea3f4c339866b1fae469c4728b9519f5013e4af86731e65006e00d85b90036000402980510b6616ec0278dfb1e2a13fc78786890c023bfa027c01b0002013c03e808384aa09da03ec07d09fe014c0288dff1bfa17fc6f7407d80a6014427f8df900a6014433c8df0809f006c2dd85b30002014c0278f130d123bf42ff8f1100a63c3433c8f00809f006c2dd8001002e) (ReplayFast.packedGroup 6 0x17547668191144e2aac03a82830c89043602680950cba1964321810b92ea312402480410cc22c043f9929281b3196406c8aee81eb12f430940d995d6036402686c90c4a0a3c07a84bd0c26002c537859306ce30c207ac0d9009a1b2414784bd0c4a184c53780950c861a8c1ce80f50dfa031a07ac65d0cb205fa06cc04115d5018e0c68aea809b018c0c680030cba190c35180d920e21fdc3fc86df0f6a4adc05e8b1115ee2aec56e8d5523b21b54968804d0bb609a413884c1098606149a780c7035e294a06cc06301b2063432c89750cba190c83887f300924a4c61c858500c6196432186a3018e0e742419015141d03ae00e824481b318b431788330d6a318a043c6850986461c99e910280c7196432e8b1715de2bec05e862d0b12018c52b89f304de021c57080d90f3e1f7430485db0baa20cc2de93b31609036658b87b707fa2c4a043d3711625018e32c865d162e2bbc57d8a950c86015c0318b1280fb1cfc36c406395560a0c34382b080af18b431887750d6e317a015c375003f03ac033401d803a197436585e70d7e0c8418e82f71292219429790d704ce0d7200ec01d003e015c624802b2246000c58b844b152900ae03e80030d960ce4654806d00c60bb4053802a80fb000c169806d83a21eaa02bc01d0b49007e153801d8d9619640ba801d05ee4b1c8c786be803b00740ba8144803b1c7c73d801d05f245ec190832d1aee0f946c640038d96043416a800303320bec879833a8007007c08682d50cbe1b2c02b84bf21221a6400140578f42007e02b85d7003e0be4036862d0d6e2f1c2de406d8bae015c00f82f70706197c8d080d880c70cbc031405780ae007a032c6c108761afa00fc10d00fa1b2c2eb8065003e4bb407a8b9f0bda1ea435f84450d85019632f82a7021a175c16a86cb067209d409f802f20a612fc043809c80af015c32f82f700ca45ec1908e79231e121c7bd4065821a1b2c00f806500da021e309918f0c4a189c0a3406d821a021c0368073003e019403e869b021605020a3c6bd0866298a0a0c0c5028d021e08682f700fa027c25f814102a2021c01741478f5200a20a0c10d00fa0bdc04f84bf2476042e1d4802e813f0b5453c9278803f0b5402d801f001a016404f815680cb2e7c380810c80af043416a865f0d96231c0cf80650282015c27c84df173e251419e40578cbe043403281410576067c46386cb0a12015c08586c107062efa085c10d118e019415d85090cbe050403e86cb033e015c421806d00e612f416a8625021600ba0a0c2fb17d9019608688c70f4201940a082f916ea3c9c27c41418cbe2fb408640658d960bec8848064821b01f4351810d073a031c342803d026f3e8c09b413b873a031c3428136821b1b2c08682d3242201f401e8b8f02762cd409b413f85a60c941978e8500c600aa086c07d027600f459a863b20e21fcc580810d252504e609c8b9e82771bbc09d85d707f104ee03e81d905ee1bbc18485de827313845df407d80fa00f47d18aa70d0e04de024895481af0f1c97e815700c202f41f68adc80fb0bdc16582cd0cbe0a9c03e8bd28183035c0604135902e1b7c8f0413385a23462098c4c7177504be1688208825b18dc883412189864702088d0251505043e1d08da4821b172469f404395a60b9c54d40018002010a044c001011100260008008821714640528235216504260dc84fc820f0d9c99041058d46001a07cc17902f634c2075c679016903265e28ba481232c04003cae7012209cc04880c70b1e185405e8369019217241ce800701d614e430b8d5f143e129457940eba3da2c1a064cae7061a032406383690b92163c58391ed12121502048c09115ce24242e480c70b1e0da42a087c50e4e47c45274091818e163c5838659073a01d45738ab706d202440188a8d017a42c42d48af306ea3b0206fc03121e9015617b805517c60592063cb07005b00b45648b050b36037c56c80c71609037e06a8b0501be287c07580f91fda2bca07ccb0515ce23443f887bd0b36176403982d71a2a2c0430e85c9168103ae58280d5156e2d4483887fb0ec6108406a82e1160a037c50f8451040a234206fcab704e62d4483887fb0ec627a403a40d5960a00f458040c795ce1a44580402d80162c040168ab70062037c24080bd00ea2a3457980e515ce11743638659226217242c8841515b2031c9c480d504de293c5179305143d037e54685a10cf2033c58140d5817a23543638659020e3afc18f802b0d82475c756817b2212062c6628a1e818f1b1c32c91310c820ab40db80d501b64c0c73a402d95ce18fc3638659061a09cc58085c90b2248b454685a11606031c296802d017a4a8c55180df15b24cfc2ac860681bf172428781cb279100b62eb85910b9209cc573863f089a47b4551802d059e0a4c56c40d5806219642d0867916aa2f9c6ae8b911645033e5aa844a819309bc1398a5c818f4c3c8f68ab681470b4491740858b9a063c74f40838b3a1a5a03ec07d0c4a05b401e865d0c8618c43ba8081913e028c3438aa680fb01f43658625132e1e8203ec0950cb21b2c32e8625162e265c1d3897503a23fec62485a5192a17cc3f58c4114fe302c36f83fa80c71b2c32e825d067619647438c490b4a4aa454a803d1521015e17b86c3178a091202ac2f705aa1b2c101853d177a0b1c0bd918e80a7)))) (q (q (q (ReplayFast.packedGroup 6 0x63c8244141800a432c5a78660827f12dc00340d38ad2002a025c1370016034c32f804106ea012c1b4814080972a2432f800b026e0514020837501a60aa4002813f05ca0d9c56a8f8f16ae114c0254145826e0104002800b0b26489a09fc00b026e034c559818d027e02546ea8593008225040cb8ba882830aa47cd413f801604dc2c980d3000e001455983490f1a1fe48659173166d04de0028b151522034c55d8005026a0b9409b41359b6a4b7a099cc2d026320f45c540d581d24862069c00b007a2bac0748003162a167c86587f10eb21fcc341863b26be294c16980d3017a1b442eb837d1c7212ec003880915b9034e2cf90cb0ff2326c57b40c781a600a2049c2a11a21001e0498ab7000e031a025c4411f31001e03a804b01aa001c25e82d50062032c0058a8d15e6039468886790b3a347a082c0b50015031e06a8031090a012e06a804b090200c4082404b81d22c041ce80c70d46035400381050d9e2bcc05e914100962b9c8ef8a8d26b6039422e8aa308fa06dc3c98d9515b1041655b809396022a3406a8105160e04c4527827105ca1a0c04983108263172406a8105160e0b9431e8a73055604c42ed8b0311de2a8a098c1351a2d0356098827301a904c65828b010b1a2c0409880d501d22c142e485d7000e063416b92cf160e060c5a8916f0bb604cc4778b0282672c145a886610ff61d8c8708041170225045c340d581aa2ada098c0d511a1024686587f10e8e37a4099904c800f2c04048827302622c14546813f0c7a30f4003409181222ada09fc5c9160104ee1b4800a826f1a0c31d87f10fde1fec3bd8fef0ec617ec2904091812204c458241338bb61992098c28f16010246098800b01221a0c5738735160104c61ce80c7143e00c4240807515ce02f40218af282531a0c90e4119851e2aec0028119051e2c5208cc59b0c9619843fd8763196904362be8128821723641c94107854e212a074c641054e316a06cc36b08d5035e2ee8b6080df07f491f902880bb12e42ec807307a20dc4207404381a224ca005cccf158e2b14542800b008612d425e8ac9142e133c3b880748087010c22e863f150a1944351800b00de168c6138aaf00ba04cc54d807526de1cf437187470fce206c1c7405d955e2a1450b8075031207e43114043950a1a8c2d1800b0d9a01bc3208e7100862a6c03a828326ca084439e8ac90eb2479406b400b8b46088402e80d900162e845668ba7158e132431e8b2b0ca2168c32d806f0b9229dc2ed8353255503666678a8505ca0464861875b19d22b3202ec05d159d035e3118a16812733a43ad4081839617ca02ec00b15a603a403785a30c82017499d86cf0102024c54d8a1700662b1a040d33b00ba1774005806f029e1934040854301ae05949a682db19ed035e2d186cf00de1904049d1e511722b245669149026101762a19357159a168c04082d30a5a15f405e816300b9020608c8acd00ee291a037c06f155e04642eb8a4700164d34613912880df175c037405d80ba2b1a037c5a300621a7434d8a47115e31ec56681d10b22018e1ba810724163d2202ecac313162b12016c67919e500160168003000a0174031934f157641d45884063800a0a3a02ec003000a0a3c01680bd269e2a4455d864b12f6326480b405780ba017c109404d85124eea002c00500ae000c32f8be30b4a166c1518d92800b015c16b802d031a3e8c2eb804d00de0014016818d000600240318093254e063404040938bae20bc25c85b903fa08043628ccb060205e40b9931280c7175c001922b0c66018c2e1406f800a00b40c6804d097213047d190710fe21fe43b287b5017a13ec0c2805705ae035c06c806f0d5e013425c809321d903662eb8056812700b40c6800300c501be016818d000602f4031802d031a01347d190710ff21ed43f887650982001425c84fb030a015c16b85d701ae1702031c1f701250016016804d001217541ea8c8100c6138c00285bd0b8218cc31a862700ba186c037884508ae05aa002c4e309ca17bc04e800500b64cd2031c4b923ce4efc464918e809b015c016818d0c762e3c026857b00922004403895520c21e343258b35169a2d640ac85de809b015c016818d171e229433387f100c6227c1718b00805b0024016804d01b21b2425e86130006342432f82a90615036636484bd0c26000c684865f0552059c898818718f1013604a8003001203645a8810b0cc21b2404a804c821702543518599018d0366342806199f204da02bc003038500b614780950d463e8c09d828f1f46268c2cc80490dfa00b43648095000600243518b51018e1664330804d90922ada016c0030cbe3424624828f166a025432f863b0cc21fcc5808d2f02162b72004c6250cb225d402680950d9200240308003005a015c07a889f271220043bd90b50fe23fb45458ab515423de4790402d80c2013404a80090cba190c95b890f0cc6198434286170fe22b640168b010f7a39da049cabb1522417c55340618cb22c4c32c804d012a2c14342800915c2197458b80d918921e0a004c0d9009a025432c8975021a305432c865d162e2c4c2968095160a1a1457d8a9511ce18942ea8643189217240498ad108a204fc55f8ce90fd640046dc87db0e6e0a1c141828506c20db41b1826b00122aac80e910100ae01840fd838b14ad04fe04a8b050d0a) (ReplayFast.packedGroup 6 0x2d62e48067051e024400285d7029e01045ed8b4b0c9619843fd8763016a41445c240b59696192c01686fd000d02b60338091007a00140208ab3168a2ffc2c690cb0faa17743fd85db17f61d8c477905116fd019e1478091000a175c0a7863b0b9e019c01680070d0a07142c680ac80cf0714033858d0d0e173c31d80ada1a20502033c03d000a07145598067163d029662c906480bb01741008c810051028622884bb07a634ea04fc1b9000d024601e81c280d712ac0034027807a0a3c32f8027007a192c2ca865f11a219842eb87f10ff61ef43b1809f00d6072c3b69051157a0244560406b8cbe00f4141864b0b2a19843fd87630fde1cec3fb87cd0fe21d1c2eb82a30606380c560921f1bd2263c14c85db157a076c03592ac813f00f454c80679fd21fcc147803d0082166c32f88d1013e0b5c033409f8cbe0c3415183031f2a2ab2033c65f0fba175c2bd85a500ce227c04f81c10e05027e18682a306062ab444f82e50e0601ae26a8f4680cf192c33087f10f7a197c18682a3060620543ee81cb154e2ab444f8a9d083a14ec17282730c1a0fa448090ef1c6d01961478aba80b71204018404b80960d9202cc4bf05aa06ba01fc0d11d16188a01cc96b000d00b608984b904061bc49628be116f5009e16b88d08043176425d8170803f15742b28158801b037c240800b007e00e400f802101be00b4240800d035a009c009835700b219640e788fd218205e438f405981be00b424081ad0026009c3758021001a19e42b3924c804300e4016803f01be1204005801f00b200840d64059822a019201cc0df007212041ba403981be00b428684df007e1204006881d00ce045401c805b014201ac810869d22c60a8402c406b80b600e403380df007e120440e800d0cb21b340b6895b17a20be416c405b81be00fc240802d0a06002c2ea805b080d00e606f803f090220740168503007207a202dc4cd003d00e632c80df005a1204281850d002e028c02d803902fa0de202dc0df005a14342818017014600fc240809500b5019e06f803f09022074032c02d09be138404e405b9d620d3c9a381de80b3074406d8d49063633ca016c0df0cb200fc240800d0d9a01648e48d4d06ea12ec292805b1faa0a847c6802d1a92065418d405b807e1b3402c80df09020dd425d8525103a1964182860b06422dda02cc0df1cf600fc240800b00b219e45f880b480b3037c73d8659007e12040058fd521aa007c21c815c807f016404a803f01be347481180db0a1239ec2178659060a144c28d848105a2028c2bf84a70b5a056202cc095007e037c68e90230902142473d86590d9a016431a818301b610bc28485130a36016c05d85b500ca1a742bf40658a2602940a6840f08a5016e06d8305012a136c03592850b6a027c2078c9e80b302fc0ac80dd00220a3201fc03f01be142473d842f121a1964182851b0902002c0068095000e019c02d805907fe0fd42018b7501e2028c07c815d00ea212c33c806513dd019e0f580de80cb019403384930171019e0878dae80cb367c1d08da880b70544928805b16e900fe32c80df0a120c1428d8481001600fc82380750b3a27ba01fc0df0a1239ec240800d0cf2065c6bb857519e5003600680de80572d941de800a801b00ac24085091cf610bc229802b0a12003428d85130d9a05ac0328659012a00fa032c2d724a500fe0c8811f027900ae0068481005642f46de810a80570034240800b0d9a00fc0b584bb005500fe00680950cb206fc240800b003e0dd401f8b6d09761764206400d80ce0454006803104f90036033800d0a06299434d869f20a6045432c8bbf21ce0272006c00d0cb21b34047809909be019406480ad0a4a2fd416b8c96801b1204005811503420034010839303c20ddc229801e83c3057c13e41a1822a196404e813921cd04f606d93af090208ac948813d0313062433c884b00e904f609e800a815b243473d8659060a1b340b38481015a02744f192f9110902b673d8659060a1b3404c913917b1019e06f80ad0976144c0338481001619643668a810055019e0568513090212f425d80950d9a36f4033418981b6049e4f78074815b037c32c86cd015a06440af8fd50cf21e1c59040ad81be357c24080950cb21b340f581270342149426f806786ea002c32c801f00ce07840ae40678016007c85e86590312019c0d386790ace2c82033c65900ce158405688fc834300740d041eb8902142453d845283d3120400586590d9a049c0338dbd0bee027438f90d705fa0a840ae80b480cf002c2d38a8100cd07861678fc483bf05445b692fa83b3180466d40f5812a001a074c0e901e907360749040839303a417641c781d229620dfc0e917bd0576074815c837703a417941b981d247920dbc0e9237906d6074849e836303a44d041af81d242420d5c0e9259d069e0748dce833b03a473f419b81d23b320afc0e902bd065e07486f8832b03a40db419181d2353a0c4c0e92649061e074931a830703a47ff417f81d23a720bec0e906a105e6074929482ef03a480640bf81d202fa0b9c0e923a1029607480a482e303a444b416f81d224a20b6c0e907ed05ae074823482d303a40b4416781d21a820acc0e90c71055e87f8a1282a72a945ad87d31885052605e8a271556155c57d4147840e147a0a2c1190eaa28ac5ad8b531666)) (q (ReplayFast.packedGroup 6 0x200483085d702661774078813705e1050e2ed8133800e01044ba811f0265050602085db0bba4e2c078413d81aa02f42218041101a02e202ec841059e01044ba8683023e175c01e877b036e204c02e80a4826f0f1c6b780b8826b0aac05241338ed602e206ec0dd017904c63a781299e42024208fc5c9000501de08f80f1000602843438076823f083406b80a10d0e14bc184857b12ea03a4029406f81421a1c40090611fde17540378007098e17944eb802e80df01bc07890af017101be9c585db00dd047622180ac81bb00cc05c40b586fe0592059c5e70cba1062037cebb0171019616985d7040602cc3c0924700ca295495f405d9a2e024202bd23d005e0144052818f00f6069413d8e0a80ab0144633403d859e175c101805520a600b401e80571142463c17e8a390139015e17f805c807b01546b285d7059e414c059820300ae1e04032803c80af02b413480dd0006080c2eb86350a5e1dd4078810d05b62f041ec85c10bb618243ed87d91e6e3fbc4b6805680ab175c02a814f005a01ba02ac1cb01ba000c5f180f1021a1db43e087bd0fb604740eb8c5f00aa176c0568d550c1209cc05a411d97c6000c31e82030c6a4e843f582a30b4a32aa037c11d0bae080c1678e3b045a01ba08ec1cb000618d4297877501e20b6c3b7804080df175c0a78203059e1e04037806504f904662c7800a822b1534005410f89a627bc11c80f71a1607b4686410b88ba02e2084c0e91afd000e0018b1281f3000c0a4406d800601b2028c00300a100d6001803481e3000c58b40e980063fea06fc003105903760018c0481af000c4f940c9800649f2063c003182103160018c288177000c47640b980062bea05ac003176902b60018ae0814b000c55f40a180062aaa048c003152901ce0018aee80e3000c61940618006311a02bc003183901060018b1a806f000c52b402f8006289a013c82f000d001625d81ae80070014001802718060182001c005000600dc32f80410b4a012402b827f03a2000c0178195066240f202bc0370006012432f85a5008207441538f3a809307040f291232505010610185d7000600dc32f8c49029e00b481b87f70e4a01049238049107608fc0a14049839609a40fa40418cbe00dc62480270b4a175c00182d102120a8c588849101ae2ccc7d991131efd000e013804115222c5400181188083010408e81cb009200dc0138b111522015c45a8269154e390c19f4041809200dc013800500822c445488b15015622d455340418092001c0138a23152204640028aeb00422c5402080bc80cf026c0a340578b160774872889a809f12ec0c34037806e0126013800514a6334458a4037804e001402488ef0bb600dc055804f0e421d541078b14809f14bc9658005009223bc2f5803725e20f4c05582cf004e04dc02782c3075218dc3188289167a1b5c0dd80710296051201bc04911de17ac29782cf0406015c84d80271f46001496588d9247200b401b811916c204a45a44037a59614bc46c9239040623bc9788781059e175c032833f0dda00dc0de804d17460244250819d0abe2752032c2cf173e2dec02ec117058d015e017803c8093009c002813700ae017401081350ff21ed403287ef1fde054c27b843d0fee1b7c3f8879d0b3601240338007181e0f1c9728a070bb606cc5cb8c2d0aae28fa033d2cb07c22f3a032c027000a04dc02b805d004204d43fb86df25961d545e7859b00920f8202ec00500ae0b4c2eb805d036e01940138b150bae0b4c0db8067099202f2033c02715ed01960138fa300ca019c407859b0cc21fe43da807305ce1b545a44073804e1b545c14067804e166c42b829480cb009c6069169188501760028027180601742cd937b171901760138fa3000e175c297805d00ca019c267859b0cc206cc3f885db0f3a0292033c0270c762e2c51d8c1b0db50196003805d004e015c00280d50eaa04c402b80d5000e01740138fa3000a175c297846300ca166c55284090cc101962eb82e700c901760138fa300ae175c297863b164e2d245a985cb20e2118c21f8409145603545ad4057800a015c02e8027018a019c4f580b9004e3e8c00385d70a5e1c142de81f7078e141c2b9857b0cc21fc43a3879d181e01cc26780b516a501ce3fd8763004e2e5c5dc905116c1019e29781c1213e17ac3824065804e001c0568755026604d4231806680af01740028027026e197c03281770da60b5c039805708fe4b2c2eb807114ce02846a58cc504fa02ec0634065800e009c4f58119164e2d84515876716a501769658027026e14bc03292ef1d9201745e74065800a009c4f580650173176c7f880271772166c9bd89a4816b2ad47f28b8a815b009c38e8b6080cb001405a862f004e18ec056811900ca2c9c5b08b490b960aaa056c52f0bae16f41ec8705015a07f400292cb0cbe06c426e86d2816b14bc38281c1000a0c0c01389eb026e0d2c6cd40ad844a0b5c08e4091859e4bc4101817e80cf1fe43da87ef1fde1fc43ce8027000e1d5424a83c705e2176c47b8c430daa303202bc52f00ae025c0fe850a8057121c01540419b6a1fe43da87f10f3a1d6471f403d8bae0fc411d40278b1a02b4033828f0122063407480050bae053c01e8041016a2eb486587f10f3a009c01681d5000e0f1c4f284cf1751009e0338041007a02d45968005004d) (ReplayFast.packedGroup 6 0x3b1c7be8f931e063d7c058824921e100a601e82d1079e0f5c214843110c20c9c097919d0055009e023806d05a2053c03281552626011c0a792870089001e0238135000e017c045808d011e0054031819b09d9001e168813502ce009c04e804d016a001c31b8137058a0b24014825f2149001e1688135007a001c0a48511028e218204ec19b05a204d40238099028204b4003402785a204d40b3804700da009c0a28063029210ec617406d85a2081c16482c70c6a4af2013c135016a0b44026806d26262e6c59e8029059229ac013406d8da601960cc809c808f0b440d5806d015e044c09a804d02ce02d40708147028a2e5402f8065233a1154243804681c304d408982d100c605243599272816b04f40a18148815f00f406b8685007a01b407880030a5a31240844079807a2342036c03d01662342032c12f00521acc0134063822604d40a5404b809631242d282a700d9012e06a897500f90046008804b00b60c4a025c0110096019496e83130062145403180e102d20cac03c40638d3a0044189808300960194018831b03a2058c031406580220c4c01885152469018e45680630625012e00883130da2020c02582cd00ca4b7417a826f01e6058c18988ad063607441ba80af016a3c5c7598f4901ee22ea05ac0310cf20c7c7a240af80620cec33c8d5680cb0044189804b079600346a3885b00ca02d498f406580420044189804b059a216c32d85d701c204cc5b9852f25e201942f488d908c1012e025826901de175c0088313079600346a38157015e4c7c45685c912d2196c17382d30106038409986db16e6176c52286ac81df00440258083062600c488480f3062603340c4407984de35da025c01100960cdc823805993c201d2025c01101060c4c01880cd0da219e40259047024d012e19e82d325ba09bc6c04011819a016406a86d1033e12f416a82ef0a4a4a2c0cd80f9080601e493f80110096016c33c807f218a23f2025c6d1097a067c02c8525019a0bbc06a819b080649fc16a83ff02aa012c8e2915b00ea27bc077800280971b4425e819f0a4a03540cd840324fe012a077c0ef01ee34dc29b8d2c81df342c29b8d1280b303340cf84bd05aa055407f80ef22b6041c03a404b81aa1b4402c85ab048e03a48ca804a81df0b540cf82ef097a1b4407c805b097a03bc0cf88c7146e0354368831f0cf219c40e888fd224605e413181a70c66071c66c40ff819a03bc0cf84bd05aa055406a86d11e320cf48ad827904ae2fb433c805b03a2043c04186790ffe355a025c04b1e9d03be1778feb097a067c16a815502f6035407f845100f2003c077838881ff0bbc7f586d1097a067c7c584530806066a07cc34102ce08cc08040c589920b9414e40bb8b1216445ae4071891228d433e4061818a018426180708033037c001400980fa00dc00c80852252006416d800900820b94048400980120c12042c6830d0a03d4020406b8082176c2ee80f1028e4b9202bc75b21c600da00cc0bd005e015c03e80f9014200640358085006d01ae05d86830d0a010409f811b028e175408b806b0c66463c2de4019805e02f40c7807d006e02b400c872880af02f4186807d006e03f407f868504e2046c05680510886015c03d8c64823704fc0a3814a81ff01f401b802f017a063c08f8e9e81f300bc05e818f00fa00dc08f86871c0e1a2c3ad871901f23ed402040f98d0e0ab405e818f023e01dc056831504e2135c157872880fb00bc08f803d005a028409880ad00fa0294703875b01f21a1c9c790b501ea03fc09440f993e202f203ec131015a00f40508687023e01f48138e070e7e1ebc056802d0012046c01680910d96219407c411b81ea4d7405e40f981e200b4365803d0142046c360407d805a1b2c098803d014200bc07f80f902d61a6c004816d01e2260c05d802d012200f4050801d00120b4c3658139067a0b6c762807d0e9105b66de9383039a11820b5c02d0d96072207cc03d01421a1c08f880120c203e2098c03d01421a1c016802f023e200483081310d96057c09f8073001203fc8bb84c10d82024416d805c826300f4050811f026200bc703875b017a27c40524131805a00f40508687005e047c07a802101fe0294098868a80170e7c00541658746002a0aec3a50015054e1d0800a82a3111c005414d891e13c2003c4ad000d052e2578006829312c4003414787aa001a0a2c3d9000d045e08b800682870f6c003414189b2001a089c113000d04f62328006826f119c00341358972001a099c4b5000d01161668044814f0b4c053410d8b92478206ec5910d2902ae2e48922812b14cc10d4081836a41f202ec687224100f60168081007a001c5f180f100ba000a040c02d007a001c3428be301e2143c00189750101017606f8400807b0254055803c805b0434016802f0bae25d4020811f026604d402e80a10556029416981b701b9043608f80410d0625d43bd87db0f92000c078810d0c9a14b42ee853f0be607643044135823e01044ba8133028202ac05092af012100b608f80410d0625d4099802d02820f54503843d229e468a016c0ad026602ec01680a10bae25d40208683023e1fac3be877b0eb6000c09a85db0bba03c417883c701be202c1f580bd0c02035487080a4826b04cc05d802d014201044ba813d023e04d2099c143000e01044ba8683023e))) (q (q (ReplayFast.packedGroup 6 0x14018899d00560ebc757929703ce00b48e084c111d20c7c47e402b8002006c005805b017a110c015402d80022a4405d84148057000401586590d9e44c400e80750822039c68e92d501523c1c86285308057000400586cf0cb244c4002801d00ea00c41da883116d6039a013c01b002f005c575401b80020044005805b017a006c5258af109921b543d986df07f61644575401b8002004422e800b00b600144878075017a110c00c92f50eb21ebc36a84c91006036200ccb15152213248e040038002004422e800b00b601d405e80190036000c514402180020044005805b017a2bc434184c912d222ca00cc0010022002c03a805b017a2a2400d8a10802f0004008800b00ea00c43678659005644c4544867901ca164468f401195ca001456b801106d62bda008c0010016016c05e800515ae110c0188011002e0ed457b85911b4d005e00080310016016c05e800515ae110c0088af70b223702008c00107720eec914400b800200c424280110016036c00b86790031005e000800b01b600c4242801119e5002e00080750062121400286cf05aa03540cf84bd0016038c78c8d1900fe21ec0c08021020a410c00b4021886e06b480d8d1d1095002e04180010062121425e82d5019619e40cf80d500ea001436789ef1a3a02a493287d706864314005807f11f9001600088b9000a0084000807500b602f457b8aeb144600bc548402180660014010896915ee2bac5298b1501061734341826f2206009c8824021800a2bdc58a8021017a05440168251242a2032019c00100620034242402d95ee288c0198aa68037062c021803f152d0016000800500ea036c02d80bd00621724016801b0b2200d40c580d118e23a0c74c80dd1fb640d41d983b907763a547498e97094a2934034894319aa04fc37f850102ea2bf201ac00103a6016c05e8a1d144a42bc5148b5508962842017c18b007d006e00080310cf2016c05e80db00ea164400d8a1d1422117401784c11ba241543ca87b109f606144f7402f800201d4018867901b600bc0c289ef00022874018867900b602f49d78a2909923722017c001006219e4338802f21f203cc8e18e870752025c0b784d2805f000403a8a1d14220394018867900b602f47568ed5007613244748a288037034400d402d8b220004002807515ca286c0168a8901ca00c4338805b017a062c367802f15e244c47568175034500be000807515ca286c02d80bd0316172431e886a805b0004572807500b602f40e98aed005628b4578402b8002074c57680cf1511001608c80010062121425d802d001a00ac09d800515e100b64a18000800b1a0c2e4863d241a292c6bf852b000900ae0008031090a000425d8011001a175491a804f00561a3490690308057172423980ab0f164e7490740298002363433c8dc08037000406d80310cf2164468140198106340a005c00b1b8236840a98daa8017002c0ae81651b39002e6d3800b1b61005e0ad80171911002605e80010af616444ce8b1515762bdc0628a90800f025c84540058d06014a001c4c9016d000600180410d0601cc08f80b9000200bc25280748003002416a807301721174001804112ea047c5ea8789000200443688005003211c2000c975000e000c020811f17aa1e5405c864f00e6117405080bd0036132400091e9006d009e0088034800f02e400180410d0601cc004811f004e00448814003805a01cc4ba8009023e00a4365800301420b3400380b9005e011405e80870079000e0158002804f010405c864f0d0601cc4ba811f017a001c3bd84c90c5600bc40986a7004e021c035402d805a0024014815f12ea12fc098403d827e06ba01bd1030d060102004c073007a00bc052863f007a047c03e8009006e1304138804d00a202e422e804700aa3e7404283450179015601e863f00fa015a028c63f0012130408f80410d063e74409872f0121013631f803d0012130408f80b9009a261405e404d810a440a023c18f017a049435c80f4807b00f400380a0807b029404882dd12ea1a1c08f880100ba42d407e8fe503ee00f40168029198a20ec0c2823c807b029404889750d0e0b74894803680030e440004029807a1a1c0568073021600a201ec03d014202b446880eb221e00dc023800708aa009c03d802f00a231a402a80c9043d00f601e80a08097361c0058d88806b054405e402b8056234415680410c7a047c01a80bd00de01ca01ac687009614bc31e8037023e03a48a78052805700dc1568076805301cc7b78002804f047405e401b808202f443580b8800f01e40038027000602e406f8073015a41143ac87af017a4dc422180f1016641fc0204007804e00f401484bf032a17543658007003603f403080c7092e1e7c391803501720244020914f01d247ac75e826f03e5009e01e88d1004e175402684bd033e00f41688bed057a4c4c015404d807a009c0cf806704f20a9c426404791a20116059804a805712f40cf8dcc805300f401b4027833601e2003c113000d006e023803d05a2001c01380292626218423f80f116ce006c162819d008e2fe403084871f55006e23f80f10d0a00f4023814f0c6e0a0431a8b3d003602541b082910006035c29680c7082500a6023814f05a2059c0148099061a01b4026800702460ab4193816906660b1443c86350b7a17a421d81e300c2) (ReplayFast.packedGroup 5 0x23642b38d850fd22c8201cc2d1097a000401d887b0072055421b817b0299001601882d100d6363c25e803d0002142428d8065008e00146c2805700964be405487d70af1012e00080571b1e146c168806b097a00f449e815a808f0c8c21580131a3a335c0ad40059b1e00f40028d111b2235dc6c4830f08ee002a018c0010062363c01e8047091636141ba8055009a016c037846f1a91011e6c7803d000200c46c280471b0d00266c7803d00763474039804b072e0e4c01a80710ace026c017855b00122c82039cd8f007a3532028c3a91641011e023813b00a1002605f90d88007000c004400d80062852000c00d000101be001809280db000c060406b81460002034c0030221019e001913a80cb000c5c4406180062eaa02fc003168d017600190e680b7000c81d405780062d5a02ac0031405014e9d7800080a3000c4f5404f800604aa026c00313a5011e0018b2e808b000c38540438006040a00ac0030029010673d8000807f34c4000403d8902000201dc6cd000100de3358000806b196c000403380062aca018c003060500be001827c805b000c0d4402b80062af2014c0031581009e2d080008043000c541401d8cfa000200dc0031531006600182a0802f3134548401196aa0002005c003156900160008ce30229000e00c800100060014005807500b602f456a8011002e2b8c0218a1905aa149c264845d117a00c433c8a8701ca4d6c8e0905502c22a7420d87930f321e5417482eb0eb21e7438387b101f6022484e8ee1026a423c27d80ed0bfa044c0658ea680330004002800315aa0044005807500b602f400b8ae30a4e074c600401780020044002800315aa117431f88c100ea00c43678659003a44c454380e5002e006482a87710f261e5c50c875905aa423c066801b17a619e44f78c570c06201a00dc011000a000c56a845d00ea2a1c00c90550f321b8c16d82f726ca2a7200cc001002e002c03a8011000a000c54380e50d9e1964898801d00b602f401884c109ea23a47558ead063e1814754401780020014001800b0cb2016c05e8a870d9e004456a845d0c7e01d401891c10982130c47490d505b62a749b286870e7a1cfc3ac8623143249b404f4003802e000400d85d70022002c03a805b017a1b3c221802108ba00640018a970242027a00cc0010022008422e800b00b602f4221807509921b543d7875925ea006200bc0170002002c03a805b017a110c0138659003648d4053801108ba47042608a65177d009e000800b00b6006c04080bd005a2a2200dc0010016016c05e80310886006c2bd83bb0051006e000800b0036016c05e8011004e0744221845d00ea)) (q (ReplayFast.packedGroup 4 0x363c02980030d2601b401b90470132030c0f185f502e620ac0278d848007000407990f9003a00d404b802303c601744ea40019b1e00042428001000a009c6c9800300e900160028001017a001c005802100ea00ac00a844b26b6012400d40078002003405e80090022001c5764011a5ae276a004c01715f22a2c003c001017a00240ee80131aba004400381e6802f000400680bd002e01d422e897326d1005e0008005001a02f403a819326d21ebc3dc87590ec6411484790e306c20334520884b1b2201146c6822f08862a1a006c001017a1304006801380260056034802900223572009c005002a01d40c9801316322bf422586fb00922ab2009c011007e01046ae82db0bb609cc0098016802b01d40c98a97007e010454882db0bb609cc009c31702190036264800b15f22a2c004c1dd05ca35748918d84800b000401680588003001406d8cf3000a00040048075000a27840338d848013351c1e582e5001a08dc0194005806200146c7803d007606541ba4005800200c400a806b1b1e00f401d80051b1a041400484cd007214340318047005e0e4c1cc801300e2159c46c8b21008645541f1806100be363c01e80011b0e364426780d2805f363c01e81051b1a026c21c802f18e5011e000804700ae3612023cd8f007a00ec1c9839900e2) (q (ReplayFast.packedGroup 1 0x3cc87c80970046030c0018005003e078a002c00101e643e402e80508007000487c80c31b1e470c001803702b214bc00090f9004a003c01180f3012e) (ReplayFast.packedGroup 0 0xc80012386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28560 : (runProg 6 (evenMask 217) (s28560,get4 s28560 0) p28560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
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
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R (R Z4875 u76 76) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,(R (R Z5719 u107 107) u114 114),Z1965,Z1965⟩,⟨(R u56 Z2888 56),Z6933,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4192 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1235,Z1235⟩,⟨Z2285,(R Z6219 u44 44),Z2285,Z2285⟩,⟨Z3123,Z7070,Z3123,Z3123⟩⟩,⟨⟨Z620,(R (R Z4336 u91 91) u107 107),Z620,Z620⟩,⟨(R Z1600 u91 91),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6745 u4 4) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3427,(R Z7357 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z4602 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,Z5534,Z1770,Z1770⟩,⟨Z2669,(R (R Z6837 u4 4) u68 68),Z2669,Z2669⟩,⟨Z3689,Z7699,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3939 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z4945 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5791 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6975,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4232 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2330,(R Z6551 u28 28),Z2330,Z2330⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7163 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z651,Z4391,Z651,Z651⟩,⟨Z1638,(R (R Z5422 u91 91) u107 107),Z1638,Z1638⟩,⟨Z2502,(R (R Z6764 u4 4) u68 68),Z2502,Z2502⟩,⟨Z3505,Z7443,Z3505,Z3505⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4672,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1821,Z5591,Z1821,Z1821⟩,⟨Z2700,(R (R Z6858 u4 4) u68 68),Z2700,Z2700⟩,⟨Z3738,(R Z7753 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u76 76),Z88,Z88⟩,⟨Z1127,(R (R (R Z5193 u26 26) u90 90) u91 91),Z1127,Z1127⟩,⟨(R u56 Z2042 56),(R Z5841 u114 114),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4272 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R Z5351 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2401,Z6661,Z2401,Z2401⟩,⟨(R Z3260 u125 125),(R Z7249 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z687,(R Z4474 u106 106),Z687,Z687⟩,⟨Z1658,(R Z5452 u91 91),Z1658,Z1658⟩,⟨Z2586,(R (R Z6790 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3577,Z7517,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u68 68),Z5655,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6876 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3780,(R Z7813 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5241 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R (R Z6006 u4 4) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7028,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4292 u26 26) u90 90) u114 114),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1558,(R (R Z5371 u26 26) u90 90),Z1558,Z1558⟩,⟨Z2437,(R (R Z6725 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3337,Z7309,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4559 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5498 u91 91) u114 114),Z1712,Z1712⟩,⟨Z2645,(R (R Z6811 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3618,(R Z7595 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z4812 u76 76) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,(R Z5678 u107 107),Z1925,Z1925⟩,⟨(R u56 Z2833 56),Z6911,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R Z4888 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R Z5738 u114 114),Z1972,Z1972⟩,⟨(R (R u56 Z2900 56) u64 64),Z6940,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4200,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6286,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u62 Z3181 62),(R Z7078 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z626,(R (R Z4348 u91 91) u114 114),Z626,Z626⟩,⟨(R Z1604 u91 91),(R (R (R Z5397 u26 26) u90 90) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2485,(R (R Z6749 u4 4) u68 68),Z2485,Z2485⟩,⟨Z3443,Z7381,Z3443,Z3443⟩⟩,⟨⟨Z770,(R Z4619 u107 107),Z770,Z770⟩,⟨Z1788,(R Z5550 u106 106),Z1788,Z1788⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3710,(R Z7727 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z4951 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5800 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6981,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4254 u26 26) u90 90) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5335 u26 26) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2339,(R Z6562 u28 28),Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z7191,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R Z4400 u114 114),Z657,Z657⟩,⟨Z1643,(R Z5426 u91 91),Z1643,Z1643⟩,⟨Z2506,(R (R Z6773 u4 4) u68 68),Z2506,Z2506⟩,⟨Z3519,(R Z7479 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4704,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5599 u107 107),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6863 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3756,(R Z7761 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4028 u76 76) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5197 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5855 u114 114),Z2052,Z2052⟩,⟨(R u57 Z3021 57),Z7004,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R (R Z5355 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2407,Z6685,Z2407,Z2407⟩,⟨(R u126 Z3293 126),(R Z7255 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z692,(R Z4520 u107 107),Z692,Z692⟩,⟨(R u1 Z1674 1),(R (R Z5458 u91 91) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2623,Z2623⟩,⟨Z3593,(R Z7523 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z5661,Z1893,Z1893⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6881 u4 4) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3786,Z7822,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z270,Z4079,Z270,Z270⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u107 107),Z6083,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3102,Z7035,Z3102,Z3102⟩⟩,⟨⟨Z515,(R (R Z4306 u26 26) u90 90),Z515,Z515⟩,⟨Z1571,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1571,Z1571⟩,⟨(R Z2449 u107 107),(R (R Z6732 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4568 u106 106) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5509,Z1726,Z1726⟩,⟨Z2652,(R (R Z6815 u4 4) u68 68),Z2652,Z2652⟩,⟨Z3644,Z7626,Z3644,Z3644⟩⟩,⟨⟨(R Z969 u91 91),(R Z4826 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u117 Z2863 117),Z6918,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R (R Z4937 u26 26) u90 90) u91 91),Z1082,Z1082⟩,⟨Z1976,(R (R Z5759 u106 106) u107 107),Z1976,Z1976⟩,⟨(R u57 Z2938 57),Z6959,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4215 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),Z1355,Z1355⟩,⟨Z2306,(R Z6335 u44 44),Z2306,Z2306⟩,⟨(R u126 Z3202 126),Z7122,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,(R Z4367 u91 91),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2490,Z2490⟩,⟨Z3451,Z7390,Z3451,Z3451⟩⟩,⟨⟨Z775,(R Z4627 u114 114),Z775,Z775⟩,⟨Z1797,Z5561,Z1797,Z1797⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3716,(R (R Z7737 u28 28) u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,(R Z4993 u107 107),Z1116,Z1116⟩,⟨(R u71 Z2016 71),(R Z5810 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6989,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4259 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R (R Z5341 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R Z6587 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3246,Z7203,Z3246,Z3246⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4427,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,(R (R Z5434 u91 91) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R (R Z6782 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,(R Z7484 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4741 u76 76) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1850,(R Z5616 u106 106),Z1850,Z1850⟩,⟨(R u117 Z2749 117),(R (R Z6867 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3760,(R Z7766 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R (R Z5958 u4 4) u68 68),Z2067,Z2067⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z453,(R (R Z4282 u26 26) u90 90),Z453,Z453⟩,⟨(R u126 Z1536 126),(R (R Z5361 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2415,Z6702,Z2415,Z2415⟩,⟨(R u126 Z3306 126),(R Z7283 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z699,Z4528,Z699,Z699⟩,⟨(R u65 Z1694 65),(R (R Z5473 u91 91) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,(R (R Z6801 u4 4) u68 68),Z2633,Z2633⟩,⟨Z3608,(R Z7561 u44 44),Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1902,(R Z5665 u106 106),Z1902,Z1902⟩,⟨(R u62 Z2790 62),Z6889,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3821,(R Z7844 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z292,(R Z4088 u107 107),Z292,Z292⟩,⟨(R u56 Z1197 56),Z5261,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2161 u46 46),(R Z6131 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3107,Z7047,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4311 u26 26) u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1579,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1579,Z1579⟩,⟨(R Z2453 u107 107),(R (R Z6737 u4 4) u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),(R Z4591 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,Z5516,Z1739,Z1739⟩,⟨Z2661,(R (R Z6822 u4 4) u68 68),Z2661,Z2661⟩,⟨Z3656,Z7632,Z3656,Z3656⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z4840 u76 76) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1950 u46 46),(R Z5693 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2868,(R Z6922 u28 28),Z2868,Z2868⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,(R (R Z4941 u26 26) u90 90),Z1099,Z1099⟩,⟨(R u7 Z1986 7),(R (R Z5777 u106 106) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6968,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R (R Z5327 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2319 u46 46),Z6443,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3206 126),(R Z7135 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z644,(R Z4383 u106 106),Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5411 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2497,(R (R Z6759 u4 4) u68 68),Z2497,Z2497⟩,⟨Z3458,Z7438,Z3458,Z3458⟩⟩,⟨⟨Z787,(R Z4651 u114 114),Z787,Z787⟩,⟨(R Z1816 u107 107),Z5580,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2683 56),(R (R Z6850 u4 4) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3724,(R Z7743 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,(R Z5006 u114 114),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R Z5823 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6993 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4265 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,(R (R Z5345 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u126 Z2384 126),Z6633,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3256,(R Z7223 u44 44),Z3256,Z3256⟩⟩,⟨⟨Z682,Z4443,Z682,Z682⟩,⟨Z1654,(R Z5443 u91 91),Z1654,Z1654⟩,⟨Z2581,(R (R Z6786 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3533,Z7490,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1858,(R Z5642 u114 114),Z1858,Z1858⟩,⟨(R u117 Z2761 117),(R (R Z6871 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3764,Z7806,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4059 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5207 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5979 u4 4) u68 68),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u121 Z3045 121),(R Z7023 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4286 u26 26) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1547 u90 90),(R (R Z5365 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2429,(R (R Z6715 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3325,Z7295,Z3325,Z3325⟩⟩,⟨⟨Z703,Z4551,Z703,Z703⟩,⟨(R u65 Z1701 65),(R (R Z5482 u91 91) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R (R Z6805 u4 4) u68 68),Z2640,Z2640⟩,⟨Z3614,(R Z7588 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4802 u76 76) u91 91),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1911 117),(R Z5671 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2818 126),Z6905,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3826,(R Z7849 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4100 u114 114),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5280 u107 107),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2209,(R Z6194 u28 28),Z2209,Z2209⟩,⟨Z3117,Z7056,Z3117,Z3117⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4319 u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1588,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1588,Z1588⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z6741 u4 4) u68 68),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3390,Z7342,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),(R Z4596 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5527,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2665,(R (R Z6832 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3671,(R Z7688 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z1046 u53 53),(R (R Z4853 u76 76) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,(R (R Z5711 u106 106) u114 114),Z1957,Z1957⟩,⟨(R u56 Z2881 56),(R Z6928 u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1058 117),(R Z4876 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z5720 u107 107),Z1966,Z1966⟩,⟨(R u56 Z2890 56),Z6934,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4195 u91 91),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5314 u26 26) u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6245,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z621,(R Z4342 u91 91),Z621,Z621⟩,⟨(R Z1601 u91 91),(R (R Z5392 u26 26) u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2481,(R (R Z6746 u4 4) u68 68),Z2481,Z2481⟩,⟨Z3428,(R Z7359 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z754,(R Z4604 u107 107),Z754,Z754⟩,⟨Z1773,(R Z5536 u114 114),Z1773,Z1773⟩,⟨(R u20 Z2670 20),(R (R Z6838 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3696,(R Z7701 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R (R Z4946 u26 26) u90 90) u114 114),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5794 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4246,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5332 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2332,(R (R Z6554 u28 28) u44 44),Z2332,Z2332⟩,⟨Z3211,(R Z7167 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z652,Z4392,Z652,Z652⟩,⟨Z1639,(R Z5423 u91 91),Z1639,Z1639⟩,⟨Z2503,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2503,Z2503⟩,⟨Z3510,(R Z7451 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4686 u114 114),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1824,(R Z5592 u114 114),Z1824,Z1824⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R (R Z6859 u4 4) u44 44) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3739,(R Z7754 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,(R (R Z5194 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R Z5842 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3018,Z7001,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R (R Z5352 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2402,Z6666,Z2402,Z2402⟩,⟨(R Z3261 u125 125),(R Z7251 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z689,(R Z4478 u107 107),Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5453 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6791 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3579,(R Z7518 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u68 68),Z5656,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6877 u4 4) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3782,(R Z7814 u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z267,Z4071,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R (R Z6007 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7030,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4294 u26 26) u90 90),Z499,Z499⟩,⟨Z1559,(R (R Z5372 u26 26) u90 90),Z1559,Z1559⟩,⟨Z2441,(R (R Z6726 u4 4) u68 68),Z2441,Z2441⟩,⟨Z3339,Z7314,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4560 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5501 u91 91),Z1720,Z1720⟩,⟨Z2646,(R (R Z6812 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z966 u84 84),(R Z4813 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5680,Z1928,Z1928⟩,⟨(R u56 Z2834 56),Z6912,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,(R (R Z4889 u76 76) u114 114),Z1070,Z1070⟩,⟨Z1973,(R Z5741 u114 114),Z1973,Z1973⟩,⟨(R (R u56 Z2902 56) u64 64),Z6941,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6325,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7085 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z628,(R Z4350 u91 91),Z628,Z628⟩,⟨(R Z1605 u91 91),(R (R Z5398 u26 26) u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2486,(R (R Z6750 u4 4) u68 68),Z2486,Z2486⟩,⟨Z3445,Z7383,Z3445,Z3445⟩⟩,⟨⟨Z771,(R Z4620 u107 107),Z771,Z771⟩,⟨Z1791,(R (R Z5553 u107 107) u114 114),Z1791,Z1791⟩,⟨(R u20 Z2675 20),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3712,(R Z7728 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3988 u26 26) u76 76) u90 90),Z35,Z35⟩,⟨Z1113,(R (R Z4960 u91 91) u114 114),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R (R Z5802 u107 107) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6986,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R (R (R Z4255 u26 26) u90 90) u91 91),Z387,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5338 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z6563 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3234 u64 64),(R Z7192 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z663,Z4404,Z663,Z663⟩,⟨Z1644,(R Z5431 u91 91),Z1644,Z1644⟩,⟨Z2507,(R (R (R Z6775 u4 4) u44 44) u68 68),Z2507,Z2507⟩,⟨Z3521,Z7481,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,(R Z5602 u114 114),Z1845,Z1845⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6864 u4 4) u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3757,(R (R Z7763 u28 28) u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5198 u26 26) u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R Z5915 u28 28),Z2057,Z2057⟩,⟨(R u57 Z3022 57),Z7006,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R (R (R Z4279 u26 26) u90 90) u107 107),Z436,Z436⟩,⟨(R Z1499 u125 125),(R (R Z5356 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2408,(R Z6691 u44 44),Z2408,Z2408⟩,⟨(R u126 Z3294 126),Z7267,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z693,Z4523,Z693,Z693⟩,⟨(R u1 Z1675 1),(R Z5463 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2625,(R (R Z6797 u4 4) u68 68),Z2625,Z2625⟩,⟨Z3594,(R Z7529 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z864,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),Z864,Z864⟩,⟨(R Z1897 u53 53),Z5662,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6883 u4 4) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3787,Z7826,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z271,(R Z4084 u106 106),Z271,Z271⟩,⟨(R u56 Z1191 56),(R Z5252 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,Z6089,Z2145,Z2145⟩,⟨Z3103,Z7036,Z3103,Z3103⟩⟩,⟨⟨Z519,(R (R Z4307 u26 26) u90 90),Z519,Z519⟩,⟨Z1572,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1572,Z1572⟩,⟨(R Z2450 u107 107),(R (R Z6733 u4 4) u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3378,(R Z7333 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z4570 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R Z5511 u106 106),Z1729,Z1729⟩,⟨Z2657,(R (R Z6816 u4 4) u68 68),Z2657,Z2657⟩,⟨Z3645,(R Z7627 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z971 20),(R Z4837 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1945 u46 46),(R Z5687 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2864 117),Z6919,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1086,(R (R Z4938 u26 26) u90 90),Z1086,Z1086⟩,⟨Z1977,(R Z5763 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4216 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1358,Z1358⟩,⟨Z2310,Z6343,Z2310,Z2310⟩,⟨(R u126 Z3203 126),(R Z7129 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z635,Z4371,Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R (R Z6756 u4 4) u68 68),Z2491,Z2491⟩,⟨Z3454,Z7391,Z3454,Z3454⟩⟩,⟨⟨Z777,Z4644,Z777,Z777⟩,⟨(R Z1813 u107 107),Z5565,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2680,Z2680⟩,⟨Z3718,(R Z7738 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,Z4995,Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z5816 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6990,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4260 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1470 u30 30),(R (R (R Z5342 u26 26) u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),Z6611,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3247,(R Z7205 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4434 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1651,(R (R Z5437 u91 91) u114 114),Z1651,Z1651⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3528,(R Z7485 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4745 u76 76) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1852,(R Z5624 u107 107),Z1852,Z1852⟩,⟨(R u117 Z2755 117),(R (R Z6868 u4 4) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3761,(R Z7768 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4048 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5959 u4 4) u68 68),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3032 57),Z7019,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z455,(R (R Z4283 u26 26) u90 90),Z455,Z455⟩,⟨(R u126 Z1541 126),(R (R Z5362 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z6705,Z2423,Z2423⟩,⟨(R Z3315 u120 120),(R Z7287 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z700,(R Z4531 u114 114),Z700,Z700⟩,⟨(R u65 Z1695 65),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R (R (R Z6802 u4 4) u44 44) u68 68),Z2634,Z2634⟩,⟨Z3610,(R Z7563 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4799 u76 76) u91 91),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1903 117),(R (R Z5666 u106 106) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2792 62),Z6892,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3823,(R Z7845 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z293,Z4091,Z293,Z293⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5262 u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6139,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3114,(R Z7049 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4315 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1581,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1581,Z1581⟩,⟨Z2454,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2454,Z2454⟩,⟨Z3385,Z7338,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),(R Z4592 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z5521,Z1751,Z1751⟩,⟨Z2662,(R (R Z6823 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3663,Z7637,Z3663,Z3663⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z4843 u76 76) u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1951,(R Z5696 u114 114),Z1951,Z1951⟩,⟨Z2869,Z6923,Z2869,Z2869⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z4942 u26 26) u90 90) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5781 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6969,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R (R Z5328 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2320 u46 46),(R Z6455 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3207 126),Z7153,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z646,(R Z4384 u106 106),Z646,Z646⟩,⟨Z1633,(R (R Z5417 u26 26) u90 90),Z1633,Z1633⟩,⟨Z2498,(R (R (R Z6760 u4 4) u44 44) u68 68),Z2498,Z2498⟩,⟨Z3469,Z7439,Z3469,Z3469⟩⟩,⟨⟨Z788,(R Z4652 u114 114),Z788,Z788⟩,⟨(R Z1817 u107 107),Z5587,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R (R Z6852 u4 4) u44 44) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3733,(R (R Z7744 u28 28) u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4012 u76 76) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5023 u107 107) u114 114),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z5826 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4266 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,(R (R (R Z5346 u26 26) u90 90) u114 114),Z1479,Z1479⟩,⟨(R u126 Z2388 126),(R Z6639 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3257,Z7235,Z3257,Z3257⟩⟩,⟨⟨Z683,(R Z4447 u114 114),Z683,Z683⟩,⟨Z1655,(R (R Z5444 u91 91) u106 106),Z1655,Z1655⟩,⟨Z2582,(R (R Z6787 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3572,(R Z7491 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,Z5646,Z1861,Z1861⟩,⟨(R u117 Z2764 117),(R (R Z6872 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3775,(R Z7808 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4060 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5238 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7024,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4287 u26 26) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R (R Z5366 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2430,(R (R Z6716 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3326,(R Z7297 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z704,(R (R Z4554 u106 106) u107 107),Z704,Z704⟩,⟨(R u65 Z1703 65),(R (R Z5488 u91 91) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R (R Z6807 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3615,(R Z7590 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z917,(R (R (R Z4803 u76 76) u91 91) u106 106),Z917,Z917⟩,⟨(R u117 Z1914 117),(R Z5672 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2825,(R Z6907 u28 28),Z2825,Z2825⟩,⟨Z3827,(R Z7851 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4116,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1232 u72 72) u120 120),Z5291,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R Z2210 u44 44),(R Z6195 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3118,(R Z7058 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z4331 u91 91) u106 106),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1589,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1589,Z1589⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6742 u4 4) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3413,Z7347,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4598 u107 107) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5530,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2666,(R (R Z6833 u4 4) u68 68),Z2666,Z2666⟩,⟨Z3672,(R (R Z7693 u28 28) u44 44),Z3672,Z3672⟩⟩,⟨⟨(R Z1049 u53 53),(R (R (R Z4862 u76 76) u106 106) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1959,(R Z5712 u106 106),Z1959,Z1959⟩,⟨(R u56 Z2882 56),Z6929,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),(R (R Z4877 u76 76) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z5724 u107 107),Z1969,Z1969⟩,⟨(R u56 Z2897 56),Z6935,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4196 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5315 u26 26) u90 90) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6255 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7073,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z623,(R Z4343 u91 91),Z623,Z623⟩,⟨(R Z1602 u91 91),(R (R Z5395 u26 26) u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2482,(R (R Z6747 u4 4) u68 68),Z2482,Z2482⟩,⟨Z3437,Z7365,Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z4614 u107 107),Z758,Z758⟩,⟨Z1779,Z5541,Z1779,Z1779⟩,⟨(R u56 Z2671 56),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3707,(R Z7708 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3983 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R (R Z4947 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6979,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5333 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2334,(R (R Z6555 u28 28) u44 44),Z2334,Z2334⟩,⟨Z3231,Z7173,Z3231,Z3231⟩⟩,⟨⟨Z653,Z4396,Z653,Z653⟩,⟨Z1640,(R Z5424 u91 91),Z1640,Z1640⟩,⟨Z2504,(R (R Z6771 u4 4) u68 68),Z2504,Z2504⟩,⟨Z3512,Z7455,Z3512,Z3512⟩⟩,⟨⟨(R Z808 u72 72),(R Z4688 u114 114),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1830,Z5596,Z1830,Z1830⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6860 u4 4) u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3741,(R (R Z7759 u28 28) u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4024 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5195 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2046 56),Z5846,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3019 57),Z7002,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R (R (R Z5353 u26 26) u90 90) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2403,(R Z6675 u44 44),Z2403,Z2403⟩,⟨(R Z3263 u125 125),(R (R Z7253 u28 28) u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z690,Z4506,Z690,Z690⟩,⟨(R u1 Z1669 1),(R (R Z5454 u91 91) u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2619,(R (R Z6793 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3589,Z7520,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u68 68),(R Z5657 u114 114),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R (R Z6878 u4 4) u44 44) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3783,Z7815,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z268,Z4074,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5247,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6059,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7033 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4295 u26 26) u90 90),Z503,Z503⟩,⟨Z1560,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z1560,Z1560⟩,⟨Z2443,(R (R (R Z6727 u4 4) u44 44) u68 68),Z2443,Z2443⟩,⟨Z3341,Z7320,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4564 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z5502 u91 91),Z1723,Z1723⟩,⟨Z2648,(R (R Z6813 u4 4) u68 68),Z2648,Z2648⟩,⟨Z3620,Z7615,Z3620,Z3620⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z4819 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,(R Z5681 u114 114),Z1931,Z1931⟩,⟨(R Z2851 u53 53),Z6914,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z4892 u76 76) u114 114),Z1076,Z1076⟩,⟨Z1974,(R Z5742 u114 114),Z1974,Z1974⟩,⟨(R (R u56 Z2904 56) u64 64),Z6945,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5319 u26 26) u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6329,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3200 126),(R Z7091 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z629,(R Z4362 u91 91),Z629,Z629⟩,⟨Z1606,(R (R Z5401 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2487,(R (R Z6751 u4 4) u68 68),Z2487,Z2487⟩,⟨Z3446,(R Z7388 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z773,Z4623,Z773,Z773⟩,⟨Z1792,(R Z5558 u107 107),Z1792,Z1792⟩,⟨(R u56 Z2677 56),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3713,(R Z7729 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3990 u76 76) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z4979,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R Z5806 u107 107) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z6987,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4256 u26 26) u90 90) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R (R Z5339 u26 26) u90 90),Z1447,Z1447⟩,⟨(R Z2344 u125 125),(R Z6567 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3235 u64 64),(R Z7198 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z674 u46 46),Z4416,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1646,(R Z5432 u91 91),Z1646,Z1646⟩,⟨(R u57 Z2509 57),(R (R Z6779 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7482,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z5607,Z1846,Z1846⟩,⟨(R u117 Z2746 117),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3758,(R (R Z7764 u28 28) u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z5947,Z2058,Z2058⟩,⟨(R u57 Z3029 57),Z7010,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R (R (R Z4280 u26 26) u90 90) u107 107),Z440,Z440⟩,⟨(R u126 Z1530 126),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,(R Z6695 u44 44),Z2412,Z2412⟩,⟨(R u126 Z3302 126),(R Z7268 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z695,Z4524,Z695,Z695⟩,⟨(R u65 Z1689 65),(R (R (R Z5467 u91 91) u106 106) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R (R Z6798 u4 4) u68 68),Z2629,Z2629⟩,⟨Z3595,(R Z7535 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1899,(R (R Z5663 u106 106) u107 107),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6884,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3789,Z7830,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z290,(R Z4086 u107 107),Z290,Z290⟩,⟨(R u20 Z1193 20),Z5256,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6097,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3104,Z7037,Z3104,Z3104⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4308 u26 26) u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1574,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1574,Z1574⟩,⟨Z2451,(R (R Z6734 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3380,Z7334,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R Z4584 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,(R Z5512 u107 107),Z1732,Z1732⟩,⟨Z2658,(R (R Z6817 u4 4) u68 68),Z2658,Z2658⟩,⟨Z3651,Z7630,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z974 20),(R Z4838 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1948 u46 46),Z5688,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2865 117),Z6920,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1097 u30 30),(R (R Z4939 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5766 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6964,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1361,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1361,Z1361⟩,⟨(R Z2316 u46 46),Z6395,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3204 126),(R Z7130 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z638,Z4376,Z638,Z638⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5407 u26 26) u90 90) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2493,(R (R Z6757 u4 4) u68 68),Z2493,Z2493⟩,⟨Z3455,Z7396,Z3455,Z3455⟩⟩,⟨⟨Z780,Z4647,Z780,Z780⟩,⟨Z1814,(R Z5566 u114 114),Z1814,Z1814⟩,⟨(R u20 Z2681 20),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3719,(R Z7739 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z4996 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z5817 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6991,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4262 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1471 u30 30),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2377 126),(R Z6615 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3254,(R Z7211 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z680,(R Z4435 u107 107),Z680,Z680⟩,⟨Z1652,(R Z5438 u91 91),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6784 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3530,Z7488,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z828 1),(R Z4746 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1855,Z5636,Z1855,Z1855⟩,⟨(R u117 Z2757 117),(R (R Z6869 u4 4) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3762,(R Z7791 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5203 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5962 u4 4) u68 68),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3033 57),Z7020,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,(R (R Z4284 u26 26) u90 90),Z462,Z462⟩,⟨(R u126 Z1542 126),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,(R (R Z6713 u4 4) u68 68),Z2425,Z2425⟩,⟨Z3319,Z7290,Z3319,Z3319⟩⟩,⟨⟨Z701,(R Z4532 u114 114),Z701,Z701⟩,⟨(R u65 Z1698 65),(R (R Z5479 u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R (R Z6803 u4 4) u68 68),Z2635,Z2635⟩,⟨Z3611,(R Z7578 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4800 u76 76) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1905 117),(R Z5667 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6895,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3824,Z7847,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4095,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1210,Z5266,Z1210,Z1210⟩,⟨Z2204,Z6145,Z2204,Z2204⟩,⟨Z3115,Z7051,Z3115,Z3115⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4316 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1582,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1582,Z1582⟩,⟨Z2463,(R (R Z6739 u4 4) u68 68),Z2463,Z2463⟩,⟨Z3386,(R Z7339 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R Z4594 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5522 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2663,(R (R (R Z6825 u4 4) u44 44) u68 68),Z2663,Z2663⟩,⟨Z3666,Z7654,Z3666,Z3666⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4847 u76 76),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1954,(R Z5697 u114 114),Z1954,Z1954⟩,⟨(R Z2876 u120 120),Z6926,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3895 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5788 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6970,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4227,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1365 u28 28),(R (R Z5329 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2321,(R Z6495 u28 28),Z2321,Z2321⟩,⟨(R u126 Z3208 126),(R Z7154 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z647,(R Z4387 u107 107),Z647,Z647⟩,⟨Z1635,(R Z5419 u91 91),Z1635,Z1635⟩,⟨Z2499,(R (R Z6761 u4 4) u68 68),Z2499,Z2499⟩,⟨Z3470,(R Z7440 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z794,Z4668,Z794,Z794⟩,⟨Z1818,(R Z5588 u106 106),Z1818,Z1818⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6856 u4 4) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3735,(R Z7751 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z5042 u114 114),Z1125,Z1125⟩,⟨Z2030,(R Z5827 u114 114),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4269 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R (R Z5347 u26 26) u90 90),Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z6641,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3258 u125 125),(R Z7238 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z684,Z4462,Z684,Z684⟩,⟨Z1656,(R (R Z5445 u91 91) u107 107),Z1656,Z1656⟩,⟨Z2584,(R (R Z6788 u4 4) u68 68),Z2584,Z2584⟩,⟨Z3574,Z7503,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u68 68),(R Z5653 u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6873 u4 4) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3776,Z7810,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4063 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5239,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R (R Z6002 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),Z7025,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4288 u26 26) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1554,(R (R (R Z5367 u26 26) u90 90) u114 114),Z1554,Z1554⟩,⟨Z2431,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2431,Z2431⟩,⟨Z3333,Z7298,Z3333,Z3333⟩⟩,⟨⟨Z705,(R (R Z4555 u106 106) u107 107),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5494 u91 91) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2643,Z2643⟩,⟨Z3616,(R Z7591 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4805 u76 76) u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1919,(R Z5673 u107 107),Z1919,Z1919⟩,⟨(R u56 Z2830 56),Z6908,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3828,Z7852,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4119,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5292 u114 114),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R Z2212 u44 44),Z6209,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,Z7059,Z3119,Z3119⟩⟩,⟨⟨Z599,(R (R Z4334 u91 91) u107 107),Z599,Z599⟩,⟨Z1594,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1594,Z1594⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6743 u4 4) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3424,Z7348,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4599 u107 107) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5531,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u56 Z2667 56),(R (R Z6834 u4 4) u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3675,(R Z7694 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z4868 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,(R Z5715 u106 106),Z1962,Z1962⟩,⟨(R u56 Z2884 56),Z6930,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),(R Z4882 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z5732 u114 114),Z1971,Z1971⟩,⟨(R (R u56 Z2899 56) u64 64),Z6937,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5316 u26 26) u90 90) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6273,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7076,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,(R (R Z4347 u91 91) u114 114),Z625,Z625⟩,⟨Z1603,(R (R Z5396 u26 26) u90 90),Z1603,Z1603⟩,⟨Z2484,(R (R Z6748 u4 4) u68 68),Z2484,Z2484⟩,⟨Z3439,Z7375,Z3439,Z3439⟩⟩,⟨⟨Z762,(R Z4618 u107 107),Z762,Z762⟩,⟨Z1787,(R Z5543 u106 106),Z1787,Z1787⟩,⟨(R u56 Z2672 56),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3708,(R Z7723 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z4950 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5797 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6980,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4251,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5334 u26 26) u90 90) u114 114),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2336,(R Z6559 u28 28),Z2336,Z2336⟩,⟨(R Z3232 u64 64),Z7186,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z654,(R Z4399 u114 114),Z654,Z654⟩,⟨Z1642,(R (R Z5425 u91 91) u114 114),Z1642,Z1642⟩,⟨Z2505,(R (R Z6772 u4 4) u68 68),Z2505,Z2505⟩,⟨Z3515,(R Z7464 u44 44),Z3515,Z3515⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4691 u114 114),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R Z1839 u44 44),Z5597,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6861 u4 4) u68 68),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3753,(R Z7760 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4026 u76 76) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5196 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z5852,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3020 57),Z7003,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4276 u26 26) u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2404,Z6677,Z2404,Z2404⟩,⟨(R u126 Z3291 126),(R Z7254 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z691,(R Z4519 u107 107),Z691,Z691⟩,⟨(R u1 Z1672 1),(R (R Z5455 u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R (R Z6795 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3591,(R Z7522 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨Z2772,(R (R (R Z6879 u4 4) u44 44) u68 68),Z2772,Z2772⟩,⟨Z3784,Z7820,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z269,Z4076,Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5249 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6081,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7034,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4305 u26 26) u90 90),Z514,Z514⟩,⟨Z1566,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1566,Z1566⟩,⟨(R Z2448 u107 107),(R (R Z6731 u4 4) u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4567 u106 106) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5508 u91 91),Z1724,Z1724⟩,⟨Z2649,(R (R (R Z6814 u4 4) u44 44) u68 68),Z2649,Z2649⟩,⟨Z3633,(R Z7623 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z4825 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1936,Z5682,Z1936,Z1936⟩,⟨(R u117 Z2862 117),Z6916,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z4921 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1975,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1975,Z1975⟩,⟨(R u57 Z2936 57),Z6953,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4212,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1353,Z1353⟩,⟨Z2295,Z6331,Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z7103 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,(R Z4366 u91 91),Z631,Z631⟩,⟨Z1614,(R (R Z5402 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2489,(R (R Z6753 u4 4) u68 68),Z2489,Z2489⟩,⟨Z3447,Z7389,Z3447,Z3447⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨Z1794,(R Z5560 u114 114),Z1794,Z1794⟩,⟨(R u56 Z2678 56),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3715,(R Z7733 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R Z4992 u106 106),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R Z5809 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z6988 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4258 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5340 u26 26) u90 90),Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z6581,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3245,Z7200,Z3245,Z3245⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4419,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,(R (R Z5433 u91 91) u106 106),Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6780 u4 4) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3524,(R Z7483 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R Z4740 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1849,(R Z5612 u106 106),Z1849,Z1849⟩,⟨(R u117 Z2748 117),(R (R Z6866 u4 4) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3759,(R (R Z7765 u28 28) u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R Z4045 u76 76),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z5200 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,(R (R Z5957 u4 4) u68 68),Z2061,Z2061⟩,⟨(R u57 Z3030 57),Z7013,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z444,(R (R Z4281 u26 26) u90 90),Z444,Z444⟩,⟨(R u126 Z1535 126),(R (R Z5358 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,(R Z6699 u44 44),Z2413,Z2413⟩,⟨(R u126 Z3303 126),Z7270,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z696,Z4527,Z696,Z696⟩,⟨(R u65 Z1692 65),(R (R Z5472 u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R (R Z6800 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3596,Z7544,Z3596,Z3596⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4797 u26 26) u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R Z5664 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2789 62),Z6888,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3820,Z7831,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z291,(R Z4087 u107 107),Z291,Z291⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5258 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6099,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3106,Z7038,Z3106,Z3106⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4310 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1577,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1577,Z1577⟩,⟨(R Z2452 u107 107),(R (R Z6735 u4 4) u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3382,Z7336,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),(R Z4587 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R Z5515 u114 114),Z1735,Z1735⟩,⟨Z2660,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2660,Z2660⟩,⟨Z3653,Z7631,Z3653,Z3653⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z4839 u76 76) u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1949 u46 46),Z5691,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2866 117),Z6921,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),(R (R Z4940 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5774 u106 106) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6965,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4220 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5326 u26 26) u90 90) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2318 u46 46),(R Z6435 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3205 126),(R Z7132 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z641,Z4379,Z641,Z641⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5410 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2495,(R (R Z6758 u4 4) u68 68),Z2495,Z2495⟩,⟨Z3456,(R Z7401 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z783,Z4648,Z783,Z783⟩,⟨(R Z1815 u107 107),(R Z5576 u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2682 20),(R (R Z6849 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3722,(R Z7742 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z4997,Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z5818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z6992 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4263 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1472 u30 30),(R (R Z5344 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2382 126),Z6622,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3255,Z7213,Z3255,Z3255⟩⟩,⟨⟨Z681,Z4439,Z681,Z681⟩,⟨Z1653,(R Z5442 u91 91),Z1653,Z1653⟩,⟨Z2576,(R (R Z6785 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3531,Z7489,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1856,(R Z5638 u114 114),Z1856,Z1856⟩,⟨(R u117 Z2758 117),(R (R (R Z6870 u4 4) u44 44) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3763,(R Z7799 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4058 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5206 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5963 u4 4) u68 68),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u57 Z3034 57),Z7021,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4285 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,(R (R Z6714 u4 4) u68 68),Z2426,Z2426⟩,⟨Z3323,Z7294,Z3323,Z3323⟩⟩,⟨⟨Z702,Z4548,Z702,Z702⟩,⟨(R u65 Z1700 65),(R (R Z5480 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2638,(R (R Z6804 u4 4) u68 68),Z2638,Z2638⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4801 u76 76) u91 91),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u117 Z1909 117),(R Z5670 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6901,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3825,Z7848,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4099 u114 114),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5271 u106 106) u114 114),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2207,Z6149,Z2207,Z2207⟩,⟨Z3116,Z7055,Z3116,Z3116⟩⟩,⟨⟨Z547,(R Z4318 u91 91),Z547,Z547⟩,⟨Z1583,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z1583,Z1583⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6740 u4 4) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3388,Z7340,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R Z4595 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u106 106),(R Z5523 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2664,Z2664⟩,⟨Z3670,Z7657,Z3670,Z3670⟩⟩,⟨⟨Z1023,(R (R Z4849 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1956,Z5700,Z1956,Z1956⟩,⟨(R u56 Z2879 56),Z6927,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3911 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),(R (R Z4944 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6973,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4228,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z5330 u26 26) u90 90) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2323,(R Z6543 u28 28),Z2323,Z2323⟩,⟨(R u126 Z3209 126),Z7155,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z649,(R Z4388 u107 107),Z649,Z649⟩,⟨Z1637,(R (R Z5421 u91 91) u106 106),Z1637,Z1637⟩,⟨Z2501,(R (R Z6762 u4 4) u68 68),Z2501,Z2501⟩,⟨Z3472,Z7442,Z3472,Z3472⟩⟩,⟨⟨Z800,Z4671,Z800,Z800⟩,⟨Z1819,(R Z5589 u107 107),Z1819,Z1819⟩,⟨(R u20 Z2686 20),(R (R Z6857 u4 4) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3737,(R Z7752 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4018 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R Z5046 u114 114),Z1126,Z1126⟩,⟨(R u56 Z2033 56),Z5831,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6998 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4271 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R (R Z5350 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z6653,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R Z3259 u125 125),Z7246,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z686,Z4467,Z686,Z686⟩,⟨Z1657,(R Z5446 u91 91),Z1657,Z1657⟩,⟨Z2585,(R (R (R Z6789 u4 4) u44 44) u68 68),Z2585,Z2585⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u68 68),(R Z5654 u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R (R Z6874 u4 4) u44 44) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3778,(R Z7812 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4067,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R Z6005 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7026,Z3071,Z3071⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4291 u26 26) u90 90) u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1557,(R (R Z5368 u26 26) u90 90),Z1557,Z1557⟩,⟨Z2435,(R (R Z6724 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3335,Z7308,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4556 u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R (R Z5497 u91 91) u114 114),Z1706,Z1706⟩,⟨Z2644,(R (R Z6809 u4 4) u68 68),Z2644,Z2644⟩,⟨Z3617,(R Z7594 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z943,(R (R (R Z4807 u76 76) u91 91) u114 114),Z943,Z943⟩,⟨Z1924,(R (R Z5674 u107 107) u114 114),Z1924,Z1924⟩,⟨(R u56 Z2832 56),Z6909,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4191 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5301 u114 114),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2213 u44 44),Z6213,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3120,Z7069,Z3120,Z3120⟩⟩,⟨⟨Z609,(R (R Z4335 u91 91) u107 107),Z609,Z609⟩,⟨Z1595,(R (R Z5390 u26 26) u90 90),Z1595,Z1595⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z6744 u4 4) u44 44) u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3425,Z7350,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4600 u107 107) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5532 u106 106),Z1765,Z1765⟩,⟨Z2668,(R (R (R Z6835 u4 4) u44 44) u68 68),Z2668,Z2668⟩,⟨Z3677,(R Z7695 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z1054,(R (R Z4869 u76 76) u107 107),Z1054,Z1054⟩,⟨Z1963,(R Z5716 u106 106),Z1963,Z1963⟩,⟨(R u56 Z2885 56),Z6931,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28560 ok28560)
