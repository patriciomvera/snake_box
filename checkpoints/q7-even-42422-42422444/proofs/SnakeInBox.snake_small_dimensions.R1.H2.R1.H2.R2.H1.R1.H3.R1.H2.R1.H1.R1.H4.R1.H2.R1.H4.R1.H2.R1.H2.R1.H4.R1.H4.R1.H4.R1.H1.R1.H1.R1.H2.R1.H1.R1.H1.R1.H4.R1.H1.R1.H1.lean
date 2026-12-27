import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 95669055742114) (lf 8265006136212335362102) (lf 95669055742114) (lf 95669055742114)) (node (lf 50032947060803) (lf 138001058709546) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307766132933) (lf 828755801064947750) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1216014783430770704) (lf 6863008536317934354460) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1515685) (lf 8412679173491640680512) (lf 1515685) (lf 1515685)) (node (lf 6107603027) (lf 8559964864919107715080) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 1071984267011932264) (lf 15906676941) (lf 15906676941))) (node (node (lf 32437539397651) (lf 117659287601196) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144030826654) (lf 126458065109076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526963769431) (lf 7969714092754625363980) (lf 66526963769431) (lf 66526963769431)) (lf 1121531562716496056)) (node (node (lf 87046201075363972919820304) (lf 136354072559706) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 1130488178931875862) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305045) (lf 8781623039076013375510) (lf 15101305045) (lf 15101305045)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 8486466144289054965814) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1130534360165761072) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118798918) (lf 828759099868315690) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 9150422815860589019164) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 8265096218100487585864) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262711230546) (lf 7969732104954111623176) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 202317522337840) (lf 8781695121958818873412) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 837756402579759250) (lf 126456051843126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197695665) (lf 9150621008329054142554) (lf 141300197695665) (lf 141300197695665)) (node (lf 119311441764553) (lf 891813890684928012) (lf 119311441764553) (lf 119311441764553)) (lf 141303889002688)) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511682) (lf 1130493676758532122) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 123710025162959) (lf 828759099197227040) (lf 123710025162959) (lf 123710025162959)) (lf 3359031))) (node (node (node (lf 1140924421) (lf 3441021) (lf 1140924421) (lf 1140924421)) (node (lf 3288719399) (lf 8043645209526441345082) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1130522266879852612) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266394278) (lf 7969849220534656024624) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 8043699236229295472668) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 8043735291414593568844) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106488855) (lf 855785093397463048) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 14832378013) (lf 123158187999296) (lf 14832378013) (lf 14832378013)) (node (lf 13624713411) (lf 138003608412254) (lf 13624713411) (lf 13624713411)) (node (lf 51133398212635) (lf 8781370837496880168982) (lf 51133398212635) (lf 51133398212635)) (lf 3326217)) (node (node (lf 125905692565667) (lf 7896107278036934131756) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 792721503199559712) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321433) (lf 7969876233336327274528) (lf 15101321433) (lf 15101321433)) (lf 3227973))) (node (node (node (lf 9887797121271134814221) (lf 126454307012636) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 5903588682303826657288) (lf 16040845519) (lf 16040845519)) (node (lf 128108608659657) (lf 1044939579503476798) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10256777044239291965458) (lf 8412697168098940895260) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564735) (lf 9150621000632472748108) (lf 1564735) (lf 1564735)) (node (lf 122609976631447) (lf 7969885227341442498568) (lf 122609976631447) (lf 122609976631447)) (lf 1693419988264583272)) (node (node (lf 12819112095) (lf 119860458373196) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1130531058946473992) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956382669815962) (lf 8560081966206000955414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522841)) (node (node (lf 127005875298467) (lf 8265123224305089069100) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 1130512369127571492) (lf 15638012103) (lf 15638012103)) (node (lf 15369789635) (lf 7969759141945038684196) (lf 15369789635) (lf 15369789635)) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 12175256455500821782594) (lf 1130514568553513002) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1062977070778040516) (lf 891813892429758502) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1433759) (lf 7896026204447548293148) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 119859653066816) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430150867) (lf 6493974564656153624584) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8560172060188781084734) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356260897) (lf 8412724221582542372950) (lf 35738356260897) (lf 35738356260897)) (node (lf 8120901719) (lf 7969732107153134878732) (lf 8120901719) (lf 8120901719)) (lf 761917)) (node (node (lf 106113677893777) (lf 136354475212896) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 1130496975025029142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 972878684917268506) (lf 14832803997) (lf 14832803997)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 119858981978166) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738507) (lf 138003206307928) (lf 14832738507) (lf 14832738507)) (node (lf 131407277777095) (lf 1044936280029069354) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456905) (lf 8043645193033766928412) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 9150548940839411433544) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237843) (lf 7305658325498614562824) (lf 121510599237843) (lf 121510599237843)) (node (lf 811091) (lf 8560289158177139441734) (lf 811091) (lf 811091))) (node (node (lf 981886983952621714) (lf 109963645616186) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231119024) (lf 126458870415456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136903762043081) (lf 8560172032700990390284) (lf 136903762043081) (lf 136903762043081)) (lf 3227907)) (node (node (lf 11208532131) (lf 8486340038001930223660) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 138001058578458) (lf 127008023060679) (lf 127008023060679)) (node (lf 1008928926708973774) (lf 8191147090228696973344) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178813))) (node (node (node (lf 9664798852) (lf 3383707) (lf 9664798852) (lf 9664798852)) (node (lf 4228243499) (lf 8265042167208377647162) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1130525565549002822) (lf 6375989319) (lf 6375989319)) (node (lf 9076870067985174806694) (lf 8560172052492199690288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1745043) (lf 112160655638556) (lf 1745043) (lf 1745043)) (node (lf 11584825526706189451290) (lf 8043744298613848326220) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (lf 7986798679)) (node (node (lf 2214846491) (lf 1572928) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1130491476527284232) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287955625001034) (lf 7305649325995941199894) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260685)) (node (node (lf 125905692565637) (lf 8043699245025388494892) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 1130507970812559392) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101305049) (lf 7969885240535582031904) (lf 15101305049) (lf 15101305049)) (lf 3293511))) (node (node (node (lf 112710479093893) (lf 6862963500321660567580) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 15101173961) (lf 828739306377019400) (lf 15101173961) (lf 15101173961)) (node (lf 136355080093924) (lf 1044942878038360132) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 117658348609682) (lf 9150593952646429409308) (lf 117658348609682) (lf 117658348609682)) (node (lf 11732417495893667069982) (lf 8412679184486756958292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076798002144061571270) (lf 8560262102494514708488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956299993)) (node (node (lf 14966579355) (lf 1671244) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 1130491476795719692) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241869901) (lf 972878684648833046) (lf 6241869901) (lf 6241869901)) (lf 3277083)) (node (node (lf 126456052375714) (lf 123156845821996) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147913) (lf 1130496976098770982) (lf 128106595147913) (lf 128106595147913)) (node (lf 1035953273856082082) (lf 7969786163542802956324) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 8412634131997808754742) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439491) (lf 1130534359763107882) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062977070777794724) (lf 1044936279760633894) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187857) (lf 8486322014807327686684) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 126456722931776) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698602707) (lf 7305631303900850290696) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 8191327250706466537534) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404369013426501148690) (lf 105565330604086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1441187619047702560) (lf 9150621006130030886998) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66526426865737) (lf 7969759128750899150860) (lf 66526426865737) (lf 66526426865737)) (lf 2056413)) (node (node (lf 864779649745649808) (lf 1867876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 1130511268676403222) (lf 1630279) (lf 1630279)) (node (lf 53332690034775) (lf 7305649331493499338784) (lf 53332690034775) (lf 53332690034775)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 125356540198966) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1130512370872401982) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608413863) (lf 8560172049193664806954) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1450129) (lf 105563585773596) (lf 1450129) (lf 1450129)) (node (lf 1107986675685179542) (lf 9150593976835685220424) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14295916741) (lf 7231889363602151653384) (lf 14295916741) (lf 14295916741)) (node (lf 2023635) (lf 8560289168072744091736) (lf 2023635) (lf 2023635))) (node (node (lf 10478164998020239958042) (lf 126456320278586) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 136904298930377) (lf 828747003898052630) (lf 136904298930377) (lf 136904298930377)) (lf 3318163)) (node (node (lf 15235080355) (lf 7822284272944942678060) (lf 15235080355) (lf 15235080355)) (node (lf 963883583378350274) (lf 1130514567479771162) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1004422578034032798) (lf 891813892027105312) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375425))) (node (node (node (lf 13422952585) (lf 105563585773596) (lf 13422952585) (lf 13422952585)) (node (lf 7449600047) (lf 8265096210403906191418) (lf 7449600047) (lf 7449600047)) (node (lf 1695943) (lf 1130525565817438282) (lf 1695943) (lf 1695943)) (node (lf 57731273498697) (lf 8560262124484747264048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1745029) (lf 8412670146501176623132) (lf 1745029) (lf 1745029)) (node (lf 137451504222362) (lf 8265123241897275113548) (lf 137451504222362) (lf 137451504222362)) (node (lf 119311441748119) (lf 7305766411889671651336) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775)) (node (node (lf 2080595991) (lf 119860189937736) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1130500272620437512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 121510733439131) (lf 7231871356900223533078) (lf 121510733439131) (lf 121510733439131)) (lf 3260687)) (node (node (lf 56628540137507) (lf 8265096202707324796972) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101532535098123534404) (lf 1130522264463933472) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15101272225) (lf 8191327234213792120864) (lf 15101272225) (lf 15101272225)) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 7822194192156302082076) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159128408264) (lf 6051207670890045292552) (lf 123159128408264) (lf 123159128408264)) (node (lf 136355080077512) (lf 1044943977549987910) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 2214780937) (lf 126454307012636) (lf 2214780937) (lf 2214780937)) (node (lf 106115691405471) (lf 9150566961834990714964) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076798002144061472918) (lf 6051207673089068548108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775325369)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 1130500272888872972) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321693) (lf 7969849206241004863510) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 3959791659) (lf 136350985551916) (lf 3959791659) (lf 3959791659)) (node (lf 128107668906181) (lf 1130511269750145062) (lf 128107668906181) (lf 128107668906181)) (node (lf 13134604255219359170596) (lf 8191210142822503530532) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860459299010) (lf 1130512369932877872) (lf 119860459299010) (lf 119860459299010)) (node (lf 57731273252903) (lf 8560199068592405823526) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 7896044218846057807900) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 8265060189303468556360) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 8560009900915381501960) (lf 14698569875) (lf 14698569875)) (node (lf 131407076245678) (lf 8560181070686570725444) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407060603027) (lf 117659958689846) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 9150593986731289870426) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510288969) (lf 7969786150348663422988) (lf 6510288969) (lf 6510288969)) (lf 140754267504860)) (node (node (lf 1008911880453079184) (lf 6863008545114027376684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 1130525562327777302) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913148743045081579550) (lf 828753601639006240) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457325))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 1062944631225090188) (lf 7379562422871689527354) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832738445) (lf 1130531062570352702) (lf 14832738445) (lf 14832738445)) (node (lf 135805726941383) (lf 855785096081817648) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1237139) (lf 8265042150715703230492) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 125357748158536) (lf 136902151184567) (lf 136902151184567)) (node (lf 990910679573217476) (lf 7231916385199915925512) (lf 990910679573217476) (lf 990910679573217476)) (lf 137455464104146)) (node (node (lf 88521223397517) (lf 112163071557696) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 138000118751274) (lf 5033746499) (lf 5033746499)) (node (lf 1117015867454570696) (lf 6493974572352735019030) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3178761)) (node (node (lf 1315075282931302404) (lf 8486367059599694495788) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1035945575865442498) (lf 1130534358689366042) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1585320401457348696) (lf 1071957877122252832) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506497))) (node (node (node (lf 42334217805837) (lf 117658213859356) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1130534362850115672) (lf 14966972619) (lf 14966972619)) (node (lf 7047258185) (lf 891817192172601406) (lf 7047258185) (lf 7047258185))) (node (node (lf 5838659603) (lf 8265105201110486532124) (lf 5838659603) (lf 5838659603)) (node (lf 4362575917) (lf 8412724216084984234060) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415303) (lf 7453367386077380771848) (lf 135804250415303) (lf 135804250415303)) (lf 16577650871)) (node (node (lf 6375596055) (lf 136352864600136) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 1130512367248523272) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 7969759134248457289750) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227927)) (node (node (lf 1324114369164197927) (lf 8265105209906579554348) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 119310502125765) (lf 1130496975964553252) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913040483) (lf 8781650066171335786528) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 253969) (lf 8412490002516081475612) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 9150539929242110165056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159128375440) (lf 828744803935240200) (lf 123159128375440) (lf 123159128375440)) (node (lf 199018987405386) (lf 1044953873154637912) (lf 199018987405386) (lf 199018987405386))) (node (node (lf 153937533730838) (lf 105564659515436) (lf 153937533730838) (lf 153937533730838)) (node (lf 105015911309471) (lf 9150593983432754987092) (lf 105015911309471) (lf 105015911309471)) (node (lf 48934106603593) (lf 7231799293808627335180) (lf 48934106603593) (lf 48934106603593)) (lf 136904835801273)) (node (node (lf 6509830173) (lf 125358687682646) (lf 6509830173) (lf 6509830173)) (node (lf 112713432342661) (lf 1130512367516958732) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305051) (lf 8560172038198548529174) (lf 15101305051) (lf 15101305051)) (lf 3244321)) (node (node (lf 102816082665643) (lf 8486340043499488362550) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638012041) (lf 1130525563401519142) (lf 15638012041) (lf 15638012041)) (node (lf 128108474425541) (lf 7969885242734605287460) (lf 128108474425541) (lf 128108474425541)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 102266259734699) (lf 105565330604086) (lf 102266259734699) (lf 102266259734699)) (node (lf 6107537483) (lf 1130507971483648042) (lf 6107537483) (lf 6107537483)) (node (lf 130307766132901) (lf 828759099599880230) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302673) (lf 7084369465202851627036) (lf 1302673) (lf 1302673)) (node (lf 1507492) (lf 9150548936441364922432) (lf 1507492) (lf 1507492)) (node (lf 5704933395) (lf 8781325793804024987656) (lf 5704933395) (lf 5704933395)) (node (lf 15906676909) (lf 7305793463174249873470) (lf 15906676909) (lf 15906676909))) (node (node (lf 50029725442067) (lf 119858310889516) (lf 50029725442067) (lf 50029725442067)) (node (lf 860289795624386718) (lf 136353669906516) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510288983) (lf 8560009903114404757516) (lf 6510288983) (lf 6510288983)) (lf 1153058409375531192)) (node (node (lf 106113677910173) (lf 1785946) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 1130491477466808342) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305037) (lf 8781695096670051434518) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 9150548930943806783542) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495245658989871172) (lf 138001461477438) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 108203214782563847118798886) (lf 7969786166841337839658) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 9150539933640156676168) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623812) (lf 8560027915313891016712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 24696913968) (lf 8560199086184591867974) (lf 24696913968) (lf 24696913968))) (node (node (lf 981871590655615122) (lf 136351656640566) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197695649) (lf 126458467762266) (lf 141300197695649) (lf 141300197695649)) (node (lf 136903762043093) (lf 972878683977744396) (lf 136903762043093) (lf 136903762043093)) (lf 3187075)) (node (node (lf 2886000675) (lf 7822257251347178405932) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 1130494776270176282) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025162911) (lf 7231916398394055458848) (lf 123710025162911) (lf 123710025162911)) (lf 3359035))) (node (node (node (lf 4899020805) (lf 3473789) (lf 4899020805) (lf 4899020805)) (node (lf 4228259887) (lf 8486367067296275890234) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130525565414785092) (lf 5302214727) (lf 5302214727)) (node (lf 8781695141208057757862) (lf 7305793455477668479024) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 8265060165114212745244) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 8265096220299510841420) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470535) (lf 882806691161735176) (lf 52232641470535) (lf 52232641470535)) (lf 8121147495)) (node (node (lf 14832345229) (lf 125357211287616) (lf 14832345229) (lf 14832345229)) (node (lf 14161584323) (lf 1130480481410842632) (lf 14161584323) (lf 14161584323)) (node (lf 52232909905947) (lf 6272631657866327261206) (lf 52232909905947) (lf 52232909905947)) (lf 3178765)) (node (node (lf 15369281699) (lf 8265042159511796252716) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 1130500274231050272) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345490649) (lf 8191237162221244547104) (lf 141302345490649) (lf 141302345490649)) (lf 3162439))) (node (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (node (lf 13893214409) (lf 6051162634893771505672) (lf 13893214409) (lf 13893214409)) (node (lf 136904835915977) (lf 1071961177267748926) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 118209782145171) (lf 9150566931048665137180) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 126457528238156) (lf 35738356244535) (lf 35738356244535)) (node (lf 118211661586583) (lf 8560181037701221892104) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988264583256)) (node (node (lf 14966595743) (lf 125358016593996) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 1130534357481406472) (lf 55531042021381) (lf 55531042021381)) (node (lf 1810525) (lf 855785094336987158) (lf 1810525) (lf 1810525)) (lf 3162395)) (node (node (lf 127005875364007) (lf 9150566939844758159404) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 1130514568150859812) (lf 13490512009) (lf 13490512009)) (node (lf 15369789603) (lf 8560054952304818077732) (lf 15369789603) (lf 15369789603)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 7822338321638029361206) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813212455107) (lf 1130522265135022122) (lf 113813212455107) (lf 113813212455107)) (node (lf 1062977070778040484) (lf 909828290939273254) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695903) (lf 8043600157037493141532) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 8412724209487914467392) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 828750301493461000) (lf 14698586323) (lf 14698586323)) (node (lf 909415) (lf 8781532989073698357310) (lf 909415) (lf 909415))) (node (node (lf 10404224882845128286226) (lf 136350985551916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738356162593) (lf 9150593984532266614870) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287332425) (lf 8560027917512914272268) (lf 53332287332425) (lf 53332287332425)) (lf 208914994659388)) (node (node (lf 123705863938193) (lf 1835104) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 1130500273559961622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 1044936278955327514) (lf 14832738461) (lf 14832738461)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 8412724203990356328502) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480331) (lf 138003608961118) (lf 15906480331) (lf 15906480331)) (node (lf 131407277777063) (lf 1071957877793341482) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187977) (lf 8265006121918684200988) (lf 1187977) (lf 1187977)) (node (lf 855785096552431766) (lf 117661166649416) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307530437) (lf 7969741112153366380552) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651122103079349665842) (lf 8781695123058330501190) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 136354475212896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709622493385) (lf 7969885229540465754124) (lf 123709622493385) (lf 123709622493385)) (lf 3252619)) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1130507970409906202) (lf 118211393151171) (lf 118211393151171)) (node (lf 1008928926708973726) (lf 8560081971703559094304) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244351))) (node (node (node (lf 109960827576452) (lf 94568469331996) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130531063107223622) (lf 7449731143) (lf 7449731143)) (node (lf 1908841) (lf 7969885249331675054128) (lf 1908841) (lf 1908841))) (node (node (lf 1286277) (lf 7896161312436369653788) (lf 1286277) (lf 1286277)) (node (lf 105015911211163) (lf 8265105227498765598796) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317907479) (lf 1044936277747367944) (lf 65427317907479) (lf 65427317907479)) (lf 7986798647)) (node (node (lf 2214846487) (lf 112163608428616) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1130493675550572552) (lf 15235342531) (lf 15235342531)) (node (lf 12765570287955625000986) (lf 7969732112650693017622) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162383)) (node (node (lf 15369281669) (lf 112161729380396) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 1130511269347491872) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709890961569) (lf 8560181050895361425440) (lf 123709890961569) (lf 123709890961569)) (lf 3342663))) (node (node (node (lf 112711552835717) (lf 7084324429206577840156) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 7896125303430559924288) (lf 4362477613) (lf 4362477613)) (node (lf 13758963857) (lf 7969624018563054534664) (lf 13758963857) (lf 13758963857)) (node (lf 128108541542600) (lf 1071964475802632260) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117659959222418) (lf 123155772080156) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732412989545260630046) (lf 9150548947436481200212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8191327264458147414166) (lf 8781623031379431981064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956299961)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 1130493675819008012) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869853) (lf 999900282413105174) (lf 6241869853) (lf 6241869853)) (lf 3293467)) (node (node (lf 126456052433063) (lf 125355869110316) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270277) (lf 1130500274633703462) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 8560081973902582349860) (lf 1876069) (lf 1876069)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300482) (lf 101166881873968) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1892455) (lf 1071957877524906022) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 136352327729216) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134467) (lf 7453205256490795139080) (lf 14430134467) (lf 14430134467)) (node (lf 16040902862) (lf 8560262132181328658494) (lf 16040902862) (lf 16040902862))) (node (node (lf 102815008792731) (lf 109963377180726) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187618913386528) (lf 126458199326806) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 5973385289) (lf 8560054939110678544396) (lf 5973385289) (lf 5973385289)) (lf 2105581)) (node (node (lf 1008894837821505680) (lf 136354877866086) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47833655337027) (lf 1130512368188047382) (lf 47833655337027) (lf 47833655337027)) (node (lf 105784551419033653416149022) (lf 7969732118148251156512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260715))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 792728653582860428) (lf 9150620988537844842550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832738501) (lf 1130514569895690302) (lf 14832738501) (lf 14832738501)) (node (lf 131407143526599) (lf 8560181056392919564330) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 7527172387765978988572) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 123158724870216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832836821) (lf 7969759126551875895304) (lf 14832836821) (lf 14832836821)) (node (lf 2056419) (lf 8781650096957661364312) (lf 2056419) (lf 2056419))) (node (node (lf 10478164998020038606860) (lf 136351925076026) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4765294659) (lf 137998105485324) (lf 4765294659) (lf 4765294659)) (node (lf 1008925627905638600) (lf 7010456384819777716246) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3350935)) (node (node (lf 15235113123) (lf 7896071249239915102252) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278210) (lf 1130522264061280282) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1843297) (lf 972878685319921696) (lf 1843297) (lf 1843297)) (lf 3408193))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (node (lf 1827023) (lf 1130531063375659082) (lf 1827023) (lf 1827023)) (node (lf 8121032807) (lf 8781623053369664536624) (lf 8121032807) (lf 8121032807))) (node (node (lf 116558702723204) (lf 9150539909450900865052) (lf 116558702723204) (lf 116558702723204)) (node (lf 4362575931) (lf 8412697194487219961932) (lf 4362575931) (lf 4362575931)) (node (lf 122610110881991) (lf 7969849198544423469064) (lf 122610110881991) (lf 122610110881991)) (lf 16712130743)) (node (node (lf 4228112411) (lf 123158724870216) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 138001058430984) (lf 1613893) (lf 1613893)) (node (lf 122610245066907) (lf 6494019608349008805910) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 1324087980348203042) (lf 9150539918246993887276) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12101532535098123534344) (lf 1130525562998865952) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 17248821409) (lf 8560262115688654241824) (lf 17248821409) (lf 17248821409)) (lf 3244363))) (node (node (node (lf 918828891648401540) (lf 7895981168451274506268) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 864788446912544912) (lf 7896161332227578953792) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008919579920498832) (lf 6124994647185017716744) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7449894987) (lf 1071965575314260038) (lf 7449894987) (lf 7449894987))) (node (node (lf 5972959255) (lf 136349911810076) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372719) (lf 119860995244116) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076798001593970114710) (lf 6272568601973985820684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956185305)) (node (node (lf 1318945) (lf 1736788) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 138001058463756) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820749) (lf 8191210135125922136086) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 32438747488291) (lf 7084387493895012302902) (lf 32438747488291) (lf 32438747488291)) (node (lf 128106595131529) (lf 1130512369261789222) (lf 128106595131529) (lf 128106595131529)) (node (lf 107598678058756990325784612) (lf 7305793448880598712356) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293535)))) (node (node (node (node (lf 106663500726404) (lf 3408241) (lf 106663500726404) (lf 106663500726404)) (node (lf 11068316686594672508964) (lf 8043744286519220420662) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 119860593516738) (lf 1130514568956166192) (lf 119860593516738) (lf 119860593516738)) (node (lf 61029808365607) (lf 8781559997477323096102) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473609) (lf 8043618171436002656284) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 9150503904843137646664) (lf 135802505339063) (lf 135802505339063)) (node (lf 8043744303020015894674) (lf 8781370829800298774536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131407076245678) (lf 8560199085085080240196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073885339) (lf 119858981978166) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 123159932829786) (lf 106115691323553) (lf 106115691323553)) (node (lf 8120967257) (lf 8560081960708442816524) (lf 8120967257) (lf 8120967257)) (lf 17249018081)) (node (node (lf 1008911880453062800) (lf 8043600165833586163756) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027664488512367419458) (lf 1130531059885998102) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 123710025195735) (lf 7453232291282698944544) (lf 123710025195735) (lf 123710025195735)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 1062946280693858444) (lf 7527136375461634375738) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 1130534361105285182) (lf 15906480269) (lf 15906480269)) (node (lf 131407143297191) (lf 972878686393663536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269907) (lf 109961632350236) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 9150620998433449492552) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 7305703361494888349704) (lf 1761367) (lf 1761367)) (lf 991349)) (node (node (lf 10537361549) (lf 116561118134336) (lf 10537361549) (lf 10537361549)) (node (lf 5570650179) (lf 138000521404464) (lf 5570650179) (lf 5570650179)) (node (lf 1117015867454554312) (lf 828750302432985110) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211529)) (node (node (lf 10773348923200854310916) (lf 9150449846254446313516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1130493677161185312) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517664) (lf 7969849211738563002400) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881))) (node (node (node (lf 9887652997286160605188) (lf 119857237147676) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1130534363252768862) (lf 16040714443) (lf 16040714443)) (node (lf 66527500738633) (lf 909831590682116158) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3691241495) (lf 8412679153700431380508) (lf 3691241495) (lf 3691241495)) (node (lf 4362575901) (lf 123158993305676) (lf 4362575901) (lf 4362575901)) (node (lf 119311441649815) (lf 7969876220142187741192) (lf 119311441649815) (lf 119311441649815)) (lf 1117028512710705334)) (node (node (lf 6375858207) (lf 1638472) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 1130514566271811592) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224371956933029675162) (lf 828759098526138390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277079)) (node (node (lf 10847144912193109418018) (lf 8412679162496524402732) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147973) (lf 1130500274499485732) (lf 128106595147973) (lf 128106595147973)) (node (lf 827491) (lf 8781695102167609573408) (lf 827491) (lf 827491)) (lf 3424597))) (node (node (node (lf 647185) (lf 8486276978811053899804) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 116561118134336) (lf 105564995960976) (lf 105564995960976)) (node (lf 123158994157712) (lf 7010438362724686807048) (lf 123158994157712) (lf 123158994157712)) (node (lf 199018987405354) (lf 1071975470918910040) (lf 199018987405354) (lf 199018987405354))) (node (node (lf 153937533648904) (lf 109962706092076) (lf 153937533648904) (lf 153937533648904)) (node (lf 864796144299327662) (lf 123159530176596) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526426882133) (lf 7969669056758351577100) (lf 66526426882133) (lf 66526426882133)) (lf 1153058410315186392)) (node (node (lf 53330676293661) (lf 126458199326806) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 1130514566540247052) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 8560181045397803286550) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668906121) (lf 1130531060959739942) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474425509) (lf 8560181053094384680996) (lf 128108474425509) (lf 128108474425509)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 102266125508770) (lf 7896107283534492270646) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107553867) (lf 1130511270018580522) (lf 6107553867) (lf 6107553867)) (node (lf 128108474179749) (lf 855785095410728998) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433745) (lf 7527091322972686172188) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 828747002958528520) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 7969876249829001691198) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 8265123247394833252438) (lf 1581121) (lf 1581121)) (node (lf 66526426882121) (lf 7010501415318493364236) (lf 66526426882121) (lf 66526426882121)) (lf 2056411)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167502018) (lf 1130493676490096662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304989) (lf 828753601236353050) (lf 15101304989) (lf 15101304989)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495245658989821964) (lf 138001998348358) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 128108608643271) (lf 8560081977201117233194) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187981) (lf 7379562406379015110684) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879364) (lf 828753600028393480) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974947) (lf 8781560015069509140550) (lf 974947) (lf 974947))) (node (node (lf 981886983952629915) (lf 1490998) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197630113) (lf 136354072559706) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709622509769) (lf 1044936278015803404) (lf 123709622509769) (lf 123709622509769)) (lf 3195139)) (node (node (lf 3422871587) (lf 8043618180232095678508) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 1130496975293464602) (lf 127007083520195) (lf 127007083520195)) (node (lf 122610245099727) (lf 7305703374689027883040) (lf 122610245099727) (lf 122610245099727)) (lf 3391803))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 9150449853951027707962) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1130534361507938372) (lf 6375989323) (lf 6375989323)) (node (lf 9076843046387410583718) (lf 7969876242132420296752) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1286291) (lf 8412634117704157593628) (lf 1286291) (lf 1286291)) (node (lf 34638576050203) (lf 9150539935839179931724) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470487) (lf 891813890416492552) (lf 52232641470487) (lf 52232641470487)) (lf 8121147479)) (node (node (lf 990879889489084556) (lf 126456722931776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 52232909840411) (lf 6493992586751244533782) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 11611185285) (lf 109962706092076) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 138001058627616) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025179297) (lf 8560172043696106668064) (lf 123710025179297) (lf 123710025179297)) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 7896107289032050409536) (lf 16040583343) (lf 16040583343)) (node (lf 15101190349) (lf 6272523563778688778248) (lf 15101190349) (lf 15101190349)) (node (lf 136904835899593) (lf 891820490707484740) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118209782210711) (lf 119857237147676) (lf 118209782210711) (lf 118209782210711)) (node (lf 96111964126363120197550110) (lf 136353133035596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135804653068487) (lf 7969903241739952013320) (lf 135804653068487) (lf 135804653068487)) (lf 1693419988130267224)) (node (node (lf 10671579287) (lf 126457528238156) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 1130485979237498892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321755) (lf 882806692101259286) (lf 6510321755) (lf 6510321755)) (lf 3195163)) (node (node (lf 100067236438178) (lf 119858310889516) (lf 100067236438178) (lf 100067236438178)) (node (lf 128107668906183) (lf 1130525563267301412) (lf 128107668906183) (lf 128107668906183)) (node (lf 15504007363) (lf 7010555471708161441828) (lf 15504007363) (lf 15504007363)) (lf 3424599)))) (node (node (node (node (lf 1161964990027153412) (lf 3457383) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 33538393350187) (lf 7896125297933001785398) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410416455883) (lf 1130525563669954602) (lf 120410416455883) (lf 120410416455883)) (node (lf 1044961022799544484) (lf 972878685722574886) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1695919) (lf 8264961085922410414108) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 7010483398720960593928) (lf 14295916739) (lf 14295916739)) (node (lf 909391) (lf 7969885257028256448574) (lf 909391) (lf 909391))) (node (node (lf 10404368998033204142098) (lf 1409068) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11806208975238779502624) (lf 123159664394326) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 66526963769429) (lf 828753600296828940) (lf 66526963769429) (lf 66526963769429)) (lf 2105595)) (node (node (lf 123708011454621) (lf 126459138850916) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 138001058545686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8265136760400524181660) (lf 8191210137324945391642) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162411))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 130304007577765) (lf 8486511180285328752694) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980237) (lf 138004682702958) (lf 13758980237) (lf 13758980237)) (node (lf 135805324288199) (lf 8781505956480817807402) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879587985) (lf 8412580074508629049372) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287311014) (lf 8265123239698251857992) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368595) (lf 8560036922513145774088) (lf 14564368595) (lf 14564368595)) (node (lf 2056439) (lf 8560262138778398425162) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236557) (lf 119859250413626) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231053472) (lf 9150621013826612281444) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904298930389) (lf 8781559983183671934988) (lf 136904298930389) (lf 136904298930389)) (lf 3260675)) (node (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1130511268944838682) (lf 127008023044291) (lf 127008023044291)) (node (lf 1008928926708908190) (lf 855785095008075808) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119))) (node (node (node (lf 109960827576452) (lf 100066027552796) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 112162668904506) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1130534361642156102) (lf 7449862223) (lf 7449862223)) (node (lf 7047274597) (lf 8560181059691454447664) (lf 7047274597) (lf 7047274597))) (node (node (lf 14295474309) (lf 8043735265026314502172) (lf 14295474309) (lf 14295474309)) (node (lf 137451705688234) (lf 8412679180088710447180) (lf 137451705688234) (lf 137451705688234)) (node (lf 103367511432038939215151126) (lf 1071957875511640072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986667575)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1130494775062216712) (lf 14161633475) (lf 14161633475)) (node (lf 12765561280206010400794) (lf 8560027923010472411158) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211535)) (node (node (lf 1026915284114751620) (lf 7896161321232462676012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 1130512368859136032) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101304993) (lf 8781541979780278698016) (lf 15101304993) (lf 15101304993)) (lf 3457353))) (node (node (node (lf 112711552966797) (lf 7379472334386467536924) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 8265060184905422045248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101173905) (lf 8559919828922833928200) (lf 15101173905) (lf 15101173905)) (node (lf 1117020816129425608) (lf 972886383511928902) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117659959279767) (lf 125354795368476) (lf 117659959279767) (lf 117659959279767)) (node (lf 106115691405495) (lf 117661971955796) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076798002144061571222) (lf 8560289124092278980616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775456473)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 1130494775330652172) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321749) (lf 1044936278686892054) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 1035927981531652258) (lf 9150620983040286703660) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012101) (lf 138001058676774) (lf 15638012101) (lf 15638012101)) (node (lf 57731139018789) (lf 855785095276511268) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 8265096208204882935862) (lf 33538124898317) (lf 33538124898317)) (node (lf 113263389532354) (lf 138001058758704) (lf 113263389532354) (lf 113263389532354)) (node (lf 61029942616135) (lf 8560172046994641551398) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731789) (lf 7084387479601361141788) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 7896125307828606435400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 7969714090555602108424) (lf 14430134419) (lf 14430134419)) (node (lf 16040902830) (lf 8560289153779092930622) (lf 16040902830) (lf 16040902830))) (node (node (lf 120407194837147) (lf 112162400469046) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 136353804124246) (lf 106115691389105) (lf 106115691389105)) (node (lf 8120901717) (lf 828759097855049740) (lf 8120901717) (lf 8120901717)) (lf 2105565)) (node (node (lf 1008911880453079196) (lf 1884262) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 47834058006599) (lf 1130514567211335702) (lf 47834058006599) (lf 47834058006599)) (node (lf 12913153249393756454942) (lf 8191093047033168429088) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 126456051843126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480325) (lf 1130522266477199422) (lf 15906480325) (lf 15906480325)) (node (lf 131407143526567) (lf 8781559999676346351658) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 7896107269240841109532) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 8486529204579442917448) (lf 12953526455) (lf 12953526455)) (node (lf 14564368581) (lf 8560054936911655288840) (lf 14564368581) (lf 14564368581)) (node (lf 2056403) (lf 8781695132953935151192) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239958028) (lf 1523770) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 5033730115) (lf 137998776573974) (lf 5033730115) (lf 5033730115)) (node (lf 1117015867454570708) (lf 7969687076654419230742) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3482023)) (node (node (lf 1017906985415508131) (lf 8265006130714777223212) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1035945575462789314) (lf 1130525562596212762) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332690051105) (lf 999900283084193824) (lf 53332690051105) (lf 53332690051105)) (lf 3440961))) (node (node (node (lf 24740152582149) (lf 112160655638556) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 8265105217603160948794) (lf 11879702695) (lf 11879702695)) (node (lf 1958095) (lf 1130534361910591562) (lf 1958095) (lf 1958095)) (node (lf 7047274569) (lf 8781695110963702595632) (lf 7047274569) (lf 7047274569))) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 9150566957436944203852) (lf 4094124077) (lf 4094124077)) (node (lf 135804653084887) (lf 8560145008904202862600) (lf 135804653084887) (lf 135804653084887)) (lf 16577781975)) (node (node (lf 6375596059) (lf 125357748158536) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 1130507969201946632) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245001371) (lf 7231889371298733047830) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 1324114368627269666) (lf 116559775957036) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12101532535098123517960) (lf 1130534359092019232) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9445746397716005191840) (lf 8781623044573571514400) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457357))) (node (node (node (lf 918828892453732493) (lf 8043555121041219354652) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105564995961004) (lf 8043735284817523802176) (lf 105564995961004) (lf 105564995961004)) (node (lf 113263389507728) (lf 6272568599774962565128) (lf 113263389507728) (lf 113263389507728)) (node (lf 7449894955) (lf 999910180299456586) (lf 7449894955) (lf 7449894955))) (node (node (lf 5972877321) (lf 100067101294636) (lf 5972877321) (lf 5972877321)) (node (lf 106115691372703) (lf 8412724220483030745172) (lf 106115691372703) (lf 106115691372703)) (node (lf 1777753) (lf 6493929530858903093260) (lf 1777753) (lf 1777753)) (lf 141303956185273)) (node (node (lf 6509830175) (lf 119861129461846) (lf 6509830175) (lf 6509830175)) (node (lf 117111747322053) (lf 1130507969470382092) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 8560145016600784257046) (lf 6241820701) (lf 6241820701)) (lf 3178785)) (node (node (lf 10994520702001000833058) (lf 8043618185729653817398) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15638143177) (lf 1130514568285077542) (lf 15638143177) (lf 15638143177)) (node (lf 13134604255219358924836) (lf 8191237164420267802660) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 11068316686594672508940) (lf 8265105215404137693238) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1679437) (lf 1130522265537675312) (lf 1679437) (lf 1679437)) (node (lf 65428391780391) (lf 8560262118987189125158) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 3288604689) (lf 8412553052910864777244) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 112163608428616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 6272631650169745866760) (lf 1744981) (lf 1744981)) (node (lf 7449944113) (lf 8560262135479863541828) (lf 7449944113) (lf 7449944113))) (node (node (lf 120409073901723) (lf 123157516910646) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744801) (lf 9150612001129799385178) (lf 141300197744801) (lf 141300197744801)) (node (lf 8120901705) (lf 855785093665898508) (lf 8120901705) (lf 8120901705)) (lf 17249018049)) (node (node (lf 1335331) (lf 9150404810258172526636) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347394) (lf 1130534358420930582) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123710025195727) (lf 8560036935707285307424) (lf 123710025195727) (lf 123710025195727)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7822284280641524072506) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1130512371275055172) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805189808295) (lf 1044936280431722544) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1728659) (lf 7822338307344378200092) (lf 1728659) (lf 1728659)) (node (lf 136352328261814) (lf 126457259802696) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232775721031) (lf 7969786148149640167432) (lf 52232775721031) (lf 52232775721031)) (lf 958565)) (node (node (lf 14832345243) (lf 117660629778496) (lf 14832345243) (lf 14832345243)) (node (lf 6644392003) (lf 138001460928574) (lf 6644392003) (lf 6644392003)) (node (lf 1794139) (lf 7010483406417541988374) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 1315106069256880132) (lf 105564659515436) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933166964805) (lf 1130494776672829472) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457348640) (lf 8191210140623480274976) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3547567))) (node (node (node (lf 9887797112474236461060) (lf 123155772080156) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1130534363923857512) (lf 14966972615) (lf 14966972615)) (node (lf 8121032777) (lf 972881985465417790) (lf 8121032777) (lf 8121032777))) (node (node (lf 5838725143) (lf 117658213859356) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 9150611993433217990732) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415255) (lf 8560172030501967134728) (lf 135804250415255) (lf 135804250415255)) (lf 2039929)) (node (node (lf 10805829787) (lf 116561923440716) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181701) (lf 1130522262853320712) (lf 42336097181701) (lf 42336097181701)) (node (lf 9224371956933029609626) (lf 7305703369191469744150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293463)) (node (node (lf 100617059360931) (lf 9150548925446248644652) (lf 100617059360931) (lf 100617059360931)) (node (lf 110514274869385) (lf 138001058660388) (lf 110514274869385) (lf 110514274869385)) (node (lf 843875) (lf 828753601907441700) (lf 843875) (lf 843875)) (lf 3473749))) (node (node (node (lf 385055) (lf 9150359765465805717532) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 8043744292016778559552) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 199018987208746) (lf 1044957171689521246) (lf 199018987208746) (lf 199018987208746))) (node (node (lf 1269787) (lf 112161729380396) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 9150611997831264501844) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 5973401685) (lf 8559964867118130970636) (lf 5973401685) (lf 5973401685)) (lf 1153058410315186360)) (node (node (lf 4362346513) (lf 136353804124246) (lf 4362346513) (lf 4362346513)) (node (lf 125907571875973) (lf 1130525561656688652) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853197) (lf 8191327228716233981974) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 102816082649251) (lf 7379562420672666271798) (lf 102816082649251) (lf 102816082649251)) (node (lf 8560262138234951729288) (lf 1130534359494672422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497681093) (lf 8560262117887677497380) (lf 130307497681093) (lf 130307497681093)) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 102266259726498) (lf 8265042165009354391606) (lf 102266259726498) (lf 102266259726498)) (node (lf 6107521091) (lf 1130512369530224682) (lf 6107521091) (lf 6107521091)) (node (lf 130307497435301) (lf 882806693175001126) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695889) (lf 7822239228152575868956) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 8265123235300205346880) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586579) (lf 7969687068957837836296) (lf 6107586579) (lf 6107586579)) (node (lf 130307430383788) (lf 8191237178713918963774) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356260913) (lf 119861129461846) (lf 35738356260913) (lf 35738356260913)) (node (lf 5973401673) (lf 7453223273088327909388) (lf 5973401673) (lf 5973401673)) (lf 2056379)) (node (node (lf 123708011454623) (lf 126458870415456) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 1130494776001740822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 855785094605422618) (lf 14832804045) (lf 14832804045)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 8486484158687564480566) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980293) (lf 138002266783818) (lf 13758980293) (lf 13758980293)) (node (lf 128108608643239) (lf 999900283755282474) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715081) (lf 7896071240443822080028) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 8265105225299742343240) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230532) (lf 7231871349203642138632) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 974931) (lf 8560262136579375169606) (lf 974931) (lf 974931))) (node (node (lf 981886983818403986) (lf 105565599039546) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 869299194036617376) (lf 125359358771296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904298930391) (lf 7969849200743446724620) (lf 136904298930391) (lf 136904298930391)) (lf 3219847)) (node (node (lf 6644097059) (lf 8412553061706957799468) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 1130500273828397082) (lf 127007486189767) (lf 127007486189767)) (node (lf 122610245099679) (lf 7969786161343779700768) (lf 122610245099679) (lf 122610245099679)) (lf 3506491))) (node (node (node (lf 1188989885118226436) (lf 3539325) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1130514570432561222) (lf 7449731147) (lf 7449731147)) (node (lf 9076870068535266164902) (lf 8191237171017337569328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295474323) (lf 9150503880653881835548) (lf 14295474323) (lf 14295474323)) (node (lf 11584834534455804051498) (lf 116561923440716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 65427317907527) (lf 972878683709308936) (lf 65427317907527) (lf 65427317907527)) (lf 8121147447)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1130488177992351752) (lf 13624729795) (lf 13624729795)) (node (lf 50033349713947) (lf 7231862349700968775702) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 15369347237) (lf 7822338316140471222316) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 855771897982861344) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321377) (lf 8781532972581023940640) (lf 15101321377) (lf 15101321377)) (lf 3227975))) (node (node (node (lf 112711552868493) (lf 6715389547731715719196) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 8265042170506912530496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101190345) (lf 6493884492663606050824) (lf 15101190345) (lf 15101190345)) (node (lf 1117020816129425608) (lf 972885284000301124) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 100066162565266) (lf 8412724189696705167388) (lf 100066162565266) (lf 100066162565266)) (node (lf 11732417495893935505438) (lf 8265105231896812109908) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122609976533143) (lf 8560199052099731406856) (lf 122609976533143) (lf 122609976533143)) (lf 141303956300009)) (node (node (lf 12819095707) (lf 136353133035596) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1130488178260787212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869909) (lf 891813891356016662) (lf 6241869909) (lf 6241869909)) (lf 3244315)) (node (node (lf 126455515504802) (lf 9150593961442522431532) (lf 126455515504802) (lf 126455515504802)) (node (lf 119310502125705) (lf 1130534359360454692) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007331) (lf 7453277329477995986980) (lf 15504007331) (lf 15504007331)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 8265060179407863906358) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 1130531061228175402) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062975421309026468) (lf 999900283486847014) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113261375897744) (lf 8412535038512355262492) (lf 113261375897744) (lf 113261375897744)) (node (lf 65425170161703) (lf 125357211287616) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (node (lf 909359) (lf 8560181067388035842110) (lf 909359) (lf 909359))) (node (node (lf 10404369013426501156891) (lf 102266795671606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1441187619047702576) (lf 125358687682646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510288981) (lf 7305658327697637818380) (lf 6510288981) (lf 6510288981)) (lf 2056429)) (node (node (lf 123708011454609) (lf 136354743648356) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 1130507970141470742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1826911) (lf 7231862355198526914592) (lf 1826911) (lf 1826911)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1130511271360757822) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288167) (lf 8191237167718802685994) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1319057) (lf 9150449837458353291292) (lf 1319057) (lf 1319057)) (node (lf 1107989974287310998) (lf 119860189937736) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14832804051) (lf 6494019600652427411464) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 8781695125257353756746) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 123157785346106) (lf 33537319477275) (lf 33537319477275)) (node (lf 1153027619828400288) (lf 136354743648356) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136903762026697) (lf 8560262104693537964044) (lf 136903762026697) (lf 136903762026697)) (lf 3293443)) (node (node (lf 11476983971) (lf 7379562415175108132908) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1130512368456482842) (lf 127008023109831) (lf 127008023109831)) (node (lf 1008928926440472734) (lf 882806692772347936) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935))) (node (node (node (lf 13422895236) (lf 102265050841116) (lf 13422895236) (lf 13422895236)) (node (lf 7449468967) (lf 7896161328929044070458) (lf 7449468967) (lf 7449468967)) (node (lf 1695947) (lf 1130522267282505802) (lf 1695947) (lf 1695947)) (node (lf 66527500755045) (lf 7969903263730184568880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1745053) (lf 8265096193911231774748) (lf 1745053) (lf 1745053)) (node (lf 137451705688218) (lf 117661435084876) (lf 137451705688218) (lf 137451705688218)) (node (lf 119311441748167) (lf 7231979435594699227144) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1130496974085505032) (lf 15235375299) (lf 15235375299)) (node (lf 122610379350171) (lf 828753600967917590) (lf 122610379350171) (lf 122610379350171)) (lf 3244303)) (node (node (lf 1368103) (lf 8043735273822407524396) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1130514567882424352) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248821465) (lf 8560199065293870940192) (lf 17248821465) (lf 17248821465)) (lf 3162443))) (node (node (node (lf 774704907479523460) (lf 7527046286976412385308) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106114751783085) (lf 8412634137495366893632) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101141137) (lf 5682272789415183171592) (lf 15101141137) (lf 15101141137)) (node (lf 136355080093896) (lf 999907981276201030) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 963870386419851410) (lf 9150620974244193681436) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115691405487) (lf 8265123246295321624660) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076770979996205891734) (lf 8781695088973470040072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775456441)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1130496974353940492) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321741) (lf 1071957876451164182) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1130507971215212582) (lf 13490495625) (lf 13490495625)) (node (lf 13134604255219359170628) (lf 7969849213937586257956) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490139)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 8412670160794827784246) (lf 33538393350181) (lf 33538393350181)) (node (lf 119860593524939) (lf 1130507971886301232) (lf 119860593524939) (lf 119860593524939)) (node (lf 61029942616103) (lf 7453376409769309945894) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 7822257242551085383708) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8043699260418551283784) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 8191075019440519381000) (lf 14698569923) (lf 14698569923)) (node (lf 16040706222) (lf 7969885260326791331908) (lf 16040706222) (lf 16040706222))) (node (node (lf 102814874558611) (lf 116560447045686) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 8412724223781565628506) (lf 106115691389089) (lf 106115691389089)) (node (lf 66526963769417) (lf 7010555458514021908492) (lf 66526963769417) (lf 66526963769417)) (lf 1941725)) (node (node (lf 8265006124671624773776) (lf 2031736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 1130522263792844822) (lf 56630151028807) (lf 56630151028807)) (node (lf 12913153249393488019486) (lf 8560027928508030550048) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375405))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 136351656640566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758931085) (lf 1130525565012131902) (lf 13758931085) (lf 13758931085)) (node (lf 127008828350631) (lf 8560262121186212380714) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570256915) (lf 8043681221830785957916) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 9150611991234194735176) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 828759097586614280) (lf 14832804037) (lf 14832804037)) (lf 1859795)) (node (node (lf 10805813403) (lf 109964048269376) (lf 10805813403) (lf 10805813403)) (node (lf 5570601027) (lf 137999850315814) (lf 5570601027) (lf 5570601027)) (node (lf 1117012018962530504) (lf 8191048005539336503318) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3514795)) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 1130531060154433562) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 53332690018337) (lf 1044936279357980704) (lf 53332690018337) (lf 53332690018337)) (lf 3473729))) (node (node (node (lf 42333143965709) (lf 116558702215196) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1130531064315183192) (lf 13893198023) (lf 13893198023)) (node (lf 8121032805) (lf 882809992917844030) (lf 8121032805) (lf 8121032805))) (node (node (lf 3691175955) (lf 8043744272225569259548) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 119860458373196) (lf 4094124061) (lf 4094124061)) (node (lf 122610110881943) (lf 7305793433487435923464) (lf 122610110881943) (lf 122610110881943)) (lf 16577781943)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 1130511267736879112) (lf 55531042021443) (lf 55531042021443)) (node (lf 120410684874907) (lf 7305676347593705472022) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 1324114369164140578) (lf 8043744281021662281772) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13490512069) (lf 1130494776941264932) (lf 13490512069) (lf 13490512069)) (node (lf 1859683) (lf 8560289137286418513952) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 918828892453707908) (lf 8264916049926136627228) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318457409680) (lf 8486457142587358347328) (lf 97318457409680) (lf 97318457409680)) (node (lf 123159128408208) (lf 6493929528659879837704) (lf 123159128408208) (lf 123159128408208)) (node (lf 7449698347) (lf 999917876880851032) (lf 7449698347) (lf 7449698347))) (node (node (lf 5972959241) (lf 102266124582956) (lf 5972959241) (lf 5972959241)) (node (lf 105015911309487) (lf 8486511196778003169364) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287348821) (lf 828744804203675660) (lf 53332287348821) (lf 53332287348821)) (lf 141303956054201)) (node (node (lf 4362346525) (lf 123159664394326) (lf 4362346525) (lf 4362346525)) (node (lf 125907840344261) (lf 1130511268005314572) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 7969876227838769135638) (lf 6241755165) (lf 6241755165)) (lf 3211553)) (node (node (lf 96218878664867) (lf 8412553067204515938358) (lf 96218878664867) (lf 96218878664867)) (node (lf 14564270217) (lf 1130522264866586662) (lf 14564270217) (lf 14564270217)) (node (lf 130307766132963) (lf 8560172045895129923620) (lf 130307766132963) (lf 130307766132963)) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8412679167994082541622) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688581) (lf 1130525564072607792) (lf 51132458688581) (lf 51132458688581)) (node (lf 61029808136231) (lf 8781695105466144456742) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 8486340029205837201436) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 7896161336625625464904) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 6493992579054663139336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 24696963176) (lf 8560289157077627813956) (lf 24696963176) (lf 24696963176))) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 125358956118106) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622509781) (lf 882806691430170636) (lf 123709622509781) (lf 123709622509781)) (lf 17248821441)) (node (node (lf 2617548835) (lf 100067101294636) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854519879) (lf 1130491477735243802) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 123710025195679) (lf 7305676353091263610912) (lf 123710025195679) (lf 123710025195679)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 7896071256936496496698) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 1130514570298343492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394310) (lf 1071957878195994672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 7896125283639350624284) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 8560081958509419560968) (lf 52232775720983) (lf 52232775720983)) (lf 958549)) (node (node (lf 10805813389) (lf 119859653066816) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 138002266234954) (lf 13356277955) (lf 13356277955)) (node (lf 52233044189211) (lf 8560009908611962896406) (lf 52233044189211) (lf 52233044189211)) (lf 3260681)) (node (node (lf 11611185315) (lf 7822320301741961707564) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1130496975696117792) (lf 57729259987013) (lf 57729259987013)) (node (lf 1585320401323098144) (lf 7305793446681575456800) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040452267) (lf 9150620990736868098106) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 5534653800828964536328) (lf 16040714439) (lf 16040714439)) (node (lf 136904835916005) (lf 999903583229689918) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838921751) (lf 8265123215508996046876) (lf 5838921751) (lf 5838921751)) (node (lf 11658630518499585654812) (lf 125358016593996) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 122609976631495) (lf 8781532959386884407304) (lf 122609976631495) (lf 122609976631495)) (lf 13872496543863466164312)) (node (node (lf 10805829783) (lf 117661435084876) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1130525561388253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224362949183415074970) (lf 7969786155846221561878) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490073)) (node (node (lf 127005338427555) (lf 117659287601196) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1130507971080994852) (lf 14564270279) (lf 14564270279)) (node (lf 15504023779) (lf 7453250307880231714852) (lf 15504023779) (lf 15504023779)) (lf 3490133))) (node (node (node (lf 647199) (lf 94568469331996) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 8265105220901695832128) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (node (lf 199018181902378) (lf 1071978769453793374) (lf 199018181902378) (lf 199018181902378))) (node (node (lf 50029859676187) (lf 116559775957036) (lf 50029859676187) (lf 50029859676187)) (node (lf 864796144299262110) (lf 125358553464916) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287348809) (lf 7231844329804901122060) (lf 53332287348809) (lf 53332287348809)) (lf 1153058410315055288)) (node (node (lf 6510092321) (lf 1753174) (lf 6510092321) (lf 6510092321)) (node (lf 125908377247941) (lf 1130534357749841932) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 8560262110191096102934) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 837765199746654370) (lf 7896071254737473241142) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1663051) (lf 1130500274902138922) (lf 1663051) (lf 1663051)) (node (lf 125909316706469) (lf 8781695104366632828964) (lf 125909316706469) (lf 125909316706469)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p37640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fd217ec70f0e0e3f1417e876304c23fcc11a8ff5835e081a7f9c7631fae30b27f8c3d707113fae30983a09faf1c1c18a8fad852e0bea3b1c2fd17ce2ff40cf8fc504121c3c383876300f201f40a38fad17aa3f64610823504ba0c0c17f8fc1850a0c14796476385fa2f9c5fe819f0ec63fac7e287071fae308412b82211822091c7f88fc106060a140e98787104e1d3c047844101013f067e2876304423044123870702de316c7d080810e9e1cac3c38fab050a3f027f8c7631fae30847ec8bd51fd602647dd8b629f833f0417d4fd785fa2f9c5fe819f1f8a08243878269046a09747eb8f7f013a2f547ea8c2c9faf09747f584411f42023c0b78c5a9eff090438380811f4e1d3c182872b05f61e1c14281d285fb1d8c7e282090e0e08941158c11184208fc17e814702de058462d8bd51f420274040874f0e561e1c7bf8bfd1f4e3eac182828505f53f1e7e387829f671c147d38fa11f653dfe13081a91efe07927e1c26105610bf63b182fd17aa3fac7e18fcf827e06427e1c2fd1f8504e609c8fd685fb0bf47f88b6285fb3f3c07882fc9fe31d8c01a8feb00913cb61368f2d03a53fbe41b87828ec73f147f68fd917aa1c3c3b182391fde05ac5ce80f11fe13fbe7e28fed04ae1c1c7f74ff196c63cd601c8f349fdf3f0417f4fdf8a8a3f7a3b1cb7f1f8a3fb47ec8bd5012a3eb412b82090e0e1c1410f820717ce005400c80251fa22ee4096805b0e861c8c3b18fef05fe022c0b7816b0836316c5ce8c55016a15140864fef9f8a3f047f6c70f0e0e08dc11d825d1fcd3fae7e2870f0e0e020c04282ff04e2029411b8fe984763f9e0d582069fcb20dc3e14fe38eca3f8641c874c9fbf04347eec7650e4e3f6e3a680809fb30584383825706360bfa7e2cfc518593e3e38687071f1d3f5e383870502493f563838161062e0bfa7e9c0f117393f460b38f829f9f03c45ce8fcd8172039a7e5c75b1f93205c3c44fc7906e1ce27e2cfc91f8e0ad44868fbf18221c1c17f808304e63f127e4c90d1f7e304412b8fc49f8f24347df8c110e0e0bec18a8fc59842082c1408be69f872f5418b8c2c9f830c546164fbf8e0e3ed27dec42d082d1cc6398878a9f7700ac0244811907e20427dcc29901cd3ede3c580810e621d4a7d4c7070e0a3ea27dac25d04053ece7758c5a9f631c1c14c831705f53ebe3838705026e04927d6c1470e0e1c140a4814b17723ea45ce4fab8346074a17ec2fd17393ea605f81289f4f09b4040879b106e1d2a7d2c12b025a2dfc7d1c03300dd3e863828449088a3e7e6268f3118a93e767ca8be69f371c1c0418f99810a0c0a7cbc2611f2b06a40f24f9384c23e460d481e6903f1a8439ac735103d3e3e04280a91f1b0cbc17f4f8b8e1e1acc01780310c1d3e2601883ee9f0f027c0264f858e221ad41bd84b89f071c1c38281289f031ad435683b3076a11742764f7f852e30b217ec29918590bee17e808905f53df604582fe9ef70dd47bcc58709713dde29186fe9eeb06c435c4f4b8b163d2a7b9c6630df51b8e25087df0dc61cde39b88329ee315c40bc85ba9ea7041409847a39ea61e8a7b7c269061d3db60b9832e9ed71b4c15b86fe9ed31b4c38e82b90dfd3d9e790801a9ecb06ac01a81cc8f631ec43d0c8490f413d8e04685ae9ec305bc1804f5f8fb220fc3fb4f5d8d761b8a7adc57d0e313d6606f82948fb720bc3ed4f57815e0cba3afc7370ebd3d5601c81cc8f4f1fbc3fe87a68faf1f5c3f3c8490fcd3d4e42488288fc721243f142cf8e0e0b3a7a8c6b91e9f005400b85e89e9b162c032818b02893d2e0c4806502893d26366850301be13327a3c25d03fd3d1612d82009e8714b438d86fa9e8316e423dc82d105e1fe2238c471010e11ea79fc6090e2e12e279ec00f002e0e1a79dc1ab05a13ce616782d103563cde12e82009e6b02a40244f3387f6013a77bc3471ded3cc622b834708353cbe38d87029e5b1e0c41b879a85a31c1c1684f2b8106021c2d64f29810e022c0c94f2787663c96312862d0d713c8e3858803105e2102790c1ad0d7113ae36a84eb08ae0eca78fc45707613c7622c841a9e371be429d4f19815e3c5e1fb804a9e2b029c0af81909e2711840474f11817a126a787c6af0d6e13b2786c71d0e053c2e36787009e13029c024419b8172034a0cac19b01060652783c3f900993c1629887029e071a1438c4f018b8e3bfe22984789dfb19c433586cf0dfe1c3435c4efb87e6013277cc0ad063e09ea77bc457082513c627886b109d53bd62e985cd0e313bce2298479010616b2778cb5b0a8a2d7a777c4ed09d61b547764ee586823b92776c45107ae16ae19f83b28b5316ac04585a89dd7058c2e38ee988a616b2773c45107c60eca1f7c0ab07de012a772c4271dc7113c2094ee18926125476e82829dbf1c2c187883d107e1eca76ec1cb0386006a76dc6c70a361b8a76cc6850d6a3b5e2c587189dab15a420185490e161f9c769c84910753b4612f82029d9f06bc0ff467d880619f2766c6bb0dc217c4400c82b0f3320fc400421b84361c2c3cc882110853b2e3428ec98b061c62763c56908061532762c46708de023a761c0c302453b0635b86b10c8a18fc75fc26303c93af635d86c70dc53aee246848f00351a3e346868f01013ae613586a2858f09fc17182d3058d3ade2b28591090a152236fc6bb0dbd) (ReplayFast.packedGroup 6 0x420683d8302a0bf1124222905ea0ff1c1c0b58299060541f60418fa29f7305ac7dc507b81161a5a826d04d170205245c1404b84d2012a835c0811fc21e3a3c6c8370f19012e025907b005600bc7f68fbf121a412e835904b16dd41ee02587070092020c0428f9b056a0bfa799c02f1e6541e6227841aa0ef02ac81e50638896111c22090530eaa2dec1f18f8780563e1a025c04b05fa3ffc82d906320ee111c225905ca0ef0bf47ff905b0096418c04e807b0e462d3a831c09d0e0e418c12e8203040e3fb400c807b0e0a1104223844d08363144052907382de023a831d063088e112c839907581e22e52839c7051e6241c60788b92a0db1c146048f31180d418e04e87231eff03c45c4472383463f7c7bf404b9ffe0bf43b187050d661ab4833804b1ff61c8c5e78f310c922f3482cc61f13291c8e2238677177e01ee12e87070406081c104819d1efd012e833905b048a1c1c38281611faa0c5c042808d04ba0bec0c88285025601ec0258fed00da04e420b872320da026c33b8b4e8e472d6c04d906c80f71c1403d8447089a112c808905d20c61c8c3a1872b1dd63142395c705082e414c20e801f00b9012e383831705f60a147ea825d048a1c140258f3120b202043a7872b0f0e3eac0ec861f180d012e383831705f60a147ea825d048a012c5ad8c09013602048048faa8e4f209c3c3404b82561c1c18b82fb050a3f5412e808d02c2416c1229071027219dc5c4900500961c9a838c12b02c2091483780810e9e1cac3c390711712401409b8726a0e309147d5506f8136025c5a1506d81021d3c39587871f562e248028727181141ae10c820f17b141a60538ff2a0cf00b4832c0ab00911cf6413873ca0c709143a5878301021a44810505d8e0a2d6c7988b589fff3ffc82dc16b05323f3282bc09f00913ffe3b18b8705fa1c1c7ff8be904ba080c10390491fda00445de80f1169a1a7404f804d07f22fea7ffc763170e415c17e9061048a1c1c82e8bbd013a052c82d828505f63e6c1828fff04161a745eb8bfb202603c45a6505b8296418480580f1169a00b40248083010e416a830c705088e112c82fcbf51e622fca82ec76320ae0bf412287070e0a05847ea8317010a023417d828520ba416c82f900b089a3bac5fc505f82a23ebc5d1500b8102402c070505b8e0a416c5f98f310cee2fd282ec09b012e2d347dd8b6ca0af02cc05a9056a0b71c1425d84c90b622fe2625c6170c3e312a82cc09b012e3ef45a150579fa22e8a82ac08b0605414e3828f31082e10b45bc4ffb813a026c5a447278e0a3fec5d280810e9a1d3c393872b0eca1d6408680e10a8a12ec2d88c0c80973efc048809d0136025c5df8b4f16de058418b802b009601cc2348198a0a3059c827c0bb1f0541360a58151173d412e1058b6aa0931c1c35681611faa0ac4181504797ea187c623500da01a017a822c8390e89410e1428faa9da71c145d18bb10c3e3cc45d748238d561c2c7698822a0832de480b8b7ca07f029401ac03500dd40f61f19032a01340243c3503b831a0cba80bc45d202d40e60a4812d0102017481bc74b106e1d0a81ac02b00dd40ce016804a9f7b113c7de4755888e112c62347338f9602043998754a0631cac817c74f010140b6040874b0e9e1c8c39587390f8e40068008046a05702041ce874f2053209c3e35027844a080a812c78b0fea1f22811c19d040d3ec65e98fb1185540860d181d4a03f306480ec61f06720e827dec7051f79405e3829016a0370054103501982722f0a80bc4e70b61405638284470896306c7988c189f1b083c04b8ffe96e73cc462447638ec63fb47df82fd1f1a2dcc60050118e0a11347758c0ca00b02cc05a8fd117492dce17e87631f1a0984386870716e60cbc17d82ff0546020c5c68ff320093fde5d78f3117612dce7fb82fd0ec63e34130870702c20c0c14282a320222dca809c02f1e0d40465c6901102a202d404b824b015e023c22080810e9e1cac3ac80e108a6114461584c9184940467d78ba8a01f016c136900d8e8a401e41c879c9fef0bf43b18f8d18293fce01680489f8b113c0474f8d9fda3efc13087110e0e1c1414b8fd505f60c0c0f283050116051c0b78167003206a40a2841b1f1a2f0c5d38b7117b62ffc60f8c1b025a151410988749f1b3fcc38881450e0a2dbc5ec8ba5177e30246068219025a151443a476384c23f140d48ff71f8a09847c6876302d6058480380350091402e3ac9009904e1d3a803cb8d200b2d4c0788bc48ec709847c68fc5035200d43b182fd0e1a1c1c17f8303011e0cbc14282a30272079c8028ba9182a1acc356900708a218fa803c245088218c40248b8d016a401c04d8081184a1d3c395875901c213242298c2aa00f2d3c227867716b540165c681511751400e0a8815517314006002839c9fff09147d34ffd8cee2e527fdcba502a22e227fac13f1f453f167e282611fea07927fcc4c901c13fde14b81e48ed3205c3b44fc585fa3f147fac29705053e363868707010602847c64fdf8e0e07c449a4fc5802a3f4400c80110e1e09843b182350e0e1c1417d8f9b06060c14037808b028e05bc0b581610256106c7e28b8b17122e0c5cc8b85048a3f7a7e2cfc51fe719dc1258c1b17c62f3c6288fdf841602742268fa69f8b2efc5ff8ba5181a302404e8245016a11347ef47638e0e)) (q (ReplayFast.packedGroup 6 0x308c149828b214602d418280d5067607543c587f50f920cf461984450a8a0c3219ec08b0e0a3cc420d8c310662132422483a08677022c04486ad0d6a184c34d8c3b0c2e187c61c8c3107c20edc27685d1032a033c78d430d967a051c3a9872f0ed60204086809b02560b6c893830d001a1ecc19d833d107e2094355475da14602d40a38705226e074c3c587f50eba03842648c311e6230cc2a28a28a26f022c04490e9849e44da7e4d05f01e2035404580890e0e412417d82850082093c7f54041816a3f245e78545088a03540a3808b007e408c3c587f50ea61cbc3ae876b010203840868ffb00822e5c25d84c902562f3487483df033e0ec4198800c9f93051c04580890e0a1c1c798841b179a0064264820701c22efc3ad82471f923eaa8a2cc3720922f4a886d05f01aa1ab4170828d22191e26146824d01aa00fc0b18789172d450e10481f48f13058c05a81470e0a17042d484bb01c21d6c40b8789204545065da8163173d44fe04185d1227b0f7c23c51298e0e27ea82fc0f101aa400404580890e0a1ab438386b517462ef4824816305662fbc5fc905f221615145fa8f3108362fcc27980190992081c5f482c514ad442e382870722160b8c52c505f8112022c82f9128a2771c14544505f81e22ef40b18bf9011203548248bef0d5a0acc8008ba30e0a1c1c35a905f17d20b144fd8a590a8a2fd406f91359e6213cc52b505f81e22ef40b18bf9011203548248bef04a2417c8008ba3028e022c3828707040e080c00c820908362fd42a28a8917da0c7c5f5809b1f4d44ce16282e4a257022c0448696a24f020c00e801f00462dd48918c2ea1470224383819d0346428a891c43700e1433600f90cca1fb184c34d50cd825a016a800c15d21fa4004895808b011244cc89390cca23b3ef460450cda19e40040ae911d200205740b381470e0a1c1c89180f1178a2f2489a8249003e02ec04081270e9604ac41b874300b6084c86651238126448a89cc249047e305a89bc697187544d68488b68a2470574045808901322da47de9123179d44ce800815d02d244c60788bd2a25f022c0448443088e312462d912d8c761a6a895c0f1177944a634b8bfca0bf1c1482f5127889a1a5c7d0512584a23042891c6771fd71a5c5ea41ed811602243828c331e62106c6188019066213247f581eca24303c45e7511f8992295a88ec0f1177d446e0448f949f3b0a140448f9ca22b03c45ea5001a1fa05740b481671f52051c5c38b83171e2e64867809921fe2e2412480810e961d3c41b88270e721f1c88a828522322e5433b90011739446604580890e0a3cc420d8b9300320cc41a081ed1722184c88bc3c10739444630981e6a003022c044869b0c7644443098b9317360f1c80051159f5205a45cc90ff02ce2e3c87e8b87219e2e24124815d170602640a380810ea2205c3d6911517160c2c17451159f5205a45cc90ff02ce2e3c87e8b87219e2e24124815d170602640a380810ea2205c3d68147010602241749113860a09ea888c08b011218ac34d502381121c1c7d581d320462efa887c44d1f4143f687e8fa902ce1ab40e7910d85662492804d00903b1442e3828a28a2132f3c7988bcca20b02041748751102e1eb287ed0fd2209441e041808904f544167d48169173243fc0b38b8f049a05745c18099028e022c04487050e0e02043a588370e8642445b2801f0176049c095805d00b610741048417212e2e545c4867722071a5c5ce510184422d9287fc705088a11245ca8f31172543f60ae8167051a43ee0788bc8a1f3305c1468b8aa1ef1c1c12b90989f5f05747d74fe1801a02047f08724a1eb057c7e650f38ea607d43cac7f50f293f9e3838bdb1fce2ffa877c0b921dd1f2e3e58bb897a306ac5e850f1811a11e2877c16d09ae03a23e5c2c518211f0641387c08f5f1ebc3e542218e0e088410150ed84b21a5a81bd03701013f8e16280811fc6042a7d6c7071f592f46383821f04092e5e5e88b96a1d70b1408550e98132024c5e18bbb218a2da2873c73d0e8d439616281f4a1c7159424285910a9543862c88b26a19302b486450df8e0e059c86ec25705fd43267d486ad1fb2432415950db82ce0aca86cd0b70101435e12a82730106413a86ac70f0e0e434e11d823921a3094c10350cf8e0e43023d2c83f0f4943361408bbaa1970ad415750c984aa09ea863c0a3045609ca862c0a3045600d2861cfd9174d1ed641687b4a18306bc12d8206a17f0f045d650bd84aa079285dc6e121731c2c415883f107942de40b875097a32f445c180f716892f4607a80f316912e5e5cb8bd101e22d7285ac0831fe51b8e35d84810a2a159c37147378e6e1f7a859c2551f2942c6383831505f53ffe7ff8bea8fd320fc3f450af82fe16fa856c0bb025120b6417882ca1571d4c04050a99fb23fb2853cfa917511f6641f87d8a14b02a47f950a3840e300a850c7071f56074c8118ba4a13f0c545d4509d831a0cb284dcc33088e30ea84bc707212d42660b38302a12f0814101801501123e0a09cc15d027142563278ecca1273fd41974fa982ca3ea2848c7050e0e02ec09d81269feb02847fa508f84ca423622a8696a1172e9433b8bb09f1f020c0538f8ea11300bc8324ef19de22d1a843c7051dd5421622a808ea10708fc1208be8a00b11842d64ff9981a301c80281591ff1) (q (ReplayFast.packedGroup 6 0x6a4000808903ca30b414e8fd28d1b051c3465023828e30ec346c68d1f4d3fde13589488eab1d54626844318a93fae61b816d171d3f9e096830b11612f963a5808097bb3ef46194b7386160b144d04b37a272090c60140018116022434b800086772e940d1833c85271c1422284491fed00d63828445089230cc7988c30800300d40b5800100830104127825117dd01065fe824d1875000619d803502be05ac020814701121c1c1498bfd17aa30ec62d8fa101021d2c41b877d000230441038203033a06ac1048be7104b00840dc4001a0022ee40a38fa101021d3441c878f0eca022c0418705058a068c0fa82091f4a042c08780010a8a315420b841d2072130e7de8b7e85270cec020870509862fe4149844708961d765b98c5085270a4c606814701161c14040874f104e1f1c33b8c511e62106c62483310682187c397d11718850a4e0a3808b01121c143838207003206740d5841b17ca31440108447067a0204309861f0e96312441b829289870cec01a815f02d6051c382870d089a130c196875d166e02043a788270f8e2f743978bbd17de2fd44128bea9f930c2c544472f8e5e1c340b5815f065a02243828707033a067c85182071fce2efc604882586162092397c44d028e02043a888170fe21d3c41387870e1a05ac0af832d067a074c30f82851fd63f243978bcf0a8a442a7f5c613089a051c04580890e0e30cc6188c030a8a081c00c83b9097616627e4c72f06163f24885472f889a1c14544872f1f93151460d4b37889a40040a380890e0e2e8c5d38ba5040e0674397475d8986113480081470eba2e8c5d381a30e5d130e226833b2002051c045870509862e8c59b8ba52116020433b8f3108361d3c7698baf06620d044138bad0f8e445a59bd001028e022c0448707040e088400c819d16ce007c040833d0e96184c30f8837175e0a4e39c82928987113419d803502be051c044870701021d3c3a88827102e1f1c3c387f10eba2f742618bbd179e2efc2a282070b32005481184bb050a03aa261c44d0676051c040874f104e1f1c3ae8bdd0ea2205c3f8874b106e1d0c044870709862cdc2a28c090406088410490cd16f52cde01a815f028e022c04185950b6616dc59b8c07227a302a59bd00101121c443828221028a05e447244c3889a0cec0a380810e9e209c3e3875d17ba1d4440b87f1006a05ac38286b30d5a1c1c1c886491f922cdc5f78bf50a8a29642cc85951646177416182c1098e130c2da88229f9311340a380810e9e209c3c380890e0e187c78d8fb3840e06740ea4f1b8e0a30242a28b2297bb022c04487050e0e0ffc20d801906620d041038c0517d22e6c836475d889a0cec0a380810ea2205c3d6874f104e1e1c3e3874b106e1d0c01a815f02d6022c382875d1e62105c20d841d06620d047de8bdd1f1a3c6c5bc812d0e553e365f88b6d004604b402e4f1b8c3e40825eecbbd179a2f2c5cdc61f222d1d760a3828b0eba1e2633b8c328ebb1c1438382c505ce296417583090a8a150c29f867517ea2cfc348c28f050e208a19dc03502be022404c809b01262f545e18b6904423ef45df828b8cee2f3a01ac041006a051c0448707170e2e6419d90ff05162e24103801922562e741278691067a026c049910117151a4604586ad0d6a184c30f861717262e6c1dc83b307ca13b219ecfb703a90a2e01a808b0112440c01a8b87048e01045cc90ff1ffa051c04587051e62105c20d8b93083a005c00983310682187c5c8802307820e743e187c7106e209c3df874f06ca020424e809901262e0c5b2813f01a5010601a816d170e0cec0b78b8f049a058c5c18099028e022c044870505160754309833d0d362e2c5ce861f17263cc45ca844701021d2c41b874300821a3e33b8b88867b0cec0a3912b173a1a44397433b81121c1c0ce81a3040e2e22145c03502da058c5c18099028e022c044878b0fea1d4c3479102808340040b68b8102c62e0c04c80890e0e080c1108209219a2d9201ac6ad01aa03c482f828b006a0b841598041051a1d7412682e101aa40040a3878902e20cec0cf833d03a52cf6382844708964422020c0f120be0a2c01a828d01aa1ab417082b30eba026c89580410f122cf462d4789851a1e243ae4b3d849a1c1c59e8c0d058a243a59ec147011602243828707040e080c00c820908363e9c2238c5080830934146809b22561d748008147011201048948b3d089a441259ec7071f661f2c10482028ebb093480081470112428419ec787104e1eac174433b811244a41628fe706760c7c501433b98022f445ee4035a0020cec5d580f11792417c06a86ad05660224186914505161d746118035067a44ac61d433da0022eac85180d5028e0224127844d0e5e43e459e81d50f161fd43a987c901020cf40498c3316ea088433b8c02967b1c1430f8c311e6230cc412c545127d1cbe127809b0d5702043a788270f0e1a2c0ea4035828e020c044870703060c7c87c809b048244ac61d844d1f4e08241018c031f1a082c5ba803517bd0cee04480d501e20c348a2905f200241245cf8fc9028e022c0448bc5062a2f0c04d8feb1786113403d8723177d0a2e07880d520020224886830d05162eac8248b9e861b058c0b78bc88517022406a80f1221a4514182905f01161ab47e482b321d20a2a149c3b30776011a145cbc90eba) (ReplayFast.packedGroup 6 0x1c146188c371e62151461940b7a0da15146064035a002000486781472256417c01a8bb9174a2f2c1258080806b1c1408080350e0e29645ec80b7099605bc811830c899704045ec905f2256051c265901101012e4605a8b8889972e44080c0b7225600048678161020100d601a8bd9016e417c89590010002433c0a38feb0996020488b83910e0a1ab435a84f302e243fc17e44cb97b202dc0f68001028e1d3441c8765021a02d42658b8e9fd72f6405b905f2256000486781471fd60204808911782de4406601824b1875404600090cf200205c417e824b1eff3dfc5df4feb816e2e442c7816f061a2f160788fea97232f640f68001200205c47eb8bc501e22f6482f8001011602243828b990a8a2e5420d90bf06822e425ecc0b722560004867816b0203300c61d87890002433c82f8147016e44ac61d8c030496020404580890e0a106c85f8341185d00d605b912b0002433c0808bd902e6057c0b09011171e300c61d824b006943fe1258c23971230342648b0697b32f640b581ed00023f5c5c6cbc501e22e325ecc12b016e417c89581ed0002433c0a38c0318762f24125812d01022dd43a690c510722f7c3928c229797417c89580012002022c0448705220a106c85f834117591cbe25a853a8b6b107420b44c797122d945c2907d05cb06848a140b78002433c82f814722562ddc0408751102e1fc43a688390eca1c14383872f220a0b946088b3918122f2c5df90ff17b243a460685450b2a296408685990ce616d416182c1016e131c4114bd98e9620dc39c81ed0002433c09590c517b200cc0109101180a444e1e0804685cb44ac39791050002433c82f814716ee02043a688390f1e0b1417281f50412445a172d12b0e5e44141628001219e417c0a38b7701021d4440b87ad03da020c044819d219e2ddc0f2828522260b9288bc1ed2223020c0448276a21b0c1413951098d6a163c356839109e61c143838a5914ae15142648b94a20b000486790012207422c5dc51018106448a874c001219e43a287fc001219e2efc8008ba50e222dbc0a2812d219a3034874c16d1efd4336382854511c92f2e0a3815f02c62e2460684c90a8a16625bbc24922491cbe82f912b0002433c0a3808b01121c141ff84170836109c7de841d0e5e30446028251217e0202397c3310026005c00c905f200200040a380890492020439790bf175a2ddc162801f219a40e40af8bcaa19b163c1c886ad0e0e1ad4279911f172142fe3a788270f8e0cc400c83c122220e72397c00120be051c12480810e9e209c3e38089217e058c888872ea17f400482f8147049202043a588370f7e1c440a290bf1796008c1e08365093a034a85fc24920be4004866816d176a310c85f8b7ca19b092482f900101e22e445b28b81217f008c81c505fa256112c2248c5b02c605b47e9cfd317a940461868c3702c22f4a7d0cfd71855132e7eb8b8c83db07b42658c1702c205ac7d08bc2899707b404580890996405434b8c208997000486781ed17fe022c0448705099630647988c1b225a2eee33b8c208997000486781ed17fe09240a380810ea2205c3d6900103da2e9c00090cf17fe0b140a3808b0112132c5e18bbb183e05b47d0c0f117152eee8678bff04920b14382870714b20bac2a282851836106c346c01903c9132e1c886ad0e0e1ad40af8163171613cc88f8c1e83db022c044869703d90a461e3902c83db1a348008001219e1d8c59b81ed052200048678763166e1a34800870d0e0e132c3ae8bbb173e2efc1968f9d858a291a3aec4470eb92eee00090cf0ec62cdc0a380810ea2205c3d6829105d20a143a588370f361c3c88d823504da3fd482544cba0020004867814717aa30443e5816318b63e84040874b0ea220dc40b879b0f5a0b947ce820b04d90a4600090cf0ec62cdc3469001028e022c382905f05222ee45ea87cb02be058c5ce8c5b016a3e84040874d0e9e20e441387650f8e04442a28c551e62106c6268331068213241cd83c118890a4680080010d1a1d8c8678b3720be0c1c0a3808b0e0a132c33b86750eba02043a788270f8e0a445cf91411762057c798841b17022ebc1988341099242fc1cd472f81161c146288f310836312419883410e5d1d763828b3d089a1d72148c2c50e0e1c1452c868d0002051c35686b501021d343a787511072209c40b87650f8e1eb4175828520222eec0af8163052202d4085856b0512150c242913518a12eee867870f0e0e446c5dd82352147082c4d64291800244645ca428985220a24411501181161c14359870f0e0e1af459f8a5d2236105c20d83710c1d132e0a387050d5a1c1c35a8bbf174a2ce4808815f02c602045c48c0d0e9a1d3c3a880b51072209c40b87650eb21fc42628c0920da3cc426484f301c20b8c52b44c5816a15143398111021a16542cc82c30ae2132c26288228ebb112c0b1875ca1433cc4628505fa19e07b61868bc9175630ec6018c3702be2e3c05a80358cee051c01a80810e9e209c3e38705186607b47988285186213248054c238002433c601808b0e0a00840d0800d06624282346c001219e022c04487050d2e1d8c346830b1876300c611905f0032428620d8788a0bf000404481e5053a408e0788b8e8d1b000404580890d2e1d8c3868173065a3fdc8678b3720021c3c38390230d1a2ee46088b73046a)))) (q (q (ReplayFast.packedGroup 6 0x43ac5f98ffd183143ae224903120bd426e04d809316e1417e3e38787073a0f048108bf09fd715140aa82e520da3014049801f08923faa800c25f04c6096411e808d1812306c5fa8ffd83461a4c30981d50f0e209c3c887ab03ea09ac1734feb878200d601a80809fab0f048164fa59fb2306a615cc1b18120b84386870f0e0e02bc0528bcf065a2dec11b8c23841e2dca5e5c70f0e0e080c103808f03562f2a59cc39b0e8b12ec07441f3967207cc61182650e8a30da611cb990e8a30dc0788bd31faa30aa607d03700b52f76105890c967307cc3a28c3704ca41fc6154745858a131460641f3967207cc847810083e72ce42a28109020a041c382844917ba115484784c71866024c00f841708361074198805d0e8e1d1441388390e521d3400681f301012f7622a84c518062f661328696967315141628b39016e097c5c88c4708a21a5a5e5c0a504752e46383825f040e0064382845b08352ce61628545020a041c000870508922ce40578455098a302417284170126007c047841d00ba08f481b4b39889215143828455098a30245df82e5082e026400f841d20721e2611e8696898b11540f6c25f0d2d00d63a7873d008d0006044808b200200d4049800116ce3ef434b910480031314382870714b20004044808b006a2e4434b809320a607b40b082c50f1230ea000c08b00022e4426281ed02c6057c8678705180e2e246068b39160e12fc60583df155e0ec41db833f0c6230141e68c0e9673000401a8b91219e07b40b1815f180e131438286ad0d6a13b41ef8045155d131601a809301162e4482981ed02c605840af8001219e1ab438386b5020202dc26282c5167231445e584ed189e12fc52b4bcb972207b404580350126414c59c913f188d2e460f6816302c2057c01a80930002433c382870722562e445e5907518762dd47de878897971ad4356839109e61c146114b918d6a07b40b186ad02be0e442798161006a024c00090cf05ca131426382c517222ce45c64b9197222f167de8b7c97231c1c88f4b8da212314259cc001219e00d404981ed02c60b9489585450cee316a263cc3716ea15145ee44c5a0e23ef45b242e5981a2dbc2a2911c83db00d404c809316d23ef45e78001219e2efc895810f8cee2f5201ac0012002022c0448705006a043c5d78f31225a4412087c0350002433c0a3808b0112131c0f6815f02c2058c5e28bcb01021d343a88839102e1d943f88b8d225a0b94086810f17210b963828b8d1e6213141728ffd016a0444162878885cb2e741728c3a898b2ce4601906d1712303460880b502220b5c2624b8d9726301c61882e5816a0b1408841ed898e00d40008147011602243828707171a05bc0b68bc5225607b47f58f3120be043c3b288390e9a2f64040410f821a043c05a82c5171d07b68958b8d02de131c01a808b0e0a1c1c87581ed05ca3cc45ecd07521350b965e68bd90ea907b6875912b0112022c0008035171a05bc5e2816d098e07b40a380830e0a02043a688390eca1e3c7d282e51e623ff405a8111058a43ea172cc31058a0b92875d05f171b00048678b8d225602240458035178a0bf412581ed1fae30025c6d12b000207b401a8bcb098e433c0a3808121d63f5c0b58b8ca1d71d4440b87f10e9a20e43c78765028e022c041870521fe043c086800922020b1461890eb187544063a888170fe21d3441c87d1180e41b45df8c0d081210742ca85b30b6e302c1ef8472a1ff051c041870509963e948748c3121d73cc43c450e98e0a1c1c83ac2c514b13e965ea8c3b1f4a0b141048111000e07d2265cbbf181a05e42ca44c7806a000486781470116022438284c702be05840b18101178a02dc5e582c501021d343a88839102e1d943d6912b09963cc43ae907120ea428605a810aa0eb0b142b5867718a22cfc2a182e705d619d416d8288a0e32e642a28b948ebb316c2a2830c8997433c05b82c50e0a31242a28c4705d6106c142868c898f00d4000808b01121c14265816f02da2f142638feb1e6244b481180f10eb9408e5ce844717293fae0b68fea978b2f14124824b186244b461d4bc5a19e300c603912d16ed131e26384cb02da05bc01a8001219e051c04580890e0a02043a688390eca408c798912d20be2f1408580b51ffa2e725e2c4cb20be05bc2c782c5178a2f2282fc001219e43a45df50239726301c61880b521d5131e265816d098e44ac811875d8eba2f52811c035011604b4811844720a641d2811c40506193e7e4138728898f132c0b6816f0002433c7cf84c716ee4402263c4cb02da3e7c082803503da051c38280810e9a20e43c7902305ca3cc4263828b85162f52263c105025605b40f68001219e04b40788b65218a131a172c12b179a04b45bc90c520fa0b945f050238002433c7bf4f9f806a00040458089225a3e7a265c4cb204644c45cc502389961c142a28feb1e62404683a8bce9fd700d47cfd07117992f6609690528997000401a8bcb219e02dc0a3816b02020b14124808109961d3441c87650f1e042c00381f50412051c0408751102e1eb40f68083011244341734bcb811602243828697221e312489790a0899700048678035016e05ac0808249028e1c140408751102e1eb489584cb1892316c798867718a1132e0808249058a1c142a2830d05ce05dc5e68f3105150c363828f9e8203) (q (ReplayFast.packedGroup 6 0x8861298220821307cc0308c5b18a2111c0848c37051e0a1a160cbf91f421d8a147c0010e0e433c12e8fbf17f2081c18182ff0412093c0ce8285060a074c3c587830fea20dc3a9879b010209b40a48c1f1fb22f4a084c1f300c2316c08490cf050d04260f9806118b60424143c677181904260308bf903e6316c223815304a202043a888170f5a15042a38b410212307c16082eb05ce0a3c14383070ce6208a160c15304a20b0c16081a70c3a186c41141098e9a20e4392874b106e1d0c030870704a60884101820716fa08240ce801f02071eac02d84010203040c006406183e60004084806102020a243918093098e098433a87628e4701840f9810902020a24172824b221e055438280810e9620dc3a187bf0ec6305c39184c68b6b083c2da47bf82120404395c00104aa19d2391c20f089e16d62da87aa8a7f0084023410180c2042439582890202024c26382570a7d04060f9810900c21cac14482e50e0a023420d8341066208f4798910f02aa02043a788270f8e040412b872321d6187c599410183e60b940808bef173630ba395c10900021cac33a853e8e5701840f9872b05ca092c38281091e62443c0aa800101021d2c3a78837104e1d0c3df87231f7a3b94227841708361074198808f20be02bc30f8f8d17792cce7ff8bec8e4730c45f9872318311efe08480010ce91cae0308289858a0a2233ac44f0a8702c404742898e0e24d2030c1f300021c1c0308289219e300c13083030ec60a8c7ec8f7e86cf041452b428983e601841728109221e0554382828906ce023411e825d04a6106c0808bef182e0d0430f809b1faa30ba1b3c28902121c143838b3e85cb0bf461d428980c21c140848f3103e6443c0aa8c1117d2300c12782e5171a40c414442e583e630445f4824f02121c14046841b06823faa144c75900021c1c18182851ff22e2483f8c0080c304240f9910f02aa1c143878289011a08f420b841b083a00640098331068201848678255016e30145ff80230782026c172808100a61d2c11b88370e861efc02f8367209617ac0e6406182121c14144808d0836006411e87070cea094c10280610a7f3ef484d4061841207cc356870502123cc4359864908360d0429f8543221e055438380810e9620dc39c8c271f7a01843458a6080c302043a588370e861c1420b841d020a0b0c16080610e562db4599861f034d309e6268c450046444a33ac1f3182219d404982e4851304240f9910f02aa1c145c68289219e02dc5bb80811dca113c60290bf08352e3600080911f890a260f982e100821c14084910f02aa1c1c040874b106e1d0c1448675167f081c00c90788f57007c02f46918d1623c233ac1f3221e0554170804101021d2c41b87430d5a1c140848f310d66192438380b717d2187c530810505ca113c00f85b500b90a2638287071822080c1038209003206ac20c8be7083a10b4010805f16fd04262a281f3221e0554348810918120a24619826104ae30ac88642898a8a04246048691047a02140f98c55167e14fc2a1910f02aa000416286750f56095460d809b01021d4440b87ad0fe20bac1738285060a0c2c1838bcf051241c40768199097616cc2cb47ab8a8a042460482c50d2208f40aa800117ea068c3d58285051a3f3483847ab85d61eac413878703a5074625d80ec82131a4411e808503e61514887815500020974867825318662fd460d809b01021d343a88839102e1d943d6810905d60b9c142828d060a0c2c8388bcf0322039c09580b3021504260f9910f02aa1a4411e854504a6306c04d80810e9a20e4392874b106e1ce48678bf518aa0974619808d167e14fc2a1810905860b040d386130c2e411c7768c53187e0f8401183b70766011c25d83310796003462781d109b6402c83841a781021d3c4138787067a07640d3828f10451a460f9854518aa14fc2a1910f02aa00043838ffd1812092c5c68c2718660c0c61580810e9a1d3c3a88839104e205c3c787870f5a43fc3484c2b8132026c7d28bce984f023c0588c2a971b07cc2a28c551ffa3024125910f02aa021c5c680810132026c5e78c1b04f60c7c6134b8d83e6151462a8ffd1812092c00087070e9e209c3c38b8d18660c0c1428fab17ea43fe87f8762971b1d4440b87ad08a2311c0438c550496055435686b5058a0bac1738b8d050a0c1488b8c1b06162f3c07681990ba213a288bc08704f5442662a86b30d5a1c1c8844ffd8a8a3ff404d8093183608845bd510d97ea1c8c60d51098c92411c53050ff85463f6489090708d23092c000870717ea1a446199043a0860c0a348cbf50346092c59f8155058a07d417382eb05b219d43484ffd83e6151462a910f02aa000438390cf040e2fd400a819d049e02043a788270f0e074c14280e7060641c41468c3283e71c140f98ffd21fe3cc422d8b910836312460683411886008c1e08fbd16fa024c882823d04b2098c60f8bf9041e068c0fa80470e7a1e42882c45b0d2d43fe7fe8c51211a08f412c826304ca097c60f8bf9186e303404d81a302a6101422a90fba0020cf2148c09b08860a427fec70502aa1514846808d047a0964131826504be3ff460181011866305c20b84270836026c19890eb2003184c3494ffda11a097c1318259047a02342a2815503e61c148008f31082e3ef4213841b06623fac84d86930c26) (ReplayFast.packedGroup 6 0x1c1435986ad0e0e001417286490896069426187c7104e1d3c0408149020e3bac5de861f1261131e38284c6800b1c140308001020616b4005861b020603fc3c480050886018438280010b5a002c07e87110e1e1a5c132825f182e30cc6018fbd1dd6105c5ba8237028a2f24234812d041e21b2002c0610e0a000408185ad0016001430dc3c517b215062e08c34800b01843828001020616c425d854101021d2c3a78837104e1ce43e3839b000a011a2a0c00b00c21c140a4869704ca131e7758bc881ff040c26380fe8a7f03f43838149209a2f241518302898f000405884c6860f433c38285ad0b621ab438386b51806170418182a309dd03fe081800b00c2000487682e5089615040d287c7104e1d3c040814901fe421c5e78bc90517095c33a40ff8016040c87682e5089600042a08061034a1f1c413874f010203fc0a487c3106e1d0c1ff828b060e007c201805c834b112c1c88705000216c425d85ad0a7e0cc419c8543208e06941cf45438e0a106a2a0c23d0a8514fe2258705000216c425d85ad07360e841e2861f0ea5130e122824f17d5002e030800b0132024c261809b061a0c1c0818fbd0515131e12a808e89871c147758b6885171c148768eeb05150c363828eeb17850c1e3828eeb177e08845b442c184c64412147c3c507823102144c2632259076614689fa83a3313480b8b9c8213054c08441a788ba118462641a5878a1704627410388a60182080c2632119002e144815300c21c14383800b07fe3cc422c84170836107400c83410202040c5c88207040a094c10481a5061a306461e802320a640340e841a58e0a3cc42258c450986309c01190e700bd040e382845908360d0400085ad082e0ffc17080fd0e221c348368c0508960f046088fbd220a3bac2348b6f028a09645df832d025a2ffc18588a482031c1400084590b6212ec20d83410662006479882e10e0e04048678b91040e010412980810e961d3c41b88270e721f1c61381030ce62fca081c39b07420f0430f8bf082031c1422c841b06620ffc83681010f8e209c3a78081047a44145bb400b80c20004382828f098e002c3aa8447202e408c77591208017131c128815300c2000438280810e9e209c3e3800b219e30240818c07202e11745c485b109a603d46054103a19e0ce4229810180021c142d885ad09760e6c1e282c08017131c128815300c2000438287230202002c0d28103188e405c22e861b1729040e0308153034a151c2a08102834b00043828bf3202e11745c385b109a603d45fb410384a202043a788270f0e1d2c41b879b00021c143838103011a16c4339901709a61eac29f8205041209b4183868b067a07640d2828d166a069a29fc74f104e1e1c3a588370e7200640ce81ab03aa074c309828d1f022e141dd853e8f57307407a8b8a8ce71d3c41387870e9620dc3cd825100021c1c60c81d10412081400a819d03a60a1414680e717250746128870504da0c2c7758bcc820700043838203040e08240ce81ab020611745e541038e9620dc3be882517c1002e128815301021d3c41387870f8e00041c8810317ea411c0ea81d900160a1414683a103a22e52081c0810e9e209c3e380010e0a0ce40818673011a16c42d684bb07360f143a9c5c117ed19ce3a588370efa1c1c1018207041206740d5882517ad040e19c80810e9e209c3e380010e0a19ca080c08100c20004383825317a20884101820704120674080872b0206311a395c45d0a85040e3a688390e4a1d2c41b874317c22de40108102820302043a688390e4a1d2c41b87430e5600841758bf516da0ce4080472b8e9a20e4392874b106e1d0c5f18b6b0672007c080c10100b51c8e128815301021d3c41387c700021c146048be90e46301c80b845d0c362e22391c0010e0a0ce4339c61f074212ec30ec4530b61131e030828f00021c1462a84c70eaa405c5ce8eeb2229131e60890cf17fa0b84020815300021c14040874b0e9e20dc41387390f8e131c626901708ba2e7430dc5b1016a0a3425d900a898f00043828339098e0f1462c84530b8216b2263c0010e0a1c1c1cd80470976007c01085b116fe2f9c0469026851f118414782c384c61a5a147c705000211842d881f305ce0b0c147901709a6100460580f517110a3e14784c5180d0a3e221828e85cf090c1268bea858700040f9846102a602043a788270f8e1e1c16184c7180e0b9c2dac25f21f9131e38284610b6212ec0a9901708022fa40848b888803097c5e542e78e0e2fcc603825f1f650b0e382800108c216c425d85ad051e0ce41d0839b0c260f1434d825f05831704605428f898a30220f9c46121d9042605a828d2015018638281f300c204247988c49051e0b9c1618c370582400c0a48fb08583316c160824b0896068c175c61f06790b0e173815305850b9e0498bc48587316c12587051e62312422580810e9620dc3a182c3183e3ef422785b516f90b0e3828f310586316c624844b049602043a788270f8e1e1c3958c5b04963124225800117f2068c30f81db073e0a1414684bb01da2e62147c1f300c2316c38281091e6231242258c0d219e2fe4127861f05d60a3c61b815305cd0bae0308c0d0212026c5c68253183d0b9e16187051e6240b462442c38e0a3cc462483c11dca310a084c1f300c2316c62881090136024c60f8b7d050e))) (q (ReplayFast.packedGroup 6 0x1400087050e0e2e8c5d3828f174a097417f8303040e0c141428019104a106a147c07f000a1c140838f3107fe000c35986ad051e0bf43248ed31fbe24247de8fec851f000c1329104820f1a6c083428b9f5201ec14580f102b22f4a145cb83029e2e62083c07f00f601e403e8003000a00043838ba3174e041c7df825d040e082417f8303033a3f02083c003211e19d203dc69b0002041c001828b052601ea145c00300020a3c14586aa80f71a6c083807f0e0a3cc4001800517462ebc5d3824105220bf4225861f00f60cea083c00320a2000c08382c180020a4e383826106060a5c0028ba8820f000c3568107051e3ea435590df21ee0c54158428f81360264001800521862e7a083c00300021c143568707020e08f417f8303051e3ea409490490562005418a82070fa23dfa147c7070006000411e82ff000a2e8c120909f174d041e34d807f00060b840028ba717622e8c1478441088e041a147c00500060004383808100f61d3c33a8ba5104e09943c3904280ff000c00280010d5a1c1c12b82ff06060c5485382b080070014001869b1755000e175800500021c140018f31051e433c33982c100fe1c14798800500021c1c149830d175d0a4e38280010e0e0a4c186800500021c145d38b811772026c22580810e9e209c3e3844f0a860cc41a08bad07820e6c25d84c90b622ed2149c00500023ea45d38bb90136112c040874f104e1f1c2278543002e0cc41a08bad07822ce2147c70500063cc40028001052601fe03c807f16f211642d885430f8612ec19883411f52135c5d68baf051e008c5cd804685271c140018f31000a00043838b3705d6000c38280010e0e0a4c186c129002e41e2149c2e705220ffc0028bb9174e2e8c769844b0136113c2a18341175a0f0418642918e0a3cc4002800108b62e442a1801706823e0c5d68ba7175e2e8c5d280230782026c0238739106e1e0c599400385222edc17582910526010434d800500022ee45d38bb1175e2e8c223800302ae2de480b8b808007026c00280810e961d3c3a88837104e205c39c87870fe2000c5c0828d0d161e22001c09b017200140009017176a039c07482850976136c0e985971766000c28c804685270a441498bb7a19e1a6c33a468f8d1e2e725c2cc1b17762ffa149c2910d360e4435686b30c9200145dc905917450a4600280010e0a1c1c22a829105260a2459bd0ad175d0a4e175845505221a6c1494401851a0382149c2e7000a00043828baf17460a4c2d884e709a62e0407a8bb2852700140008401174a068c5d3809b16f22ed414990fa852300043828707215a0a423e1c00500021c1435686b502ae05345bc8b830b6216b4395c5c509dd1aae00080990136406484d469b8e0a1c1c00090ac8523115417580050e0a2e9c5d882430d56098c34d86130c562edc148814d16f23bac5cf46ab85d600145d380010e0a1aac2d6872b0b822eca395c705000a3bac07b8b9e8d5700145d1869704be2e940d184430486026c5bc90fa8ce744e459b8bfe85d7001400087050e0e2e341758bab05ca04a400b86730cee41e4619467385d62e141298c0285d72e3400082eb219e095482787c285d70bac00280010e0a1c1c33986ab1e62106c5d7801702511aae3398b8d00820004827800500022ebc5dc8ba3176219d42238bd10442094c3958ba116ce2de40cf80930d5519ce5c6804105d6001400087050e0e2fc42d884bb0ce60ffc20d8019002e0cc47c18bb917463b4c22583a10f921fd43c590d1000a40845d24bf1971a0104175800500021c145bc867307fe106c00b833106823e0c5d68bb91da60f04225839d0f8e209c3a7808101263ef45b34673971a0bac000904f000219cc33ac00522050bae175808d171a433c3e18fa90e0a1c1c0008129002a1ab485e82af0cea023477c8f7f1fa619dc80847c3800a00045dc867521150bae0028453011a0004382870705d61f0c5f88129002a081c3df86770cea11446234bf188a22eba175c08d000219d40028b79171a010400087050e0e42b4220808d000a1c1c5dc8ba3211608841038b67033a024c1754bcb97962e525f0cc110c3e2fa25e5c28d14692f161268be897370e6c7f28738971b11548764b85800a000438287071756300c80d812896f3055c0ad8b991f522ed25bbc30b14812dd610789a496d7442c89d4b41861644ea59fd01518412cd6220840080eb029403a44c782a6052426387aa966740048104825811a1c1c1038203033a082479647d1a106091c5f547c388aa114462647bf88a2301a29fc0810a7e1d323d5c15302aa30da3c4d00901011d4e1238faa8e470a3451446738162130a30dc12d2199018638286b30d5a0e44030453f90721f42261c253011d0c36040874b106e1ce4023800306790c1e0568192800b00140d2c7051305040e5f4822116d90186324800b8c3e2c8a002c00100c2002c00280910132026c263830d04ae03fe229808e800b001438280610002040c2d685b1007e03fc77585c1034a405c5cb41a58d5a1ad4277905b1849041e5ec82e481ff001403087050002040c2d8800b1862405c2698b8f01ea30d2002c0610e0a000408185ad001603fc00281070ec6150407b84c6820f0e4403080010016098c34d83070c2618ac84391050a7e423c60b913918720a44619400581fe0e44081800b00c2) (q (ReplayFast.packedGroup 6 0x438287071de22dd45a14597858a1c1477580010e1e1c1c5a88c1f0a8a002c11a8bdb134a084c7fa8b7087df00048348b4e8527115400182e702a60004382870d0e0e0cb41f78b4d17d22fac5de80ab058a0c2c04e8a41080610142a28a3b01022fe43a585ad106e16cc2348775030204b41498b6c87df1c34001832d08aa0b9c38282c10b5a16c42d984bb061a0fbc1628597000a186a339c4690099186e2e080010e0a1c1c5a48b5d1ff60c2c5208403080a28ec084843708d22d145ab8a39202e0ef45ac459780060b04173870d065a115438285ad0b660c34203c001000a2d421f7c001000a2d3a186c1530e221c3c11b8145080e0b140d18597061a0fbc5b4820f012e07d4202906a87df186c162830d0e221c3c383830b16e6412c201802f14760fbc21f461b80021c1c5a48c231685165e000906716a1101e0a9870517fe2dbc5df812d012e0c2c1f3c18111521dec20290d885d71d4404042c18e1a000c1968291000a1c443878707046e051416082c505d60c342a28bd318462df2186c7050e0e29044d2830b041e2da2175c7050e0e2f0c5b88c1f025a151444d42c18e0a2ffc5b78bbf181a04b4185854511510a4600087050e0e2d3c5a88b491de20b145bb428f8c8a1a4a0ecc02b1e11040e38782370e0a1c1c5b88b7d0a8a269405bd04b001700bc784400380021ab438386b5000602240a3800b17562ec45a38ba3049a2e348818bb917a208841018207088e2e845b382090022009405b8055012a45045cf858f02be3c641598b81176613b414684bf144902de0008b4708420fbc5d6400b8006040c05b800b000241dc5ad40b7971a0104005800301121c4435986ad0e0e076415980b702c60a445e88221040e051400c828f00021c145a68b4516c62d245a58b43051a111c012812d012a40e4201888a8523000c5c690b5051502de35681d905662e340058391000602243598707016e081c00c810b051f0f9c3208ee6821700043828b4d168a3bc439140b7816e0b14085828e816f2fa45c4828d016d076600580030106057c0b6903d03b10a3e382870713ea19dc3ae41d980021c447788b5f169243a45a78221028a069e30d8b42820f000477890e9169d002e001800b0207000485a8b5480171ab4001808b21da1acc324800b17ea315482382c1011643b462a90470d5a1acc32487110e0a057c8848b23058a041460488f104420512005c003011643b402086ad0d6619243aa814701060224388870703b20acc0058163020e0a3c0f78bd10442080c10381450412067414882eb17e62e1c5de810317ae0ce405a812d004a025400681a700b50bae1468b9317062d9430f809506790a46000830d05d62fcc5a6861505222fea175c30d05d60a44625430d8e0a1c1c4fc8a27020a2242175c00116b22d0c5a4861f025a2242147c28f061a19dc5f441078d5a1acc32480010e221c143838b6317fa2e746268291051a317430c89f9144e1f2c0828221028a2242005c003011643b404180890e0e041c005807900c2081a160c2b317950a3e33b828e851700041458b4e83b3000c04590ed01121c1c0b6800b020e076403cc0791819000e001825305d60b021f3c0a900220fa402642eb8162114404741d983b2081a160c7070006094c1038b8d03b2002c0f9c0b101fd0766054806080171ab4359864900021c145a68b6316b23bc400541a79f3e1d1a030c0110091015681b805e8007000c02a910302a630cc601867705c9015602a8bab03e62de202ac1f30f55000e0008061171a440c16083e700062d54054903c80071ab41598707058a000c5fa81d91729000e35682b300060e4414580a900aa0bac14686771739042e874854520e20a345fc4055858a1c1438389f5080a15143478677080e02d45fe8c5b034e068c2d884bb021203843ad8759102e209c39687930ece00340fa810b003a0154104812b00de2dfa1f3c00107ce132e8528b5487cf1ab45c686b30c920b04881806105661c1c16283e717ea2e5462a9047051a27e21f3c2c1171a440c03081070516114c05487050d5a1ad42d685b109de1494028430d851a1a3a175c67717f90a2e000828a85832e3488186ad00c20acc00180010e0a2d3c6018c0917d22e2460880a9051a111c1478391016e11742d884bb02123bac1f18bbf012a2dbc149c02b009902de38280b714510a3e35986ad180e19245f08a3480c301845c690a5051d041e33b810718b50a461fc866b1f160132147c00116b60a2e33b8b62848f151400087050e0e41d45aa41078a8a43a2030c705171a01847758001169e02a45d28c0d207a01e203dcc091822111c382874f0ea2209c40b87c70fe2041c03d8c0c820f00045a78c091822111c5d2854500f216542cc850318160f9c819407f981a114403cc6b30d5a301c3248be11e3501866048b8d1822111c0008b4f01522e940018bbf00f2018404080951f762dba030cc11088e1c143a788270f8e018403dd0170b62301c25d833917c20e82030c751102e1fc43a688390eca30442238001169e02a45f48c0d0a8a132c08680610012440203cc6b30d5a1efc229845117c230343248f1a800b00ac82b4003800609241238bee80072f1460140018006414400182c1000600043828707020e00147d48129002e106c046845920920a2a002c10700fe01ec03c807d0006) (ReplayFast.packedGroup 6 0x45a3870f001602dc5d08ba5046a2f7203dc06117462ec40018bab05ce2e9c3868707065a2e7c0a6830b013a01ec8818bb9088e3e9c104868b040a067419e407b97562e8c03d8405168101ee04e814d08aa1a5c349825f0c260cea030c0030e0a0184619807b1dd630dc2a2800116aa002c05b8c1717be1c143878c03046a082c481407b80c2000c619807b013e0b940008b550cee01fc601409f85ca305c040c69d187101fe055870f0e0e0fe4809804d002200ac11d820480f7305c5e48bef00022d5403f810900f6110c0408c3080f700045aa80ab013e2f7c0cf8461013a0524120833d0b6a01ea040c4610e0a1a5c77980890a82405c0798b8e80f7300c04e8149048201ec040410988c20a3a04fc02f009901ee3a788270f0e118403d407f9792052461b8445098a115460b809d048202043a788270f0e300c03dc241166501e6008905680c31c1404f8eeb013e000c000806116b602dc0008b5b001601ea030c061013e091c0018001021601fc03c810916be02de0538707001602dc0244109888e0b9c0a986ad0a8a2dac159815f20d20424087c0a11f9d0426186906f010a02040cc87510b66205c3f8859480f3000c123809f00c2042c143809f00c21ab42a28b6b00f2057c159407f80fe0422085c2e702a600043568b6317fa316c053910f0a8a2dac005828505662f9c0af8f15033e066409581d30b661e2c3fa876b0fe604342c980b30e89018604f824700060b9c0a98001060a01845ad8c1b18a2002c8878be3020600145bd407b97c6306c3878707181208d416290a280c31c340018329013e091c03d810f060a01840ec82b521ea042a030c44700fe0b9c0a9870f0e0e0c34042808902fa002c11d8061040905f60008ef116be41bc0408751102e1eb43f882e90b320a1425d80ed0215043e03f830505ce054c0008b6318b6002c887810f000a2dfa087cbe70207025c10c8fa680ff00043838b51014e002c03f80b7802200ac86a820480ff00040248b5080f701e4001809f0d5a1c3c041815f03060acc05b810b001608d481a40798006091c04f8109021e027c22380790142091c0018267011e19dc03f40798006027c084824705ce054c00080b702062dbc5a78079012e029c228807b0101043e00087050e1e1c1c5b18c110f96316c0058545046a2f9c10589a48213165c5ff409f848e000c17386ad0e1a0cb4084810f17ea306c5e7830b013a027c628816d056607445ca410f821202243868003065a091c356870702fa163c0b682b3021e080c18681a7177a2e0c1468924834f082435682b316d60b9c0a981a7061602742028fa6834f1ab41598b6b0a8e1c1c5f58b3b21f2280c1848ed513f62dac082889300da284a087c6ad05661c3419682e7170a069c0878bbe834f2dac0a9830b013a101434780810ea2205c3d681a70cee2fa40e8c28d1405069e0a98bfd18220a34899417d8e1a000c19682470582069c5e18b3f02fa307a084c70d00060cb412382e702a60004382810916b6306c62a8bcf0616027404f8c5103a2014c22985ad080e1dec40b875120c602020e8cbcf0e222dec0a283e2813f00045ad8bcf02a61c443828707221e02045448a470e96041441b88b10eea00b40a28181013e16dc78b8c4e82131c34001832d048e0a4c1f781a707ce0424000800516910426173815300021c14185809d02122ff45a6906108a616b420390d90ef5042604e830b02a61c140e8844701021d2c41b87750212114c20385ac8213054c04e844701021d3c41387c700021c1422985b1097604245a29017203a2d620e8c09d0616054c000870516c6114c2d685b10976101c3bc877b104e205c3ac87510102110c0e880b50801101e2d9809f00560604095867300e10f9e2c782e702a61c443828145061a02342d685b10b6612ec1f38bbd17aa2cf45b48097010204243a78b83104e405c3e3901d17990f9e0a9830b013a101c5b6812d07cd101e0a983e7025a2dfc223810901022d943a79041104e0ce430f87c707410f9e38283e6834f1c34001832d034e0014000870516923bc47e441a7861a021438881451fe600045a481a716bd0fbe386832d05ce2fac5e18b3f184205f460f840702a61c145b8809501021d3c41387c7061a02342d884bb02122e2c80b901e861b1c3c3838fe9040505f617381530e0a1514544817f02fa165404090b70fe10a4e001824704ce0b041458293013e03fa149c003048e1c341968b850e221c3c3838237028a0fbc14982c10e1a000c19682e70e0a114c2d685b306190fbe5df8fe716dd0f8e09688b0848f0f8c123825f20f50f8e3878003048e097c3838203040e06ac11d83e3014242121f1c003048e097c83d870f04be1c1c1018207035608ec0088209166a0b9c0a983e320ae00045a48ffb06163e9a1f1c00116a2027c8424247a256091a05bc003016e040c2cb40b78e1e08dc35682b300021c145a78bff17d230345c48545051a02dc4cd4293977a308c5b64247800600041238b5b18120b1414981d91812306c3878707046e2dec10789ac852730241628c1b0e1a0cb45e7830b05250a3e35986ad07c60fe414742938e0e291a123c0030e0a0a4c77583ef0b2e040c0ec87051dd600041238b5e82070b1400182e702a61c143878707046e186c081820f012e26942a2840517f202040d190f28c37))))) (q (q (q (ReplayFast.packedGroup 6 0x1b641574b658ac21ca433f47978d361e5a5b1c37f0c1d2d8638f818d06552d7e17082ce96bb15fc5ac4b5b8fee16e25acc11b0a8d2d5e1bd8f3e96ab178c00d4b538e8a20cc7ae4b518fb612825a7c25d05fd1fe63fb87f90fb220b425086a71eb92d361a985ee9697178c2f0801a9693122c2034b398ace2ce23dac7b50621062e0c58185011d2d1e3a885b4968b42e436f4b43835608025a0c82d10252cfe4168f5c967b176c33f4b3b8e3e1c6259cc4810a992cde12e82cb21311dbe391876e966b02840474b339e96023a520c57d099528ee01b807082b7056c0a88a3a82b7056c69981591b19056e0ab815302b634da51dc15502a635ca07fc163015e03fa513c02301360f3402349fb93f6392c1e58e4293f70f041e28e4493f31694248840693eb059405f8120934b1a1421f499b8aa63b0a454c0a900623bea44dc4d1080d22460b280e6911712442bc859b080d212605d815d026e0482423c121024a030c203484584ee210e046847487ef0fdc028483b89b60f7c075883b0f9521060b785ae907f02c413b46398c6618e435c483d8bd21ae241dc2a110730d2c1a486b8905f3fd409f8033045e20ba41bc2491fc520be0a18ef510420652413cef5032920963c1838690430c9438c481788a20eca40ac3df076d203e1908718901b0f6c1d9480b8b8e0662404c16d01cd20160448190900702c413d47fd863602b43f947fb8b0e1c623fac2d105fd1fce12b827a8fe30bc404747ef84ae05bc0f947cf82de1f3a3f2c52109123dea3efc3330735091e0b582468fab03a400b83b08fa31e0c1c542a7854e1ae23e7c2651e251f360558f068f9711441d84221814208823e3c08501060bfa118c2310e31050e0528143087201c23e1c01907111efe79081cc8f7b099434c47bb8eea06023d6c0a102c20c5c7e747ab805e01223d4c45107711e4e0b58fcc8f1f05840c8478b84ca0bfa3c4c0a5086e01ca3c3c5b50eaa0c423c1c34506861ae23c0c5990e9a16e23bfc2410ef7025c0128219201d1de63bc80e88ea71e443938752844311e411084748ef31b641564773a04a0e72275c4eb09d91dc63838f388be71af42f944a38d7e128a253c6bf094d129635f84a489431afc25046e18d761b82372c6bb0dc9127e35f849e8beb1af42fa45ef8d7a17ba2f8c6bd0be11db6417880a8ed720bc3f24765905e200a2cbc83f0b2d1d8641f876c801b209c006475d904e1e023adc83717c91d6641b87ce8eab1ef43dd47518f7a1dca3a7c7bd0ec11d363fe87fa8e971ff43f747458ffa1f7a396c7fd0ee11ca641088148e4b2084406472390421f52385c8210f991aae41088048d372124407468f9092202233ac8170fe119ce40b877a8abb20e42ae461b90721dfa2dac8470e151666422870a8b2f20f4385459590761c2a2b0c8430e15157e420870a85bf1ea416f400d8e5200322aec7250019156e3688f768ab302bc78045478e0a156a2a0c7050ab9132e382855e880f1c142ac42cd8e0e0b32202c7050ac101ee1ff807a8003000482e4401868e3c7a1f7c0ab20250f9e0008b6287c700045af433d80022d7219dc00116b50c260008b5885d300045ab42e780022d42172c001169d0b160008b4c858300045a5429380022d22148c00116890a3e0008b42851700045a3428980022d52143c00116c1091e1329084844310ec77a41d98e3e3b220e8c15f01cd069e342823482fb14a436886fa8217401c3c7410782c617140c940b78b5a16bc248855e814f02bc23a407ba14a01e604080030e0e095c18a806185fe020c13d401d812e0864012805a8007000c7d78003000201ec00e8061219e1c34196800300f200045a88b49061600045a78b510e1e42445a18237041e26f2030c0030002018403dc07916a901860018fa90d5a0acc386801d065a018403cc0bb216a3e0a030cfa900022d345a88b4516920a341858910803b00740018fa90e0a1ab4383806102ba04a400a90bd055e0c7c8644061803a433c0018fa90d5a1c34387807b06560abc86b90b3217a08e403c806080f70074001807b217a004400a8f8301060124030c01d219e018203dc01d04aa02c415a827a803b000c3828707003a0574094801500f61c1c868407b80060074382870702ba04a4007807a810300045a9407b815a0124030c00116b62d3c33b8b8d16c5007600e8001099500ae05d801a803b000c7d486ad056642947d480010e0a2d345ad8b49168a09340a6828d171a2d8c2238677169e425c5e8822104122d2c5a18095004a01542018a288007000c86780811762440c03d8baf0886018405b8ba717562ea40008b47014e433c5d28249001601245d0800f003a00ac018820b020e2d9c5d68b81012e10840ab8054816f2eac5cf8ba706161c341968001168e42245d390cf174a1c3c5d08235041623e2040c0b7010200048348b54816f020483480b6820f057c14e80e6816f020400190cf0e0a3bac08340818006000403080b716aa0404055903305ca305c0008b5507f2020205bc70d00c20cb400190cf0e0e02dc60d8bcf18120c2c7ce41098352073205bc00300c21c341969067219e0a44145807f84c6118434b40618006000403f806116b501fe5c6800300c201fa04fc3a909dd01fe867828a80f7117c14440619e6a02a412a90cf0e1e09dc7dd8238800701ec0308003174e) (ReplayFast.packedGroup 6 0x3a5e7e78e9697c700845f1506384924392619c581186541662bf90589f4b05a47d2455582d21552830c15f01d12f9604d8be4a0bf19345cc4b958ada2e525e5c57f1795224605f88909e0b1c6c782505d8e0a1c1c0938017024a022c20d816700053b6e35d8eda98731c6c61c499b82d2266a0a1c03302853b3e12d8ece80e7415c82e807296b3105c20a8019069a2d64102505d8022004c100808d0829416608d8540a0af0214043820100321052829c52d0dfd413663090f4a097148425c50498a56122c5c7504784aa07aa821c1a903d141065a08f5ca07b1a8c5de86e4a073118481bc16f0b5940d616982d7114d40ce46e82d714ad40c62b385750ae6230280ec659203940b636c86d707692cb632c86550cba2cb2813c68b1579409636b85df0c7d408e3298956a0430b4410f8770a03f255480ec65d131d406e1b0835f12952aee32686590cae2aea55acab70ca62ad280cc1ab0399405e2458546a02b05a45c54f538ad63d4a809c6b90f0640462f3801aa01b0cfc3e54f45835e3d12087c15f021d3e9622c8fa48d2b05ac18046938d26023434a41d3833e074c0de90098c361e12796c4fd0a06142457c4733897a05543998f2c9da71b0c2ec8ed30dc11f0630f87c083771d1c3ae81baa00f159c240849e976f2edc2df45558aaa048a5f7c1f50f2a2fba801c2450eb5400624d86b89fff1a0476b4e279cfe39d433b8e269ffb173c2e487189ff308647fc87470eba2f8a7fcc21900b53fae13582d906253fa6822805a9fcf180c338405f8432017a7f1c8310dc93f7e0cf81d29fab07c416347378e6e1b92732cfd5198a0f2c7324fd5878a0ef46614fd38782399a74cc6c51eb9335e1e183c919ad3a5e7e98e97079e3a627e9c3cb079a3a9a7e7c3c1078e0f1474e4fc981ba01523cec61b0f393f0667183bd19b90e5e120819f0432015402f83970e8e1c9c0ea4bdd97ba0b927ddc11b059d3ece2b38c229f63177c3054faf8d6e1abc27746478ce219bc2ef860e8c87191c35786429f5735940788dae9f4f0f341e08e709f4b15542d64fa18af61c627afcf5f094d036e6bd80f11b95035e06d80d71fc10ae636982b918913e7e34187189f3b11fc24f4f8d9a9632840788d929f1712242774f7f998e03cc63c4f7781e236d2737ce6f0c3e39fa7acc4330e313cfe0e382828f63177c32243118f620c4279cc6b703693cb619983bd07351f4e0cf87c1849e0752204c58909710d9620483650f821f4a78fc45f07653c6e04580870331104e1a084129e33091404b902e81c3054405a80e09e2f0c5c1664f1589263c4e1a786b89e0f04ec5c54f018afa10344fc4efb8f6a1b92778d0ad02893b9e2b087290cf13b7e39487ec9dab03a41594ed390561e642f74e458e0e1c62721c6c30dbd37962448d8d8db21ae23d4c7a907f935f6016804e9ae714bc7bd4d3786be34ce2ed85ee9a2f1244203876f09e5196e1ad865b0bdd34160b08bb4884b0b742124ccd8e2e05140198072988b177c622442580b21584391842498c31b642744c5d8d16177433c4c5b8d0a01b411b4c5986da0df400d4c55806e01da629ce6b199a0f047394c518cd63122627cca51c0e0f047044c4d9c02382c33b8e1298971b3c624c71d0df9311e2ba8c1c988b19843044c438d7e2d42620c745094130fe2948c04987b09dc1974c3b976e16ea61cc527180930de3a2849e986b0a041194c338a5612e204fc6d5013d30c659f855e985f084c1058d16985734141078de4984f176c2f84c2586060cb2611c4810941308628185911af9307e3668f58983b11fc27e84a09837100c33f4c198e2e051260bc5610e6a1a7a40fc81f0ac130462b08c0d8d5617ba605c7290cf5302624884ca980f1cdc2504c058da21bfa5a8cb510abd300e5b9849e9803096c0d781e697ff0f342f6895497fb02b412a827697f709547c84bf992da25741ad894c97ef1c345fac1b30d712fce35c81b305a12fc63f487f70b752fbe11f90aa97d702c423b480d867e20325f4c41508362f9e2be8b8c97cb025c04e8c6097c7067c0dc4be182ce0b2c0904bdf82c2023a5edc163011d2f5e129827697ab114423a4bd384a6087c0d581fe97a3005c5d48ebb01a52f3e40086e089cb124c272834b0d712f361d1801a979712445ac4bc9807a1f425e2c6bb1d7a0b6485c4bc385b209ac76f4bbf968219ea5dec73510612eee2a2840897730544850427384ae09ca5dbc74d0b312ed612e808e976709840f24bb188762de25d7c20f034607d25d6c03d00352eae0d0821303e92ea62f28ba78dae1ae25d2c087010a1a5a085c23f04da042c0fa4ba38c1e1a043418076873b112c30a839c81df059405f80ee902711741db476f88ae204a099c57705ba0164212876f02652e8628f8525070d08be117827d814601ca13ac27d010a09d25cfc2ed05992e7612b830297371fbc1974b998bb217c25cac47f09ee12825c9c71d0e312e462c08b3a971f160425c4b8d8922151a5c5c0bb02412e263568718970f12e45c2c6b70c112e0e2458f7a970309741804b7f891612e25bec4610d31204e1a383b2871f1d944094385870a004c1c74b7b8ac21cd43514b79814a01ca5bbc037085e0d041c34b758df61abc3054b738e8a16625b8c71b0e312dbe2b285ba96db046c1684b6b8fb21e642f786a9093d2da636c84f296cf)) (q (ReplayFast.packedGroup 6 0x10740678ac323c62ab44f08a8706b2144c16c8b72a3c72acc1ac91bf8a26479a5adc41d019e47948d780fd1586478c8df8b5b1549479606580cf235e045c8ce91e523d92d6e28c8b5b15d946fe8ef80cf083a2b0c8d780fd23c647a435f91eb237d47b61c38edd0c1947ae53482d91389479624991e4a37f16543f391bea3d30d6428591e788061f5a8f1c0cf15e6478c55751e58e0e1b448ce86b8a3c7107406791df15860d642858b7323c32a2416c89e496e71afc5b951df819e1c7415d86fd0e061b442994f49890a16447a44c5d8b2a1a6c2cb881b23ba100c62e8eb91211477675c88fca35f46bc79b8771002200641c3860ca3ab2c0453d89d523aa2a928edc0690d02467430451d9a1c62b3c8df8aeca3af0a5c16651d58caa3ae28e9cac715e62c042018c5ca3a32e040418161199947062cc874b0b2e206c8e891d31d7247028e9ca71237e2a228e8d1d113a92e061688b81059d47462cb881b160229ec8e7c68b239b09ac350481986fa1832347c68f1031472e3458b28a39309ac4a047f5a2e61c1c0a28ccd010a021c16787f500e602da8e3c301059d461624886d92309471622c8414a1070b44167825d2105470e2489176a21f177c887400d834200343c881f4a31f06ac8c7513b8bbe1832887c3a9221d430e36290c2958744ec561431384d60c4a7a0cf411eb92ce659c840315c947064e589e5237f12047635083a1060804577c01100320e1a561cac30ade15945604ac3958615a457751bda35e1dc430551bb8bbe2e9a8dccadb06b22aca5dfcbbf0dc146de79884e880d3162c340801300d20e0483c51b595f6145c55251b38a362bea39bc737094546762f185e1233946c687a8eeea35f178c79b50a1852e458a27fc4590b5d13e61358b7a89ef13e427b90a109fd1f5e2b387d6a1b343648ce4af9836a07f404744f995f246bc27c4af995ce2be42828aa0a35f13ec2888aa695630ec432144f9956213e458544ff95d613fc55151ad8d8e1b0c51a51aba2520bb408980e905552d6e871859116b546a62ee868b0cf5469e35d8c30a34b1c4c30451a3881611e28d0c0a304ed467e28189dca33b006c8cdc1171e6d4666284851d154d465e2f181b4a32b06640a25193811a021c13b50eb9e62105c87584f2a0f341e421f519184d60c3a8c7c2530401463636286c71439462e2ca87e71d8d46262b78780a30f0d0420a51858e0e178c35c51838b222d6c75b51338a3244ca8c0c65f0e0145fe07e8ec6a2fb1dc4308517b8912148c25c517983c245de322864122eb117c1d8517382de0b3a8b8c68121a145be34091449dab1b4c16682cf1e8a044c08b8ed4a0271c1c8094df39be613246a3516d868210623b5c76b0fd545ae07384f2826305e40984fcf8ae23f3a8b4c7071bc9459e2c88a24a2cb04ec3fa4b198dae179c35c48e9a2ca2c642b588e8a2cb15942b888e2a2c73d1416651618d6e1ac48b05109a21202ec1684f3785a23cdc167516183c219225a2c6bb1689457e1a98bcea2bb200436f515b80760e228acc6c71d99455e0fd8238a2ab1b0c57151538daa1ae28a8c2f705992b6656c856f0ae2231256ccad90aee239a8a7d14f15b615dc475514f8ade15c44644b5f81fa2d7a8a6caf30ad22b1a841d0830401233e8a685650ad6233a8a6caef0ae223325e7cbcf1a65452e6998c37986e201a8a3c575228d45262278416a107178c8414c0386c2300a8a3c5670ada237a8a2c7071dad450e2b3857315ad45062408c02a27f0d845b5513d85b2166289dc5670ae615b45684f158db23c5289cc99f226f037c4ef510985a24424091513583de2cf288dd11b100d42562ec86c321292d56308860b07022d527b7c2e11edd44ce0bf8bb6a2631b5c158512f89223182601c6bf180544b612f82cc9e270d34789512985da0b3a893c47d0941449622d8648a247448c89288bd0ade233a892c5710aee2b0a891c5730ada15d4461512191a615dc562511f82f61e1a88ec0a500e1446e3a284a6a2331b145425115869e17a2889c44f08292dce5b984a6a21f1b5431f510d8e0e2ea2885c34708ae1052884c2f90599440e2ed91019e4617c2773c5db1dcd43fe1a680c30035413682684f0a1fb1b3c32450fb810e106a87cc6d50c9143de063801aa1e705e445650ed81160c023d3c8490ba90e5e04b839685931e9c16450eb8116039a5adc7e916b543a6249801aa1cf1a6c40c50e588f202bc0a250df894a1d1440350d9836606ac30550418d86410462e4e438ca6390a86bc6b70d5e13a2868c377188943360b280bf024543260578478a18713ec61850bf8cae42e62cb90b790561b92856c81110361a7a853c6d10a5213a2851c6cf0c7d42862808517153d427e00d909b892a1ae2847c5db211e34da3ebc48116721f5c24f509996d620aa128c25100a92d4e5a984a6a12f02240cc447b88f61b92847c38f0cfd422e3458b00a10f0e6431050838356183a83fc6490c82198c1d8507b8cc6190283bc3770c1d41d61c081c98392183a838c15d011d41be1c785f0a0db094c13d506b90561b7a5b2c6bd16c9403e32c8d369f9f05ec0984aa987ea0f7c32144f78a16143427b8aa896cb176c5b24ef18b0a3bc2212c577084920de35d8b4682a7054c41b4ed3812e403a399c4490e6530be3278ed2985730bc6154f5385ae3d4a02fc02500bd) (q (ReplayFast.packedGroup 6 0xbe47a64a7589f2466c53a519d88d227128cdc97300d211a4240914b138a12048a584692335452e1af86592295466e24086bd188229a28cac71b0a623dca53ac4f914e946460c6871b05760cac19782ef107d41be04385b09dab046c16782ef05e23d3253aca751daa0b8417b82f91e9a2a2483789e494eb01a4383858516e210c453a8a89232211fc583519193ca1af4620cc41227929d603485850e0e2dc435e91911daa0b8417b82f91e9a273c5e18a749e9b01a408d8f4d011e10342ce9058a32310c45794af195e2159c2b48ac495e32bc42b98ad495370d7c54d420d8c9a1a2c106518b88da11940474edf8a122c22763cedf1d8d46168938bf280e72bfc3718b1e80d301cc03451038e0e046c24882111e6e0b4436c8bf4a1d72dcc87550118ad2462a7f1c6d51e971ae4603c5e520212ce658c801a80e701cc4c547cf807a0e24327c019039916967f185f08423046c1088bca8b27046c3b88f3705a23d142d242118b4e2e02039c0cf00e502de242859280e725cc03980b70cae440c4c140b792e62ce4039811b016e0b3c16887711e6e3d2c1788f450b4a2ed462e840d08fa1ac482c82110f9e193a59cc07312e6301c28686571671301e4a482d91219193e325864f180e26522d2c11b05a206cc00c82cf05e215fc5e584910b4a132c57c8f4b082902de08d82cf05a21dc405b8282a1cf420c8735183892645f62f2915280e701cc4cb516389262ea2873cb9f05da0ad47a290e70db246aa40dc2d90d7a165c40d86571d711d663ac8742a20712041084fe38d563f8a87fc1b70ce9301e5f982d10d6e3d1432042118a1a15b43ed420d8d7a08342cb85952206206c34d86a10416393a106c20d10361e644088c270422393a5f7c23f17dd200636f8801184d1dae60386de8b271b3406f85910b2519d615e82828b271dac2a542eb85d619d42c950e7a2c60ab286cc2b70cc63c2a868c65906be144c8a55083802a466a837c6bd178501ce4c5807309f31c7415d84f9026e415e197832b1d6f095c41f4bf18aca140c5f88eb6862700e4084407380e601a60348990842f14a4380420d8bb61a84106821720de393a039c0731292415c48685650d7a0b642cb87b302fe0c4a82bc6bd13ca05fc16c80cf15e615b4791c5970f660c4a727c5db0cf52fce3838bf31e6d01ce08d877100e60a0c15b8ccd9702302e041808b08f101ce605807298bb15fc08d8b5d099645cc27f407382360b443b88073050645cc15b8b8098773c8c6994c0b8236302c3b88c23856e0a0a605cc0b0afe046c1678f3705a21dc45c080191e8a09740d982830106022c8b981610d2e1bac37b86f51fe62f2c2a0814520fe10bc3d44c0b8afe1c1c38c84318afe046c1678b8122e605842a0843102892d6e1358eb9061f1edc1874ae981be3582556c5610bb6302a3b5c76b0999126e00c849a8847100c21147d788060d8480387d70fba03f4394913505a12a7e3c18388942f285c06f8ae8903f0d848a544f9857613e23fac5190a062a7a034c06902361dc414182cf0fea45bc40f83190dea1c82553c51309fa2a9a3fac0cf02361dc414182d11e6e0b3c2bf8707016e2ab4390871900e645cc3fa8b810332461404385ae80e715fc2a08b5900e6415c0459194955b0b3c168825d0ee20a0c15b8aad060219940418161199a46f205bc57f02361c1c1788319062e3914666808720ae02dc82c47b78e6a1eda59cc6bf0ada42e2561c08b08e509e65f580b1011a09e2543c4931db91fde332817c8fdb030407547eb815e06642a4c08b08ed045e17081ef059901a64c5854900d2045c06789730d02434428689950ca61b0c3f3c68b167e207434f45499306033c561811700d225cc2a489688fb7301c37245498a1a100c820918316b6152433089948a931434383897f132a2a1c36a83a91db61ae4322892521423b8208bc9831316045c2a4916f0e3a265a2a4c997022e01a406786650e3a05f438e856505761bf41418f0d0d9e1dc427a80fd23b21fac3f687db0e52308c8e9411780d215241bb916f0d021c84332917d0c12184408b85e11db915262b280cf0a922a4c4f88b0305b21afc2ca85b50fce1d5459c80fd059e0b848c84549819e25cc4b480690e0e09d45ad85490b22100c28787f696b7032c8ce47f7921a25244bf826b0da214a435c8e4f092610622a4c6bf0aca152453889cb05b2143c5ad45498902159420185490fd21fdc28785b896e7116420b4069930601a44cb898b019e25cc4ad85170cba1b94543c4810aca301a4f0c4930d71207e34091bd022e032c8ce86090c160dc476e44f98ee20a0a034c06909f21c7438382bb05061dc4301813d0e311b9e135881e89f301a438380cb09f2162c8b786810dea1b9c14185fb038618143b8813b0d7243fc21f44f9819e2dcc57d8b7300d2033c561864b0d7e30ec4f08a8705b213e261dc0cf16e62ab407e8adb237246fc5594b7380d2033c32f8b7323aa439c8e94b73819e2ab407e8ac300d2197c32586bf16e647848e04b738d7e2dcc8f489cb14e20b6462e4b738d7e47ac8e04aad859e1dc48418283056e4742034caad00d2476c1b8868121b20b4408b8edd16a92ab65568adb019e2ab45638aad15ae477c55680cf15862a7428586bf23ca272c5388acf05b216445adc17f18752ab68ef80cf083a46bc07e8b5b15f6) (ReplayFast.packedGroup 6 0x2a6a467d147119d41d6342907496c71a045b1405f812e017a711c5791c4504662bf8118a42f1a0c90b4b7f8af62dfa830c0b920c13fe6798800297a300645e847c181263fe23b9c61f0ee61f02919c6bd0b2d09be138826f011d48c62b4855ea45f00ec79e80d2a45b149c37d5085815e42123dac7b50dc148ae3298b44a45308ec11c826f040d47a674b8cdb23d233a2913c0e3244b13bc8f984eca447038c158522185361ae290fc5e106e618228a0c56722813f667ec800285ff05bc17f521d8dae191290dc04f010148665a7816102ce051290bc5e30382182a84bc085212d484630c8956946f28dc549519f89260d424f0c6d913c1426e09b8fbf859e05845c04e238b362e326f4d19f13cd379e1738fbf051d377e36a909a9a0f341c6f3820f1bbd2a0e5418afb0ae62b6a6f0c1290289349e6f78e410432349a68cc56d12e5344638292109a1334247118d19042637a2684cd09041608646884d099a12083c6f0521585ce000c5ee82c0a38730248e08540a2071ac48e150598c86416420041198232440a909c253040548462488d8c95634164558504f8e32413c0a2520f8062013a561c083158548360b280e8a4170a6c167520985a626b2139c7c704e53efe7df890d041e0b92903c1ab040948160b381289fa305147e880bb20a200ec00192038682006a900c4190bc20d0430751ff80760e1a8fec25d040d2f767da8bdc9fa3006400a870502523f4404591fb8a86000a8fcc2b1055a05ac0744a879b1a46f4543506f810641ba8fbc26103cd13fe27f84caa3eb1dbc8e284e8a3e711741d951f19ba633a4531c0f11afd28de53182e3146d47be06591d8a3db1aec85c47798ef20aaa8f5c53b09e147a61df8ce0a3cb15fc24c811923ca479e8e284caa3cb15fc2a381190035045608a8546948f0b5416c8a46a3c7031476e51e1924a24d41718948a26715bc89951998a3646628efc2b10183030435c51db8c1617842f191d9818a006a618c6bb235a30c23c4c0370f11475604583b2a3a7137426886b8a3a300840e95185892246128e3c9e913ca16444ef51c188a616ba24fc6a7093d46fe2b785be9eef33247bb8d6a950715b42b78ac6925f146c4974a7394e62a0a8dec6d9213546d66db8ccb01e235b2285c50b0a2a46d2581c1c70475142e55f8b030a162caa3fac50f0fe946e601d882496d303945b451af8b0a2dc28d5c0bd0d7146760b185aea337058417f51918b1626928c2c57f080d45360318144a287062c04780631de14466362897ea20712642a350e78dc242fe36286c316251fc617787f0a10f161459d500fa2864532541ca8314f129ce28a8a7283bf08740ef80690b0a13d438f818d0baa403c034818d08da1c7c843832d17ae0b32843c2ef2315077e067821d03be420e28a897283bf077c841821c94e714245394a8389fa2a0a841c4f500d2421c58184692105421e38d8f6a83bf033c0ef49bf8a2a14744df474b8a2a27520efc1df043a1d2c7a6c51d0a2a2a924e6c5150a1227322a5c42b0e31077e10e80cf0e963b547a681df0a9627c2841c513157d152e10e80cf0e963b547a681df057a152a82cc6d50c81152e10e80cf0e963b547a681df160601a406584f909ea16141418771039a04ec07e80190a960e2c2c790790e2617527a6d19100d131067a68c409dab3b547a6c51309fa2aaa76acaa50a0e2bb2620caeb0a0e2a8a3a5c46900d1152e35e8b250ace12042a5874b227a2a4a5e5cb4305992d664e984fd13b92be6277880909d1196e2ed865a8cff07bc33f4a9b8236132a33fc3ff0cfd2a260428083060128a619f83b48b3f176c33c421d819e2a242cf80690b0a1c1c38f8719043a1a1c4b990e700d22a6c51485670902452c2348a08953725cc36389830ace120457c4a898b3e01a42c2818d02363b5479b814500222de240dc0df1ad11f5e36b86408b3f08742cf8b591536450c544881b13ca1f5c4e54a8995121f5c5384a9b96b2453454d4b5992e62d642b3898296b32524034881b13ca12048a5919c95f3195c3b54a9b93aa29ec16c86bd217d1e5e1a98c2e8b3f08743cb897302361dc414182cf05a209742cf91c705362fcc23e806909f22a6c4e58657103f15cc40f4a9b8d7a2a6c572c57312d12a6e8c28745106644f488c8f5c8f2f046c3b88283059e0b4412e86dd1e9a0be415e459386c22a6a218c68b210d0876218821d0f2e164c03484f915c9164e10e8b5889f3166c5e5421d886213e410e8b0300d2164c5928481188108765819103164a120410e44f989f201a461c82b700d246440efc06918721c6c36885270df61614383908308d2175433585a1201e11b4073905901960a0435b849300362be40ef918aa323061409b8b80a0b31ae427784e50c4a205a572cb250fae2b92218c4310f2e265a5acc7971605167e03485850116167c5ac90588f2f01a42c287070d0e2dc2218c4310f2d403e08991728f2f1e5c76a8069162a2c0c592847f1883159c8a58469157d1e5e58a8b0308fe08764f88a9305b21af4135821d164a159c620421d80d2161408d82cf05a207bc12e8f4d0b3e061482c814507fe014c59e8797043910c60349191086129d615d832a886329d4218856712e510c603485850e0e2dc42188b0715e611fc2348aaf06be403c40387450945465636791948863046c21882cf05ee)))) (q (q (ReplayFast.packedGroup 6 0x13ec25042c79d7a1e8c1634b6588062d9294cc37b18dd3b9e38285790e313b4e35e8ee6993f1a1476b4c679b5a03c46b14c65803e3b4a631cc65193e318c1058c66993f083c1098c9e995f15e42654ca7877e329a64ec4b5071531966328c9d043232ba94bc49108092d563408b54a52b1a0430452938aee165a93ac017092e290493a8406a2bb457469952918ae215b4468528f91ca15c458d528da51a07ec166528d8036047c167528b86de103c4d241c98d060e0c0e452878472028c038528585ba15c42cb4f359e6a0cba0ebc19f03ad49fe0fc82cca253046c8945241885a02942278474a2e706342ea508584820752825c0a5086e28ea3dac6c70f692bde28d8af6a02b1b5c1594fa189e613b42908f1e9eff38446b6828d1cc12efe2ee868b0ca62efa7b7c68b0d3d3db611a8f6f05993a967cb82829c37290480a840696d72dac8354e1983f60b423e1c0110f85385e34181c71f6137ee341860a9a97161c1bf84b899cb46f400d4ce182d245ca218c65508611e763878235242906e604d823f03420084105826d0f3a06e2659c7051f4132862bc8585024531fe8fd8341000531f62c0851f18eb00ec25c478588c22f6230dc7850c3606e2639c6810c2131be244904a97af097c8424bbd8126011a5d5c25f040d203622883b68f1b02bc2ea477b8d7e15d42cb47438e7e3864751861f1d5d1cfe39f8e170c2a386a39fc6190c2e3a92339c1f3131e19344c943c3977a1a8a0f9c6570ca6263202fc025043206ec02f407d819e3e2425a81f30eee0f0c18285b30e7e08246508095004a016c3a187490f1a19cc0c0814700fa05340a4814b18de02ec5c582bf17561dec07b8d59059635c23bdcc7b17c231d239fcf89096a07cc3bb873f19411dde7bf80f701e235a239fc5b3060a02547c483c3096a05cc38f85810baa07cc3bd8025101a084c05887770e7e03c40798bd719651cfe39f8bd718e91cfe18280f71ad20c540238d710e7e0534670480d812a016c3f787490ce606040a6814b18f603dc6b8477b83e612d41e18f89060a16cc63b877b02e61c7c3bfc281065d1dde0b980951f1212d40f9871f0b02175422983c3060a16cc1dd8d4b18fa403463b877f029606047b687770502411400e8c708eff16cc6728c7f0a3a31e41408c7104321dfc43e8c73101a4642672c0f701e233946b44ca1850231c263bcc7701ee03c46af4c77994231da6a5c3bb02e62e5c2298c8698fb31f438f8173060a16cc1978ce585021dee3bd8c7198e203dc920477b812a00743bd874900fa3386339818098fb31f40788ca181e632f2638cca101e631c2655c1eb03ce0a7c7ba4c7d9abe31dc1e28d5c986b328c1e28dfa821b02d408641f38b0212d438f81730baa02e40b6880902e60ad4197832b04ae07ca5f7c1670596211a2aac53d02450f0e93f8f89025604b482e8c35077605cc38f83050b0200ec25a85d508a605bc6439287057e391417782ed065e10d482d928501762f840918555111640346a58bef01e631f41e18c810c020e243c186ef0ce12fbe04a8c7f19c2339465e8cb30296110c1078bef033a068c0f28caa9a97416c6a55289879e0f146bd4d4b81ee02540788d5f1ab20a049388d4aa50f160438f8173096a17540959015186a0eec7c4812d20ba49fc2298c87065e4a1682d8c6ea5071b7433852818606021423a527f82e61c7c2c0927f096a175293fc12b0e3e05cc2c08c3507763e24096905d08a6321c196505da0ba0a2a643c719086a49e261ac12d02563e240b9871f0b0212d42ea8453019230d4195832d056a02c4643880918dd321e0b49277171530d60648c870b0212d47c49281186949e60588474986b10d438f81730baa04b461a8c6f0e3e49fc2ea4c358256014c5f087ef065e30d493c52818b021c7c0b984b50baa05bc064845302563e2423792810fe22e2a940c71f02e617540968c6f24ff3ee45cd4d3587ae4032643c5810e3e05cc25a85d5025a04ac7c48e45202a0a2c38c4c6f990e03dc0798c6e990f321c0788d34a4fb020c0458474a30f113c8c3527b87fe101a93cc9c500b22a72937c00f24dd49de26182cca4eb05a4090527382da03b2938c1a10416042a937c01707110fde05583f69dd305b4774520d8bbe197c305425b835e096c0f240bf817e483222bc457068e0ee2936d26d151a05e4458526d82fe05dc475526ba4b2132c2a3860d24d30d048e252678e2608d2932c0b901d5498e0b580eca4c316742278406a4bf1fc416684c30651497628a8575234d2dbe2c88b6ea3231c6c8c842178da2085a92dc89109e5496635b854709960d3c8e2525793a6143c4f349d18a3614544e84b59939a2d6292acebb0971494e24a84eea4a30b5c2cb524f856a0a0a91ac5db0d561ca491a85f09eb71c147ad50b98d7615dc16d90b8a15b42b433c51b79e3a46da683c1ef0426341a556c6bd1559493616780bf0035492e30f86171ce103fe07f845109d149260fc8068a48f1a1413a52458276048a921cf7503d12036318880c863b0c7438c50178af6405a347c68f0c4149060788d4aa47f38341468e5ca47b15bc2cb523b9cc6187c72c47738896067c3b945b98ade16e25decbbd0dc148e635782b0a46f11fc3b552359c9e06dc0f78234a45b12b435c4c4586f631127e7c2db1f9d4646368922ca28f01b48c84a9b8afe) (q (ReplayFast.packedGroup 6 0x492c7085121a24215d42b988c693470b744d14cfd80b233f29b3c48b0932034a9b2c23f205d3f3e0588478968f3f3c2b88b46a6c715cc1b0911b25a13e0e0b484591f06005c2a15361a60219229afcd4b0d6e2d8a9aec6bd24a130ee35e8c3aa6b7148c96153598b1e11ea9abc50d1f654d563308fb0a6a723ac28688d4a55b168c956535183ce300412a8232a69f47cc7d7529d87c24a729a6c545088a0baa9a2d34511613f0e36c8fc316cd3bbe7758eeea69712245c7478d8f1a06442ea4eef89123bbc5c7511f8ae2447a9a4c2e30f0d4d1e46a857115f54d16171889280ab025c02a4249849a092470047a79c46166c3d34d539aa6132a9a1c6c714494d063628b069fc315ec7f04bdf815e2f7a5d7c241175d4a2e2bd928aa4eb103c93a479d8e0e1e72405c163101549862bc9260a3cb00548f251038d6e440a7e8c7071fa1077e2f581de843b17ac10e533f81622b9a8b9c71f22e54cf63428f5a9ecb08947b24de79fda379a5dec01f17794cee22d81ec969315ec5a452e9827e4ba2975c13725d531f62448c7ca6731ab435986930c8a117c3828f3117b2000a915c6c32455430e35f90c296b70b645ad507f8d9e41fa8f2c00f23c9440e24b9102a42b1c1c90a4bdd8e0e2f72620cf4d188102860508a3a9ecf00e47b3533782ce2ed2066c6af0d664b92063c0cd018e301a7f8c26103d53dc619f8ff096d715bc1b0850d16d511ee28d847b1ee1426684c86e4a613148c984855aa66b1b4429186faa66701a48a2c68522894cc606f8d0aa1c710cc4074b6f8b1231ba097d0e3025e2dba997c66318954cb62978b829dff3bfc995c453010616ba966c163259901fe2ef87b100fe18fa994c1e10369307e13f8c1ea64f02e40744b9b8e3e2e6c5b0513f8ae644fa5a8c6bf16a14c961d486d5091213a28b9c58522e53f865bf9187169103763428e4481b3037406c8fe0a6470b742af4bdf88aa2f7a40dc509103546c616d855e8ca346c45c746218bb21944310532180721efa6a1c78d08e933ce3458b3098cf319c6604ae788aa11e230dc19f0432009430d45a78ef2039a08ac5a702292a9e2f382069543145457647f58fea2a9c550850715cd327601d8c9c99e3350c6788cf2a63f461c44551b1a362175298ec5df22a54c6e27780b915f14c6608d8f36a62f0abc1588261257d2e7612b827701062e7298acd991a9e03c4652531384b60b34168826102ce0c02988c6010cd54c3e15d8282a61b1ad425787189d8f14b4797467988063b1c33c530b8de61c62984c489097200ec1c48017068a0d0419f84e909de05b47dc80e700063792983c71d057630fa55fcabf15661404555530589ae02fa635c47f0d8a1daa630c0f101e631aa5e6c281056129d638e8a74912b4aac63080e3179921a644a886b05a621a244ac2d905aa2252981c2dd05b626d280dc2dd05ae26aa5f8c45917e1354e090812702d2101a4b1d01b17f2258a6a1c05319e2350c10c8d52a60320e41d852ff802200540694805810a201297ec01500322bbc5aa838a97f32fe480d835912a94bee06580c5180d4be601d87d0a037406c5fc52f78e3e391297ac2e314d12eee2228bbaa5e707c48d450e9817a43a2978c5a125df11442784b3997522ce2976cb4b038e49127a9c2d7168e3d4a091c0bb02454476019911ca5d702ec0ae8122a5d30284973c03300e14b9641c83b4a5c7126424b8edc965b2cb4326865512a92cb64ab865913192ad65968ab4a5c3006410252df8a1a2d1296ec015001e073296dc02f009d4b6616b91a69b27364c2f68dc0a5af2d2c30652d5869e1062969c2e302ee1ed291bc4fb246d4b461b085ee9033177c33088189e5b00e49274efb81c6006a68dc1771df5344e3538b509a171b9407c875f10651a861d487b0861f0c3c3504bfd856a0ca41958bfd05592fc61a0841a96a315d45a84aeb9e5a2bac28a851b15cd2bde28a8af697b711645ed42138b222fc2105c2131a36342c1058d12a59f1c4c1944aeb9e5a2c2c796850f15d54b3679485aea5971ac415752c98112079a963c68508e90bf63c282fca58b134c22e884099eb02c477f47778eee33d2961c4891a954916341860ea2af0b649194e25837e455a6f5c7150e2610fc6f1c0a500dd34c635782ac97bf09945ef442f885e45b267bc0bb24892aee698812d19ed084e55d8e25042637aa55dc219041e378a55acabb15694b060d48730a5770cfc1d84fc788ea4aec23c86851675075e0eb80211f8d4afe7ba81e6806300c402452bd87f235f295dc4750b0611e295cc3c707394ade16782068c7b18dc31e86b8a56b0f843e55161a2c22c627e5cbf5040d076e0ed8fcb01c13f1e7e38046975b0534121875a8f93092481747318f062eb21d0c3a10c3e1f2439887d2a30f109c8c343a18c3e0ccc22583a08e571cac27952b38cc21a0c32352b185064abe01c80d29f4312247d05257952229841718a3494bb28c454782e314b9351626c84cf0d7134ee4de899f05c626b267acdb3191603d469d4cf199e2084c1058cf499e333c41078d4493a3274492b52ad81ca4aae36c84ec822b15fc08a4cc39f56330a08ec11d059d4aa6168816705994a9e0f382b2a54b286452982e314f54a8e52b8a2505c62a12436c2d905b621b2950c01100320e2a94fc48922a54a761eb8608a53715bc5db47a388fe) (ReplayFast.packedGroup 6 0x3d5c94e497592e64fbc7c4865d0c963ec40e581c305862a848b886d70bbe430c304835312c21d144198e9912fd2586803897512c215cc9cc465d8cba256a161c6d70c960ea481287b108ce0b0aa27c65312dd1fbe26f85d4874f0cac3f785d48183177c36b87b10c820e9c060407fa2760fac03f544d92ba15dc42b544b8ae6215203fcfb10e2e1c4c89d85d507ae01fa581c683160551263298af6a88f192c30694238bc2508a698d2950d5e1acc35b9317017203a4044816b1a613e267c4943ea88b079c12a8234a887095441f54418ca6261c2b6896ea87f194c4ca543d810a023423b50238cba408a060c6d722562f640609014a8031064a00543b8bbe1b5c325860b22761c3c1c1837322f2502aa1cc5df0dae182c89d870f0d0246e294ec6d726024a72a14c5df0706502a94ed025283a1ec27c4c64b27de3d5c2ef86dd1f1245c494e870f08ee2e9405590250fae0ea41d283df07ae183476e81cb281650a27abc45108aa40925f5cbeb1eae11da94ecf890bbe1b5c325929d204a1ec4a1bc455283b078c34b4f898bbe1b5c32584710d024a547d8837f06e23e2476e853b0a165072573cba515cd50d649582d511fd50ce90b93e8a86302ec167542f8912147c956542d8c96385aa06d40d000550ae43282db129134c62f181e71a6150a657585df0dae5072913c6d9244d1e2e0b3878aa84f4b6c9078610970b0dfc5c28d4aa84b3b742f08a86a847178c9f454218b222ca2a0fc5e1269d065e043808b032d507619e91aa9e9f3d3c8d553ff85b20b6c43c483780b220dc09a4a43a1120ff24dcc9b905aa290a4d0c499080921a643493ff05ae0b744d04a618032004c0e649ef93de0b54530541b891213ca22cd01708b2354aa0cd06105554136290848918de3bb48264115892204526a9c48b0af6354c05d84caa82f1f2c8f45415a64e0ac2a09c569119950460f0940a91330b6c44c540f8e0a122c35c54038bce500aa06c0791bcd40460829010a8173aec5d3540985b64a4aa03c25d154d50160b5932685ef0bdc17c808e86f310641bc806b20f12f460098bd0a80717949f4540180060a5c04053e981a24fa20b4c5af02d2132a4d7c9af059d4ffe16d8868a7fb1adc26f863e9a270b6c68953fb8d6e18dc279534b98fa4d2a9fccd7d01022e9a9fbcc7d0a3e4d2e1c4934aa7eb14745554aa18a122a829f9c5090a362c329f8c45126014fbe32b8990a7db4ac497f93eb81c64e0299cd3390c8144be2cd912ea7d3032400d53e7859e02fc15953e583c248729f1c49916714f8605c82b0a7bf48741d38696a7bb477c8fc53db85ea023a9ecd2910aea239a8a9d0e922a52ebe2498fe2952f02ec06948b79d762eba459ca97116622da9ebc7f105994f5628a876aa7a7046c7dd8b5d02de2e029e8c1611f32064a328c4890b0219429e7c353279b147c9a546518a3e19429e5c7050af22cea9b5c2dd24654bd62cd936aa13b0b549194dbb80da162c0a24b9b8e3e4272525c18d173645ca51cca4b13fa292c97a8a389497292c1718a089ae335c466980f11b750b260f882c8a7932fd410253c7a19a0aca9e2c6bd1821153641c8f268593100c2428105059215329e1c57121754f060918770a77f33c407a8c62816f041405b53bd8ffe1a6c72753bb89123f8a9dcc71704752a5e2b58577152d3d2e25680c91e954ede0bb8fea916715a445953b582be03b29d9c087011606426d3cb79240a051260fcc771b4d0c46171817f0622307a9d8c671275f407473c51d5a3aa3f329b0c6b726c14eb60b3816124fa10ec60c4b3f8d8a42ea4d7c0bf055d2296035823889f71b1427d8b3e90db21b445282dd135d037606e81dea75706dc613513f84961d6a61bc68517252dae2b9836116d61a943538c370bdd41ae89f906aa16f145485b53a98d8e469a9d3c68500da08e29d2c6c721750e3e201838e8937005424d50b7a27e42da9d1c6c321752ade16a90ba954719bc30545939546164c55b51cd84d623ea5aec0cb16b91ede7f587b723992d765b68b5d03f612629d0c15d026e06425d7c36f1ef1049616581248ea71d4c5d7506d815a41b23ebc1e10fad030606080e896a30b5c5a844318bba10c23b9c3330ee54cc62849330a73f1a040ec539d9cda383430f8e7aa0771c7c81d539b86321c629b1c51526c54e6627e8f9c9a73322469c80f51b4d4e5e6318d0901ea33c29cac66907f94e4e03693918d0a08ea606c7dd0c9a1764606523fa47e35a29c7c6cf0dfd4e3616a82d710f94e2e04683029333266416e8880970f19941bd852f0df61c4c38a8b86a7131bec357860ca70f1abc358852f16ad4e162ba87a2871f34cc1c7859ea03f4304119501da03a195c80f501da03a25629c1c38b070e1a047d853818db213bc7d786b519c94dfe36293429aeb09ac4804ce593c233926b0cd3f1aea0c2c6b0502b889640aa2a5c4290a954df625e8d66a1871c1435c84998932125c00d434d869a2ea245ec8bd118e22fc81890c2a6f7242c13589469fd33fa43e25379900602347e742fd85fa000a9bbc4b11e2128ee21e8a3a977f1b0c5df537581ea37529b9c5c108e14dc63328216a1771aec85d5345a68a228a721c59115552d067218b41235138c67508e310cee3a6a9a7d34f1e1d4dbe0a781591a7d4db64b18e68a6d712442765369956a199c73c524b9d02))) (q (ReplayFast.packedGroup 6 0x33541e08e8888b3354c20a808b1716116276fcbab0c850e363c1803b07193afe22a8474953f034454f4d138d721e0c25891fe988b1dfc6194211a52208448074bf1891231f40648fe2978b284c2bb889296a71c142488fe295a73b0c5c04a73a51e15942b588ea943f3cc45f884f291c315942b888e0934f4e945154961802e0eb4904489d91aa4edc4ea484da3da42ec28d918c8cbb01fc1a983750cba221456c86c7179d1dfe1b593e88ecb4dfc85d465d8d76157c85d87650d4a1b1436385ef143d194e06184b888230ea436a8a0a822b3dec061c48d27d101fe32e811527de01fc06186830c96071c308835306f60304329892112de1b1c28a884c81874fbca16807fa87e030432e93ef22e2030c08a864b0822258438f80cf031a513c94b877f26fe44ec03f835306da4c94358889d238a213454d943492c30454208806928c1217616a890c8823030432e93ef022a192ca2e86c7082251ac94b890f15423d7441587d912c22192208c115109e030432e93ef1032030c32586dd08224bfc35085351e6e217408f8c5900360e9483283fc90bb243c55080c128ba3af441588290fb21f8c42e896185ba4e14480485d90ba216448dcf4910b5243e42b82dd11fd213e971945b109d104640c91710bbe0dec62294470e26070c75d93e905020e941a8914908222faa005c00b1e69030e9f780c10dba0af479f80c2913b03049bf93ef289e3d7441587d910f325844b940c38dba030432e8115289a033c9f787090c96194ca2789bd0cea1dc406591e3018a046c5a5836d225e2f1406183a522920d42430c18d0b0a02ec0a2484d8e122d4a40dc2d914e519f6932881a8b2b165444e82dd134d165616a82d710f113ee89386b88233239c16d8a8a822b030443086531242192c060865d10c24fbc08a946b023245c448b89150ae64a5c56941198a2a245a08ac0c110c2194c49080c11a2621849f7865d22e204643258e17148e1aec2af85950d36245c48e891511ea4a6c8c481790b1e213403484fb121e24640f8910f07521b5434481150cfa246a689d3ef0cba194c43080c10d76033c48e884d1242146c0bc9171253624525abc6bb1a264972566c51b1dbd261e46d8577159921869f793a90cba218462287172532192c1bd913b22e251b440c80cf03863aec5ab84f5229e030456946a18d423afc88748618ca651b44c386c70a3651048d38571019e21827eaca5314f63f544ea4a1591222852a36c65d275251ae1bd8c33288e51a6064848d1db94ea69d4944f8cba192c55092970a2a513a9d4c65d275250fc8b88ae512e55106a209449234d519e08d8b8084fb08ac13e477f9c2e1dfa061c0c326863b723bfc18d05021dfca09ceb716c14d0e00c83491d814c961f5917296af2d5c2f093e89fc3166c7f052618daa0ea498d525b81da498c0af832aa06314ac5bf8b83091649846a9836b08293a66290932495a71aec2af882d1d324d0c8d3481983962062430c65310c12316462857715a52e16248925a95831a045c248bda06222f42bb856b1581230e2b288c2917b1c24818941311794a5e88781010d41496e1d486d524b64a5a93fd27f011d51966b180f51981518e16692a9060149267d987a3160d26e616782cd0226492404749a993720b6416989a887b313b41ec84f294431b0c5105461921a0b5449a53ff8a2a2bfa4dbc5151601227e9ff89b7115921ee44f887b05ae26a244fc2dd05aa227aa26d3f9289a2142a2fc11f1e6d517642682dd11e94f069e08282a8b70b744d6516b802e004c0694b8d89222e3420389f5142b442c2784a0f8daa0ea42908a0b89124c6a08cc119141e15cc50a41198ade15b45054115822a124408c916aa413124c57c4a47945e143450c49bd948e48244de4885910a15c42bb8a0ea8b30b6ca2648a385ba0b544515457a5b2294a55dcabb01f1513616c887ea55f4abc141544b811208049ec52afa5ba4aba9ecc2f105992216442856f1119221e9ec8a0b0aee221a9ecc5750ae62212948d44d0aea512a350c6d50d412bd694893d915e94d1e99c9346a8ab0e048ed496590c215dc4b24a218d8a1b1c5104bc5921224845e28944a8a7166c32842c79242242449882c71289514696d8080917722ec2bb8a9ca88b1a143fd4ba78bbe2e9aa1dc5a30ca150e673683c7198d509e05d8b80884b240442c842512bd23164708569118926de16e89b695a715ac56954018c3a17527adc6811eb54fe616e82db11f14ce62ba856d11d50b2613f82c8979702241788bcaa5c70b5c16a884a858f07c4163529d980e190293dc683038e184287bc37321ed44be1b89294814708e411a80a325cd401e60094449f1346ac06949e180362d2c4f04f5785b24822715c495244d2e9e1bf92948f5307c471542c39116442c89740c1a7de192c7c482c3174e0304811837b0a5630cc24687a908de3fca060d3ef1f120b0c5d385df0c963d5c38791bb091a0344247940b1dba0784060943a9eaf4fbc2ef86d70c96311490f8609284e45dc1bf81e1281e5004a144ba78b024fbc32586d92532122428f90231a962e3c2ef8d11174e45b400193f9052e4ce24bac58f24f50b0ea1f8f8927de192c36b89750e1e46ec7ab82c30182078480392e3253a0e94788529d83c640942338696a00f177c325913b10321e0c8618f109eaf192c2ef9439150e) (q (ReplayFast.packedGroup 6 0x19f403f86c70dc220d43aa87a51382033c9db88b48f4b0b1c08a85090a3a146c32e867d00fe0a543d086c70dc220d43aa882d09ea1aec1bd8b8f16fe02f424680cf20ca1e949db88d71dba48c446188be8f4b275c439856b23611e86363807f0dc220ac27a86bb0f424b0c3d289c314922a6416c8069252622e23d2c37b25322dbc2b193a505b60b6443b47a189ea01fc4ec919914aa0b641bd806921762dfc46c856b160919f632e82c70a36147428481150d8e13d403f867d0b021e8494c8a688f431b1c35d89b314ca0dec5bf8a7d0dc220b406788a70ad64c8a33ec07f0f4a158c2c4912721751976163851d022a1b1c27a807f0d761b844158799019e197433e93cd06a634cc4ad889f0fca3f8446285968cfb0b1c06786c700fe19f437088350eaa142408a8c1513b64edc46d465d858e033c363807f0cfa1b84415851b0a3a142408a865d12b601fc3f287a1113e2b644d347a18d8e1b844158bcf06a631bc2b19157274a0b6c43b465d858e13d44ec9199159a236483291570ad619745bf8b048cfb0b1c28d851d0a120454363807f0d761b8441587990cfa033c3d093cd06a634cc54747a193e6299233eca6714fe1f940678a6d224e4a4c455438f86c20e3a08ad43b0cfa0b1c28a851d154a01fc16387a10d8e19f408a85151aea1ed436386e110561aec16d929308d22b1a3dac07f0dba1ed446847a18cfa1e84163467d8dba50d4163851d12b61b1c03f867d0dc220ac3cc81150d7622b416d929311624f343f283531a662b7a458c2c70a12305458748ad8d8e01fc370882b0f320b1c08a85091aea13d445888ad279a1f941a98d33270922c6363807f0dc220ac3cc81151aea23b416385091aea1b1c456c07f1162236a33ec2c70a3a19f47ea8a688cfb0b1c28e895b00fe1b1c6ba82c70a12045433e86e110561e6435d8a81252622b49e687e506a634cc53748ad858e142436388ac950301fc370882b0f3222b4476d3cd06a634cc47648ad80fe1b743da8a808cfb229c33e88ac822b0b1c08a81198a2a46ca08ac2c70a3614742848d750d8e13d403f86bb15160a54370882b022a071c4618fd51532502445c411595661b1c08c81150fca4e942b18ad922be31ba08ac6e1106a1d5441586bb14aa236458492930bb63b3456581b70d0a04540fd8f6c82331b743da811895170b1c28d851d0d8e01fc5338fd511622a2a7eac37b243d35d636e94351ae93d5e55082c69aeb0b1c28a80cf15fe305603f86c71163176ca178ecc8f6b176c87f8ecc8f43145453d42958d8e1b8441487a105a609fc171829501e61ed23d2ca7f2532299a33ed3cf179d0b1e49282c70f4a19f403f86c70dbe20d43aa885190ca05dc7f5890c8f4b0b1c9fe807f0d8e1b7c41587a50dba0af433e885127f64e1c458877b1fa9214636386df105620b435d8c1510a223e49fc9323286615ac340837f127e1c147fe8b7e982b1b1c36f93a9105526d60bc89b496c7177c94f42c78cfa09d44a480cf27fa01fc36e82bd058e2d8c6ba8e3b182a14dc81a8ee122f92d8e3378d751c790b1e16389490cfa09d436e82bd16c6149471d8d7584d624325b1c07f27fa252433e82750dba0af45b1866124ca38f46b6826b226d2d8e03f86c70dbe20c439a8b63239e26525b1cb63121119f6a1d93fc858f033c8c693fd287601a413a86c70dba0af47ab91a7150640d400b8371225e19f477082c70a7619bc36a83ad15f10b1e2f086dd287e0e8c163919f07fe410233ec6dd057a14d433e8d74a31b033c9fe807f0d8e50ec034918ca8830eb429d8af8a87f198435081c30ce946364a0893b11f2249c16a918ca8771b74a1ac2bd1e7d41b69c9906d274d35d66ba8e3a8f772eb43dd543390a24a4c49c53fd932201fc36393fca85f06dca16c6dd0ce94ff636f882b0f321b749fe541f819e14ea9fed0ff184d4fee4349387a5fe0a0c9c38f36a7531aec4288941250a23e29c3c1cb152d346e16d8d1a9e9f15c48f6467d8dba0af433e4b0180662a5a53bcf4f01a528f64ea91cf160126c64d88a7725e628f29c2d3a51fc223129bbcd7d26d70f046654ebd8d064daa5b1cb631d794dae06591da96c720c439a8f6e94d70b6c169888093e726cc4538a8113e64a149b5929314fe15ac535852b170629f2461d42316c5230646188c0a43f032406892eca1e71a0c90f94329347268c0bb90f3151503fe04680fea663177ca0f53098d5e4fea97ec6d527f90c46169831096d714345b540dd8b1603725aad12f16a94b7ea17943a8faf179c3eb412582ce0492969c665270d4a3e1a19376a4eb15f493a480b815e202a8f2c01723c93f463888fd0a25f178489752778fe249da904c6bd0abd427e383909e8f83007c3e051e38da24c228e2c2d325a546362b692de872f00941cb4bf9883a2fe28c4c01125f92eb604e8bac9c3715f470d4d0780a6341a218c6c9086140d68f182828cff4e9c33f9146934722b40bf88e6912f225c16b89a2912f225c16a8870947f0b5c4334899a06a226451f410b8342042a832d0650a1227ca893d303115527ce4d982dd114d220e4f982d7110528fe81a8a3ea21f05e4998506585b20b6c28488729e6b1a043054a4f8a2a14245274ea985a6294a74fc6b126c123b647682db151d3a3e009806b007641e2744c3510d621912676ce9f1d520f046764cd59d1e) (ReplayFast.packedGroup 6 0x462c34348c1942238c41e088c094eb023412c8ab094df1794321910506a129b610f918e94d7073413b8019035a021c5d28ab094d318b4533c839003529963168838907f19c40e3883f108a02347e7939f0a6e310419e4a55908a29262e8832e946b09948404a2b955e390c5594a1d9962337c33b8cd89437379c1944a1199ce32d433b8cee941b1f2c503ce971f812816283897c94071c7c18f8c8708a617524fec2b50b021c7c338837f0c022cec6598e4522da27de0018f9b13b611d24ebce97199526ce02883b7132d25ae846864291bf25f449188df01be35ea46fc97d0732264a46dc71f17ae11542d885d4908b02c442248d9993201f463648c19d563a8c33b8e32917f1964597488f8a32141c58548878d021fea3a7c4350ff50ede15d871d076e13d437f8f0d0d621ab436788c111bd0ede38e82bb111e1d3c1db86ff0d9e1a4c4fe43b7911e0aec44383b69103500c35c43b78d26409c555871d0576220453a83291e524b3405683b71cfe064c739815f099235ba440c2bb185a1c74440926511b635bc14182f105de12cc5c988d91e5222fc116832e91b316bc46c48db857649946b788db14ea3ca496688d891b7275c4ed88d99cfe0edc2648e72917f021c7948c3c911f0aec2968c2911811d3e38e82bb0e9e1bfc78686b10d5e236c77e474f85761d3c443c6cf1afa0204468474f8e3a0aec3a78a7506523ca47e7474f8d261c7415d888124ca22fc383828305e24b6c25684b3096a2e4c4438f3f045a19ac197874f1e520eda443d2db0d261dc409188870c06223c3a748bf8576220438e89db13e522d63458b12911f10044098406910f236434348818576493c36982f305ea3e44a0a40519daa22fc028899690cf4ac436b91aa8fc3037c4be47a992ce100c4c046918caa264a1c3c9b31ccd014615d88b500a20e1c6258693204e3a04141803901a6005c1da8e7320864844709438780a22aac38f82bb00a2192c1c3865f1afa2a94040847f255e3b2c54e881f15710e1e02882bb116a1c7c34990271cf619ac79f93870d21014615d88b524ca01446258f0d18921a4c356828325b600e40698017076a1d3c1c3939f19391d3e62987e10d16172e58980df1469014638f82bb00a21b3c32f86ff1afa02043a78283255e00e406980bb05a24084113832f0b962cea3a7c2bb116a1c7c4b980510d9e197c37f864b24ca1d3c5878a0111b91d3e6be80810e3e11fc3a78ecb1406037c44390d113ee2d44447474f8e3e1a462e888b880a31c7c4b982bb116a4994349866b25fe3cfc9c388b9040a063c0c38051171602049cf897f0e9e037c502888110ce1a443d4474f8e9e1a446b74917922e037c4b547e19ada35941df8d668e9f311c3f0874f00ea2aea502cc470fba1c942188920940315d45004a03870a258c6b24a0186be446c69b48b5916a3da245fc8bf13ff0aec4cb48bf917e1fd429988c51b662cac0bc88f2917f1fd4299871d0dfe0a0c78686cf0d2622fc4fed0271cf527ce7e790c9065d276e046905493af05bc9c5884093930a0c01c819a938f18dc15848ed8506048c47693c093870dec3308281227527061f68b8e9367331c1e08e6c934f4e2c23c48ed844e0b42473cf3f0ce1237e33588db9a9611c246cc42b1dfe2d22468c0d11e95231679490c891830aec38e86ff0d9e1ac47868581171e4c4438c48bf8072034c00b83b51cda35f43358cc70c0a3f4a45cc32f173a0caa45ac2bb249e1b4c95882b91e664bfc05e80b90102432c15886b90c4e47da161c525058522c65a58de4915b22b456b856b119122b62b4857711c91416282856f0ad215dc46f45058e1214144608f4f0ad62b42455c8d50ad62bca454c8710aee271a453c50913bd227e2848b0e913b22742bb856910e92276437856b1391084624582110682132a1b2cb3d1c9e0cd42238364911b1b1491b4889943215d4449488394d6220a2f7c6e1105a4822288c7990fb217bc35484a483e307c42888b40910b4c7c9e646a18cc21a820e8c5790b362e342bc8e231116166c08f910b0baa074427848739c46222c2cd8a14801b167c59e824b001921b658b856b11cd141643685170a0a2b2a436ca950a022a623dac085256d1e967c388a904751e860f78b408ecb07ec32ec2d12552048a208d12f1dba2d52163c6810c8e31ca108c48b23ce405a08ac115058e145450c865d058e146c28e8509022a13d403f82110f421d94208858125322822208d2c3111a281c44282db08211d9628e850909ea222450282db06f62dfc50d856b0ec91e864ff89fd14021e5e2c0929884231974163851b0a3a142408a84f500fe280c3cb821114124f341a986bb0fca283c8d686e1179e20ac4479409142108464468a0704220b6c2b18411a1761b0c2088a2c8f2f147428484f5111228143cb85770ad628345c18a1a8f2f0b6c3b2465d858e14540678115143108465158a1d140e283c63787971459045632e8115058e145410887a100fe1b1c3708295906a1d5444e4211858e145428e865d154a01fc3d082c7022a197428a86c70a360a543d287b513aa0b6485d84690422294a3dac65d1ead1e960348a508f430b1c28a865d14f519f69af94691a95197608a86c7058e13d403f85090a3a146c32e867d052a1e842c087a5279a4b0c94c80cf10da4c7c45990ba8f4b0b1c08a85090a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32453493e906a2230c95980770e26192c15a80eb021626ca4ebc61b0fa5042e27a86df10661d7c182884524fa45242e885c1089e151c196847517162cdc04882bf13ae042c631913901f5042e1e089dd01e233c46a48d57021635724eecda51b2249c46cf49d793ae37d472392711c5d275e36f88310e160f4435d8425078637cc26492711aa923a614080a19afa02823e7c0bf05550ede4739368835b4f6409140a1850600dc4748a75014200dc1db88e9007a12d42c087cf039a12c40d68efd1d8e40741438435167523a601b83b7019223a45c7848d1dba2e3c24686b10d6e1c7c37f85810d6a2cec4ee8fe7019a45dc1da901d13ae256a4eecb8f0d62123435b86b5019203449ee81a9003526767c98bfb065123a605083b70e3e174482b487da18a424a1dbc3b7050502de47489e3133a26ac4f389dd016e21f2476cf7908e10ede4768037076e28143378a49158211c2524c88f26d1281601b88ed160a223c5028a4903862bca524cb052761223e4478abe940b23b45028a49038600dc0688ad0949300dc5bf8b05203a19c453788e71cf128164768b05014200dca018a05007a292453ac1c314d70dcc9f44a498ce20734084801914ea29aa502c8ed006e028458290c501a221145bf85871ef21ac435b848d20f21a04338810922ed0286050828291db14e41dbc3b7006d157e61b8670814300dc2af80a1038e19ac7638ab5050e2e44116895b11ce4da438f8a4891cf1474502455f814206fc0e380370cd623b49f483410abe2c2c47348ed814206fc0e380370cd62c2457a80370a72239c55282b9259e058496693d1169223b22afc55f156a2aea473c53911ce1ab46244b09806e071c050866b037e08b403c88e715eb157c55a8af315772dfc537888f00a129be55f8a2b0b523ac2473c53909662e4a050c0370142100455d81c5037e4fa400b83411d762e3c296871f2806071c473901d050e2e4459c822d259e033482c826514dd2aee0508037157600dc0df81c527d20d0475d8af516fe12e47bc84170e2a3ca41974abb84e206fc9f491a308e1028655d81c5037e071c01b8b0901421c3c3898685259e0cbc93783891d762ce419f80cd096a2c143388bdf0c852c2e3428470814306fc01b8b0b0e3e2e44197832921522b640504b0b837e2bcc01b4b09957607140df803716121c3c38b8b0b162e3aec5c74b178e262922585c1c5037e500c75d84b90d721b3c29c4b09957600dc584871f17220cbc35a85d1171d2c2655d81c5037e2b42582c71d271d2bd601b85390e3a2a94367832915163ca40b08b3521522342568c037118a11c455285870a72495255dc1bf038e00dc1168abb189640741438b9115a22bce2388ad986de4fa2568c037218a2b2c238488fa332223a565c587087d2aee8628037045a071c338871d0d9e1bfc29684710b0e12d421f4ab9952e0b42559ce0d01ea353a1c3ce65070d185630a86170c3239ca30ace090c2a384a558cfa71f55298e9328a62955f14dc3bb4aab810a43c2552c2bb0e3a0cba54ed0bd17660cb254cc03b1f112a5601d8a8fa2d60e2a53ec03b07152806483884b140223fa532ccad194e32a251dc80d14ca4ad250bc0391e421ae47b385e10399219e72f8d6b051a383a327ca211689157e15d8f0c8997276c193443d8c9e0e2a066d0b31f2e0ca201bcd7d006d014640691e8806f219c97f80510dba310403f8537087a0cf4265924f019a00dc9cf922e806f132c028807f0dba14dc620843d10ce4bfc92780cd050600dc2af8205142d03366fe860d22763a740f48693019a387475a8ea723d21dca50bce37230e2b9c75689a18cee3ad2433c86700a21b7429b8c41067a26841c2843503b1268602886dd0a6e310421e89a112b5219e02886dd188201fc29b843d0996493c4ad937f10ce26868f4916b0f95219e36f882b0fb20d4c8ae8af524ca129c50b8d7e89970a0421e84cb00a1210e75a91e9204d132e36e8c410a6e01fc73c443d80a24a0c36e853718820cf421e939f151e219c33792ff099648bc9598f370176034c01989a1031e3c5c421820093431c7c422832d17c2225a265c0510dba310443382b5250614dc19e843d273e2a3c33785df25fe132c9bf92910dba310453e48478e3e1754422927d08a64a0419644cba48a1a0c8259228887b014494186dd0cde219c547843d25fe211c265855f9e6e00ec54b44cb80a21b74620886700fe1b944238353250619bc547843d0a6e0cf435d84cb2246157a265d28325fe081403f86010702034c05e80bb0dca0d4c35d855f0ac6233c40784cb16ee225e684890c8abf20ac3ec882d094e225c2af484780a21b7454792830b1b0b1c238443d8bbe491401bc3530d060ad402886dd0a6e310419e843d2736203c5818235006e2ddc2c68a97059d163636e8c4100fe1b9441587d926fe4bfc1038089011a16bc4238541119e129ca2b88d4887b1a0c97f858d0076034c05d8f3d059e10f418a8b028b1b48a401b843d14762ddc79e858d01064cac09089a0951f0a04433c28300a24a0c36e853718820cf430188671dea23144334a8b810a2a2a433ca8f00a24a0c79f93870dba19bc2ef853718820cf4433832f064e1c7c4edc9db18163e6423c4a8f80a21b7441f4a8b8112064a181c25724fa0c0a540c41108e129fe3638a7d80fe213c5a24a119ffa) (ReplayFast.packedGroup 6 0x36c26c84d519da10ac21d936f01b237dc7508d291d3638547248447049e040a1d0c4b90e2e183a1cacdc519ba03c46bc40d981b2338c6778ca3074232b21a8c2bb00fa3d1c427820b109624147a7890a837735dc66d80f11b8106b61308caa81f7147428c8988804b35f401b802501f60aec0678533261e2d8481d8257035a08ac8d041ad806e009407d81ad0576033c299903b0b162d8412b818d028a059c8c541ad806e032c07d802508e20aec5b0903b0b0a063438e930f04fa05140b3904f045a295207dc037035a009601b802505761c74786930f1ed61bfc93286ad01f6180c5c981410eed03ee01282bb160a19ac7864025806e0d440dd80fb004a0dc481a4025806e03ec525888f004a4eba07dc281050600dc1a88025037603ec340945481f700dc0678c41004a493c0dd901d19d249945318dd3063e04fc9c980fa83770d4401b81af019e310419e81bb0c0e0e520ddc03706a206bc0128ebd249e11c40c6858522e6114c3c4927d078500961a880250ce218141414025806e0d4433880cf1882102c01b8601067a162c302880f06e247bc0ce82b524ca3ffc19185eb02563e3460f8025086e10c2012c025043206ec00e443199f63184680440b806e19c406783510c02310419e8395a10e11c21a8c351072a00dc2058a4b206a109600b8a8088170d441ca803705020f5630683d38bc617848f743d1a602299c046820303690e561a88037019e0e540c685850e3e292c8b982b508a6310419e939f1f3e49f423a80a5078705148b98585031a16c408d8846872b00dc06784f7067a11c42c583510d02302c1ca8f2d056a031433780e916724b2c18e8776872b00dc067847106a21a041c9803708e21a042c58f3f050640d441f806913b60d74193813f087d0e4e140864686a300dc06783510e3e13dc33887130e2a0e4c8f4895a872711c42008451087e019423c435d981611c400b840f2482102c09490e486a300dc0678c4106a2063452582b50ce240746748a631ba50d461ae8671006e0d440678c41067a162c7818a61282e256a1aecc0b06a200dc0678c41067a3b5c21d86710b163c0c927895b01da47a42288fcf203a03ea1a8c037019e3104338901d12c63a720dec5890b160e120d7c0cf070906b606785368217342448540379afa00da06dc07d0e0e2fd40d68bf281430cb497582ce80fb3cdca25812280871f84492403792b60284140803701420ad403e801501d60aec02184b7096a036c825810b0f86407421a828703b2203c447823b01f5042e021904b01b600dc050807d096a0ad400a80eb0576485c1bf884511d2239c07dcd2f1ca237f46bf82192271036e01b80a100860aec338837f08e201de15d89fc808701f400c80150022028415d804325ae407403b8a0d282d01de01b80a1057614e403b89b3083a010c03e8011002a4b5c80e828700320d4425684f5056a03ac06d83b5144210ec2e885c10dbe20ac41889790e4a10c436d8f7517ea1e64676936f036a175c2f880d918da338c53283970785036e342801908761f2c06d81af2886292206dc5e70c8613140da40778086028415d807d0022005496b84f5056a01dc00c83b5203a005432d40d98782036a03bc03700fa010c05082bb0022005496b901d050e179c91686c101420aec80e84f513cd010e03e801101420aec15a80370ce219bc32392b311861c5c03b89b300862dfc25c80d9035e49f44228ec305a2239c68488f5113a29fa06cc0a10576191c38b8037008612e403e80190ce2230c5bf866f0bee06d43e586b10c9249f446d84708087028415d8671136600dc461807d002219bc95980770c8e1c3c30985f70bd6192c15a8015033a14e491686c10c5e18b402140d781be25fa021c4f50dbe20cc3af88310e6a1c2c07583050ba240f434f824500862f9407d83d507a6042c199844b06ba036406b891880870914021804507260f041ca81bd0efa1d747f7879f0fa609b410c8d0e872b36440788d488727011402186bb07a210941c98395207a1a7c12280d91a8e35444eb8cf88217245406f895e80fb256c0508281006e4fa401b80a10216237c03e82b50576278c80e82870db61e0a03ec03701a2263401b80a10192042c46f82bb13c6407414382b500360cfc1b7904b08e212dc5018b3b00fa096c119868680fb11c438f864308aa239c6a18d2f0ab201f46e9498d806e12d4085497990621c9441587991a6610c64c6843112f1278e01b8a6b021523a603f89b291bf0aec53586708217256c08580a1057600dc47480c914ea407414380c311be3de49f4835109ea14e44d98a6f14d1237e08580a1057600dc47480c914ea407414382b5140a030c4f1880d09ea196e07588df1442196a53ac0d125ad281601b80a111d2030c08582bb22764074143895b140a3de49f4853906a229a401b80a1057623a4085913b12b6281480e80c31ef213d44d98a6f84d240f2534c6850e3e11b4232843b0ba20cb43f892e11493082c4864a058216028415d88e9227640741438037018628144f1c03709721c5c4f14a058216028415d88e9227640741438037019213d40688c07245a1b044f3c9b30cb71b7c41587991322196c4b449e3806e0d445c7847086a3028415d80370a7212cc59d410b92b6028415d866f006e19c447486470e2e1c3c2fb80d11d761ae436084b90a72)) (q (ReplayFast.packedGroup 6 0x5362ea80b101b3114c23a407d80ee036403e84710b0a1c7c8438f9f0c02181c2fe82b5004a033c5778b9b17663cf42c2818d0576032c8ff915324060cfc4458693035e24345bc814d028a0b2c10541af80fe264c3d4873e80fb01dc06c82bb004a0314065828125ae2d2c976860f0cde1c5c03e847100ee2e6c82d818d018a009406582bb0cde2d4c1408b79029a051415f82cb036a18c44ad8305121a318c0228c6319e203c44ee83c11b1e368c10c8cfe81b301dc0d780d884a32ad4524414d818a032c6d340d9857601dc06c80cf0a7619c403b818d0576407438f80cf088d03660128077057611c40c685850e3e1754229867112b60c5c26f8475014a21840658fe309ca205a03bc2bb056a009403b831501b21ad435687050006036c0a684270d661c3c140860e829b000c3828f3112b6109c18482e9077e19c414340fb9e622be400b91b681b743ac00b841881b301dc06d80d9086a438a06cc0db01f601dc19082bb004a0364897939f110e3d6c94a853b0bbe4cc440b8ee921ad036606d80fb00ee0c8418f82bb01b23b2c342901d0ff614ec2858e9d1ba633a404c8023063e374c18a8e93029a09c4104841d1f8e13ac99f84411a5e094475a40d981b20aec80e84f500ee09a481e89fe89d710ec21c880e885310ac214880e81b301dc15a80d922223f3221ecead134238da06cc07701f6104c228831f0576009480e8fcf279a256c8f8851d01b1036e06d843d09ab12d4917443d89aa03ec93d843c89ab009406d84d5070a147c23844d580ee02c406d80fb057610f47e3901d08e2113c22884551ffa088c262c8c112b510f6422807681b710f426a80fb00ee0ad401284c50e2e0a043058fb101b5135603b843d070a12dc262ca0308e110f607d807701622f54209c31712b503ee15d802501f6104c0e581c300fa19ba07dc4130576009421e92ff098a4e7c29d80fa898b009415d8077082610f4917866f2566211221ecb630cdd104e15d8670881f1b5406990e91f1202e431284f280ef0a0403b4371807a10f218bd1e91d2e335c503428d8ee22f2c09141ad9a8a191206cc51312e102860e1807d8bbe454a03bc02501b21c7c05080770b064e7c34088c31eb6391435a86ad0d664bfc307838101a602e450f800323fa1e7203bc0a100ee036415d82b5004a06b428f92ff245e184489d860d0e2e1a0c35b86af0bc20a342e290f525d2345c34992d500fa081452490230f5233cc4858d2d1a0e38d2146c71f065a416c40b80250b8213ca0d6c0d9056a0094207802501b2028403b82b510e61c7c196905b26624bc4306860b1bf6104c9178c550e1e1224328837317e247cc3c281ad06e20aec81187a90e86264a0ddc3af051901de05082bb01b201dc33785df004a1b5428f92ff056a48bc30792b30e1e1ae46a2849100fa174438f832d153a28d487c407781b2009415a80a100ee4bfc15d866f0bbe48bc30792b310e61c5c03e840f108d01de01280772799028606c80a10ba2009406c80a10a3e4bfc27a82bb0ce24074143871f03763b2c15a832d12b6280418b8205041600cc83e8f9900dd0c5e17782f12315028606c82bb0ce24074143871f03763b2c0ec82b5004a131497f916b09aa0c5c87a8ff509ee0284248859b09d6222a27bc95b040a082c0818a0089ab160c80e86710e3e0cb42ea905b0b461684236843b12b62ed48f8820b020513160ec8025086a4f320ddc02501b206ec28f82bb0ce2407438f85d1088f0e14196905b0787258c1ca41bb8576036438f82b5004a0f0c0dd840f831e43d4205c55925de11d20ddc385203a19c4196905b12c606ec66e80f51af10f0e15d8671203a036438f82b5004a4b7c32893cd26963f3419f904b0ab20dc646c91f112b603d4944435184160f3c6314103937e040a146c267011d040e28989d281b30aec012847101b2230c29d850b25fe0cf407dc681058e0dc41c0801b01724cc46ef8aa281b71adc35785e12662475498d40d985760ad406d83230ce2407406c853b0a1647c46058fcc81b30aec06d832306321c3423882b5004a122406480d127760364397901d0ce2256c07d842718163bb470d80e71de613c207dc2cf112203ec8f840d9804a122406d871509721c3406480d127760c643898471056a302c08180d91716096c0f5924303d2069c04684d500322fa46f540d9856a0aec06d895b004a1c5438680c901a24eec80e867106460c6438984710976302c07380d9014a01bc23c81a708a207bc66a80a508f2115480e867106a233cc4918d83051a387a1a8cbbf1329036621f844f0ede11e4042869901b20e52081cc0b004a122425c84f50576407416781231e0211e4052843f04760ffc486810310c633cc4c4898f0ae20b7476941038d761b94415898b250a219206dc0db0076040c547424f802e0e2a081c47101b60aec338901d050e1d3a06dc8c50576036c29d850b065a416c338901d23e1036e46284710b0e0344064802509120aec196905b0ce2407414387fb1fc63c0c0d680db049e4fa493a8102849f3ed400c81b50d5e10ec40b820b2836212c48293591215040e2448f7909ea10ec1a840db857619c40128489203a0a1c06880c91fc606b44ad905b05de1a4c06d8f01020600641d9842b14822f84460410389123de49f48201081e2d2426988c081b712247bc84bb060a) (q (ReplayFast.packedGroup 6 0x21ea012cd7d004901de7e5823280cb20e4277402580ca01f403b924f1e5a00940c685850e3e40ec5b082f505e60334387904f231609f2066d03b249e421c11680cc804b01dc927802500fa0194067812901b60ae40c787050e1a1b64796819b038e197c8c9899d055a01e417a82f320a22ccc20b419b8cd6066c0df822b23b20eb40dc8fd106823f620dcc7110d661c1c1ae919e83371c148c98a61083601e20c7c70d143604fc552418189a20ac2094c0771e5a009436c807d00ca033c9278181038e1f440c39163107219ac15c8128830301f403b80c5004a493ca1280771e5a009436c807d00ca033c062924f142e042435b82b123a63da428593b082531a4c285853b0ce22ad4421407780fa01940128077031a292c81d812904e201e2094c07d00ee019481d9087019a08b414140cda82640ea03bc065050601dc0e3818080ef0094032807d00ee033c06d812905061c340c08187019a19ac38286b30d5a1ad41d690f9225640140ec418180ca01f403b870d0e0e22e409f81b91435036e29d80da80ef019403b8f3f00ee01f40c7871d0301063e03e8065019e0eaa0c3c283030706fc8f74181993e11c203bc07700fa060438e8fff08e1060603e806500ee40d4212807d00ca01dc81a80251dc2033c33780170daa510203bc07d00d201f403280cf037200940c08129099643242ac845100ed06060dc807d00ca19c438e8aa50652060c0c489a682531b44624407d80ca009403e8c3902520a0c0c3806502520a0c01c87050e0e01f438f8025187221f4903828f14360b9405081c3232613dc0c08f3100f1060682e86ad0d6a1c7c2d983090302066c3954181860a0a4c1958149012a04b45ec818107ce1dd4225913e830f071c050412980fa1c7c0328025031e493c7968129065e061c36c8ecb038e09bc95889c9092a1cac117931684df2a7c9e6418780fa1c7c0328129065200940c786d91e5a493c0c382b1035209bc8fb85df253e3e22137c18f249e009436c806500fa061c18982b0830f009492786d91e5a272424493cd1bca3c842ff81cc825300940c786d9249e01f438f806502520c6c0c3826f17fa4f3476581c7153d04a60c7807d0e3e0194012832b05ea04a4137c6d91e5a493c7c489c905622fec2ef9309255e168413741298b024f3409484350e31063e03e871f00ca009461c84eb031e3b2c0e38671203a0c0c19790f508520e02181c07d09d6063c38f81c51d96087c1168b911dea01f438f80650656034c05d82d10605063e032807d06de1c7c19790f5031e0094262939f14aa102a27bca6b2799131695784298a3e514c777436f9d6e464c03e871f00ca009419590f5015a061c92f88491c460dbc957851f1ddd103e338901d07030e149b6436fa73e2112094c51f0b02053203ec065010201f2050c671025101f6032807d0142009477086d118920a0c2fd86b88143019403e802501421b4462840a180ca009403e86d118921c742ad80a105064bfc0e2840f19ea231455240a18da2312432f871d0ab64aba03ec0a1249e0e040df80250db23cb4032836f21d201f44e4931680fb1b64117807c86df02849278381038e407433881bf08e21a140128de515b2500c1b78693222a2b2c7b284c4870300940508f2d249e019436c8381255e27242148f88870312240648a16863f4e3480d88a081430e04238806501421dbc2288eed13e611e43898715014a10fa050c025063e0194275803901420eae33883aa89d7019414144478c0a19b2214c53b26610e0618f83810cde11c40328429082202e429d88c50eed10a618f83810cde01941d5d01d0a76142c73c4381804a0c7c032828300724bfc36a90e90a764c6a18fc47100ca009418f82fd0cde0a0c1b7c02505fa1dbc0648411102e161c1b78a61075626940338fc6863f11c418f866f01921044032831f12b6407406488c51816039c1c084b50eed0e06462866f1562332a18fc02505fb500c94f422f9f1227244e341d99f9a13ca03ec53b27d901de87a91ea80cb009415a807700ca01f40ec818d045e09a418a800304e31c1479887110d5a1ad42e08fbd09e622440a24269831a0a4c0a4870717360b9c51a804a829305240a5828b1f520a42117c7110e0a1ab438686b50baa03ec23684650b460bf4001833b176a19dc17241d980ca01dc15d941f01b504a680e828681b7033c285833c80fb019438286ad0e0e1ad415a802501b627da032c077004a01f4032871f03b23b2c1179193031a02c421484eb04ee222c4308c19011249dc094422f804a01dc03e806503b22e6c38f93ad273e3b2c062822f031a1704508843b085646141778129183108be38f818d0b16175421d846d08ca166c4308c190fe204a2032c06500fa009415d80771ffe0c8c1178381064203141408411272601a43378b530b1610dc6058de0845f0a04163406580fa01dc0328321193e06e68c98fce80cb0aec032872f00ca0aec03e8077203a19c415a8025019e142c7288671203a33a4067812b05024be46fe91890daa07a470e84370f8234ba032c2bb00fa01dc80e8671056a0c14067853b0a1639441408671203a33a40958dfd0372256c71b831704b6114470e84790f8201946974223818a032c0d7cb4b0d7101f6012807700fa11c418f9087062a032c117884504e2088c166858508ea113c93e89f91de1) (ReplayFast.packedGroup 6 0x22c2139c00304e648521d0c48904fe0dec907838306e6230c927944d00fe0e8428f9227067a22c21d0d14f10250c7e4a4886512b625a428e90b88593116485f944d059242ec28e88b2859322b4a2691ec84ff09fc4868865124a25cc16e86c724b909fe14186dd00fe19d406480d1004a2d2c1bd89c30c1e1c5c94c86db281e25fc48688650592142416e864e84c3145483541d1a16e286201bc037109e26444328969124a15dc36386572175073e29281d0806f00dc0e78115004a4bfc3509291109e25cc28a8c30839f00dc2448115004a03241bd852101a22d2c1d041298dbe20ac3ec906b1192311c5674037806e265a03ed0b51e123fcc8528085184900de0e780c9132e00dc03e80d30cea009440c937f25222a8435d8f5d105604a42cb40b78942294a01bc99700fa098405b80370d8219d413f914f27e618b418f8f5c84ff1c7c46d40378d96198401b82fb057a09d413f937b146e38e2365d13b06e6116213fc64b0cc200dc4328949124a471449a4261932e098413f462390ca25fc49a82c90a124b6213fc84f04fd0c7e41581298e12228c094427f84fe0b26432856b130509fe9bf90bb234e195c44f426180fa19d401289c3050501f636d807d016e073c18f912104fd073e9bf807f252223a205bc70510f901f613081cf229e19cc05b807d109a0b2205bc0b711be1f9a130c1cf0db6188c0688675169600941bd860f0e1e1c4c35c82611d763ce410192131f6a22ba0e7c075039e03ac36586690ce622e4339937f11791b2e33a81cf01a222dc2c086690ce60a1c3438b3a839f073c311c87b0591073e33a80eb004a266403a80d128d614ac2ad88b7232e073c823884f113a1b2c4638cf311161774311876d103a3dba44ed37f21764e5c44e499993324bfc10249998cea00940f7946b109e0b249bf90bb0dc220ac40891a912c90d3606281bf23de1cc41a691468a93020c2a4498d931a47b23dac783107918963128fae81471a0c97f87b5014625e68fe8253256d1ed697f8b0312f24b9c8fe87b4931b4e8c57b49898d02177c54c860e92f308d41198683006629da45bc8b71af9248e34089230c15237e46f8de8928350f440144ed9d864334276493390c6259c02c890a92630b6c88f492f932619544ac492d95ba100c58e4923a0ee19ba471d3bd184d20f6790883c91c3146c8f648cf91c223fa42dc943127225045b5893a85af238c46786e523da20ac16b87d910ae3ecc42d48e3925e24b4372882b0fb23ecc49548d78d16100c85648cd93320b5451f48cb9faa19bc87948c79196238c2b488c6919715dc2b58ad4890b235c4658485119924663308e16922b1dfc5bf41ffa5fe07fa05bcde9016d19e62ef940e820b0414242867890473dbc498427f8d96264c491893312fa25c42ee827f08fe1afc41148efa0860a0a46bc48108fe235a366c283037e4fa2365c6cb14461b2451946cb8d961b3458848bd917a23a642790ba91c30b5491548df8a3614244ec48db8d0e32ca130d04703d6098445748d99b2e35340788ca29173010c4b3890b19fa218a45bc46f0091222e18f888a85930c7c485898110c615ac4c0886312fa248c49982c912cd22be545832c90f722f4510807f0fce2d6455b8a4e90db238443647e7944201fc32787e710f522ae2348ee290e721cc45782d714892286789843e911f15ac7a945939ce24ddc734440b8816164a445ca5f11de2c445908a3315c20b244f6487d88b23c4c6a94877a5fe1dd243ac80d062d21ce16d82d3114121c600d90e9017213b206cc78d20de0362430cdd519d603c46c048478f0640023c6cd4301161e32422c03301a5210e06888b727d120fe2eb8b4c90271aec5a286c322aa2a4455e913316511f3e3e782ce8fc30324068801b0f06194a3e9c3450bd11e160bf87848f8303048f6432f8d4a0cba317c8ab0aea18ba3c9c7930aea15ac4e745058a0a47b23cfc6c720d51e4e438856710e91e160bb88768c5b18b48d3477d8cba06cc3ba44e58ede2d248f984e510251dd679b81230ebb022410092a88e9f0d8486f92d08e8722445c0816b059d1cfe7ae94490dc11b9e16c86e68e5715cc601470ba1823b7a33bcb4328c5196e27a821c8ca3194407b80f318f5194664680f51a7918be2b388e48c5b2b3432b884c8bfb12d454a45f3878a3bb475545ed8f960c5a2eccd450a6d13de7fe85c10856101a218c4311f1a086460f44cb89ee132a2e2ccd50b8a333c1e38e828b8b0f341df8cd08ab703441b743038b8a156c18145c59d06333c1e28e848b4303642ea459587561744633455b87960ef46684559991236941e08da286bb322c1ae8dae8a33371c6e683c1193513fe0468bd9225913de16a82d9148913ae04690ec899726ac16989ba85c7296c54682e3145d13162f28e888853004c00c90c3082d066e0cd8b28884b17642f9441ba50e08d2205c40b15fa0d641af8adc88170d6c1af8ac4875b1c5437f43aba8ca39721c0c5ed13450dbe75d8c4486bb0f046d8432f8d7a4402193c8910f260b3a181ccd307823a3217ac9d105ba4d4a178d275003509f66798e7e84e3438458f420f99f6357c1078d5884df5064193420d89fe151a0ecd30922a506e608982f1059d066e59185911625063e5958b250b222c52094c87f13d64d744d640db89da0f9427940cda35a1b8203ec595041a)))) (q (q (ReplayFast.packedGroup 6 0x2c8a0c6c07d00be487c4b9851500be01f479f807f0dba487c92285df252225cc44685e3286a1a0c80386110c8e1abc35b87f9031a49b40ce82b301aa342a0ced26d05c20a644bf80db0b1e16ec4758d1b1519063602f868300fa487c92285df12e601fc36e86e510561f647d99291111a178ca1a80a3200e184432386af031a2a5c05d8033160608e4129827b17c2020c1598123058603a20c6c2d103de25fc1618b411645028e02f807d243e25cc28a805f00fa487c92285df0dba1acc35785e30bc2063479f8683245200cc54b80a3273e1adc308807f05ae4cf419081a7249e25cc36e91ad0e7e20ac3ec93390f46191c103808d03720f941dc88710b1e06720dcc6dd0c8e0fd498d897e833b219423d898a831b1a0c8039435033a028c0c682b30172034c0198b0312f208e20cec9f521b62e2a03ec05f0d0601fc1a9807d004a493c7ea891906fa0ddc20d81ef252209a48d686df10561f64253897280fb1b741a9805f00fe00ec03e8707050650b40dc916b01a62a5c0ce80bd05a2177c0f781f106ee088c27a92271881088e372882b0fb225cc25387370aea4ce4317847f1c4623720f8c5df0bae4a4413486e510561f6440884a7211619ea0dcc8cb14d612c458c419d8e0e00ec54b920b153101f636e805f00761a0c03e86b30d5e177c5a585e3119602e405d8115200e028c159818d8f8e47f43f981a680fb1b7402f8dfb00fa19846be818d11860dcc2588459022a45b48dd800300f21f1c9738de6831b35f4a1a92ff245e1b5c4c490d516ee000c8fe8079034d01f602f8dfb0dba00ec1a9807f124619bc46583f107b650d497f80d301724e0485f86e110561f64550818c80bf09fc06786dd00fe017c14183d300fa18343078681033a198401286751e9a009437288310e6a20ac3ec81b915ca07c20dcca7b1d7227520cec27f00be0f4c03e80690dba0e0c0ce81b91d8a11bc23382ef24ee2e6a0cec07f04fe033c02f83d30dba01f43078681033a19d414182c907a6032c38380cf15420c7c672419d850606744b986dd056a46b436f882b0fb23ecc0348707044613e44c143a187ea45ca0cec2830dba19d437288310e6a067437288310e6a20ac3ec81f10ae60e820f8c70709f61b640f843a18a0a272a0f8c70709f6492414d8fba80fb09fc02f83d30e0e033c03e83a103e21b5c3c191ef1e9a198421743a180be09fc03e83d3018a0e843308c5903e210be3eb81e109fe4f7a1d0c6dd04fe017c03e83530e0e033c03f80250cea12848dd407d84fe033c841807c863f06d40f78269977e26da0f8c27f018a50b401281b918b201a4762846f08ce07f49eb407d86a609fc02f828307a61c1c36e807f124601f492786e510561f640f884a71f66128c2b9847d08fe36349108fbb159107c613f807f0dca20c439a80cf033b28f453d407d8dba09fc02f83d312460d4c38380cf00fe46b4a1683270dbe009441587d900d24c9484392690c0201f425384a308fa2a6c807407d8d26422c75a8d830a4a245a02fc27f019e01fc03e85df04d21b5c02f913b0c1e198438786811e9a1b9441587d903e225ca02fc27f019e017c0ce83771e99067602f827f04d20314065807d0dae493c2ef80cf074235f46898aef240609ca02fc35304fe09a4062807d249e09d406580cf00fe17ac18f847d23761c3c38293551afa09cc17382c1240210bc901841d051e067402f426980fa09a489d81150cc20092134c07d04fe033c03f942d004a031413483a187422a82134d17110320d4c13443a18cc24a5a134c6e510561f644b98fb30946129c4c1847f0ae62d4c4af407d8dba09fc067807f00fa493c1d0908304d10e861e9892284d309a41d085730dca272c41887350a0b29c48e78ae287431b94418873523da3dbc4d4407d84fe033c36e83d31246420c8d6807f00fa09fc08a86df10561f64307870f004a033c4b98fb3130618b428283a08c5b46b436f88310e6a2a0c411898d05aa3dbc48445058e2e1c4c1f9c5250f4d0e8636e82238db607c657284fa80fb09fc067908304fe01f406580c5249e2d2c0f8837704461c3c382860b22da0fcc13942698dca20c439a882b102228f44d8422383e20ddc1a9827f00fa033c03f86e510561f6406280cb074206341618b4b0dca20ac3ec8879094236320f8c27f019e07c20c6c973094e128c2b9847f12bd01f613f80cf210609fca1680cf00fe00941b69035235a1b7c41587d9018a0ddc1be835307421c7c992807d24d220240c682692162000a0c6c18d004a0db41bb837d06a61b74843860123e22e8436d8223094311f418f43a19506129c4b788cf12550c7e39b8972859330048eb427f859209fc927944d12e62524432851516ad07c64b9890d126a256c0f88994859309fc461924f00fe0a0c16489c3063d0b2613f924f059203440648b4b22d201fc85f86e1106a1d544288948859309fc927944d118601fc16483a10dae177c89d860f281e198438787130e2e379491680d9233214121d0c27f249e0b24461944d00fe0e849e6914f21761b0c4ca43a184fe493c16480d10192230c36e944d00fe42fc5a583832176453c8188622870719bc30642c984fe0dec90783731186493c16486d70bbe19e413a8419242a344a164c27f06f6483c1b988c3249e01fc16486d909120e8427a9227070647d413943838706) (q (ReplayFast.packedGroup 6 0x28642348a470fb504be24f807305ea1a1401286bd0dc220ac418882910661e6440887e30e9a2f3c6138353036e00a423d85870fca4fcc1b28a73217604bc38382830eca1974407865304b648d4344868b1552073a097ca730fd205d4819846f025e494452c447b8dc220ac3cc8c27036e204403982f50fb2127c23d848313064d5c4b9448395f61b8c58d447b823a15f4382868525fe434c03582830932203c70d81a707fe44d2237c91b11250d5e234802485eb127c252802500e61af4370882b10ca0bd43f2846f250a262a17ac6e1105620445e785db1d9a00a443286dd09461c24971884f121e0bd416e83570ed627a443b847d090615f4006897508f512963638924894742ec99c88d527862bea24fc02508d201ca1b2c6850b0e127401283bb083a14f4382836503de0a0c4078234823b0094231846b0fe2047493f442586a61092039c5eb27de01ca0e8ca8d05b623aa039c1d100ae06dc03985db093d01ce0398a2e893f146c2d241d192d2074408a428d91aa0b6c53d41d1a7de07443638057036e127a0e8c02500ae06dc5e281f3051a06fc0e2836f03a1128600b8bae851b1a1c46693cb0519127e2ed8ecc80af017c4c88057006e50aa051c0a321a511669e6883f1bc910be1b084a483af1aec2cb87b280af015c4b441358eaa3faa02bc49f229e1164250849f018207cc217835b06a600dc060926d032a0a1402f86bb094642ec2da91ed0d821b0c3a884f527e62dfc24484b9026a1c4402b84211bca0a0c96a8dcf257a324c0eb8d9b1eea0a7431380650bd1128e47088ea893f116425084a30aee15a4472848b093e0d4c1ad8c331175128e060842f06a60d6c9e684a3094e442485d81ef16ca4d02251d3cd0d76128c85d84a70d4e1b149a0901114ad13ee88c90ba894f122c619895a89472cfc46e44a188b20304948842f06c225ca24fc0c1110a2f3c36288dc88b300dca16442f8d7617bc3528c10882b22a42b9857510dd0fce1e08620842315ec10843a7802e38aa1bcc5e726510d8e0e38ebc866f4b4c5c343158e0a3cc47ec800308ba40dc386871102de16c4269870704ae0bfc18a83a6865f0dfc69842df85b62d1a130c661148507c6009837882ab05549a641299d324132039c5db22b100de02f93ef00e600dc067842e806f01cc012924f0d76453c09484a30dc220ac01b81f11192494452641f1806e01cc094924f004a128c37088330e9a20ac8a786bb02ea146c8df817910c905d6475925114b500de4b48073006e146c4c5403780e604a4927802509461b84419874d006e0afc4188735229e0824182898b0d3e1a8c2dc91bf089a05d40bc91a705be0274801412980e6453c012924f006e082402f8261093e116415f81ef065e284c56d8ac70a2a23243638edb08f64f5409486e32132176c5df88011056163c19b8483082a0d8c5718811001a0ffc5c241cf833607c2039c96900be4fbc0e780cf00e60cbe85b897280e7009402f93ef039e161492780cf0e3e28c456f93ff15fe1b1c2b98c6b00e62c3c27c83f2839f0094927803704c2073c88e832f20621284251d1ad141e4dfa250cbcf06a64f3431141cf84c21c7c012924f2522073c4b9445985060b3418a8458839f073c35286a70d8e1d3c50941cf8dc220ac3ec85110f460d8456781cf0dc62b5a24fc9732522127c50988c9149a1b1c28a92d8893f4a441b09083213111661198b0105a10cbe01280d10506156c00c876503f64a3418a823283e70cbc85d40598ae60d8424f906a806f493c01b865704c100de0f9803708b200940678a0f26fe4fcc36f882b08de262c4bf80591426443c4644059a29e21943b082dd00b205e409a446f93d2267c43f910f13bd116601b842f84c225cc4c58b6b12d1098602f8990806f017c36e82610b0200da130c05f12e626444b489250a2a1e7a0f9c1f304c2033c8a7898b121a25a4432817905ba20da130c1f30b02017c36e8037819e00dc34392f683e7017c0f991ad00be26444b9826112d1105658f936315ad0fc60438ba526c10fb6071931687070e6469540a38066028a193c57b023e0842190c50927e90c7e0468f7c8633078415942ef8db21f3a16bcd5316fe0d0422c42cb8dae3ed47a2820504063b449e4808d22c24054271936084ff4804001416d82da405a134c56f16f5088e0e490f681b7198489d40a9815208ea03ed2a314720e6492b405f80be01f475e83d3248a036c1f6802481b701f406d80cf2105067636c86b909de0a6400140db80be50b403e83d3248a033c03f80db27264e9c0c6c2531005036e1a989730dca20ac3ec84a70e6e403c2b9847f1a222b3a051c41b25ce0214103407d80be01f490f89730a2a017c03e921f248a177c0c6924f12e6178405183270dba46b434186110c8e3cfc35786b30d6e01fc36f882b0fb23ecc0ce93cb04464cf499c888d0632036a111c6dd00be1a0c0c6807d248a177c051921f249e25cc79f91ad00fe1b7c41587d91f6606749e585e1064e184432386af0d661adc94887a301b60c5411d823525ce07bc1658087082a10142c78b4103e323c423d8b2881b71a0c16782cd251a07bc0198b03101e153c06d8b41162506e69e382ce831b017c03e921f12e6145402f807d243e49142ef8973031a1b7405186830c22191c03f86e510561f647d984690e424cf40cec65d0f42) (ReplayFast.packedGroup 6 0x14cc972866b1ffa17442e084f5004a09d45968ced26de0e544b18bf90876120c105851704020974251c5c511b2128c1c045178a2e250a251cd61061603c465f43978d7a1afc4b643819b56372c6ce83971a05041617d85a9032a28ac51c81051be23a1c1c08e948857009415e837f0a5a065437886f709ea01d46be84b325ca1c64349895b08e2302c215944523822d24936944d14e6264425191cb0a31154e48e80df12ed104e0128875076b0bec51c8e931d0a37bc5ff8cd286ff01d46be82810cd6009415e83b516fe0dfc35892e51e860c5c0ca8a2b0b5249b408243b59afa19ac8b583b508250dfe5c788ec820b370c6ca8c9717fe375a03ac075004a0af4082837f0dee1bc47ff83d31a25126e78d90c886ff04140678075004a0af4140803b018a126c1b191db16aa1c4c38b918909aa3b543c4837e89ab01a498c875d1e6e04dca00449b80761bbc37a8fff1049041603a8025057a041437b83d5896a13543b5853286ff09d45778205112d041603a8025057a0a0401d837f0d060f5497f8a9701a602f40828b750e361bac555904b1816200c03b8301256e518a082c03b02090f5687984b70dea3e7a1bfc07524ca0a04349920f06a6009415e827520960dfc38d86f5032a2a042388c0b002a032405d86790fea3cdc4308869040a342438f437f86fe48bc3408f5886ff009413a8693241e0d4c1bf84b1096e11c438c878d01b24c44405926b01fa0f5421c88610267141c42c895f0266240221cc8b50a0e47c434e8c1e87ab271442981331295041637785f91f1101d601282bd050249946be876100ea033c7ff80c507aa032c1e9864b0dde1be4976860f0d724b9413a871724fa2de4082843928ce0bec1818d3b24ae4a9495183990a2634ac6fc82191c9510e693e8471093618746a185d5011a13ac09b879e820b04140b98750820b09d43aa4075850235f401282bd08721be437886110c1a31cc97287170d061adc2eb85e10bc601d413a93732226101c3be820505f604142e28d3b24ae19541054105a04e041221cc025057a0a043b08d7d24ca154c9c486ef101a11c460588c30d024bfc38c84390afa048c5c0864f04ea1e8c2fb47618e261bd430845f7a712192c01287608aa749941408025057a1c6c9c486ef0ed6154c88e8683160606360c682388aa71c6c9c4876b24fa00943b692ff25ca35f413a80750ec61e8c2bc8ee70f1a17dc22986b908ea154c0428a890f3f2e04100879e8f4745ac788887727921e8617d879f86064e5c69d47638e361dac34990270ec627123b5c6811d911d8e97f807524fa1dac2bc8ee70f1a17dc22986b908ea154c0428a89170208043b1476d8b02221c5bf80d88ed745ac788887727920bec3b1ca39185638b23b0d26d0ea11d566be89c508621d4407b80f318e231dc10c8c5e8ea3409c49b87b711f51d3e48880df12790416494894b129e214c08289508e7f254c489893712520c444a747379a4231a41e08d1e8e3f422c8a089e48e13115434c427d8d2616a40c7827c889338242248e0e87db00e40e183ed150d1b8e3348673050d1b7e5a790dd046d1b2e61f866b0df91a9e060937a8d4b197c37e46a384d6241a1c1c959132625f449988e707051a8636984a501921404141469f83f60de233dc52f1ed119e62be84272385193e34190d28c5b30048fb82cc860f0c1c19543ed8d6e1acc2f083ec8c57199415c43ed8db20fb400d46238d06178c0e0860e8c431b6491146018da61c6c37e45058da614121b2c365058117be23d890c8b7719cc334937b04ea16e216dc94705b6218a2dcc6930b7107c636b81f08b7333cc72a45b18d7a48f2183c3070651141638d9052894b1414252854f837e0a0a28bc93b06be24da282c4ff094d14068fc8f931f220abc04480e889ff0a0c06580c5021247e2253d2ff094b12948fb93e123f1129615782ad25924c9a251c6bd176d120e50088fa854f1344153446f802a003c8de940b0a6510fe7898418841b1acc03c8f31220a43e20b6c0bf02da08321b4c401201a10fa106c57b04190d5e5fa841a864b378c565420d89160832191cd1913150bd649d8fb3127d07c689880b923f1073e38293e280c31b5c95889c9017a44c415781e30c56189c35c870700c21d8a0c4cf93056104be0f091f882330bb415640fb822a016632b807301f600dc08c805909ea0a04525411980e60164067811880b301cc06780fb0dca20ac3ec897300b225a207dc6dd00e611bc1ab812f10561e6401280cf031203ec5754189804a0bd407dc1cf031203ec19293ab272503ee03686850b16327c76c933d171242a400181f101f601241fa8286839f0d5c036858b004a0514065889106461c340e7818706d20e8c8a3846b1f4a012427883f523690c8e342858b193e4cf45c484a520a23fe217ac357004a033c03686850412162c182812b0a6a120c1fc833d09461c641918821063a348c6638e3b05ea3972252cc9f1db241440018f8309e5128e19e81cf093f49943bb448398ae073c73c446f804a11a4237447b932a4bcc49a446f80e6033c097882b00e601a44b9898b121a24d42b6909c86cb2f74173412f8dca1b84363812e85eb090c63241cf8d0a162c4078281272505d628d851514a104be5178a470a2e140450487e5144901ce08a85eb27de01cc012812f0d4e1b1c9bf87e51112))) (q (ReplayFast.packedGroup 6 0x1c4c13a9107098608e2110c4db01d508163838b3883d301a410141bd99921514642418584e22c3a07ac0f301ea32620adc185077e0f34648414d85f6000a091c6d10e01041604b936482034e847df40638ca235c2028c025057a014436780630e0e1acc17d80030802040437c90a30c8a116c131868d0a85040601280630e0e0bec00183ff24ca35f4148828900020cf426092a280fb4fc418b4075920209ac49e4063804a0af4028807d00c61be4367807525f64fc408090a280eb4bec35c934322ed018e03e80cf1afa0a0401282bd00a21b3c03186fb0e261c6c7d887f525f24bec35c934322ee4c4c2f683b480c7009415e805100fa033c6be926505021b3c32f86f525f2041403a812304b618c40318471193e3b5c999837e80c71b3c6be80cf25f2096c01291af00c6327c21d825b26261e82091c075019e1b3c32f80cb018a009409187f508e2327c76b933325f60f44324843b1da234240ad4123819e1b3c97c8d7d004a46bc2c293f10246119421d8c9f037a135410287a082471b3c09140758cbe192c012807504b60534989873e829b033c8d78063193e271421d8ed51a11018e3438585046604fc03185a080eb033c36792f9004a05344aa807501ba1cfa0a6c0250b0a053464f89c508ca06f426a8a3916b624da0dec0190bce06d40f6907e829b033c0f44123a7e21b3c97d86b90c920fc475f410580fa009415e86f504ea0e0464f927880fb49941408025057a0144367807d0df21bdc08288d10bfa13d46be802525fe45ac299895b029a1f2c2e885c10b923ff47608123026613dc3ba862f037a0bec2e28a5d254a0d7c110894882471b3c97f916b0f963b04012927d223a1a1c0538233080e1c2c0918b8084430e540bb8184837b121442b914b10bd06166df83c7191d053601280d91ff9041614083d52275036613a88030162093a03ecd7d0502009415e80510d9e01f437d87130e2a1c6c7d880d928061f8435c940f003212c48bb825b0cba17b408240d98502014401282bd0d9e1bec3898fb10e3635f48b592f90bda1fd40ca8d7d24ca47c44aa926d1b2501f601282bd00a2499414086cf0dea01f406480d1180e1ae4a07818501b205346058ad2829b00946be86cf0192034460386b909624c349bc848d0f9611c421d94450f422b9c12d90fc81b3009415e80510502499432f86f500fa1b3c06480d1180e1ae4a0780c3030a4c3424684af029a036432e876504b607f4343918b0f9644ac87e40d98192034460386b9091a12bc258940f1afa00940de85d50f960364a22843b0c3a1e84044820281b31ae4257940f004a03620ded3b3100a0ec411080af258e080c3d0414d804a491c0a641859afa00940c28a2b0b5206f432e8ad304b6022c8958e9e837b065451c82fb0ca23a420c2d30d095e03446be802501b2511492384651bc627140c2865d04b607b474f418594720bec69386511a4e201410193be80fb009415e80510cbe35f4367916b25f201f40ca87f512b61f2c936818480fb009415e80510502499437a807d037a01f432f86cf25fe192c6be80250606160c099871904ea1d7421d918b100a3b542188a0086074be48b58d7d004a1f2c93e8b81017632843c6880b1daa06144b18310837b0a0497f8025057a014432f8d7d24ca1b3c0de813308da09d44e2875d1f46064476a8430829b05344028ef880fb197c36792f922d635f4012807d032a1fd439f87cb030a0bec181934502f20b8a1c0c08d222d01f632f86cf25f245ac97f8d7d004a256c03e85831e061c6413a82050f960dfe21d87a080fb4be48b58d7d004a0bec03e80d90f1a16741d8830310164a8c52e92a50a0e0d7c0c283119aee03c466d407da2d64bfc38b857900fa3c44792911d01461e8a0f4c6cf037b4be403a407d84ea1c5c0514051804a01446be870705f6000c1ff828900fa00020c2cdc11b920f0464a415b920a240447a88f9062223da053cf13222501d64a68913129e258c06f84fd1aed0146053807500a2009415e81bd019e4be41c286eb086a2e22028c0a700ea0a0401282bd0cd6033c6be815b00a249940c28875026617440f4424f811a4b1a028c7f50a6601420c2c15b165a35f4067866b004a0af493288750de214cc97291af0ba2061412d8ff1059a17149528a5d06be0e520c2cb2d019e14cc6be866b0ba21704676936f09ea009413a839512c62fe428b843b030a0bec2514185843a26420adcd7d02b6033c3358025057a49940c2824f0fea14cc20993d30d26409c2d48a2b1d65093e6be80cf026607a633583c2830b19ac09b8fbf030a1fd429983b4830b41b40c28693204e2e0451c82fb12c63a2a0adc02504ea49944e2866b122624dc4a78b2d04d62ba2053c28100ea256c05381e882671c6c76540fd801e093a053c025057a499454a85fd019212dc82580a701fa04cc5558471100610d411d41338cd6483c596871b288a0534349843923e217cc67740fd945219ac90785fd20962a5425884b700762cb413a80fd155611c460581eb0602107421391c123e22d249368c350246056c1c040fd8cd6483c59683530e362dc421a87c301b2480c65780fd026647c2053c19527663bd421a80a683d30a040f4420b859a095ca3141e980ea0dfc2158533004a0af437886f70cd649946be92ff03d2256c2e8820b1d960f0e59683c28417) (q (ReplayFast.packedGroup 6 0x3fc8644023803a001c6cc803f194a0024559815f1c1a02e487a81051b0a017483086d9006a343400f809317da171c2e98e0f1c46008c0958ef5020e0a0c3bc87fd1c0650945ef8bc91c26381c12284210e66382c704854b1ded041e2e685d30b8e4f34244843501fe350a082d3a1026e0bbc090405d800e366401f8ca500122acc87a80b902be0074083846700ba041409b82f7024104160828e03000e366401f8ca500122acc0af810708ce007402e8bb51c0208fc2e38e0f0b66418425d90f5006a34340498bed1b0a388c0aa8e0b1e2a22aa083c0071b3200fc65280091566057c87a80b90ef2001c6cc803f194a002400e8ab302be064c09b8d85028204ac0cc906121ea1b6401a8d0d003e024c5f682f3063a3f148e18e0b1dd6383c09484211c0e10d41c68607050504160038d990ffa01760038d99007e32940048ab30172057c2d34009806a343401f8ca5000e366400e85d100ba064c083815f1c1e353c08283bb07be0fac70484491c0e13240044105800e36642e888c500bb001c6cc85d1006a343401f8ca5003e024c00e8bed0256041424d847908e20234228844f08aa10742c58e091c16384c02e83390e8e40a495c8e11189a07a410d855e820b0fac70383df1c120ccc1fa8e11077604ac0038d990ba200d4686803f194a2ef401a8d0d007e329400f8093003a1ce439d8fe5208a0e7402e8e13083a115423b403f800e41a46cc4035800e366409f80071b3200740028ca5007e064c2e88ab325d211a401a403f800a32948258e07000e36645f6814702ba058c0b08d851c1e381441792e91c061074216809b0486382c19a84450a7e2eea01ac025021d008e0128190800f00740038ff31949001e0b9803f01ee4c5470680b9000e136c11080e903e2022c40a4007807e05cc07b8e0d073e383c98a844902a6052c00389c9096a381c627802302d638146c2814f01320b3c1418035218a44445e98d0d041209240968c0e806b008c0a780991c06090c01a400782d602242248e0f029e02e404c8bed02560a0c067810502ca134426e8303000d059607585350da60ab2082c12b1c0a05cc2d9858516c205148638e0306161eea003c03f189e381c7028d85089238245f684bb09a213740828d0d000e2fd495b414b82a600fc0b980f71c1a0e7c2248e0f029e4c5405c809917da130407486d9097613448e981651a1a00cc5a58e0917da0a0c7908f650f7e08ac3988e011c06381c627814b26c905965f680b901d2474c26886d91b0a383c04c801f025a36141418bed1e423d9c398834f1c0e10847054153807e05cc07b8e0d073e1124707814f262a02e404c801d02ca224405f85a7097606cc6868153025605e48668be10a7a3804175824b048e384a0d9cf07027633dc17b8f0125cd054e05f84d1112202e401f801f09761b647048bed05063c8401c94250e621efc7038c4f04123fa43ef414ba0521f7a082ce05003e00743ef87c520524114817805b0486082413b8e0280130ccc1cd87af0e822ef2003ce091c0209240a987c92156002400390290f2a418c1cd82090f12313a055c7670e7a2ef2023c3e509b2133c2a6401d815632940528d0d003e02bc6cc80b11c06020c5f680f7262a13047069327017212ec26d84d71c121124707814f003a011c39c873d1fca2eb408287df073638147008e0706620a9c0d980918076006a00ec0ab194a02bc6cc80f71c1a4c54041932709b6134405c84c1003a384c0438bed189e00ec3bc8b390f79011e0488046803b02ac057814b1c1a0074707839fa1de4c5200ec0af1b32053c0528d0d0156329422680b11c06052c706801d1c0e3c6439e8a271c220fd4041868920520e7c62780ab015e021c041931509b61f521cfd315264e12ec26d839f1c11052e05580af1b3203dc652401d815632940578d99098e02ac0578083003a4c9c98a401d815e366400e814f0296383c26b8d4e803b1354704844b0162380c12280ab014a34340578d990122020c5f68fdb0eb641143cd93150982007426884dd01c60c0c6ee44d5815602bc69a84d509b64c5226ac0ab194a02bc6cc84c781ee3832260cfcd262912f67cb8ba91f2512963498e8088730aec997802487df046c70c90c287cf188c90b866515dd07b6320864508be07b21e9c2b718464224040428f8dae430a112c6d3056e1b2c25240558d9e1bea020c6b30082071c6fd40418e221c1c10d841d04120f4c86084390382087c302822523fa2eac4d2804107fe0fbc00082e920ba0b9c14783e70896009c263805488731acc35686b50d0610e41bb87a5086e08ec213807887a71acc83a821b0d06071c11c8437174505260a48292843701b434181c716064e9c1e9860f04a60ddc0128802822f2f0c08b821a89470bb45cf84a30db20ad49278c0114da09ba251cb9f05da0ad460082ac890b0adc369802509064cbc33d84a489074c1c01244398c1e1c3c35c44319cbe396425e8e5c88430cd42108bbb0eb20172215c45320e5104e5a59294880314f42d4439f8fbe0e7c735861f1c0d0fc60968d2485df0bb4177811887ab1b3c8c043d18d9e1a921e1c1c700bd0ed615b8050861b0c3462d437f8d46250a18cc6b106310c4601282bc84db09047ef42198db20aca00ec09d043200740bb826c86071e0c7b34271833e186c842426389de13c42488f2a849f) (ReplayFast.packedGroup 6 0x155c4cd86710a6e31049f38bef0043017c085401f8012003c01880d125620c4485080111e6e00e402d86d7006600ec1058707004a46ec338901d149207bc1008be104be40549f3864309ce007c80e867126f625c44c7895906be392200fc0570afa101c1ff899112b6423c4b94009806235f4105802526ce007c0b58021050200243a18677022a20149bd8da1196e03c46ad400980624d9c00f816b01a600841408707004a2ce4337869309ca002400c8a610c5a44bc0b489651212045c4a240098062007c0b580d326ce0a14010828104160afc9f48edd0356378c00440218e0e009402d8b390ce9007e01893670e0e007c141831100b62c64886802080b702ac1414021803e0a0c188828500624d9c6be820b0e0e4fa49468a97052e488401091bb0ce2407453e805b04761c5c342925880b70c4414c8a971afa1eb402d806700ae259a033c15d00ce103417b405b97f20e5200fc20900624d9c29e8d7d04160afc14081c7037e19c480e8ccb1c7a026c05e8f65044e07e4692801f03a64fa400d8a97139202cc6c58d6d02a204443b4874900b6065c0c941d38ce200c43838025002e45ac6598721110a08bc0e781e70d2613940a5c169132902f61408e3d0e0e0afc16682d11c5202ec11f801b097a001c0d181f50f221c9c0ea861300fb1a2c252403180620a0403e81050ce101f6018831103a61b5c1408d7d04161c1c05e910d163246ec35c93e923de29f480e877d12b6197403e81f902961a14124823b00ce087c14b9430843f1b5c0dc82f7075e25aa0a5c70712c610fc02b87a91d3502f6018831103a61b5c14086b7017a40740a580c3091a12248bc40bd817a1adc383913b0822344a0a5c02512b602f435b80310622074c36b82811afa082c38392f9043e052c34f824912c610fc74d807d0f52458c8f7805680fb14dc03e42498d0a4e4c422823a8297052c9bd421f997e39241e583c11ca21764726414b843e14740a5882b0fb20bd413589031f6623fa10fd1cd126d074e0188281015735f41888285059200864ca8025041619bc055901d024a1a4c3458dff12b61b0c37088310e4a39546778e1f048200840e983f3185d049634985bb19e616e41048dff19de387c136900917c502ae33785eb00be2cc44ac8cf30d26195472a8dff19de387c12091d0806335f40128283007202ac092874300622a5c7df8263038e21da018c12501560a0c01881ab00721c1c9f4821f094208bc0e38774845f00943a18671203a35b408a8042843f0a0c01881ab004a049405581ef0eea04540e3898110c6263c67982db0ad62ab2092c0ab050600c40d58125139202e415193e8824b0a0c01881ab00721c1c092923922620bac67293e9043e0dcc25a83b712b5087e09291310cde0a0c01c803103561c1c91c8ce501561dd40e3901d12b620342c9412581560a0c01881ab007235f41058707004a18b430986d717a20abc9f4812500c208bc7c485df0c6a40743e88e811c7a332c6b68e691ce2164c6c5824501360ccc0a8902a81570a0c01881ab007235f438382bf0256033c06291ef043e0a8c12492eb027e0b3c175862d054a458c3988839188214dc1c38d891a46331c6b480ab17710bae1058707004a48e48988ce50cde310429b8e3b26d239e479f86a685470a0c0d5870704960a8c8b194250db219bc80e87311072164c349816912ad0a8ea0287ce84971c1c31682a30552458c4d74249850606ac01c8d7d0e0e09243169163155d092691c8ce5155d087e1418031035600e48f780cf1afa009484d80250e861c1c10f84a1155d087e33791b5204624ba018c283007235f41058707004a0b3495482d10cba33dc97580bb019e087c124824b0e86518c13282631dc24c7401842638ce240748da424b8506082c38382bf050a509400442498a6e4c9c3bb40098ce240740848e291c7a34943a98008843f0a0c10581c718b6103a105c02504ea092c141821f0492082a125c025062209261c091070162200c2619150848f0e0493c41978e0e009477a8721219211c476b81968487197c70b422b9ece2fdc11c4221856e1b4c907808125f107a66e58dc507823262017c665005d015632f805483674ed4931832c83331ac424785008327362c1f88db6832307f48a8416b802a517a0b4c61524950596208838a82c702fc982889a82bf2a4c595817b11e505765208e19093105562918122812f153c2ad405d814a017204ac095012e36aa0a9c07f179d053e83c806f21f60c920a5d3ef0dc9051e948862f268e166c5f3412d907213a2094c8ef000d045e13582d9060a08241418275036e304c08b410f912249cc3f68546820f00bc082c05f132d039e00a93ea80630454679937b1c7d00be29486d1020a00bc05c9252805f04148c886d10a5205f43898107005e3ebc13180310c1100be294812302fa1c4c083810f005e012404182b701cd043e308860b06fa2d2a083c1050a524644368817d0e261c3408383fd06fa0ddc229847704c631645a584e11e42182a083c1050a520ff41b6817d0e26435c76e860a820b14a4091828102fa1c4c1eb861081ff11843de405d88764b1c5bc403f82d216a201ac43308e616041c2402388a20f84793401d9e7e09da004c671203a3842003c01d000e366401f8ca500123834559815f20c243d436c805d004606647b4850b0912))))) (q (q (q (ReplayFast.packedGroup 6 0x76a0cec7050d661b642698f1d00060a5c81c8648820f021c36c8489096a13bc955833f08ba47cc1c480c70e0a0c548fd823504ba40dc0b7918a818f12246f28b39018e041a06ec0870db2122407180dd096a00ec05481630f060e2400d8bf5274e412c11c41638e0a06741a091b681bb021c0c9848901ba033c0b187070e0a1c4425c84db034e004474780a2834f1acc0548081050e0a7490e8ab482c7033c9e681930db212240b181a3288a009439041a384e6028a0b1c0cf0506038c36c8489053a3ee40dc82cf059a15ec5bf816317ea3c4c9f4419d81023ee400140dd8326191a043c08728463792043c6b30e22072494c921b010e1c4494c86b3039212ec06e8003052e0a640208285009e0a44a0682c500f2414497482e7051605247fd8241016a402c02584410f79037602087050d06071c9004087833a147c38892990d66072402087050e0e064c36c84890976184c0278081034610641a38b73082e00645b484f3011a021c22d8207053a416c10680dc83470204383828500060cec14c829700f60a4416282e704821cbc8288623051647f40ed81a305c9067638892990d66072402087050e0e122425c837322da000c0d3804d033a0a6414b83af25560c5481b816f1fda44748a1822303ee07048cb41a7800612240d3804d81023e3c02641a780061acc0ce82991f01064e0d385230db20f4c0c98c22834f12dc0d3427380220d5a0d3c52322f61c547b540a99f0e02a40264107834e038c36c827324a60f6c1939191092a0f7404f8333020e1b8c7a84327834e038c36c827324a60f7424a809f064e0cce1408332864f0c9c927926c8667020498b4327834e038c36c827324a60f6c1ee8495013e493c083819505263d42139c3eb034f003c00a81a704e617f4193832f85025142139c1a7074e1b64071925305024b6c19641a7802e09cc0648a7c81eb47c407a81a6865b125431080810c7909ce007804f092a038c36c82731f861884040931d257d09ce007804f092a038c00b80150db24fa479e827324a621c41d3845d2376150c0208315242909ce00b801527d23cf492782b7001e013c05d849501c61b643978e230012287c196804104e50cb63408ffc864f17fc67240e7a3a62d9a05ec3a9017a1984073811718b10c7636a8960841f19945ba41a7990203dc69f416ba5a21aa40b540978576025a038c4911d8501be03781a700e106ee3028bc881bb06ec3244097863a1c7437f86ad0e063014012930f0cca06dc06e820f14963b2c04b89912522417c403874512fe30744b9420fa61e03740df81b70e3a1c0c0128665063a30147b48991124a25fc4c5905f0ffe201c3f18745065a24547a4898281bb3da449283270e3a4c3c01c8703004a199480c8c0501ba2a948308ff5041d0cb64bf898b172a25ca107c90d12fe262c06f8503041d0376193871d261e1c0c0128665036e2c1418e9193065a4abc4c8905f0ffe1a6c5f580dd0bdd0cb638e802523261bfc19386b11ef62faa193c71d0e06009433286ff0d62292c4e092ae864310d4238431d960a2652188c133255d08fe7f890470651084635a8c7f171d054e9f9815315420c7402f8211019e0f0c0e18775109d054e27a8aa1063a017c188815300fe08fc1908b8f1f0a00e435b90bb26fe42fc4e1941103e10c7644f831186222a849f9821102a601fc27d832109ea142413080cf0eca40ca188c15300fe13ec453832115424fcc2c085eb05b20c44234868725ee033c42743118a122a12108caa1064213d45bf837b113e13d45bf8311042202ec1a9803b09161c1403f80fb1a662ce4355883121cd0c4655084f517060c820a9c153154108fe44f837b0641054e067850902a623742b58b0682a70c8428484f502a623742ba8aec82a71c142458b7f170608fc1a9836b06f6015c1938f670d82054c4c3430b94e601fc8e391ed05ba0c1647588dd0b222392181c0bb026e4ac217ac5230a5e0ed2177c2d326910bae47e826b12710b6e8e4890485af326c9ba8d4085931e144da886a854b0e144b18cc285471b3c7b9426d8cca0d8a131c2e7008209d2130c5810efe194a12fc57306c21442125c0c10dc108fe2458f7b05ad08be0df823a844b071c611421f8e0a3eb47fc420b8e3614b40fa8b8f0b023d0c37f83b51a2617e48f141f58d6212241da86fe83db25a42bb80cf10c9075615b86a082b7056c0f441d3804a18ac242419787da177c543419389123c843f040e7801e039a0c0c3bb165905ae2b9842e82bb15a421141178bce4f92086c151021904461dd859282172e9c197402d805a22da032c49300c9040e35a8e9e81b70eec08140bd84c2036a059c531004902ae37e82b7232a4644028409b8a4e4bc2033c2ad055e06a4125924c80c31b4c15b8f6b184613fc6be80cb0212020402dc1810f7d00c60308224803f174424d4009804a00c400480c501963eec17080670506016c33a801f0536301c325867107de017c4858b5b128d019e018800902363eec5b680cb018a033c383802505021dc40df93d3030e126415184bd05d5007e01880091f762db406580c5004a0a0c02d867505360a5c60381ec8013082c0128009001e034401c8033003e092458180572242102c80e82db1876263a00fc009001e00c406892b1062200e402d86d7006600441058f372142007c88184910aa2) (ReplayFast.packedGroup 6 0x68c3e58817004a11446be8001001e039480a81e10c6e18f48de8d1122a6137c15b80250196209c0b88009024d0176228808f01ca40540f0863722a6071401980b0805700940158274809706cc21e402b804a003c0d18451102e35f43e5800100ee00ac6c684e3202a078c13d402b804a036440b87cb08a2179c31b901501c6039400d84c3038a2294123400f804a01dc3f9807708a2009417b81a3102e35f43e580010096003c0378167005601ec02e80150bce3444902407b804a4b1c36f402b88a201dc0379337001e205c1bc802a80df068c03b804b08a2009417b881700de0a048f78379169e48642c58585158501be0d18281034601dc0258451004a0bdc40b8d7d0f96000403782fd00f501be03b8451004a0bdc0d1804b01620a6440b8d7d0f96000415b82fd25fe020a007c1a300ee012c228802505ee0a6440b8d7d0f96000415b8011001e032c03782fd00f6020c058d2c70475020e1708f47272e020c060890a81074e5c06d884b1216346c47c407b856e009427a8d45280e051c11988690f82265a037c2810345003e007801102ce47bc090405da2a6177c0e6404b88a2009417b8299102e35f43e58001056e012c02e8033050247bc8a9940700dd01762288817056e00443eb805d0725012e40b87cb17be18cc3148d4517aa4a5480e80f480030e442a1800123f601eca06829905ce0a44041828b02a22f6402540838e0e04e43c58149009501de6be8451014a02c403b8de723f501de40b87cb03460adc012808300ee038c80a80090f8d01de0d1828100ed06ce06088be80ef020c6be88170f96068c15b902d004a0bf400480b1014a021415b87c7202a20ec2718d8d004601dc55381a7112d020e05880af014a020c0428d7d102e1f2c0d182b7205a078431886370c7618f414b829d22a64a7c6888d4525fa0a0406584ed059e407c0ff81a71a1227c406080f4834f0d4406d41a38346205c3e58d7d01020cb40f0863700364a7c06592b0834740b440b87cb1afa0204196913109c63d9c14141a19f2a0a0a0cfc4930746429a0cec683008209fa0c9c4eb1081002e38e800b261d062638d852d03ea2e3a0bdc3d10e2648320bac2bb087204a203ec07d012e31243578c4b132a193432a899112b61a0c1f5860880fb05ec0ba8c4b00f905ee1fb809682eb05d438e8c4b057208fc62486d124b646d418d8f7f124105d638e8c4b05723124368892112f6037c0d98d6c82df089c80c404788a2011c51d40f382be06549bd82751b51026616b80f301ee320a04ac099012a340a0a6c6bd0b690276382811b16da032c06281fb0932027454d8f1518b9052e367907a816702cc04b412d8b52066c73e4125802e1b3496e40e781ce0a9c0c44119810e075205bc0b7024a219205bc0cf0296016410485eb249e0ad479681b7062640645cf80b7041204b484a81f113dd02de19182090bd603ec06086d90296493c15a81b70626046409682d502ea1b942d2882b0d521f6405b414b81f60824096944d0dba03ec09682d90e420b5406085eb10b64ccc493412d81820c8c4b9898b0a1a47b2092c12b00e604b416e81b7024a075c4c5924f129205ec7f5412d825601cc06082dd03e604962b8898a820f1ae43e984b881ff0bcc9ed40b58e0e0532054c3c512b5028e15e81951b6e057c03989a2813b386400d40878912021c05180a90fca148404e836b016a1c1420c8003013e1b647c98bcd0db203fa04fc6d9013e03fe071908902c502d605180870152027436c84891e4214843da809f01c61cc204ec5210db212249e68c6f16fe1c4401c8f21013a02d441e409d8a42122404f8ba91df5026604c809d197d02a606780a8818f3c4c1a7830d085102a605480a3010e064c36c8489004a03fc3da93cd018e065455a866d24da36da07fcab50cda4b6c14340c78502028a054c2fd065e028e06780a9249e14843f2848900ae03fc25c8c7506a60dac14180a3018e041a051c6d90e0e1c3c38280a3083645b40fb800305fe0a641ec410783261f9404386d91bca175c2f4869319e619a43398107058606540af8dda820f10fc46387651d5e21cc9e2892c81ff02a429087e5010e1b6424487170e2216042bd8de503461d9417e85e9016b0194774812c8153021c36c848901521c3c3428de5016a3dd407f85e90f064f3423840ff81521c3c17e40b581521a143878087091202d45d493f708e102d604380a903261a1405a40e18d26052a05acab50cce0a1406780251afa015c06c81248153034436c8489016a03840548f7527d102a607093e9015202d46f280e101bb179c40b40a981ba1b6415980b51bca48e407080a9020e4f340438193091213bca0d84b302de1c649cd93e90bce2fd411c926704ae03fc8b2819c81c302d46f280dd0152041c9e6808703261b642f2834b00ca506c25980e124720acc9cd80ff019e06769368195156a19b46ed8d971b8a36740f487731b95038605a8de50bca006480340b581ba02a408393cd050a122425d87070e220b041748291097200a40ce80190662434c848828b01c202d43ab855d033e068416290cf05c906763828489033a069c78e800308a640da0d3c29101021c1436c848909e63e841f18f3102b2000c025807905cd067614880810e0a1b6414284bb0c2606742798f3100060a5c82882c500f20a2c0cf82e70482)) (q (ReplayFast.packedGroup 6 0x4c36b80170bbe008415b8299053a1ec400c860523761e0c0048d1309622a6410d91ef05960de2010c5df0dae02048dd8783096240d454c401780261b5c9078011002e020401d80b925f212c459c4017802e0adc33840198d6631fc8928002802f004c00b8001022e1b5c90780a10031005e36b920f056e0884785808109562202009c0130cd6005c15b822102aa1a8200bc0130cd6483c0c082870022000400b82a9053a1e0c7388ccb193a012a00bc0130cd6004400080170532038200bc0110172004c3358181241e000400b8e7119961de41e280e5006a4da200bc011002619ac9078181050e009415082810f064be464e915b019e12c425b84350ff6412c390846508da041c1278bf5045e0942009c0110026005c0108281020900860128f3f04ea483c00080130102004400b800f1ce2332c71e83c526f639e402f80350bfe1b640734017856e180405c8a80802719bc3028c228023004c15b80110cde004400b8013056e000436b8021005640540f08627007900663c18018807b00ec3388a6b218606748d589e1108d00ae15b80250dae0a5c0048671063e177c5ec86488043009413a80010026005c0088021018a033c01d86d70c960adc907802500561e0c97c91bb00be002426591ef22c20c6434482e126f60c3c4a3402b8d6a1c1c1b2802b2029008601d86d7056e483c0128021007a2a5491780d300be177c8d5937b04c500f601d86d7019212c4102802b05660d9459c402b8dae0784767862724061e7435c4021804a09d200ac15f059202dc4d14011802e483c00080110dae045c00a82870f0600ec9f4938280334fa497c40158002004408b80170026005470b803b00322a5406484b12096435459c40198076385c08b86d7019e031497d87d1070a480c90e80031fae092200ac0c100221b5c00b8013056e483c012901d04ea4dec7d885df05ce1a046894011802212d4008801700260adc90780012312003c14382b70a6e1b6429d803b21d213cc2e192f90ed646e2008c01700260adc0008011053600548c48019188201ac907833d25f1006601d9380802b00647c580148033033c01d80c916960d14359802a802b033c825920f281e3b94a06928f0d710046000801700260adc14280210566086435686af0082005400c804d007a033c042808d002200aa020d20f0082310402e91ef068201ac55a8e1d1d263a9c6748d7f1bfa3ab4126804502ae3f7c2218fb680d7017c598869319e6195475a405d952a3cd49174041819e412c907802514d6210c55a805701ea02bc41393b3258e0e0a01ec019009a06d4067802b242e0024101402ba41e009455a915b086a209c07a402180260a7c01081e7003206c402684b1281e1ae4772800280433004009829f0076000400b82b7011a09540ee8c7f27021e0c8f793e9209629f462093510041005e1408013a41e020400986d72262078414192c10056005c07e81bb0bfe0f54300846e8057078436b920f01020004960801701fa06ec0cb8c410a6e50e473c4017a8520492009d20f0002009401582af16ce0aac3698283007a111c7c881a9010a023400981090022005c8f78805008100ae015805d0cdd00ae015805d8da60ac47c98c22805700ac141404b878a39e2015c0091f260ac436c920f000200943e3831f002600ac0e18011002e47bc3c780418eee00d625a85368057009455a8371236a033c3c74013a41e020479f92c7156a00d438c8e7119960f1473c85cf0a7100462088474801f03043484001801e00440158041067e004c9078001205a00ec5334041867e1f2c009833f205a0094020808d063e0ebc9534041867e004c9078001237a0ecc2ef804a800340b40128081043e0acc18f80008057003c02080b900550106007801101c60cfc0484011801e0cfc06e8015241e0cfc81680110056138c26d81630d7100ae95d808b01d1004600a8011067e00ac25a8aef07163b7414182b70a6e34446a28f31000601e4173804117ba0b02015c013067e017401580cf004a4ecc402819507660ec48cd821117e100ae00a8011067e40b4577838b1dba01ac124833f002a00441c58edd15de1a04026801325fe3fd40a08369102e0ebc1bc8fb5005501ae3fe80ad05664bfc0ee821b04ed0176008833f205a00945cb86b91a2612c497f838b00ba086c13a405d8eee0a04008833f205a2e5c35c84b10716017c15b8d13002a0094027824926f5013e63b8d388097032407e4013867e004c025809101763cda025c4510095013600a801102ca2bba025c707067e0ecc1d88b1903c2138c89882b70011004e19f8009056e08940c386cd1529003e0078019002e004c1a383490696012c001805c8097003c1a583490026005c00c804f0096013402ecce516722032025c34700320a6c41c870700f247f4140879c80570ecc8fd805c801f068c15b902d004a11443e588171afa01dc000800f00560174037804b03c6405427180e3163218e400d826708ea01ec0e2806b272101ee00493c880df136c6a2863720290176792863109c64052025c07708a211e403787cb279a068c40b8077004a11446be8001001e00ac02e82b7205a1c4c38b808f01ca168c956901525ea3c3c2ea83190c760764838818b059e07fc798807b0106012c543860c81070f3c1e48a1c80f710f41408033034d01be03b8451011e) (q (ReplayFast.packedGroup 6 0x11a44c5404993060c140c2819b0d7a012498185610e5246a2024c59112fd010e4c1804900860c140c2859124da1af44478a5680870bec0ca8043268a4a8c0bc85031ba1010e0ca804280930bec0ca803f85c600fa021d26d1b7900fe8338062807b005499687e508d216a200ac00f08d2265c07d80cf002a1f949bf803f159a21b401e8f41164d00fe23480150fca16a44cb80cf001e0dd48b886810cfa232c46186db09ea070c0e593e91d760c941a7912f06160fec1f186b8807b063c07d8184804f03442c393e90eca053a00ac00f002a45c404f8996802b2e0c1fa8015170614ac24585870fca118c216803f169100565c1852b09160dd4382800f0b0e1f9406780d101921b6c209867301460054342811d0e324a2c11582f0802b0dd406880c908261f942c38b83019e003c087852b0ce6005435d803d01f620ac4838985250a217a00ac693008633cc6c1400f86ea1f9420e846b08d2012403782750172003c3828b8309164cb41fb83df07ea033c06880c902da2ce40ca8fa3002a19cc2dd86931b96340c04a8dab1b8a34fc6ed802706fe01d4122844b016e3f22007c0cf017201243f2800f00f20752007c7e508d2012403780cf016202e400a819508d63fcc14980ab02a6003a058c5a9016102ae06480d109ea0fd42568b390b5219cc05585ba817302e4140837526be0fd463940b9a2e20dd42c387e502160fd425c819926bd01be024846308d60dd43f280d10192493c15a806f08260fd433e406f862603fc3bc911104dd0126234846b06ea161c3f280cf01a203247ea8049017a02e492782b5036e06fc03380810186194c1788b3907ea16a4339827d00de39f484a8184817b3f542978061023102e60ca8721288a49b414940b1831e03ca055c30b1bad029e35b8ce4814315f44c1409f81f62642048d1e118cd020e367871b015501ee32a895a80cf0ad425182ed0dae019a028c00100a101e615b80610a5e4aba03bd3ab00ad01be334812c80d706ac02b4061a1b2000202ec6fb0e061b441da405b8506500c97d803902de2ae2029c1530439013601280010229012e6068f9c808b15ac2cb40418f06228201ec01f019900ee00080130502017a015c01f1056008635d8596803f007c88c824a803f092c36189950076007c9e68c7d0912030437284f5000203240678b390fca027c02b401f8076021c06086e509ea00ac01e8021003d00f6060851b0dc900ae06086e504961b0c015403b8182420c372402b8a362ca2010c0bd0001007e5938017816e27a2009c2830bbe198400b86090e1e1b5c00f8021074a004a010c1e30cc24234812401f8cc2177c00b86090e1e0a0c36b91df0f620e9476e40199d8a01a200bc6d705064224040836d0bbe004e8d58edc80233fdc486400f861616a46e84009818a1402000c95b0002004400982b7002e007c01084f51afa0a047fe85cf0032003c015927d001219bc01280d90ba21704349803b132e015c06785370db2029c8c28ef10452230201dc68700be4dec2dc402b804a1dac76580090b761b9441588110bdd0066012801f0026008400b8ffd01b2173c14082b7002200ac21d876b1d96006400482cb203a2922018c6d7243a507431f402b8dae007c0098021002e3ff401280d90ba20a046be84f5056e0044000800900561ae4916847d0a6e460c68880310ce2017c34182cb26f62bc426583790ab247bc62188d302ee29e2018c01f0dae000400982b70502008400b8ffd001200ac90e94370c7d00ae01280d90bce17942ef86870ce21c2c8f7911d046500866be801300220adc00f8001062e008401882810c8e0094389871701b200ac65c40318022000418b801f00260adc01282810c8e1c4c38b80d913f600ae338805f1f3e4dea010c0110002004c15b8021062e009414080190c8e19c4123868300be4dec4fd8cba80430044000831700260adc1e083bd0502006401286470ce2091c341805f26f632f200fcd7d0e1e004c15b801100020c2417483bf07260a1a00bc0130502004400982b70b1a00040088013056e005c6be8671062d005e00982b70022000401285390a76033c0438195050235f400b815b08e200661638670802f057c02f8014802700440008025002e0e1c009801f06b9004e14180390022000400b83870102004c39b81430032008481f80cf0a66065c01a40218506005c040801100020e1c0098737005600e40a1801900da2aac010402b8072050c23880198b9e3ff41188bb08027006401d802b0022005c0008081070e00ec018805302e616140a285cf019e004c05f853700c204cc15240138022000400b8c39002500ee01880cf00a6006414180390022000400b8387010214cc36c8197006a00944018471228e061c22780c6806b1b64084805a80630064010c02524da00440008017010200ac0098021026600c2015d08d005500c60008011002e02041c385cf004a004c3698601041600c2015c01701020044000838705063ff430181110c02409400740218002004400b8020803300440008017070e0204042808d00322aac7fe92c708ea00440008017070e173c040876b00434abc2828012803302340428479011a02140088001002e0e1c0408ffd258e11d40088001002e0e1c2e780811ffe0184009c671203a004a00bd2db0505004e734936b1ce100460088001241e) (ReplayFast.packedGroup 6 0x2f4231846b137202fc0478bb504ae316a05fc113255234146dd40bd8002009439086d10dd21bac0758d7d09361dda031c04d00c601242928019142a01ca05ccdb101e2359a05bd10b016902c654484eb08f1026604c886081572484326891e814f0f044ad40a3878e256a04fc3cb12b502761e6895a812b144c4ad407f8732256a03cc65912b501de29e85ac80e7151c4c1406b8a82260a033c4051305018e2cd898280bf047c4c1405b8236260a02cc4971305015e2bf898280a715ec4c1404d8af2260a024c491130501160228894808f01e400040458d6a029a01ec5df00b500ee1ef8046806f0d0c01e403588a22052014c5af181216b2010c64d182d007e1ad895a802f056c4ad400d932e00a400b85b3001a01a403f86bb121a219494282dd278620ac363801f12490036010800d002e16cc02683c3019e003c03f884f229e2382006c00d132224d41e1885d002e16cc19189730a1a01fc8f64017802e04540108949078600d401d8994806b007c41887350182473c48640179316005c014c00d0786264200bc01700fe00344c8804d00be1e5c48689730a2a1b94415802910ca0b743bd40298502018a00bc04d002e003c29580370042070c1304017954201fc00b4021801a264200bc04d0dca20a43f1882b10221f640068991121a25fc4b9805f0d8a11fc6238865002e00ec01a847a802f25fc492926501be13342c783a1050235b2006c657008a003402c8072801b033c07d8017008a030400f882b0f32003401480530bb617c40db805700421f6428a8fb3130601245264053801a007c41587d90f3203040b580528053003400f882b0fb21e64060816b0052014e0068045002e007c41587d90f32030428a924f1e5a06dc0df8b99012a3ecc0298ae28053003400f882b008a1aec01482d315ca165a014c00d0182011485b8a708043007c41587d90f3203040b5400d808a2b1c0338021002e00344c191290091003601082bf003e20ac40887e90f32030400b820900d6176c6998403183600a41aa81ef001a0b44243917e80d7007c41587990182309a010c01f10561e64060806b00423aa453d406b80ce032c022801f105620443cc882d01821aec9188597130647946998c27083e06dc59e859f03de422c1bc81ce80cf03040228059803e20ac3cc807680a70a3c4c14005a14a001411d40458dba03ec060801f10561e6461381b7249e005c35d804d001e2044699835308d20c8c2cb85db0cfe1f64390933d130601149ab81d0808b03ec060801f10561e6461381b7249e204400b85db1a660d4c33f804d001e0a3201ad24f1e5a019a015ce2523b1005e00b8059003e20ac3cc80c10043309c0db924e8033101c4c14017803202dc0558019016e16cc00b401980321aec02680210b6603ec00f882b0b62272c00783230b2d008602686570022005c007874b2079005e00b8021019e007c41887351056195c0158a7b04be29c2015c65723ba097c4b9402180560bec8f082750dba0af40088e38802f005c0398019009a0084007852b00ae06dc01a801f10561e6406086bb0bea0d4c5bf8045130500d635d801900e6030400f882d10561e64010804d001e015c0db85f501622322015c0fb003e20ac00c86bb0b2e00ac0348323017203ec00f882b0f32030403b402b8e0e006435d802b006a13e44c1807f022a077c00f882b105a1e6422c809f2462257201ac053005701cc00f882b0f320304383803508b201ac4c18073003200ac04f80a30f2501ae01a88850043219400c8073003e20ac010857514f601cc14a801e806b00d4035809d0173003c026409d891601cc38385eb00ae06dc99086d7003e20ac3cc80c1009a26542128c3280d700d4026809d0cba003c03540b186a60d6c918895b2092260a01ac073015602c401a80a2816301cc0608019139a10548f640ab88d20132051c01f10621cd40608eb914f5027e2b3802a806b006424e8073003e20ac9489232803326f4a26870701f6032c06280350032006c051905b0536027c32d8064813f027c36e80ab0439028e06280cb013e03ec00c801b003e20ac3ec804d0dba3eec4c180a301563ecc53d82d913a902ae40d8b5881471c1c2f586dd0db2460c1d18783043a419c27a9394803301340c88019059e01a40898ec48033064402682f9003100d6065870701f6027c2f58283036e07340d49019212a3cec4ca813b03e200d413a80111c76388468a82150e95027e067944c813b156c02640958bae17c2037c35912b5018e2928a4a809315fc08d8b6d1f764f4c5ae81f9013a16740c5914d05ed010e2b68780807f02f4000403d896229f2013c02506063efa00ad0670755003e3f28375001e00549968d730a5e123404b80cf24ca11a40ca804305461c4c01382fb007e1f940078015066e4cb42978097019e00f423483751ae6123402182a30e26009c03792651306018c024406f85f606540c289a314ba36f2031c8831132037c61040498fca0dd400a932d0a5e033c23480430d7a260c2b28d73091a0a8c38980270b321cb402483050b220d9c0984049802a14bc04b8469265a260c2b286bd019e02542cc4043802a14bc04b803d08d2003c1ba87e524ca033c9968d73091a0cdc02180270cba1a1492381ef14e6012403786bd289a166403180958e9a49b42de406f832a268c1bf8da880c7)))) (q (q (ReplayFast.packedGroup 6 0x1c4c386871525622fec0d48f91011a00e47aa91ef008a08dc78a813b0051002600680010da6004c9b88337050600244e4401ba3c2003417080150e0e0b3c1668283002e02ec12d81ab0072006c01e87430a5214bc958830300b604ec09e8113009205bc82786e90de620e43988f13098a014c05583f72369014e00a8401009f009c4334049801a005c332804e807b0034141803905c20b340d582cf0176005c01e8c590cca2d2c8d28702807b003400b82e105060b340db81ef007a192c331804111c6264201ec00d05c20b3412d82cf024603bc01e8f7f124900f600682e1059e048c0778f0b059a096c00a80ab247e26443268b130a062ca200ac00d0e360a0c00a82e1009214c478286650dfe1ab401e82cf059a02ec0d5803906de006c0b791af22d500f601b8015007a4782024c015007a00dc00b91e0802b00f400a40418d16265201ec0b3001900560068037050630e400a926305f62a2400b87ab0a6204043bb4015802a00de006871b1ed614c40004015801a30e493280150a6235f42ca402792fe16444c540179afa009400080171f7e02bc9d04017802e003402483b500a6009c01e8707008200dc37e86af252a0174763831080bb009c012926c806f00340138025006d01060068053004e009403280378e3649b200bc00d0092014c0138041007a0094000801700ca109c219871b18162e048e080bb0822155401b8018809300340298027008200f401280010da246443a18d7d032a49b4024805d0dee005c032c4350866391202ec00d007a46440118027004a00041418039152e3332029c00d004e00f438380250002014c1da8283007211c47978ec71ffa4bfc54b82d11702089c3ae4053801a00f48c88470809f0d8c0344027801a009c01e919108e200ac0344027801a35f400080250e86033c020803d076a009c3bb91b50a66020c094804f18f2331430c85ca809f028c05c404989e213bc670807080830124006804100a2013c26787071a8a1b4441c8025000247bc97d8bf5059a13ac1d94049801a010401e8051232200949bc800d008201443838025007a46443688839102e0ebc024802325fe000423c84710162021405282cd27220802027c00d0082014401e9191004a4de4006803d00ba1c4c02080510da2014c0248707107235f400080250e86013c07a869d00f2026478f8fb11321014e006803d008201448c8802500023efc09b819480930a04020c00d007a00940008707050601043689191024620e42678f6701763332020c00d050600e401e802500024c4c02086cf10190106383883925ca4c048ba808b284e4a7201ec00d00921be414180390e0e1bb4012800100a6010403286b9280600f454b8ffd1999010600680530cbe012437c870705061bb4379802500024c4c06792fb0d7201d438c804128c60b3404682650206351487e4053801a012437c82830de61c1c02980cf00da01d433586030e3101d601c813d0b0a3cec874853280db003402486f905061bb438386b90bf619aa029c04900a619aa032c6b7095a3e22029c00d0df20a0c01c86ed0de61c1c30185fb1c8a1ae42548f88809300940008743001a009400093130e0e35f402980510dea1bbc011806500ea021c335934f244a01248f7916f232e0f9c0fe80690136062c064404980921c1c8d58023004a000497f806d00e22a6404492450401021e00680750e0e014c02886ef00ca008c37a802500024c4c3128ddf0196021c03880b5220e092493e40b5801a1c1c02980510dde019400080250dea01d431280cb2626021c6ef802325fe02d402440c984ea0044027407180e22e0205ac0b51e6d021e00691ef036a07f40fd80690b0a026c34b818b0fde43f203ac28100a701d4029800d006e0a0c383866b1dfa1b3ca0181ba80a735f40294075850635f430280538eee00340128001004e033c0c48194806700342b18715012e008c2c385810b12014c03a86fb0d621b3c200819500660334a1e870904f249b404380c90b2251345468b2713d204d40a640c99bae36a434e8dd8810f2a145899459161e277c5678b0d0d7a1934135826880eb021c1fc800d012e16242c08195010e0cdc2c38023095e00cc13a8549264e013c936944d00ea0dfc17582db0a061af494d4087801a1c5406486ff00461b4c93280970b1216040434033896e003425c8717171e3de42048033012e44740688941050208ea068c00d0e2a008c04b86ff0e061b4c3e68195093d0336006833708e1032e00682830dde1ae2019c00d012e31d438b8039006606349dc40c980460142063d3271eed030e5ed80c181123d8a05fc68f1edd02f6a108b12816f24c45af82de816b1d742aa408f9f9a319a043cd7d032a1dda011c023001901b6954855505a1008e291806d0da2282c011800f011e03447b8917b0e2a0f8499a4023816e148c03686d114161224011833f010e16aa011c523012e01b405b86d114161dbc05a848922f61c5499a8839004502de291806d0da2282c2449261063a0ebc05b917b0e2a1c447939334816f148c03686d114160ebc24480c901a2025c80982fb18fe3f8a047d35b0da2148c04b806d091203440648a0b016e06ba043c08b1f9a4892036c06d001a0cdc000406d8912021c36c80d1001a0f4c3df8c22808300e40b7402b8e0e1a142c5806d228a032c062802b0082) (q (ReplayFast.packedGroup 6 0x8c00783b480270034016828916e1002600686830e36000402881c70a62083a003c00d056e0002001c00d057600060068019000e006c00086d30006002461181b7002600bc10b85290cc625cc2878e5d1f260ac406a8949132226540bf905f01f21d7c4034013801a001c00e8c2300720f4c062801b00021b4c00a8501025e004c7aa908903060d3459c80590802009c3f58549018d007600e80070032006c0018015004a3cfc1cb926d129250ac3c34025801a006400380010da600940149371094d00a600c92ae804b003400380010026011a00cc00d000e000401180cf007e0cdc00c401d8012001c0008015064615c42b780cf001e215200cc04703a9002600a898a800f003400e80070032002400a80251d4a1a54544830105f63d840b381610506518c3d587771eee14a401389950d9e198c37e871500e601ac35b933b0295009600684391329007600e800d000e000c33180090d9e06843808217087200549328d630aa61d3c0bf8dad032a4bec1ef8644800f001c0058003004a395c00680031afa330404080151a6a11c41908e59086602a40518e5d26163982012c00b000635f46608081013e029c04e8e5d1cb200ec7304007801a002400e80230006002c0148e570062001c3678d7d0102009400c8015100611c421b8035007a197c1ea85df035900f600680230d9e35f40408bc8806b000c68e8e3904e237b2018c00d1f2a07940bd92a08053007400580031afa330400b8025002a027c0538e5d1cb2136c1d790c9012100764ca80198032002c0048613000600d40208e6280330034004861303d6001c00180190906085c0148f6116fa0072014c00d003214a424186d10012067c014869506020bec787816705063cec01c909e8053003430980190062085c00481eb000e000c00ec3e12475006600686130012000c00e8029012e006434c84eb08c2117c2184019801a00a404b801d0012184c0f580070006005400c803d032611748ce8e631cba36b430b80f71cc20fa4660403d801a184c00e80290032115c04b8009000600f407786951b0e396c72f854500ce01ac35883ac807b007401480190012184c0f58007000600f430b80451cba358c25f8e5e808b00340048457012e005427583010772059c0b0834900ce009c73b8e7d1cea36d41f480f7037900f66b78e7f097e39ea00cc00d012e002430981eb000e000c00a923b0d2a064c00c40298012184c0f58045005200f2022c6130d2500763098031003900d6309870880630024384401d8012184c0f58003002a00749958031006a10ac7314035800e185c01a803d87ea05a201ac003002a4b141f28e6080630034004861303d6001c0018015012e064c731923b0c2e0f84730401d8012184c0f58007002a00740148b0d006200d430b803d07c239f201ec5b707c239e201ace7b0b6e39fa018c00d012e002400180351cc600c46dc4035801a025c004861303d6001c30b83e10012000c7308db70063058418040298c2600d200ec0090c2607ac0038003002a05a47378b0d24760fd40068007012e4e742db830102c236c430f8db88033001c9ce8e6f097e4df2004c00d0012002c1328ea504ae00a400a801d090610e455280c11516265400680570872120c0188c4902d21ac422b8018806300341fa8096803b0034004800b011200a40428015212e0bec1418b810e86017c3d5803900b6034c29787768017009400b82fa801300340018015003a030472f808901da358c0ac8029047a0234042800b0e3a0cac1838009065204ac4dc8cc104b2398c226813f109234746c380931fba0432005c0150112425c00540298052005400e8026805300344928089011a005403b8029212e1c74241925b01ae35aa014c00d0006397c12b8085154a0bec14187430f563dda00ec00d0906005484b8089010a002c17d8283002e1eac29487430eed002e0019067011d0026005800c8007003400a82e100121c74241843906560ca40b980ad0036000c1ff8457018600740148031007a09640ba8e6f008900f600680150012120c21c871d05c20cac0b9801b00060ffc19480ad0186007401480450062115c01e8174808b2c4c1098a2c807b39bc22d86988063459c5174029801a005400484830e3a0b841958329015a000c061801d0036496c21c823f009d0076006801d00121c7402b8025012e0b84195813700e61ac41fa8c48803b0034004871d05c20ca419580ad002a2a2c13b800d00124c3c00680090e3a0b8419481a5045a2e4c050800d002a0024170871d06520cac0568f2908ed000e0068009004a025c38e82e1065600540018a8b003a14bc97f83f5261e3d54006807d0011000e001802900ad000e00680090e3a0b841958025012e14bc181800d001200540018483018201ac014c00d0012009404b83f5001a00a40048483002a000c060871d05c20ca412c8253003610e411f8169017a389a014c00d0012120c21c8035012d000e00680090e3a0b841958329015a09dc1708003001a002438e82e106520cac141822d02822e4a00ec00d00121c741708329065602b400e401b83a60032004c00d05c2006c3698001055a0abc004806103c2198c29785291846272401c9327018a47bc603808b074a00c2004c00d00360b8436982af055a00346008009000200540ea8023187e14a407180e51846) (ReplayFast.packedGroup 4 0xbbc0158934802b000c00589690012262c007832312922194a1580030d7a05fc0038787016e4782009c0030012002c4b4800f06461af44a4898b02fe243416c8f228017000c4a48009131615bc35e817f0016033c4b9850f06c23d7c2df400b80062524004898b0ade001c492817f05de24d405b88648013003400180091322006c0098969000200dc00a801f076a005c005802323c225cc1c280951d09005600680030012264435e9195132a00544b98025019e50ac0208020802b00348ca8995002600244c889690ae60d8400a897f09fa012a00ac00d232a00dc8c880630c9601041c74009801a000c00d871b00aa265400c8337005e25cc4bf86930d16002427e80148033003438d801b00aa265403d801912e6008c4bf86c900fe0072012c01303d9007634585dd017d0066001800d0e36006c02a899500f6004c4b489490d7e15cc34585dd0dce235c00c401b801a149c4bf852d12e611fc29884f5002625a400d899100f2207a00dc003001a004c4b4852d12e615cc293897f0a6201bc9cc87dd0e461d1435f871b129244f40ae8019921a06940268f9e802b004413a8e52802711a40068003001e25cc01b80010b061c6c04a8d7d076a005c005852723c20cf47658013248e00447204013800600dc00b91e10016004a007c00d0002))) (q (ReplayFast.packedGroup 3 0x207c201864b042605f44bf400b800600344a48009131600142b18007124a16244b986bf02fe0bbc49a801700ae1204287858b12d21c54021872b004e1fdc4c8400580062524004898b02fe00144868feb0f721d3400580cf12e60c8c28790ae8017000c4a48009131605fc002890d1fd61ecc16c8275002221940ca85711782165a002c00300162644004800f032a004c001800d038e090c3418007000239143a1869300821bdc00280988027000c004898b10ca15c40ca894902fe001c492893505f647845e382ee801f0034004821b04da11c2005c003129200244c5817f000e249435e800b12d2003c1918013002a) (q (ReplayFast.packedGroup 1 0x21944a480b71315001e001800d000a015c2c48973090200244c5850f0d7e162c4b485630e2a25240bf8007124a0bbc49a801700160b64486800f1322) (ReplayFast.packedGroup 0 0x2800112e61afc0014001801a000417a80328007000c00380130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37640 : (runProg 6 (evenMask 217) (s37640,get4 s37640 0) p37640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h89 h90 h94 h104 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u56 := (R (R (R (R (R Z5191 u20 20) u63 63) u84 84) u120 120) u127 127)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s37640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5436,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1876,(R Z6456 u28 28),Z1876,Z1876⟩,⟨Z2598,(R Z7568 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4952,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5619,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u57 Z2089 57),Z6762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),(R Z7768 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z605,(R (R Z5064 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1604 u127 127),(R (R Z5782 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2248,Z6942,Z2248,Z2248⟩,(R Z3121 u122 122)⟩,⟨⟨Z782,(R (R Z5170 u20 20) u84 84),Z782,Z782⟩,⟨Z1757,Z6172,Z1757,Z1757⟩,⟨(R u126 Z2386 126),Z7289,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z5476,Z1105,Z1105⟩,⟨Z1931,Z6532,Z1931,Z1931⟩,⟨Z2634,(R Z7633 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),Z4977,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,Z5665,Z1377,Z1377⟩,⟨(R Z2159 u10 10),Z6802,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7817,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5097 u20 20) u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1650,Z5830,Z1650,Z1650⟩,⟨Z2270,(R Z6994 u28 28),Z2270,Z2270⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u3 3),Z6240,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2432,(R Z7434 u28 28),Z2432,Z2432⟩,Z3572⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3876,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1135 7),Z5513,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6616,Z1977,Z1977⟩,⟨Z2661,Z7701,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z5004,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,Z5709,Z1450,Z1450⟩,⟨Z2198,(R Z6839 u28 28),Z2198,Z2198⟩,Z3018⟩,⟨⟨(R u74 Z691 74),(R (R Z5120 u20 20) u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1692 65),Z5942,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2304,Z7201,Z2304,Z2304⟩,Z3359⟩,⟨⟨Z897,Z5249,Z897,Z897⟩,⟨Z1822,Z6305,Z1822,Z1822⟩,⟨(R u104 Z2485 104),Z7464,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3635⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4916 u20 20) u84 84),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1172 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2695,(R Z7739 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R Z519 u3 3),Z5030,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨Z2228,Z6865,Z2228,Z2228⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z739 71),(R (R Z5140 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z6024,Z1729,Z1729⟩,⟨Z2347,Z7246,Z2347,Z2347⟩,Z3439⟩,⟨⟨Z958,Z5285,Z958,Z958⟩,⟨(R u104 Z1850 104),Z6376,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2541 121),Z7508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z5453 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1893 u5 5),Z6472,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2607 u122 122),(R Z7590 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z4957,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,(R (R Z5631 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u121 Z2112 121),Z6782,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2825,Z7774,Z2825,Z2825⟩⟩,⟨⟨Z618,(R (R Z5068 u20 20) u84 84),Z618,Z618⟩,⟨Z1609,Z5796,Z1609,Z1609⟩,⟨(R u12 Z2252 12),Z6955,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u62 Z3193 62)⟩,⟨⟨Z798,(R (R Z5176 u20 20) u84 84),Z798,Z798⟩,⟨Z1761,Z6188,Z1761,Z1761⟩,⟨(R u126 Z2393 126),(R Z7358 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z5487 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u104 Z1952 104),(R Z6556 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2645,(R Z7650 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z366 71),Z4983,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z5678,Z1387,Z1387⟩,⟨Z2163,Z6811,Z2163,Z2163⟩,⟨(R u57 Z2945 57),Z7830,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5103 u20 20) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1654 u94 94),(R (R Z5846 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2276,Z7014,Z2276,Z2276⟩,Z3321⟩,⟨⟨(R u65 Z840 65),Z5230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z6256 u28 28),Z1799,Z1799⟩,⟨(R Z2448 u127 127),Z7441,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3598⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3881,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5525,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6644,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2665,Z7710,Z2665,Z2665⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z5011 u63 63) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1472 u61 61),Z5717,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5972,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2316 u61 61),Z7208,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3376⟩,⟨⟨Z909,Z5260,Z909,Z909⟩,⟨Z1832,Z6316,Z1832,Z1832⟩,⟨(R u104 Z2491 104),Z7470,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3649⟩⟩,⟨⟨⟨Z291,Z4923,Z291,Z291⟩,⟨Z1182,(R (R Z5597 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u104 Z2067 104),(R Z6721 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7746 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5040,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1578 u63 63),Z5755,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2236,Z6879,Z2236,Z2236⟩,Z3103⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z6044,Z1739,Z1739⟩,⟨(R u62 Z2356 62),(R Z7253 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3446⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5297 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1854,Z6404,Z1854,Z1854⟩,⟨(R Z2556 u117 117),Z7518,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1081,Z5458,Z1081,Z1081⟩,⟨Z1908,Z6492,Z1908,Z1908⟩,⟨(R Z2612 u122 122),(R Z7595 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z334,Z4961,Z334,Z334⟩,⟨Z1360,(R (R Z5646 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u121 Z2121 121),Z6786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2837 53),Z7791,(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5089 u20 20) u84 84),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5809,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2256,Z6978,Z2256,Z2256⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,Z6204,Z1765,Z1765⟩,⟨Z2402,Z7404,Z2402,Z2402⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R Z5498 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1960,Z6576,Z1960,Z1960⟩,⟨Z2649,Z7665,Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4990 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1391 u89 89),Z5691,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u74 Z2171 74),Z6821,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2956 121),Z7849,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z5110 u20 20) u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1659,(R (R Z5868 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2285,(R Z7178 u28 28),Z2285,Z2285⟩,Z3326⟩,⟨⟨(R u65 Z853 65),Z5237,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u67 67),Z6272,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2453 u127 127),(R Z7446 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4908 u20 20) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5544,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6664,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2669,Z7728,Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5015,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5725,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2219,Z6849,Z2219,Z2219⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z5130 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5988,Z1706,Z1706⟩,⟨Z2328,Z7219,Z2328,Z2328⟩,Z3386⟩,⟨⟨Z932,Z5270,Z932,Z932⟩,⟨(R Z1839 u40 40),Z6336,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u104 Z2498 104),Z7483,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4927,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1222,(R (R Z5607 u63 63) u127 127),Z1222,Z1222⟩,⟨(R (R u104 Z2077 104) u120 120),Z6750,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7752 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5050 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1582,Z5766,Z1582,Z1582⟩,⟨Z2240,Z6903,Z2240,Z2240⟩,Z3107⟩,⟨⟨Z754,(R (R Z5155 u20 20) u84 84),Z754,Z754⟩,⟨Z1744,Z6060,Z1744,Z1744⟩,⟨(R u62 Z2364 62),Z7261,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩,⟨⟨(R u53 Z1032 53),(R (R Z5312 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1858,Z6420,Z1858,Z1858⟩,⟨(R Z2582 u54 54),Z7536,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5472 u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R Z1922 u69 69) u117 117),Z6508,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2623,Z7621,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z4970,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,Z5656,Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z6791,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7801,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z632,(R (R Z5093 u20 20) u84 84),Z632,Z632⟩,⟨Z1639,Z5821,Z1639,Z1639⟩,⟨(R u12 Z2260 12),Z6988,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R Z809 u76 76),Z5208,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1773,Z6224,Z1773,Z1773⟩,⟨(R Z2427 u63 63),(R Z7413 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3868,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1127 u94 94),Z5509,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1965 104),Z6596,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2656,(R Z7688 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4995,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1427,(R (R Z5697 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2183 u122 122),Z6831,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩,⟨⟨Z680,(R (R Z5116 u20 20) u84 84),Z680,Z680⟩,⟨(R u1 Z1672 1),Z5906,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2293 u76 76),Z7191,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3351⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5242,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1817 u67 67),Z6292,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7452 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨Z267,(R (R Z4912 u20 20) u84 84),Z267,Z267⟩,⟨(R u71 Z1165 71),(R (R Z5565 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6700,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2678 56),(R Z7734 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u12 Z497 12),Z5022,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 Z1515 62),Z5732,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2223,Z6857,Z2223,Z2223⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z5136 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z6004,Z1723,Z1723⟩,⟨Z2342,Z7234,Z2342,Z2342⟩,Z3425⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5278,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1846,Z6356,Z1846,Z1846⟩,⟨(R u57 Z2509 57),Z7487,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u120 120),Z5615,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6754 u28 28),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R (R (R u53 Z2740 53) u54 54) u61 61),(R Z7764 u28 28),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R (R u53 Z2740 53) u54 54) u61 61)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z5060 u20 20) u84 84),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨Z1591,Z5772,Z1591,Z1591⟩,⟨Z2244,Z6909,Z2244,Z2244⟩,Z3117⟩,⟨⟨(R u12 Z771 12),(R (R Z5159 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1751,Z6076,Z1751,Z1751⟩,⟨(R u126 Z2377 126),Z7270,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3471⟩,⟨⟨Z1051,Z5426,Z1051,Z1051⟩,⟨(R u104 Z1863 104),Z6440,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2589,Z7548,Z2589,Z2589⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5442 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u53 Z1879 53),Z6460,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2599,(R Z7578 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z320 71),Z4953,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5623,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2093 57),Z6763,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2816 126),Z7769,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z606,(R (R Z5065 u20 20) u84 84),Z606,Z606⟩,⟨(R Z1605 u127 127),(R (R Z5788 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u12 Z2249 12),Z6944,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3123 u122 122)⟩,⟨⟨Z787,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),Z787,Z787⟩,⟨Z1758,Z6176,Z1758,Z1758⟩,⟨(R u126 Z2388 126),Z7292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,Z5479,Z1106,Z1106⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z6536 u28 28),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨Z2635,Z7639,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4978 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z5670,Z1384,Z1384⟩,⟨(R Z2160 u10 10),Z6804,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z7821,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5100 u20 20) u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1651,(R (R Z5831 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2271,(R Z6997 u28 28),Z2271,Z2271⟩,Z3318⟩,⟨⟨(R u1 Z823 1),Z5225,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,Z6244,Z1793,Z1793⟩,⟨Z2434,Z7436,Z2434,Z2434⟩,Z3589⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3877,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1137 7),Z5516,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6620,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2662,Z7705,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),Z5005,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,Z5710,Z1459,Z1459⟩,⟨Z2200,(R Z6840 u28 28),Z2200,Z2200⟩,(R u57 Z3020 57)⟩,⟨⟨(R u74 Z696 74),(R (R Z5121 u20 20) u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1694 65),Z5956,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2308,Z7203,Z2308,Z2308⟩,Z3372⟩,⟨⟨(R u90 Z899 90),Z5251,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1826,Z6308,Z1826,Z1826⟩,⟨Z2486,Z7465,Z2486,Z2486⟩,Z3642⟩⟩,⟨⟨⟨Z287,(R (R Z4919 u20 20) u84 84),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2057 104),Z6717,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2700,(R Z7740 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z535,Z5034,Z535,Z535⟩,⟨Z1554,(R (R Z5746 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2230,Z6867,Z2230,Z2230⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z5142 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,Z6028,Z1732,Z1732⟩,⟨Z2348,(R Z7248 u28 28),Z2348,Z2348⟩,Z3441⟩,⟨⟨Z961,Z5290,Z961,Z961⟩,⟨(R u104 Z1851 104),Z6380,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2542 121),Z7510,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z5454,Z1077,Z1077⟩,⟨Z1898,Z6480,Z1898,Z1898⟩,⟨(R Z2608 u122 122),(R Z7591 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4958,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z5632,Z1355,Z1355⟩,⟨(R u121 Z2115 121),(R Z6783 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u56 (R u53 Z2826 53) 56),Z7775,(R u56 (R u53 Z2826 53) 56),(R u56 (R u53 Z2826 53) 56)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5071 u20 20) u84 84),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1614,Z5800,Z1614,Z1614⟩,⟨Z2253,Z6957,Z2253,Z2253⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z799,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z799,Z799⟩,⟨Z1762,Z6192,Z1762,Z1762⟩,⟨(R u126 Z2394 126),(R Z7360 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨(R u104 Z1953 104),(R Z6560 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2646,(R Z7651 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4984,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1388 u89 89),(R (R Z5679 u63 63) u127 127),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,⟨(R (R u57 Z2948 57) u61 61),Z7832,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z652,(R (R Z5105 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1655 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2279,Z7018,Z2279,Z2279⟩,Z3322⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6260,Z1802,Z1802⟩,⟨(R Z2450 u127 127),Z7442,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4904 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6648,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2666,Z7714,Z2666,Z2666⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5012,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1487,Z5718,Z1487,Z1487⟩,⟨Z2208,(R Z6846 u28 28),Z2208,Z2208⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z5127 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5976,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2318 u61 61),Z7211,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3382⟩,⟨⟨(R u90 Z910 90),(R (R Z5267 u63 63) u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1833,Z6320,Z1833,Z1833⟩,⟨Z2493,Z7472,Z2493,Z2493⟩,Z3651⟩⟩,⟨⟨⟨Z292,Z4924,Z292,Z292⟩,⟨(R u56 Z1197 56),Z5599,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u104 Z2069 104),Z6727,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7747 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5041 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1579 u63 63),Z5759,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2237,Z6880,Z2237,Z2237⟩,Z3104⟩,⟨⟨(R u71 Z748 71),(R (R Z5148 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,Z6048,Z1740,Z1740⟩,⟨(R u62 Z2358 62),(R Z7254 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3447⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5302 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1855 104),Z6408,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2560,Z7520,Z2560,Z2560⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z5463 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1919 u69 69),(R Z6493 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2613,(R Z7596 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4965 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,(R (R Z5652 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u121 Z2123 121),Z6787,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7792,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z628,(R (R Z5090 u20 20) u84 84),Z628,Z628⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5810 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u12 Z2257 12),Z6980,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z806 u76 76),(R (R Z5185 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1767,Z6208,Z1767,Z1767⟩,⟨Z2423,Z7407,Z2423,Z2423⟩,Z3522⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1123 u94 94),Z5501,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1961 104),Z6580,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2651,Z7671,Z2651,Z2651⟩⟩,⟨⟨Z387,Z4991,Z387,Z387⟩,⟨(R Z1393 u89 89),(R (R Z5692 u63 63) u127 127),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u74 Z2175 74),Z6825,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u121 Z2958 121),Z7850,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z5113 u20 20) u84 84),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u1 Z1663 1),Z5878,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2290 u76 76),Z7179,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3328⟩,⟨⟨(R u65 Z856 65),Z5238,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u67 67),Z6280,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2454,(R Z7449 u28 28),Z2454,Z2454⟩,Z3615⟩⟩,⟨⟨⟨Z247,(R (R Z4909 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6668,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u56 Z2671 56),Z7729,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5019,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1504 62),Z5726,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2220,Z6852,Z2220,Z2220⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z5131 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5992 u28 28),Z1712,Z1712⟩,⟨Z2334,Z7227,Z2334,Z2334⟩,Z3388⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5275,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1843 u40 40),Z6340,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u104 Z2500 104),Z7484,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3665⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4928,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1229 u84 84),Z5608,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2078 104),Z6751,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2731 53),(R Z7753 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5056 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1584,(R (R Z5767 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,Z3114⟩,⟨⟨Z758,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),Z758,Z758⟩,⟨Z1746,(R Z6064 u28 28),Z1746,Z1746⟩,⟨(R u62 Z2365 62),Z7262,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3458⟩,⟨⟨Z1034,Z5418,Z1034,Z1034⟩,⟨Z1860,Z6424,Z1860,Z1860⟩,⟨Z2584,Z7539,Z2584,Z2584⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3827,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1098 u54 54),Z5473,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6512,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2626,Z7622,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z340 7),Z4971,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5661,Z1374,Z1374⟩,⟨Z2131,Z6792,Z2131,Z2131⟩,⟨(R (R Z2877 u117 117) u127 127),Z7806,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z635,(R (R Z5094 u20 20) u84 84),Z635,Z635⟩,⟨Z1640,(R (R Z5822 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u12 Z2261 12),Z6990,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z810 u76 76),Z5214,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1787 u3 3),Z6228,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2428,Z7417,Z2428,Z2428⟩,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3873,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1128 u94 94),Z5510,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1966 104),Z6600,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2658,(R Z7693 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5001 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u90 Z1433 90),Z5700,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2189,Z6832,Z2189,Z2189⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u74 Z683 74),(R (R Z5117 u20 20) u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1677 1),Z5910,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2294 u76 76),(R Z7192 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3352⟩,⟨⟨(R Z887 u20 20),Z5245,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,Z6296,Z1818,Z1818⟩,⟨(R Z2477 u64 64),Z7457,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4913 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1167 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2680,(R Z7735 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u12 Z499 12),Z5023,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 Z1516 62),(R (R Z5737 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2224,Z6859,Z2224,Z2224⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z6008,Z1724,Z1724⟩,⟨Z2344,(R Z7238 u28 28),Z2344,Z2344⟩,Z3427⟩,⟨⟨(R Z943 u3 3),Z5279,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1847,Z6360,Z1847,Z1847⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7488,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4932,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5616 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6755,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R (R u53 Z2741 53) u54 54) u61 61),(R Z7765 u28 28),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R (R u53 Z2741 53) u54 54) u61 61)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R Z5061 u20 20) u84 84),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R Z1601 u127 127),(R (R Z5773 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2245,Z6913,Z2245,Z2245⟩,(R Z3118 u122 122)⟩,⟨⟨Z774,(R (R Z5160 u20 20) u84 84),Z774,Z774⟩,⟨Z1752,Z6080,Z1752,Z1752⟩,⟨(R u126 Z2380 126),Z7276,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3472⟩,⟨⟨Z1054,(R (R Z5430 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1864,Z6444,Z1864,Z1864⟩,⟨Z2590,Z7550,Z2590,Z2590⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5445,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u53 Z1885 53),Z6464,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2602,(R Z7588 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z321 71),Z4955,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z5624 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z6769 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2818 126),Z7772,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z609,(R (R Z5066 u20 20) u84 84),Z609,Z609⟩,⟨Z1606,Z5789,Z1606,Z1606⟩,⟨Z2250,Z6950,Z2250,Z2250⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z788,(R (R Z5172 u20 20) u84 84),Z788,Z788⟩,⟨Z1759,Z6180,Z1759,Z1759⟩,⟨(R u126 Z2390 126),(R Z7322 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5480 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6544 u28 28),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2642,Z7641,Z2642,Z2642⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4979,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1385,(R (R Z5671 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2161 u10 10),(R Z6808 u28 28),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u57 Z2939 57),Z7822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1652,(R (R Z5837 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2273,(R Z6999 u28 28),Z2273,Z2273⟩,Z3319⟩,⟨⟨(R u1 Z825 1),Z5227,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z6248,Z1794,Z1794⟩,⟨Z2438,Z7437,Z2438,Z2438⟩,Z3591⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),Z5519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6628,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2663,Z7708,Z2663,Z2663⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5006,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1461,Z5715,Z1461,Z1461⟩,⟨Z2202,(R Z6841 u28 28),Z2202,Z2202⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z702 u94 94),(R (R Z5122 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2310,Z7204,Z2310,Z2310⟩,Z3373⟩,⟨⟨(R u90 Z907 90),(R (R Z5257 u63 63) u127 127),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1827,(R Z6312 u28 28),Z1827,Z1827⟩,⟨Z2487,Z7466,Z2487,Z2487⟩,Z3644⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),Z288,Z288⟩,⟨(R u71 Z1175 71),Z5589,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2058 104),Z6719,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2706,(R Z7741 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z538,(R (R Z5035 u63 63) u127 127),Z538,Z538⟩,⟨Z1574,(R (R Z5752 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2232,Z6870,Z2232,Z2232⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z742 71),(R (R Z5143 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z6036,Z1734,Z1734⟩,⟨(R u62 Z2351 62),(R Z7249 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3443⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5291 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1852,Z6392,Z1852,Z1852⟩,⟨(R u121 Z2547 121),Z7513,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3789,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1078,Z5455,Z1078,Z1078⟩,⟨Z1899,Z6484,Z1899,Z1899⟩,⟨(R Z2610 u122 122),(R Z7593 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4959,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R (R Z5637 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z6784,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u56 (R u53 Z2828 53) 56),Z7778,(R u56 (R u53 Z2828 53) 56),(R u56 (R u53 Z2828 53) 56)⟩⟩,⟨⟨(R Z621 u5 5),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1627 u28 28),(R (R Z5801 u63 63) u127 127),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2254,(R Z6961 u28 28),Z2254,Z2254⟩,(R u126 Z3195 126)⟩,⟨⟨Z800,(R (R Z5178 u20 20) u84 84),Z800,Z800⟩,⟨Z1763,(R Z6196 u28 28),Z1763,Z1763⟩,⟨Z2396,Z7367,Z2396,Z2396⟩,Z3517⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3860,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1115,Z5489,Z1115,Z1115⟩,⟨(R u104 Z1954 104),(R Z6568 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2647,Z7659,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z368 71),Z4985,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u89 89),Z5680,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u74 Z2166 74),Z6816,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2954 121),Z7838,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z654,(R (R Z5107 u20 20) u84 84),Z654,Z654⟩,⟨(R Z1656 u94 94),Z5855,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2280,Z7026,Z2280,Z2280⟩,Z3323⟩,⟨⟨(R u65 Z847 65),(R (R Z5234 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z6264,Z1805,Z1805⟩,⟨(R Z2451 u127 127),(R Z7444 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4906 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2667 56),Z7716,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u74 Z484 74),Z5013,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5719,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2212,(R Z6847 u28 28),Z2212,Z2212⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z5128 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5980,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2320 u61 61),Z7213,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3384⟩,⟨⟨(R Z913 u84 84),Z5268,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,Z6324,Z1834,Z1834⟩,⟨(R u104 Z2495 104),Z7473,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3656⟩⟩,⟨⟨⟨Z293,Z4925,Z293,Z293⟩,⟨(R Z1203 u20 20),Z5601,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2071 104),Z6729,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2716 u84 84),(R Z7750 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5046 u63 63) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1580,(R (R Z5760 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2238,Z6881,Z2238,Z2238⟩,Z3105⟩,⟨⟨(R u71 Z749 71),(R (R Z5151 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,Z6052,Z1741,Z1741⟩,⟨(R u62 Z2360 62),(R Z7255 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3452⟩,⟨⟨(R Z969 u67 67),Z5305,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u104 Z1856 104),(R Z6412 u28 28),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2576,(R Z7522 u28 28),Z2576,Z2576⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1084,Z5466,Z1084,Z1084⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6496 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2619,Z7610,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z336 7),Z4966,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z5654,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),Z6789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7794,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z629,(R (R Z5091 u20 20) u84 84),Z629,Z629⟩,⟨Z1637,(R (R Z5816 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u12 Z2258 12),(R Z6982 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R Z2425 u63 63),Z7408,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1962 104),Z6588,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2652,Z7677,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z4993,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),Z5693,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u74 Z2177 74),Z6827,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u121 Z2959 121),Z7851,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u1 Z1666 1),Z5886,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2291 u76 76),Z7184,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3335⟩,⟨⟨(R Z859 u89 89),Z5240,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1815 u67 67),Z6284,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2458,(R Z7450 u28 28),Z2458,Z2458⟩,Z3616⟩⟩,⟨⟨⟨Z259,(R (R Z4910 u20 20) u84 84),Z259,Z259⟩,⟨(R u71 Z1161 71),Z5552,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6672,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u56 Z2672 56),Z7732,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z493,(R (R Z5020 u63 63) u127 127),Z493,Z493⟩,⟨(R u62 Z1509 62),Z5730,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2221,Z6854,Z2221,Z2221⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z720 7),(R (R Z5132 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5996,Z1718,Z1718⟩,⟨Z2336,Z7230,Z2336,Z2336⟩,Z3390⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5276 u63 63) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1844 u40 40),Z6348,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2503,Z7485,Z2503,Z2503⟩,Z3675⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4929,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5609,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6752,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u53 Z2732 53),(R Z7756 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5058 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1585,Z5768,Z1585,Z1585⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,Z3115⟩,⟨⟨(R u12 Z765 12),(R (R Z5157 u20 20) u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1749,Z6068,Z1749,Z1749⟩,⟨(R u62 Z2367 62),Z7263,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3469⟩,⟨⟨(R Z1044 u5 5),Z5423,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u104 Z1861 104),Z6428,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2586 u54 54),Z7543,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R Z1100 u54 54),Z5474,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,⟨Z2631,Z7628,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z342 7),Z4973,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R (R Z5662 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2136,Z6794,Z2136,Z2136⟩,⟨(R u56 Z2885 56),Z7813,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z641,(R (R Z5095 u20 20) u84 84),Z641,Z641⟩,⟨Z1642,Z5826,Z1642,Z1642⟩,⟨(R u12 Z2262 12),(R Z6992 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u126 Z3303 126)⟩,⟨⟨Z811,Z5220,Z811,Z811⟩,⟨(R Z1788 u3 3),Z6232,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2429,Z7421,Z2429,Z2429⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5511,Z1129,Z1129⟩,⟨Z1968,Z6604,Z1968,Z1968⟩,⟨Z2659,(R Z7695 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5002,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5701 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2194,Z6835,Z2194,Z2194⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u74 Z685 74),(R (R Z5118 u20 20) u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1678 1),Z5918,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2295,Z7193,Z2295,Z2295⟩,Z3353⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5246 u63 63) u127 127),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1820,Z6300,Z1820,Z1820⟩,⟨(R (R Z2478 u40 40) u64 64),Z7458,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4914 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1169 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6712,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2683 56),(R Z7737 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5028 u63 63) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 Z1520 62),Z5741,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2225,Z6861,Z2225,Z2225⟩,Z3071⟩,⟨⟨(R u71 Z733 71),(R (R Z5138 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1725,Z6016,Z1725,Z1725⟩,⟨Z2345,Z7241,Z2345,Z2345⟩,Z3428⟩,⟨⟨Z954,Z5283,Z954,Z954⟩,⟨Z1848,(R Z6364 u28 28),Z1848,Z1848⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7491 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4935,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5617,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨(R (R (R u53 Z2743 53) u54 54) u61 61),(R Z7766 u28 28),(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R (R u53 Z2743 53) u54 54) u61 61)⟩⟩,⟨⟨Z599,(R (R Z5062 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1602 u127 127),Z5777,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2246 12),Z6915,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u12 Z775 12),(R (R Z5163 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1754,Z6092,Z1754,Z1754⟩,⟨(R u126 Z2382 126),Z7287,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3488⟩,⟨⟨Z1060,Z5431,Z1060,Z1060⟩,⟨Z1868,Z6448,Z1868,Z1868⟩,⟨Z2592,Z7562,Z2592,Z2592⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5447,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u53 Z1888 53),Z6468,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2605,(R Z7589 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z322 71),Z4956,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,Z5625,Z1352,Z1352⟩,⟨(R u57 Z2102 57),Z6775,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7773,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z615,(R (R Z5067 u20 20) u84 84),Z615,Z615⟩,⟨Z1608,(R (R Z5795 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u12 Z2251 12),Z6953,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z794,(R (R Z5173 u20 20) u84 84),Z794,Z794⟩,⟨Z1760,Z6184,Z1760,Z1760⟩,⟨(R u126 Z2391 126),(R Z7353 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z5483,Z1109,Z1109⟩,⟨(R u104 Z1951 104),(R Z6548 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2643,(R Z7649 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z365 71),Z4982,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,Z5673,Z1386,Z1386⟩,⟨(R Z2162 u10 10),Z6810,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z2940 57),Z7828,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5102 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1653 u94 94),(R (R Z5842 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2274,Z7005,Z2274,Z2274⟩,Z3320⟩,⟨⟨(R u1 Z827 1),Z5229,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,Z6252,Z1797,Z1797⟩,⟨Z2440,Z7440,Z2440,Z2440⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3879,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5520 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6632,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2664,Z7709,Z2664,Z2664⟩⟩,⟨⟨(R u74 Z473 74),Z5010,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1469 u61 61),(R (R Z5716 u63 63) u127 127),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2206,(R Z6844 u28 28),Z2206,Z2206⟩,(R u57 Z3022 57)⟩,⟨⟨Z705,(R (R Z5125 u20 20) u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5968,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2313,Z7207,Z2313,Z2313⟩,Z3375⟩,⟨⟨(R u90 Z908 90),Z5258,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1828,Z6313,Z1828,Z1828⟩,⟨(R u104 Z2489 104),Z7467,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3645⟩⟩,⟨⟨⟨Z289,Z4922,Z289,Z289⟩,⟨Z1177,Z5591,Z1177,Z1177⟩,⟨(R u104 Z2061 104),Z6720,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2713 u120 120),(R Z7744 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5036,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1577 u63 63),Z5754,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2233,Z6872,Z2233,Z2233⟩,Z3102⟩,⟨⟨(R u71 Z745 71),(R (R Z5146 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z6040,Z1735,Z1735⟩,⟨(R u62 Z2354 62),(R Z7250 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3445⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5296,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1853,Z6400,Z1853,Z1853⟩,⟨(R u121 Z2548 121),Z7516,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5457,Z1079,Z1079⟩,⟨Z1902,Z6488,Z1902,Z1902⟩,⟨(R Z2611 u122 122),(R Z7594 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4960,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1359,(R (R Z5642 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u56 (R u53 Z2829 53) 56),Z7780,(R u56 (R u53 Z2829 53) 56),(R u56 (R u53 Z2829 53) 56)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5088 u20 20) u84 84),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u12 Z2255 12),Z6964,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u126 Z3197 126)⟩,⟨⟨Z804,(R (R Z5181 u20 20) u84 84),Z804,Z804⟩,⟨Z1764,Z6200,Z1764,Z1764⟩,⟨Z2401,Z7403,Z2401,Z2401⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z5493 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,⟨Z2648,Z7664,Z2648,Z2648⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4989,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1390 u89 89),(R (R Z5686 u63 63) u127 127),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u74 Z2169 74),Z6818,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u121 Z2955 121),Z7842,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z655,(R (R Z5108 u20 20) u84 84),Z655,Z655⟩,⟨(R Z1658 u94 94),(R (R Z5862 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2282,Z7032,Z2282,Z2282⟩,Z3325⟩,⟨⟨(R u65 Z849 65),Z5235,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6268,Z1808,Z1808⟩,⟨(R Z2452 u127 127),(R Z7445 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4907 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5542,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6660,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2668,Z7719,Z2668,Z2668⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5014,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5724 u63 63) u127 127),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2217,Z6848,Z2217,Z2217⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z5129 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5984,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2325,(R Z7217 u28 28),Z2325,Z2325⟩,Z3385⟩,⟨⟨Z917,Z5269,Z917,Z917⟩,⟨Z1838,Z6328,Z1838,Z1838⟩,⟨(R u104 Z2497 104),Z7477,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3661⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4926,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1210,Z5602,Z1210,Z1210⟩,⟨(R u104 Z2074 104),Z6748,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7751 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z545 u67 67),Z5049,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1581,Z5761,Z1581,Z1581⟩,⟨Z2239,Z6883,Z2239,Z2239⟩,Z3106⟩,⟨⟨(R u71 Z751 71),(R (R Z5152 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6056,Z1743,Z1743⟩,⟨(R u62 Z2362 62),(R Z7256 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3455⟩,⟨⟨Z1023,(R (R Z5306 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 Z1857 104),Z6416,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2581 u54 54),Z7535,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5467,Z1087,Z1087⟩,⟨(R (R Z1921 u69 69) u117 117),Z6500,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2620,Z7612,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),Z4969,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5655,Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z6790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7799,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z631,(R (R Z5092 u20 20) u84 84),Z631,Z631⟩,⟨Z1638,Z5817,Z1638,Z1638⟩,⟨Z2259,Z6983,Z2259,Z2259⟩,(R u126 Z3207 126)⟩,⟨⟨Z808,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),Z808,Z808⟩,⟨Z1771,Z6220,Z1771,Z1771⟩,⟨(R Z2426 u63 63),Z7409,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1963 104),Z6592,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2655,Z7683,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z405 1),Z4994,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1424 90),Z5696,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u74 Z2180 74),(R Z6829 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u74 Z679 74),(R (R Z5115 u20 20) u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u1 Z1668 1),Z5902,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2292 u76 76),Z7185,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3337⟩,⟨⟨Z864,Z5241,Z864,Z864⟩,⟨(R Z1816 u67 67),Z6288,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2461,(R Z7451 u28 28),Z2461,Z2461⟩,Z3617⟩⟩,⟨⟨⟨Z262,(R (R Z4911 u20 20) u84 84),Z262,Z262⟩,⟨(R u71 Z1163 71),(R (R Z5558 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2677 56),(R Z7733 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u12 Z496 12),Z5021,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u62 Z1510 62),(R (R Z5731 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2222,Z6856,Z2222,Z2222⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z5133 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z6000,Z1720,Z1720⟩,⟨Z2339,Z7231,Z2339,Z2339⟩,Z3424⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5277,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u104 Z1845 104),Z6352,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2507,Z7486,Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4930,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5612,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6753,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u53 Z2735 53),(R Z7763 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5059 u20 20) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1590,Z5769,Z1590,Z1590⟩,⟨Z2243,(R Z6907 u28 28),Z2243,Z2243⟩,Z3116⟩,⟨⟨(R u12 Z770 12),(R (R Z5158 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1750,Z6072,Z1750,Z1750⟩,⟨(R u62 Z2368 62),Z7268,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3470⟩,⟨⟨Z1050,Z5425,Z1050,Z1050⟩,⟨(R u104 Z1862 104),Z6436,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2587,Z7544,Z2587,Z2587⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5475,Z1103,Z1103⟩,⟨Z1929,Z6524,Z1929,Z1929⟩,⟨Z2632,Z7632,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z4974,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,Z5663,Z1376,Z1376⟩,⟨Z2157,Z6795,Z2157,Z2157⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7815,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z644,(R (R Z5096 u20 20) u84 84),Z644,Z644⟩,⟨Z1649,(R (R Z5827 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2269,(R Z6993 u28 28),Z2269,Z2269⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z814 1),(R (R Z5221 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u3 3),Z6236,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2431,Z7427,Z2431,Z2431⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5512,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z6608,Z1975,Z1975⟩,⟨Z2660,(R Z7696 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z424 65),Z5003,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5707 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2196,Z6837,Z2196,Z2196⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u74 Z689 74),(R (R Z5119 u20 20) u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1689 65),Z5930,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2299,Z7200,Z2299,Z2299⟩,Z3355⟩,⟨⟨(R u90 Z895 90),Z5248,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1821,Z6304,Z1821,Z1821⟩,⟨(R (R Z2480 u40 40) u64 64),Z7461,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4915 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1171 71),Z5579,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2694,(R Z7738 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u12 Z503 12),Z5029,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1521 u26 26),(R (R Z5742 u63 63) u127 127),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2226,Z6862,Z2226,Z2226⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z736 71),(R (R Z5139 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z6020,Z1726,Z1726⟩,⟨Z2346,Z7244,Z2346,Z2346⟩,Z3437⟩,⟨⟨Z956,(R (R Z5284 u63 63) u127 127),Z956,Z956⟩,⟨(R u104 Z1849 104),Z6368,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2535 121),Z7506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4936 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5618,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u53 Z2744 53) u54 54) u61 61),(R Z7767 u28 28),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R (R u53 Z2744 53) u54 54) u61 61)⟩⟩,⟨⟨Z603,(R (R Z5063 u20 20) u84 84),Z603,Z603⟩,⟨(R Z1603 u127 127),(R (R Z5778 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2247,Z6938,Z2247,Z2247⟩,(R Z3120 u122 122)⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1755,Z6100,Z1755,Z1755⟩,⟨(R u126 Z2384 126),Z7288,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R Z1070 u69 69),Z5434,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1871,Z6452,Z1871,Z1871⟩,⟨Z2596,Z7566,Z2596,Z2596⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37640 ok37640)
