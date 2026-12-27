import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s42029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 8191327237512327004198) (lf 57349)) (node (lf 1335331) (lf 15301640203) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 15033794656) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 8486511200076538052698) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10268778629) (lf 3440987) (lf 10268778629) (lf 10268778629)) (node (lf 1044931881714614408) (lf 1144037459110920203) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 131956429430990) (lf 116560447045686) (lf 131956429430990) (lf 131956429430990)) (node (lf 69826572574827) (lf 7969786148149640167432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940557) (lf 119855827861515) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 9371900836136794882072) (lf 16174686381) (lf 16174686381)) (node (lf 12691900407449987481624) (lf 136352327729238) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 679987) (lf 8781415867995595816972) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 136350985551883) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752142506) (lf 123155772080204) (lf 12752142506) (lf 12752142506)) (node (lf 1843297) (lf 126459138850916) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 972878684648833046) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335429) (lf 3522871) (lf 1044943977549987910) (lf 1335429)) (node (lf 6778298403) (lf 9060401228) (lf 6778298403) (lf 6778298403)) (node (lf 99740291179273090748661770) (lf 116559775973460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 9372063008604333998182) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 86321394720901) (lf 3457381) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 1008892088639291416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569923) (lf 8265096208204882935862) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735787) (lf 8560262102494514708488) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403111059) (lf 1143997877296545816) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1409180) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 1053968769527660646) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2023543) (lf 8781695091172493295628) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 1026920777309929483) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115691372703) (lf 128653330301014) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709823844560) (lf 1053958868151468108) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227913) (lf 8560289131788860375062) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 8191327255104513048646) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 1026937269984591883) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 1008926174841929818) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 828743704423596040) (lf 16712081641) (lf 16712081641))) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1144008873553674264) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 8634085132875273601078) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017710) (lf 8191020978444014092300) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235077) (lf 116558702633044) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 1008906382558887990) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853149) (lf 16643981388) (lf 14832853149) (lf 14832853149)) (node (lf 16577781943) (lf 7969786154746709934100) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 116561118134283) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1117021360918298730) (lf 12953567408) (lf 12953567408)) (node (lf 15772442819) (lf 1035944469373567060) (lf 15772442819) (lf 15772442819)) (node (lf 3178773) (lf 104465953177632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 15637815463) (lf 139646433148939) (lf 15637815463) (lf 15637815463)) (node (lf 14966972619) (lf 1144039661221429348) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 6125012661583527231496) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 119856968712216) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 16644571256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 765688905285763084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279848181766) (lf 100067101958198) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 131954281513072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 16107044950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1941725) (lf 8781559987581718446100) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 1105996) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1573036) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 8855473099850629562452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 8560289139485441769508) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548869) (lf 3178801) (lf 972878686393663536) (lf 548869)) (node (lf 2886000675) (lf 15436177510) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 16107536496) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 9372026973210245202010) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 3244383) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1053968765970890854) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 125356540198966) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856897071) (lf 936849886690279432) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 936845489248239752) (lf 819738704125280280) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460881) (lf 1035911484024733720) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930329) (lf 1053962172457893978) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007251) (lf 7453340366678639755276) (lf 2007251) (lf 2007251))) (node (node (lf 10330573015638421454868) (lf 105565330522123) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104465551409306) (lf 131951865233484) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332287299617) (lf 139653278580836) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 8191210135125922136086) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3309887) (lf 972891881070067792) (lf 1597575)) (node (lf 15369281699) (lf 128649974611979) (lf 15369281699) (lf 15369281699)) (node (lf 1053955576127045770) (lf 1035944474071318612) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621357445551800420) (lf 1103466580496564236) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 702640716170477700) (lf 3424615) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 95119232770189) (lf 1080949682677350424) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 9150539923744552026166) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192058063) (lf 666609712812425228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 100066028216374) (lf 14161240211) (lf 14161240211)) (node (lf 303125) (lf 119858311430234) (lf 303125) (lf 303125)) (node (lf 121510733373595) (lf 1117021363334217834) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147447) (lf 7305586274501646270484) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1080963975187660854) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1117012564825276506) (lf 12819292335) (lf 12819292335)) (node (lf 6778806339) (lf 131948912230476) (lf 6778806339) (lf 6778806339)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 8781695125257353756746) (lf 4630683653)) (node (lf 15503515811) (lf 1144030862645379156) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1080983768879988826) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 8191020976244990836744) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 3408241) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 8486322012608304431128) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 8855491097756464660534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372022478413690945710) (lf 675616912067182604) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954848893111279762) (lf 119857237147659) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015642841255) (lf 1080963976596946998) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911)) (node (lf 206716307161192) (lf 999900282278887444) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86321998758028) (lf 123158187999243) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 12215222326) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 1144030862041071700) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326229) (lf 122058139484192) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 1053962166686400523) (lf 12416589989) (lf 12416589989)) (node (lf 16040845519) (lf 1080992564973011050) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458493610) (lf 909801896485847048) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 167129056133136) (lf 128653061865496) (lf 167129056133136) (lf 167129056133136)) (node (lf 53332287348821) (lf 119859653066828) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057660081) (lf 7305658327697637818380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 1409159) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 14228357204) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862875) (lf 125358956118106) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884563640414) (lf 6125012669280108625942) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 119859653738586) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 9372026969911710318676) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 909831590682116158) (lf 548875)) (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 11543429196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 9371972933313251541088) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 3375457) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 1144046255204073483) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 136351656640566) (lf 6107619411) (lf 6107619411)) (node (lf 61030076833839) (lf 1071957875511640072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3422724115) (lf 981868287690473483) (lf 3422724115) (lf 3422724115)) (node (lf 8855301943827497320592) (lf 8265123213309972791320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354006204568) (lf 1035951072483262560) (lf 136354006204568) (lf 136354006204568)) (node (lf 2023603) (lf 8781541968785162420236) (lf 2023603) (lf 2023603))) (node (node (lf 101715094462601) (lf 100060658843655) (lf 101715094462601) (lf 101715094462601)) (node (lf 1432179319744348190) (lf 1026937273742819412) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025212121) (lf 139653412798566) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1044953873154637912) (lf 1335443)) (node (lf 15369281669) (lf 116557292945492) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 1144030865128407124) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 134703329247300) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 139275) (lf 3342697) (lf 139275) (lf 139275)) (node (lf 130303739076749) (lf 11543969816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 1035927976699150390) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773485287) (lf 6493920523659648335884) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704458261) (lf 12886179979) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578662) (lf 131952939335792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 14227767372) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798679) (lf 747678904554356756) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671595675) (lf 1144014369366392839) (lf 10671595675) (lf 10671595675)) (node (lf 17114325151) (lf 1035953269090599012) (lf 17114325151) (lf 17114325151)) (node (lf 7181459491) (lf 1117012562409111628) (lf 7181459491) (lf 7181459491)) (node (lf 3293453) (lf 8191120065332397817882) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 123151745466379) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1035951071141085280) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545428901930) (lf 6124994647185017716744) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 954868684320047128) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 14228652116) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856716849) (lf 6125012663782550487052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 126454307283046) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 12886179916) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701911) (lf 131955623329876) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775325369) (lf 7674728321559367811092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120956816359564) (lf 128655746220039) (lf 120956816359564) (lf 120956816359564)) (node (lf 5570650179) (lf 981884785868357686) (lf 5570650179) (lf 5570650179)) (node (lf 130307497681093) (lf 8412724220483030745172) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277079) (lf 1044946171204288544) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (node (lf 15637880997) (lf 1144034160575987723) (lf 15637880997) (lf 15637880997)) (node (lf 62128917192721) (lf 1144046258291196016) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726117) (lf 6272640657369000624136) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 83568655695896) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348761) (lf 139650862661708) (lf 53332287348761) (lf 53332287348761)) (node (lf 1085498367919390896) (lf 8781397853597086302220) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 819742003734659206) (lf 116559775956999) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 15302099044) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612367) (lf 136354072559706) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204310388959) (lf 972859988789952534) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579351) (lf 704523) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 128655746760810) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391780423) (lf 1080987063388209238) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 1044942878038360132) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 16644104312) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 128654404042828) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 8855491120846208843872) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 105563586494488) (lf 15772000427) (lf 15772000427)) (node (lf 6107586579) (lf 1080963973643862070) (lf 6107586579) (lf 6107586579)) (node (lf 110620845065368920025317422) (lf 8560181037701221892104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1035911486239457304) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 8855446045267516456984) (lf 417811) (lf 417811)) (node (lf 52232909905995) (lf 1035953271506518116) (lf 52232909905995) (lf 52232909905995)) (node (lf 1108019663920054450) (lf 8560199054298754662412) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 119309428007061) (lf 100061329932299) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575599) (lf 1117009266290393172) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 136355548954736) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 8560199059796312801302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1071984267011932264) (lf 1089541)) (node (lf 56628540137507) (lf 1008922871206674439) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104516) (lf 128654404042838) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712016103) (lf 7453115184498247565320) (lf 16712016103) (lf 16712016103))) (node (node (lf 253963) (lf 3457387) (lf 253963) (lf 253963)) (node (lf 1062944631225090188) (lf 1026915283241828376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 1144014369366655030) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 7305577262904345001996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 10469605383) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 12215091254) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 15301640268) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16712130791) (lf 1044916484389994516) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 1572999) (lf 14698127515) (lf 14698127515)) (node (lf 106115691389105) (lf 1053968767111741542) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1144050653250650188) (lf 15369789603) (lf 15369789603)) (node (lf 3244303) (lf 8191327230915257237530) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 131948912230411) (lf 11208532105) (lf 11208532105)) (node (lf 14027448519) (lf 1144037462198173792) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245291) (lf 7969669054559328321544) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1144019868669952024) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 15302393956) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792661942320) (lf 7453178237092054122508) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447000599) (lf 136349911810059) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 123158188490848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 15033172054) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521802424) (lf 7674755343157132083220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228128799) (lf 136352327884920) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1053942379906416694) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 9150593983432754987092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522841) (lf 1071984262045827104) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815433) (lf 1080987063388209163) (lf 15637815433) (lf 15637815433)) (node (lf 12396716473473078771728) (lf 105565330784310) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906676909) (lf 8191102041038283653128) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 8486457120597125791768) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865689) (lf 1053958873923010644) (lf 66526426865689) (lf 66526426865689)) (node (lf 974931) (lf 7453250294686092181516) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 123156846174304) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819259563) (lf 16644276344) (lf 12819259563) (lf 12819259563)) (node (lf 1144037465621479582) (lf 128657893703776) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 140204243271902) (lf 828753600967917590) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1297054836638023696) (lf 15033491552) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125357547602052) (lf 1409100) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407277777123) (lf 1144040757645852758) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 8560262118987189125158) (lf 90117)) (node (lf 2617548835) (lf 15301959780) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 15302230116) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8855464095949909688410) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268844169) (lf 3473755) (lf 10268844169) (lf 10268844169)) (node (lf 1044936279761125512) (lf 1053967664244621323) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123159329751184) (lf 12214517814) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129856929871) (lf 855785093397463048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456905) (lf 85772108619800) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 981868287690981400) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 139650862661718) (lf 136904298930389) (lf 136904298930389)) (node (lf 1666396739890462770) (lf 936849886958714892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233365) (lf 136350985707640) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752142490) (lf 125354795368524) (lf 12752142490) (lf 12752142490)) (node (lf 53332690018385) (lf 128658162139236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 999900282413105174) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597573) (lf 3162431) (lf 1071965575314260038) (lf 1597573)) (node (lf 6778298373) (lf 119852807847947) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385788735498) (lf 981901278542774356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 9150666053121420951658) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 3506533) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1026906487148806168) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8486457137089800208438) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090831) (lf 8560289124092278980616) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 11544002567) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 11544002636) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 1080990367291932774) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523817079) (lf 675621310113693716) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822186296669536392) (lf 1035927978913873974) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117047) (lf 136349911810134) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 1080980466318344268) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 747682203089240090) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1035944471588290644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 1026940573351444570) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 7305577260705321746440) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 8855446061760190873654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8855513644349823500462) (lf 8559955859918876213260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 116558702215179) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1026920781068402742) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 17046683724) (lf 15101305045) (lf 15101305045)) (node (lf 1144050661371723958) (lf 855785094202769428) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 121506572230805) (lf 12886007894) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953518256) (lf 1144042958682570858) (lf 12953518256) (lf 12953518256)) (node (lf 15772442787) (lf 1053958868151484500) (lf 15772442787) (lf 15772442787)) (node (lf 3195157) (lf 108863999754272) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 1008926169741606923) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 1053968768185483366) (lf 16040714443) (lf 16040714443)) (node (lf 129207851638955) (lf 747672307484590088) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 123155503644696) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 17047224446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 909804095509102604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546408279781031942) (lf 12886310923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 136352328024184) (lf 12953526455) (lf 12953526455)) (node (lf 105785658228184424395685918) (lf 16643981398) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16376496348) (lf 7969930269934786052116) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228112407) (lf 622603) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 12886310988) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 9371981933915436531796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293467) (lf 828755801064947750) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 1044936280431722544) (lf 155655)) (node (lf 3422871587) (lf 15704342535) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 16644407416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 9372063002007264231514) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 1342097980609806346) (lf 1117019160754192486) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1728595) (lf 126456051843126) (lf 1728595) (lf 1728595)) (node (lf 69826572574799) (lf 972878683709308936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 1053925882802651160) (lf 16174817457) (lf 16174817457)) (node (lf 136354476007636) (lf 1117012567241195610) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007219) (lf 7453376395475658784780) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454856) (lf 12214255623) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 136349911810124) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 128658296356966) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3252619) (lf 7453367393773962166294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 3350935) (lf 999913478834339920) (lf 1204363)) (node (lf 125905692565667) (lf 131948912148491) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053962173398212746) (lf 1053958872580833364) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1621361844068098150) (lf 1103475377529241626) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 774698310208405636) (lf 3457383) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 1116978479696379928) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 9371900852629469298742) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 6051198665889813790732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 100066027552779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328146415636) (lf 125355869569124) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066955) (lf 1144042961098489962) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800679) (lf 7969669061156398088212) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270031589404983306) (lf 1080963973643681803) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819292319) (lf 1144034162589548634) (lf 12819292319) (lf 12819292319)) (node (lf 6778806307) (lf 136347495612492) (lf 6778806307) (lf 6778806307)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 8560262142076933308496) (lf 4630814725)) (node (lf 12282355879) (lf 119855827861590) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 1117012565899018330) (lf 5302214727) (lf 5302214727)) (node (lf 58830516477995) (lf 8559955857719852957704) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 8855256894083166552088) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 9371999931821271629878) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 7231799293808627335180) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 123155772080139) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 1116992773615976502) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 125358553464916) (lf 53332690034775) (lf 53332690034775)) (node (lf 206716307161176) (lf 1044936278552674324) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120956816408724) (lf 125357211287559) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033746499) (lf 100067101474870) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 8265123246295321624660) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162391) (lf 127555697704992) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 1080983764853276683) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 1117021361992040554) (lf 1712209) (lf 1712209)) (node (lf 1062978719843958954) (lf 972852292208558088) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660497424) (lf 131951596797976) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426882133) (lf 125357211287628) (lf 66526426882133) (lf 66526426882133)) (node (lf 132506789224625) (lf 7453232280287582666764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 711652314142883974) (lf 1409035) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622839) (lf 1278038) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 126458467762266) (lf 123710025195679) (lf 123710025195679)) (node (lf 1720444884563640382) (lf 747680004065984534) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819095707) (lf 14227767307) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 123158188621920) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273252903) (lf 1026940568519524438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3326257) (lf 999903583229689918) (lf 286739)) (node (lf 12013838499) (lf 16107044875) (lf 12013838499) (lf 12013838499)) (node (lf 126457193447558) (lf 119858310889548) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394310) (lf 8634112177562782056544) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 3408225) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 1144050653854679160) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151171) (lf 139650191573046) (lf 5839151171) (lf 5839151171)) (node (lf 69826438324303) (lf 7305793433487435923464) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570207763) (lf 1008889888475185176) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 9371927857734559154200) (lf 1466419) (lf 1466419)) (node (lf 136354476007576) (lf 1053965470992777312) (lf 136354476007576) (lf 136354476007576)) (node (lf 1859795) (lf 7674755338759085572108) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507017) (lf 100064618446902) (lf 119307280507017) (lf 119307280507017)) (node (lf 1432213954964602910) (lf 1035944472997576788) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025212113) (lf 131957099724906) (lf 123710025212113) (lf 123710025212113)) (node (lf 3449251) (lf 8191246163922941165590) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1071975470918910040) (lf 1597587)) (node (lf 125905692565637) (lf 116554004594699) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 119858310889558) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257893) (lf 5460866824533992112136) (lf 15638257893) (lf 15638257893))) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 94568201240600) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 1053942375477067830) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 131407411994831) (lf 828743704692031500) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5704425477) (lf 1278087) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578646) (lf 136350985846904) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 704588) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 7986798647) (lf 101165002129428) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 1144014369970962486) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833775) (lf 1053967667600113764) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 1035951066443415628) (lf 15504023779) (lf 15504023779)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 126452897726550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1053965469650600032) (lf 7449731143) (lf 7449731143)) (node (lf 1630361895557480490) (lf 828744803935240200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 3391859) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 105563317518360) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1572950) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 6272586616372495335436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830433718291) (lf 128653330300935) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505322647) (lf 116561118724180) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701903) (lf 136353669906516) (lf 69825498701903) (lf 69825498701903)) (node (lf 136904835801273) (lf 7453376399873705295892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302559) (lf 128655746220043) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1008906383632629814) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 8486511196778003169364) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293463) (lf 999917870841004064) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 1026943867054456843) (lf 15637717129) (lf 15637717129)) (node (lf 12396644407632502292496) (lf 1144050656337707128) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726061) (lf 828753600028393480) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1116976278525280280) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 116561118150740) (lf 66526426882073) (lf 66526426882073)) (node (lf 1085498367650955440) (lf 828755799320117260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 116559775957003) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 15436316774) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202699612319) (lf 139652607492186) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204310388927) (lf 1044917583901622294) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 131954281644144) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1117018059967332438) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227941) (lf 972878685722574886) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1071964475802632260) (lf 1106053)) (node (lf 15235113123) (lf 16644137080) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 131952938975308) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 9150639026026098540640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206973497100812292) (lf 3375461) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11745452195) (lf 10470227992) (lf 11745452195) (lf 11745452195)) (node (lf 14698586323) (lf 1116992771199696950) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332299202606) (lf 8781541966586139164680) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094675) (lf 1080947482513244184) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 9371954879332323426328) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 1053967670016032868) (lf 52232909840411) (lf 52232909840411)) (node (lf 2040053) (lf 8781559983183671934988) (lf 2040053) (lf 2040053))) (node (node (lf 119309428007049) (lf 981884780365135879) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 1144030864054665300) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 139654083887216) (lf 123709958095064) (lf 123709958095064)) (node (lf 3383707) (lf 7969930271034297679894) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7969930296323065118788) (lf 872488965)) (node (lf 56628540203047) (lf 1008922873824018516) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 131952938975318) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803301) (lf 5534689829625983565832) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 1062946280693858444) (lf 1053936881006100504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 8634058111277509328950) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452495) (lf 7453151215494289850380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525670547) (lf 10470088780) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 100066027733046) (lf 101717107957911) (lf 101717107957911)) (node (lf 999919527894007962) (lf 15435874380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712130743) (lf 7969732111551181389844) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698143899) (lf 1572875) (lf 14698143899) (lf 14698143899)) (node (lf 106115624272048) (lf 1080990364876013670) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 981901273039814740) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 101166210138144) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3260753) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 136348502523990) (lf 15637733541) (lf 15637733541)) (node (lf 14966989007) (lf 1035953270164340836) (lf 14966989007) (lf 14966989007)) (node (lf 130307900137643) (lf 8191029983444245594120) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433735) (lf 3375481) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 10201169944) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 15436611686) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792259289136) (lf 7674539165976971395084) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 47832446984211) (lf 139648446742535) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 125357211746404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451359) (lf 15301640278) (lf 69825364451359) (lf 69825364451359)) (node (lf 9187586568371679461560) (lf 7969903248337021779988) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375612447) (lf 139650862735486) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1080963977670688822) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 9371954912317672259668) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188963496369373188) (lf 3342681) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880969) (lf 1117015861950873696) (lf 15637880969) (lf 15637880969)) (node (lf 12396716473473078755344) (lf 981890284097585206) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080994218402152620) (lf 8781397851398063046664) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219409) (lf 10470121479) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 8634031073187070640152) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769369) (lf 1080980471687282772) (lf 66526963769369) (lf 66526963769369)) (node (lf 974899) (lf 7674611223571009454092) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 125355869110283) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819259547) (lf 17046929534) (lf 12819259547) (lf 12819259547)) (node (lf 9371954918371161129118) (lf 131956428636256) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204243271870) (lf 7969741119849947774998) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10625756950164884619280) (lf 15033171979) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1026937276495052932) (lf 14228488276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726957799) (lf 1080992560946430038) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 1044936280029069354) (lf 155653)) (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 15436447846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526599) (lf 8855473103149164445786) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 684626317392527492) (lf 3490139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044936280432230536) (lf 1080989262411497483) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 131955422773392) (lf 119858981978166) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856929839) (lf 891813890416492552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940553) (lf 85772107710475) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607917) (lf 1008889885857857560) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493337) (lf 1026940574693621850) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023669) (lf 999900281742016524) (lf 2023669) (lf 2023669))) (node (node (lf 48929945329673) (lf 139649520484363) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752076954) (lf 126454307012684) (lf 12752076954) (lf 12752076954)) (node (lf 53332690018337) (lf 131956697071716) (lf 53332690018337) (lf 53332690018337)) (node (lf 3187075) (lf 1044936278686892054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3244351) (lf 936859785516154954) (lf 1204359)) (node (lf 1315106069256880132) (lf 125351037075467) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314768067) (lf 1008922876307046484) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642343) (lf 9372063010803357253738) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1035913686403563544) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 8634031089679745056822) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132507192090799) (lf 5534689831825006821388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 11544002695) (lf 14161207443) (lf 14161207443)) (node (lf 417829) (lf 116559776546900) (lf 417829) (lf 417829)) (node (lf 122610379350219) (lf 1117019164310962278) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147495) (lf 6124994653782087483412) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878684850667656) (lf 1053942375476805639) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200686117039) (lf 1035947771532460122) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 1117009263874179148) (lf 6913040483) (lf 6913040483)) (node (lf 3293449) (lf 765696601867157530) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 7969930299621600002122) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1117009264881107028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1035947772606201946) (lf 5436465223) (lf 5436465223)) (node (lf 1925227) (lf 7453151213295266594824) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 3342703) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 819738700836945944) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 9371954895824997842998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762365821102) (lf 8781316788803793485836) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 702645114753925252) (lf 10470088790) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802102669479) (lf 1035927980323160118) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 14227783764) (lf 15101304989) (lf 15101304989)) (node (lf 2039929) (lf 882806691967041556) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 12885606411) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1144046257217454192) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1080980466318360660) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 114361557975072) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 15637880999) (lf 1026940568519524363) (lf 15637880999) (lf 15637880999)) (node (lf 14966972615) (lf 1080990365949755494) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458690250) (lf 101164196823048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7600842271574581133446) (lf 3506553) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 125354526933016) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215052822) (lf 116561118134348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507191877809) (lf 6272640659568023879692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 12886311051) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 139650862907518) (lf 106115288719513) (lf 106115288719513)) (node (lf 105785658223678075989245982) (lf 17046683734) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2089087) (lf 8191327227616722354196) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 1138764) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 116561118855252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8855491114249139077204) (lf 1892455) (lf 1892455)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 1071957878195994672) (lf 155659)) (node (lf 6644097059) (lf 15704580202) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 17047060606) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 8486529217773582450784) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 3318163) (lf 352267) (lf 352267)) (node (lf 1342130966160039946) (lf 1117021358502264843) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5839167571) (lf 128655075131446) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 999900281473581064) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 83571944112152) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 1080947480969527320) (lf 16174686353) (lf 16174686353)) (node (lf 123159866671256) (lf 1144034165005467738) (lf 123159866671256) (lf 123159866671256)) (node (lf 2023651) (lf 8191246158425383026700) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 12214919222) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672815) (lf 139648446742604) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 131956831289446) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260675) (lf 7674728322658879438870) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1071971072872398928) (lf 1335435)) (node (lf 11611185285) (lf 136347495530507) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173196812426) (lf 1080980470345105492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361844068098148) (lf 1103492969715548186) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 774704907479523466) (lf 3228009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 819749700382408728) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 981884780365398070) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735759) (lf 6124985642184786214924) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 12886179975) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 126455381196902) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1117024661869101168) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800663) (lf 8191029990041315360788) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064574955216906) (lf 1116992772206690358) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 17114325175) (lf 1026943870812586080) (lf 17114325175) (lf 17114325175)) (node (lf 7181492323) (lf 1053962166686400588) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 8781650092559614853200) (lf 9463472261)) (node (lf 15503581351) (lf 119852807929867) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 1144034163663290458) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098570) (lf 8781316786604770230280) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 9371765728147973521432) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 9372026953419035902006) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856913489) (lf 7453160222693544607756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954848892909928580) (lf 125354795368455) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1144014371380248630) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 126458065109076) (lf 69825498701915) (lf 69825498701915)) (node (lf 206716307046488) (lf 7453340371076686266388) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120956816408716) (lf 125357211287563) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570617411) (lf 954863188104085558) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 8486484175180238897236) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211543) (lf 972886377069330464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 1117012562409111563) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192781) (lf 1144042959756312682) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071985919098699946) (lf 1044909887320227848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660497424) (lf 136349643374616) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106603545) (lf 128655746220108) (lf 48934106603545) (lf 48934106603545)) (node (lf 1085498367919587536) (lf 8191102043237306908684) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 819738705199775878) (lf 1409163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614297241) (lf 14631010394) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862863) (lf 128657491050586) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884563509310) (lf 101165136347158) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966579355) (lf 704519) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 125357211877476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808365639) (lf 1035947767908483158) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 1044939579503476798) (lf 548883)) (node (lf 15235063971) (lf 16107266160) (lf 15235063971) (lf 15235063971)) (node (lf 126457663250566) (lf 123156845822028) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870068535266394278) (lf 8855473106447699329120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 3440993) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1144050653250650123) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 100061330112566) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324271) (lf 7453376393276635529224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 1008889885857349643) (lf 1812127763) (lf 1812127763)) (node (lf 450611) (lf 8412724187497681911832) (lf 450611) (lf 450611)) (node (lf 1117015867454554264) (lf 1117015865776078944) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1859763) (lf 7969903243938975268876) (lf 1859763) (lf 1859763))) (node (node (lf 119309428007063) (lf 954863185621057590) (lf 119309428007063) (lf 119309428007063)) (node (lf 11732696719070564040734) (lf 1053958871507091540) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025179345) (lf 136355146301546) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 7674755344256643710998) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3260741) (lf 1044957171689521246) (lf 1597603)) (node (lf 1026915284114751620) (lf 981901276059746388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 123156845822038) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 630578716770140168) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 981879286968041496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 1080963973643943990) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 131407411994799) (lf 7010429357724455305228) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981044251920580612) (lf 1277963) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512780695877238806) (lf 139649520730238) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 14630469708) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 7986667575) (lf 891794094777696276) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 1144014369366392843) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833759) (lf 1080989265364385892) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 1144040757645852748) (lf 15772459235) (lf 15772459235)) (node (lf 3162383) (lf 855785094605422618) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 128651921014870) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 1080987067414872160) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164155175485482) (lf 7305586267904576503816) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 3424627) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1035933477612863512) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 14631305306) (lf 52232641470535) (lf 52232641470535)) (node (lf 1657386792662138960) (lf 7231817308207136849932) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 30238650343447) (lf 131951865233419) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 12886179926) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701855) (lf 139652204838996) (lf 69825498701855) (lf 69825498701855)) (node (lf 1121531563521933528) (lf 8191246162823429537812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846491) (lf 131954281152523) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1026920782142144566) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 8634085149367948017748) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 1044953867785797664) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9739988966106397196292) (lf 3178841) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 1035951068926492768) (lf 12416589961) (lf 12416589961)) (node (lf 12396716465226540220432) (lf 12886392886) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177957) (lf 7305658325498614562824) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 1143997876692156440) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 981901279884951636) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085497268139327664) (lf 7010528436916257636364) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143619768341) (lf 119858310889483) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622809) (lf 15704752234) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479630) (lf 125359358771296) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 140204310257855) (lf 7674584207470803320854) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 53328528793625) (lf 14630469643) (lf 53328528793625) (lf 53328528793625)) (node (lf 125358554259650) (lf 136352328155256) (lf 125358554259650) (lf 125358554259650)) (node (lf 108203214782563847118798918) (lf 1053968763756265558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 999900283486847014) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 909835988728627270) (lf 1138821)) (node (lf 8338730055520019054755) (lf 17046757502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 136350985551948) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 9372026976508780085344) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15772016811) (lf 85772108136472) (lf 15772016811) (lf 15772016811)) (node (lf 14295916739) (lf 1144014369366573110) (lf 14295916739) (lf 14295916739)) (node (lf 110621361574202983892762670) (lf 8191264170624869285896) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 1116976279532273688) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 100067102130230) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 1117018064799334500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007269) (lf 8560262104693537964044) (lf 2007269) (lf 2007269))) (node (node (lf 828746454143238280) (lf 981884783385329718) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 119857237147734) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 139654620758136) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178761) (lf 8560226081394077073430) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 8560199086184591867974) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1008922871206674443) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 136350985551958) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145189) (lf 666607513789169672) (lf 16175145189) (lf 16175145189))) (node (node (lf 647179) (lf 3162479) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 1080958478770372632) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 8855419040162426601526) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773452463) (lf 7674512144379207122956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657349) (lf 10469605387) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 954863187030343734) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 15704342604) (lf 15101305051) (lf 15101305051)) (node (lf 17114783975) (lf 828753600833699860) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 1573003) (lf 14698111123) (lf 14698111123)) (node (lf 106115624272048) (lf 1144040759659315302) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1008922871206690900) (lf 15504007363) (lf 15504007363)) (node (lf 3293455) (lf 936839987327189024) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 136347495612427) (lf 12416589991) (lf 12416589991)) (node (lf 16040730831) (lf 1053967668673855588) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962059) (lf 8559964864919107715080) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 3408249) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 15705047146) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107217) (lf 8191048000041778364428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84022336846697872777953286) (lf 139648446816382) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 126456723374182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664186958) (lf 15435874390) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1121530463204868280) (lf 8191264177221939052564) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2080595991) (lf 139650862661643) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1116992774689718326) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 9371972926716181774420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 1044936279626416164) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188963496839159814) (lf 3359067) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 828759099600830600) (lf 1117015860944044043) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 132506252353743) (lf 1116998272918945846) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 828755799051681800) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 10470088715) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 8855392002071987912728) (lf 12953460909) (lf 12953460909)) (node (lf 12691792317210438565912) (lf 119859653066838) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 811091) (lf 8191120057635816423436) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 128654404042763) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819194011) (lf 116558702215244) (lf 12819194011) (lf 12819194011)) (node (lf 1144037465621381278) (lf 136354475212896) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 140204243140798) (lf 891813891356016662) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1297089471455674384) (lf 15033524320) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125358554259588) (lf 1409110) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407277777095) (lf 1117021358502264918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 8560199068592405823526) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 8560199070791429079082) (lf 286725)) (node (lf 6644080675) (lf 15435874315) (lf 6644080675) (lf 6644080675)) (node (lf 12027736546106338197510) (lf 15704883306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 9150639022727563657306) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 3162463) (lf 1138699) (lf 1138699)) (node (lf 1044936280432214152) (lf 1144039658134208523) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1080987069898670224) (lf 123157516910646) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826572574823) (lf 909828288926007304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027202705) (lf 85772108652568) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1026904284635775000) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026649) (lf 1035947773948379226) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007267) (lf 1044936278015803404) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233353) (lf 105565331185718) (lf 48930482233353) (lf 48930482233353)) (node (lf 11946770586) (lf 128653330301004) (lf 11946770586) (lf 11946770586)) (node (lf 53332689952801) (lf 136354743648356) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195139) (lf 1071957876451164182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3277119) (lf 1044946176573243466) (lf 1335431)) (node (lf 11611185315) (lf 126450682920967) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 1026937274816561236) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642341) (lf 1103463281961631756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 3408231) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 1053928084913078296) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 5682263784414951669772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 11544002571) (lf 12013756563) (lf 12013756563)) (node (lf 417813) (lf 11544002646) (lf 417813) (lf 417813)) (node (lf 122610379350171) (lf 1080992566315188330) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147479) (lf 828744804740546580) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878684850651272) (lf 1053942375476805643) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140200686117023) (lf 1080983767806247002) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181475939) (lf 126450683002956) (lf 7181475939) (lf 7181475939)) (node (lf 3326217) (lf 101165404782618) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 8560289160376162697290) (lf 4630618117)) (node (lf 12282290339) (lf 1117009263874179083) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 1053962171115716698) (lf 6376005711) (lf 6376005711)) (node (lf 61030076801099) (lf 7969660047360073564168) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 3375473) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8264961083723387158552) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 9371981917422762115126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762097385646) (lf 5682272791614206427148) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822122132367603810436) (lf 10469687307) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 1053942378832674870) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 119860995244116) (lf 14832803997) (lf 14832803997)) (node (lf 1693419988264484952) (lf 972878684514615316) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 121506572181645) (lf 119859653066763) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 105565331488822) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1117009263874195540) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 118759604551712) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (node (lf 15637733513) (lf 1035947770123173978) (lf 15637733513) (lf 15637733513)) (node (lf 16040714439) (lf 1117019162968784998) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458690218) (lf 891787497707929608) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 126454038577176) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 12885606476) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 828753600296828940) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985504407) (lf 1409031) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184567) (lf 1278028) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 123159932829786) (lf 123710025195727) (lf 123710025195727)) (node (lf 69826438225983) (lf 8560262109091584475156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 14227767303) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 12886310998) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 9150639019429028773972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178785) (lf 8781442903887011250214) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3260721) (lf 7969930285327948841008) (lf 286731)) (node (lf 11208532131) (lf 15704342539) (lf 11208532131) (lf 11208532131)) (node (lf 113263053914246) (lf 116559775957068) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143297191) (lf 9150612004428334268512) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 3342687) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 1117024657037197323) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 131953610063926) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324327) (lf 1044936277747367944) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 981868290710913048) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 1143997876692238360) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867454554264) (lf 1026943873228505184) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2023635) (lf 8560181039900245147660) (lf 2023635) (lf 2023635))) (node (node (lf 119307280507029) (lf 12214255627) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216672799) (lf 1008922875233304660) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401054597152) (lf 136354877866086) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3318163) (lf 7453376400973216923670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3178821) (lf 999917876880851032) (lf 1597579)) (node (lf 15369347237) (lf 139646433067019) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 1117009267364134996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404901) (lf 134702523793446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 774704907278172292) (lf 3309929) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577741) (lf 105564660236312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 1026920777310191670) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203907735727) (lf 6272559594774731063308) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704425491) (lf 12886179851) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 128654404452458) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1144050657679884408) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800631) (lf 8559964871516177481748) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033136959498) (lf 1116992771199516683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325167) (lf 1053965468576858208) (lf 17114325167) (lf 17114325167)) (node (lf 6913024067) (lf 1080983764853276748) (lf 6913024067) (lf 6913024067)) (node (lf 3260685) (lf 7674611231267590848538) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 8781695132953935151192) (lf 10000343173)) (node (lf 15503646887) (lf 123154362794070) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 1026943871886327904) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098538) (lf 675614713043927048) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 12886147096) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1572940) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913457) (lf 7674521151578461880332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848893111279748) (lf 125354795368459) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015642742935) (lf 1573020) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 128657088397396) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775456473) (lf 7453367392674450538516) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990878240020267148) (lf 126456723234918) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 100067101556790) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727093284) (lf 9150566961834990714964) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227927) (lf 1044943972181000224) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 1144034161180262490) (lf 12416491657) (lf 12416491657)) (node (lf 62127843418129) (lf 1117024660526923888) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177963) (lf 1071931485487104008) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 1369155862660497424) (lf 139648178307096) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769431) (lf 136352327729228) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587504) (lf 8560036924712169029644) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 819742003801809030) (lf 11543347211) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953526425) (lf 15033663584) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 131956025983066) (lf 140202833862815) (lf 140202833862815)) (node (lf 1720444884026638398) (lf 891795194289324054) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819095703) (lf 1106006) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565910645915652) (lf 126456723505254) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 56631493189671) (lf 1080983764853276758) (lf 56631493189671) (lf 56631493189671)) (node (lf 3326241) (lf 909828290939273254) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 936856486981271620) (lf 548899)) (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 126455380754508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 9371981940512506298464) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 3490145) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 94568470216728) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586627) (lf 1053942375476985910) (lf 6107586627) (lf 6107586627)) (node (lf 110621361578709332567834670) (lf 8191246156226359771144) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5570224147) (lf 1026904286984699928) (lf 5570224147) (lf 5570224147)) (node (lf 417827) (lf 8486511163792654336024) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 1144037463540351072) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 119307280490633) (lf 100064618528822) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575607) (lf 1080980469271363668) (lf 12953575607) (lf 12953575607)) (node (lf 123709890961617) (lf 139653681234026) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 8191264178321450680342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1071978769453793374) (lf 7158066364012550996100)) (node (lf 1368103) (lf 981901273039798283) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 125355869110358) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 7305541231908302716936) (lf 16175145191) (lf 16175145191))) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 1008900884732313624) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1116992771199778870) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485263) (lf 7231790286609372577804) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 86321931657363) (lf 1278091) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091763) (lf 105565331357750) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 15033172044) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17114800375) (lf 972858889278324756) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407060603027) (lf 1572871) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588483047582) (lf 1144039660147687524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 1117021358502264908) (lf 15369789635) (lf 15369789635)) (node (lf 3211535) (lf 1044936278955327514) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 128649974693899) (lf 12416508069) (lf 12416508069)) (node (lf 14027448523) (lf 1117015864433901664) (lf 14027448523) (lf 14027448523)) (node (lf 131407546245323) (lf 7453160220494521352200) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695883) (lf 3506547) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1053947876122378264) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 15033958496) (lf 52232641470487) (lf 52232641470487)) (node (lf 1657386792662138928) (lf 7305604284502109274124) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 47830836387863) (lf 136349911933048) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 119859653607514) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 14630469718) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521933496) (lf 8560181044298291658772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214846487) (lf 136352327729163) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1035927981396901942) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 8855446078252865290324) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490073) (lf 1044957166320730144) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3227993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637881009) (lf 1053965465221333003) (lf 15637881009) (lf 15637881009)) (node (lf 101553901350691461298487312) (lf 954868686333313078) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177901) (lf 7453232278088559411208) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 8412670144302153367576) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 1008922877649223764) (lf 53332287332377) (lf 53332287332377)) (node (lf 974947) (lf 7305676342096147333132) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 123156845821963) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 16107405424) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1008928926708908190) (lf 126458870415456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 140203773386943) (lf 8560027923010472411158) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528744465) (lf 15033171975) (lf 53328528744465) (lf 53328528744465)) (node (lf 116561454579844) (lf 139650863038590) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 1080990361923141718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 1044936279760633894) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 999907981276201030) (lf 1204357)) (node (lf 1351717) (lf 17046683659) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 139649520484428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 9150639028225121796196) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482650996746) (lf 3424613) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 15771984035) (lf 954848893110747160) (lf 15771984035) (lf 15771984035)) (node (lf 14295916691) (lf 8043735279319965663286) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090855) (lf 8191327221019652587528) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161191059) (lf 1116976278524854283) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 12886311068) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 1144039662563606628) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2007253) (lf 8781650055176219508748) (lf 2007253) (lf 2007253))) (node (node (lf 972861642219094152) (lf 981884780365135883) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372719) (lf 126454307012694) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958062288) (lf 1035944469373550668) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211529) (lf 8191327228716233981974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 8781560015069509140550) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1008922874092453972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 139649520484438) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712016101) (lf 6124985639985762959368) (lf 16712016101) (lf 16712016101))) (node (node (lf 385031) (lf 3244399) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 1116987275789402136) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 9371927874227233570870) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017742) (lf 7969660049559096819724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525703317) (lf 116558702215175) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 100066027814966) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 16107044940) (lf 14832853205) (lf 14832853205)) (node (lf 17114783927) (lf 7969741118750436147220) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043492070650799079562) (lf 12885524491) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567416) (lf 1080992563899269226) (lf 12953567416) (lf 12953567416)) (node (lf 15504007331) (lf 1026937269984608340) (lf 15504007331) (lf 15504007331)) (node (lf 3326223) (lf 972874282441244704) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 139647037456470) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 1117018063457157220) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962027) (lf 8781325793804024987656) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 10201251864) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 16107700336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 8559982881516640485388) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517438318590189256710) (lf 139648446742539) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 128655746629738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 15704342614) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2007277) (lf 8560199058696801173524) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 622599) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1144014372453990454) (lf 15235342531) (lf 15235342531)) (node (lf 9003056068993060733092) (lf 8634112170965712289876) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244315) (lf 8560181053094384680996) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9731907717) (lf 3391835) (lf 9731907717) (lf 9731907717)) (node (lf 1044936280432230564) (lf 1144037459715145824) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 132506252353681) (lf 12214435894) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929895) (lf 7969759126551875895304) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 1105931) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 9150539907251877609496) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987498008) (lf 128655746220118) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 811059) (lf 8560054939110678544396) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 131952938975243) (lf 48929945346057) (lf 48929945346057)) (node (lf 12013887643) (lf 10469687372) (lf 12013887643) (lf 12013887643)) (node (lf 1144036915530023070) (lf 139653010145376) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 140203706269886) (lf 936849887629803542) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10625756950164884619280) (lf 15301927012) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 14631141466) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1144046255204073558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326247) (lf 8781559997477323096102) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p42029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471e22d80e4a38b0bdc07251c385f203923e3c8c10f8d47063688474a37f04040e851bd811a45028ddc8390f391e46031808f0f2246628dcc7dd107546de1b48358a36b01bc3018414a367457c0ff518d8796463288dd11b018d46c616390f0a35f041c88e51ad9076211e4758846a23b025416980e48857025c21547b580c6031c3da88e90f3a01e400390f2860f0c1c072483d818e44740af47b9818e1ed43dc88e911b21e7441e8077001210128d4c0c70f6a1ee447488d90f3a20f48d48404885f025c21751ab80de0b5407251a9801201e28d3c58108f1469622d857ea3470cbc88151a188d215fa8cfc32f228146763d08804a33703cc225878aa333110c03183cb080d465e0318406a32b03cc22885eb0f15464e42a84748f7f1efc0635191818e1ed4474879d00f1463e031817b02bd46363248422a317161c84351898f4221623c5c0630f15461e3da80c6a30b0c2c1e050f3a1e608fa469c8ed11a61c0a8acc09b22b21ff28c1c05b033205128bec06322f946063d0880ca2ff03c403ec06300f945f601f8074a2f705ec07882c1220545e60319110a2ef018c0208076a2eb161c23c510380c6449444687fd047a004c0039102a24b018c3d287d32249446e88d8242904f230441351098032031c8848786900f22344035173823245b28b8c2d90d9145be0718486a2db01b40f8816aa2d7077c045916a9067236441948439056210a8b5c391035620a48b4c88d0fc51ede3db80c6a217031c88581aaa10f031c23c90870f69459e8a181f8a2cb018c074809b00ee458e3d087aca2c312442a5851e85170234145515f8f9e1faa8aec85f10561eca8adc80722b322343d8478f8f1e217a873c48f09f2439a3cbc79710d11226244858ca2af1c8c3a4515591e621fe476887e91bf238446f47bd8f7a031a8a9c873113223e2431c8ed10c5454631b86f4a29f1cb42a8876ca29b188c83748ef91e223bc87147c38f8623ac3cf514b88ba03928a4c4690af5029e07e80a6a28f01b40f7833f02d120064748800a28b08242f982448ff323643fc51438fd61e8646c87a0a2830194063911d02c544fe401912105d51eae47587aaa27b418444d513b8b9643ee38190fb113544e63fb913791d6200a88dd11b0ff144ae033912aa26b075488ac0c7013a1ed447487a8814f024402680a68feb1a045de479190861e3e06387910f7d1e163fa87fd0f0a1e3c3ce8841222944ce3dc80c68f17031c3da87b90f0a1e2c3ce883d222b445403c5131818e101c3dc912f91b220f2896c7fd111a2102895c209047d44a61e584db0815449e08a9118a24b01d4002815ca22f445c063512381360ba43d5912191d6202a88fc09708ae039288cd119018d1f3e46c87cea23b1f3c88dc8d90f7144663dd909702b9445e3de82ed85da20463c78810a22b002420347cb91d21f2a889c065007e03c40bd911180ea43b606390ed0f391f8646087e0a1ff43fc3fa510f83ba0572886c8e90fe91f7647587dc907323a441c510b8fba442647587b6a20f1f9c0fd510581ee07e406390ed0fcd1f463e888c10ff5440e0ae807522031f2c87fc8e90f3943f63f488eb0f8543ee47888d0a1f303dc87750f78f1e1ff287ac8f3116b23b445a50f38ffa031c3c787bca1e3082411e50ef85d2031c40490ed91d21ed2466c8f70dae1e563ca88cca1d703f404250e98e461dac831d0630e8d419e391906690431a9c3bd47998f322082873c4b121cb21a43a587978f2e23923cdc79b11dd438e391876ca1c3237440ac8ed10291e6e3cd88db0e95437e39d871b06ce1d6286ec71b0c821d5a863c71b218d436e391874a8427084c01b50d990ca12c286bc72f0ed9206e478881aa1ab04fc0e550d382b20cca868c71b06e21d6246ac8d50e0521964708864a19f1cdc3bd50cd8ada42f23ebc7970fad432e430887d91e221f2864c87d11e2236a863c6350ea91e4e3c9881f06654316381888111c22352861c86110db23c443650c187060e1419082a0902f238440b50bf878242f618782fb01c942ee39a84f12173056427050b785b60a8285ac70d0e0e140c3aa50b38ed21b5447788f1118d42c63a388958b16122646f88e11129120624080d1091142be38e85db0ec2130a856c48d095d42ae00f803307ed42a61c18387214f025410882dd054142961ce8382a1030f6c84050a3812e117c1ed842ea1430bac3fa88e91011427e066909d81a215da84dc46503e215da411c8e91045103e038840ea13320fc84bc8c10fa1085606b80dd006d084e10982150e314256038845f081d424e39b85749ecb1bb437a82d91eab11a40724f2d9eca3cb42698f54a1231ce43ad508f888611da443c8e9110d1d7638d875ca11b1c6c39b8758a117116c243508988e620e4843c8e910a9421639b873d0c85420e16c86c6a103025c22f8426a0ff164c3b15077812e0f5483b507d88b215e603883d3082115d62bc80e10ae941ee0358459082141e60358105010941de22b8426a0eb116420750738e5213ec3a55071883a1942837c7490b9641b646e889d91da2272835c41d0a4541a63079056a0cf1d24832c76b20c7236c830c8f111dd417e39384f30e954176387870906da14243ac505b825206fa6f8c4eb1be1416624e849f006d415e10b82db04a541562a584910a39414e66984ef19ad414664184ef190d) (q (ReplayFast.packedGroup 6 0x104964c0f300f14b1e2dd8664a58b0b0c961c7bd10520e42960c54503a14afe0208407257b46ec03b52bba57639a40748ee2a57703c40758e38a573013405452b788ba1b0a95ac0930ada15a40728025037d4ace296905aa56316ec36252af8d9a179c34c52ad813649040fd52ab83b201d2954c36902e14a9e0f1832f02b948ee338923aa27f081489f52a58f3a01e2948c16d252241d2951c1ef02d54a862cb8762a53f1b9424351e38b86478a94ec5170aed4a6e22d857c8c0b18143058718a533015405452978e3e1d8a94ac5470ec54a4e16b8310a5230cec1a3928f87be0f7438c510b811a0b24885528da1fe08fa945d12d047d4a268e083f6a50f0abc0555285917a4a0e440851ca5031ab43bc527f8a9607ea93ec19522d949ee101917d21fe08f293cc447113149de1e99074a4eb01b40f780e4a4e700ec21b927180ee458e8b1809ca4df07c40b4526d8b6a176a935c66f24d31a8433452678dd21d8a932c0e9007601da931c2cb226549860718482a4bf04540d5525d876e0c6c1c3525b8736039292cc2d703e6472292bc1f31ea949560818084a4a71b1c36292518b7619aa927c58908e549361e38404a4971a8c0725249823205c28f3c1ef00da479a923c16b248b00cc207524383f60274920c7ab0fd1485e2349216a47f0d4c1a587189eab0b947aa523d88ca105291dc5b50cd548e63e287aca46f16ec30c5235823205aa919d14303f548c61e9922f88ca103a90bc777242d472e07b8043239548b621b809c9e173c2c2f58f18a45716240fd52298fa20912913c459090548963738762a4470f4c207522187a60fda90fc03507f1487638d8762a2bf161426881fb22be057a90dc2c10bd21b3c850823ea433136c0b151079132441a8c9c8992325485e17286c6a42b12b409a52138cd616d42e18234a42307bc0b7520f8eee15fa906c2b10ec5482e87f91b0a4131e8403c520788ce15e2902c5d70509480e0288084a4030f1c20351ff88b2105a8fec5a520dd47ee23380e4a27f0afc89f828ea3f3215423951f78eee0b941db487390e61c0a8fac87d0a3947ce3e5910ea30f461c3d451f18f4201da8f7c3d307f147b608080aaa3ab175c1e983faa397026c8ad828ea3830f641eb8718a337078444c519780ee44048875195912e162a8c7c14b0a8e0732891c0ed008a448a8c6c17b221d461e3ed81aa86bf1fdc89b828e86af0d5c388835ea25b44b420351238112448a878c08921e144560449114a1e7019c879511b80ce446a89ac0eb226945ee0278084a2eb03ec8e05165811e466a8a2c2c123291e4622587908f0b01a43c2511383ae444a894c0f508e523c6223917491db0b0c17748eb811e4632474c06922892386226912891b302248b248d7a0a6338246ac1d723a9234603891ca919f075c8c748c583ae45ea461c445232d01e6031807880f7018c03d407780c601da0d5c08b035508f6033823c835f022c0d7440780d2101a04dc089013510860478420880b01a4202440b80d2102a204c069081106b604581ac8483019c120424580ce0912121c0670485058e032816282bf01940af416180ca05820aec06502b9107e047841e813b022404e409f8112027a460c46d08710a3e046828e8847023c211428d811a0a3245ec8e111a922a647088a890e32384438481f91c2207a44fc8e1113d213e476884e8f1323643c448ad91b222b243bc8d910ed1fce46c87f28f8b23643e2489991d2461a3c1c8e90f05211647488bc905b23a442247d9905a1f6244bc899112d221644c888490e722644394869913221a2429c89910a522e646788b89157233c4554851919e2142450c8cf11411e36478878c916723c445948a591e22292415c82b118922c641588b0911f20ac447487b905621ea42fc82b10bd20de4158836911b223446148af911a22ba445c8c1111521e646088788fdb23043f6478791d61e1a418c8eb10611fc647587f08e07235c381478d91a21c0a00cc78d00311e263c480188f0f1e1c00c47838f06006203ac0f100c601d28d8c0672361443e08a8065221d47ae2a390d4a3cb07548f251b588b246d285bc095216d424638d9090a0eb01c483a4427812e109a057c091015d02ae04880aa8bbb1c742ee506980de41a2214c097085110b604b842c84a701bc12942a1812a0a823aac71b0ea9131638f84c482d301b40b4417180da05c2056c091015905ae036816a8bb71c742ed45e38e3a178a2efc71d0bbd178638e85e089971c7c26544c78e3e131a261c71f0985132638f84c88eaf1c6c3ab475b8e361d6a3acc71b0eb1416e049905a837f024c0df441380e2104a20ac0710829431e39c90c6a3d30f6c84a505780de415a8f3c2e52295459e0c381fa80eb459c03a51e58116043c0d551e38b8200da8f0c11902db01b40b651df8cde1bd20b7c06d02dd02a604880a8a2430b0c07b82e89007448440150eb809a01ac8754411804a00cc208441780e2105a8eec673056d45a6350877e9053223441447fda2d21ff28edc70f0ef947662a88c32909720ac42551598f521f6e47487daa1e30b04076915921e1475e04480ed008a026a8eac10d02ea05728e9c09303da47228e8c165025541e60299078a39f0b7c36447bb88ca187211fc067047d02160358084818f1eec06351cd80ce0cbc88d51cb820e116407251c9820e) (ReplayFast.packedGroup 6 0xc6c1c1547783d2064c0b55475840651ce167823ea8e311cc904d20910b151be0118029005e00d482c84c6a8db20cc424546b842a105aa34c467082d519e06880cf0eee1b22a32c3d5084d456e39f877a8fc71f8c0d580050026456a3f1c7e30fc2201c3d7828b000e026aa31c51b035d456e15f915aa8c3077408a8162a8bf01940f287bca8bb0f8c38c545b8a5e4202a2cc2c70489515e02e83f89bf704940b84df787e6016c2f04def88c619741f184289b531c9c3948721196a36a46f78569075a1df26d4c7270e5232d41d687270df21c8439487251bee32d43bd867d0d620c6c6fd838107060a240d48da920d641c4a2ac8b91105514e1b183be95472a8c0988b90a8a3237444e85c8a89f1a9ca26c73d0ef1512e24e83f88dff1bfc19554498b4e1722870c5450b39206639f83a30ef91bee31386fb1142172c37b86ff0e92438419546fb9032238c19586fb0e9151162a694450dfa1be4a23c64d21ea1da2a22c54d270e50eaa21c7230e8d173637e84ab0b9951061b88756a87f1d84a1ec1cd03960154055534d8bba176c02f934ca6a7169c9a9864ca877153428e54398cfe16b432654378a0a4d1aa1ac059015d494604b809524a150ce1de943185ce1b5aa17cfe31fde19247fc48cb913e232aa16c5070eb150ae048809303914a369468078a85321b427048218e7a2082812c46d083a4092767c0970126150429b4ecba8523b3c2188ecaa85310cc21a8f8ca84f1ce43ab542582b23e0aa11c6e1090d5086830876aa4d319bc934541f87d25076381941b90d212baa0cc8690e05505e18586f4a82b19ac336866f0d8d504e33e876aa80b14f4a0254118cde19a2a07c67d0ef5503611782b2a817024404a830527e1502634d888d0f79501e2d385caa80b025c04985690a6d500e20e864ca803107428e53ff89ee4ff624784b0a7f7025c049853f27e9434e39a90d2a7f3123427684b0a7ef1074329518f812200ac00e8093231e07229fac49b0a714fce3b081cc8bf317e438c53f18cee0ada96ac44b25a91e663cc8748a4d3025c04a926891cf1ca447347938f2623d29f7c7990665239e199874b0f331e6447353ed8a9a147a9f5c091012615140e653e9917a23d29f3d10102b94f9602c80aaa7c7086410d8718a7c31c6410d8386a7bf023415f87bca7bb112c1e5840b235a108a9edc06704061e0a9ecc44f079617cc20553d7822a20f29eac08f089a22629e9c2cd03ce44ca9e8c0ff054a02aa9e7c72b0ed54f3623384149e973c1c0218f4aa797189c6c653c98c4a188c6c253c78d0e3662477c8ef11b54f162d3906ea787123c28f53c18c4e4efe2e793bda0da1d229ddc5a70b994ee682b8280a76f4e8c0728093070d27fe4f083e913fd4ed621984311d6d4bce979864ea7671b5c9d8c79511c54af695e8404a2ab455428f52d1888a4b4420453af8c9244fa9d6c03b086602729d5c51b083d4ea602d814aa2b7026c8ad828aa74f183c12953a58fc21ebc04e525f83ba497a90ac04924294e8e04a82dd01c91f0e25687c300ed4e8608681151d4d1f0e3e18134907b019441e519da33a0a2a9cfc05f006d4e76102828aa73716f49ccc7410e314e5e06880cf0eee1b12401c2bf05d2200c1455395857e0814147539388a6179c20353918da20bba9c7c1e9024205c29acc45f26b14e36327938b87164e261448380a70f221447c888311721a0432693858dee1da2157c2af270703fc0554693872e0c6c1c045598ab21a4c3b4537da6fa0f0a9c0c46921054dfe284875ca6af150c9ab537da4b216829b1d36326e94dee2d285caa6f3123427484b0914b17dc452889aa6eb12349ba513b8b4a44ea9bbc89711f14dd6274914f09624dce43288f4a6e314249b7c5450b354db61b9936b85fa0f0a9b4c3710eb94d9e2a18762a613150c261414f8e764c220a4c14f003e05229b2c6810ed54d8e1c583bea6c30b741db535f8936130a9aec66f0ec54d6e1b98758a6b30f6c20b53578b42166c1e19259077d4d5633c8762a6a717249a8c89f116d0ff633a86f487eb0fd401183fca69f01649a6c3d507ed4d2e3aa870d0bb94c0e31d9302a693220c428843ca68f14fc24d84c4a68b218c44e85c90dfa12ba9a1c48d10c612ba9a0c49b09914cfe38e8762a67b0c2c377532ba6564cd299dc865095d4ce638985dd0bb6017c1eb83f6a66f0a641c353358d021942999c5b50cc94cc63858762a65f0e2c1c1532d8a824c9a995c8b310994ca6449858aa64f06e429a53258a9a1482991c08b011e4b7c24790d9a1b22202990c6730ec54c7e18583c2a63b23743a5531b8b7216dc01b5319893614ca98bc08f011a1942183c2f5060d4c563828762a6270394988c47f0b394c3e35780e4a61b04fc262530b86de0f0a984c63b0ead4c1e14c8666a60b06640e553038b6a1772980c29907014bfe4288882a5fb0c1437852fb84220a8297cc08f01124bba97bc08f011a4b8297ac6530e8e4bce46f88b6a5e30bf41de52ef88da10ea976c77507054bae8b092e991024b9e46f874aa5cb0e743bd52e388b611fc07252e18b4e194a96fc48f0a454b760338841225e43dc899800f047d4b6e047844f113149060fc924101354b6602c80a89f1307740f081df1f114b5e3d5883aa5ab0f2c969c40725a346ec03c52cf80ca136c470909902c54b361618390a597))) (q (ReplayFast.packedGroup 6 0x19463288a12aabf11a4aaec2df01c9284e4b586771425556e1c583c0aab311b42c55551811e295c82a8a68aa9f1c441c0540f85ce0f02528d3f90f2e417a4f5c72721ca4fe24bec9eb12f619c44be46518ca2283c339896a93d719e43398a828ca3278c3b0808b011e0224328896b0cf2503c45b88bb11be214c44292f9087a10ec1f3846b14a255641f49551150228f44f584c30916126c2918a6293d7139c4f58a7d0c4e510a528c65112d619e4528940f811e023497b9335150d29464f1865112d619e40478089117622e442988f725f210f421d846b14a21a0450f4a5193f615243b08a1f0ed252a43968a5d13d61682328c9e3011e0234528867912c60e74aa7955d11ca22ecaad940f0ca155762a4808b011e214c44292f90a4225dc2b48974aab71c8439e8737140e2604aabc6250e91553e047808d0efe1df433e87210e7a1cdc3288a07130222dc312954b91be1d22528c6450d96278c045808f0112023433d954b0ca622ec429888525f210f421d846b2a9e5564aa895570a4612445285559929e438453955578ec20fa4aa8894b14c628f4aaac1b92a1155463b0859caa9f022c04785490a42553caaa85692aa20e744e355559392252c531839d03721decaa9c7112149553e3bb95512a9e2722aa8c569138e553e17e83c0aa97022c047808d0dfa16b42d38a07139a1cf41ce877b0efa19f432888bb10a6221497c85232a9629caaa6c6310eae185430984652446095c2ef49eb93f6140c50083e913d5552e2b48a64aa930c6c1ac554786ea1d729fcc13127f155162818758aa874ba482a554186e22812a9fc73928814b9639e92e4aa7b0e8c8ad47b98f72000c00892bca5634ac4120553b8e2a1862a9cc5b50ce21772a9bc17b0c3554d636d93b10e9954ce0798784aa63440403b552f82de49240d3552d820202b2a95c46305be19843614785a5621e12a94c46903e61ddc2bd545984125162a93c05b029954961f493baaa473c9c74555218a861312710c7310e4e1cb47104e539e4e394c793817d1cc9547e083859eaa3b546c6c8867f1b2d546e34386811b155466576862515cd545e1c382a32151545631086271b1d4f266c393c91b01236601d88d89eab01ac07e8f54aa27064c875551184060b3411e52b981fa4ae2a87c04f023206340a3550d96462cac1f48b24aa1714f4a84c49b0a69541e2df8036a0c71c8c8318768aa0b0f24218841eaa0717f4a3450b7842e42daa80c04b0b8e0fb2a7fc4610a5e15eaa7ec545298153ee0f783b68d83083c12946bf8d7e038c36054f985320ad2452c5a526f61a1c4525087858603ec3699086a9ef13b427884f31bb151460298084949f1c942d294510e9128ee5278a3b09de28c2527c4f509d6293aa5ad4b50e91244e48984e9121951ce2f99472a9eb123c25754f38f361da2921c043248553c63fb823ca53b165494e54e184ee5382a77c52f037d53b62c08482a9d7075c07b883ca7bf1f4c41492cc900f0a2c40393dea48303ac92044a5894a1c62a74c1e529cf136c0af54e5a0ee538e9a383f6a9c309a42ee54df894e0fdaa69c1d701e2534a8f8d1f10fd55376075809ca9b71f143ef5239808603ac91c54d98bd60b0407b92dd0816004400b947aa9af06640a554d5865e2312a69c17b29a348cc03b54cf8f3a01daa66c5b30bb517d634385f4a9971c9c3a554c981e60b0444c883d0f3a001403b54c7841243ca895c2c7225553164779156a9871fc440554c18cee1d8aa5fc7370ea952f6358877aa97706e4a3c50dd8e7e4372a5cd23322f952de2ca8482841b14bca32420b841a082c3c654b58f1a236aa59c83f225e425c899800d02bd52c62d985dca26b022c89a51a3908e1fda30dc2cd2345185e30d870d0c2d3e8e0eb8fa2a95f004420554ad8f960572a55d4510e9952a63918768a94f080ca3d54898e7a5222a52c0dd00525272a51c3cb083d4f5e0ee93d6a94314fc3b15239813a48e409a549d8cde10a2a48c31b06b94b4e1b5948ca563005c00392d293c327844dc4a058e6e1d5a4f0c37113c21d5c39c92b1140a5244037949d1fe9527e33a85da942316942e449ff860a0f0a4f0c9ff13f22784236864114214b5e96b809ca93b17ac81a549b8e760d9c3ab5499826212d295fc3c7257d52561c58360a563037406c949493ff27fc4dc4e9f90620faa4ffc37113fd3a5e038806d00d63a7c72d84d31d2d407e30c92b10c3527fe4ff949900da01c4817901f1f06134c4f7549981ba03643ac94958e6e15f2815ce8b02fa394a4ffc9ff292a40aa799c1751ca53c9e799817b03023c9a799cf3302ee3db2a4bc2450fa2058aa4ac0dd01b215f2815d02b06e226e2815c0dd0196120c815549381960374241549180e2407aa47c76d232b465447c548d8e761d5aa45c5410372072a4ffc73713fe1d4ca2089b8a91301c403786a70c35521e1ce83c0a90b15043b150dd80de01b41d68fc586360d824ffc7370eae27fc06e80cb0c82121c485806d00d63dfc744817b1f8927fe283837513fd405e2d9861893ff037439b80cb0052006c3ab90dd090e27fc31f83fa93ff405c4f4863f13fd437639b90dca84703740659422a90701bc03683a306ad430e2469481218642eaa40c13126f151fe3d1883f080a002403b547d8cc2198c30952cd83b24b32a3dc2c121e51e163c2823ea8f3) (q (ReplayFast.packedGroup 6 0xbd4ab0954f07624c4cad5964b289e2d8c5ac8b5d166e13d42d68725062a1d2c46e88d3091a2d52989c0970a7a4c54214802926255586ab0963f16fe45445af5561acc258fc5bf915105ea590c5b28b6316a22d6429e95cd2ac21c2c38287070e3a06ec1c08b5b076e169c1f496632cbe13ac5aa56638c3e188c5ae824f0c315986b1f8b7f22a21604b31966085eb033c07182f508520adc01180a8a2a30c145d082b5056e015c05480cf02024542b31c3012c795986b1f8b592c7e2d7cb1f8b6316fe58fc27a8b5b16ca2d442d383e92cbe187c18082b5056e1bd411681010151597e2e4906d2885597643484b4acb75494180821f05692dfe5bf8301174210a4b2cc3e30c7a4d32b2bc28725720aeab27c3e307aa593631e85daac9316cc31785dcab9b14f43b14ba188ae57325bfcb7f2c7e2da25bfd6492b560c145bf964f0c8259325bfd6572c9256ac18282892c7e10645bf8b8707d22f045e1872317421d2c46e8863096a0ca4b29c74b11ba227443185cd095d2dfe97088b71176227c429965311be169c5c58b8d0e46596459d8315117a12345bf5659872e0ef41b2874b09f22a72b2bd63f16e156ae1ce95ab0efa14a4aa9565588ae10a2b29c3e92a4a10f410f8099057559463118748ac9f18d4a9f564d8dea1bbc22b91ce9a43293c690564b875a1cfc3be5649ac7e2d4c144963f08322d7c5ad8b5125c20fa445b88bb113e214ca92843d043e0264b0c55e98c6a57a2707c3010de937ce70784e91be5591e1f490acac8b0c6c9cd564387b6117c21456418e2e0e0ab1fc5412b7706e4add563d845e0ad2ad3c3d52b4d49760df925cac771c441c3554faa9e1df2b1cd0c5287558de1c081eb037d58d618082b6a2a3454497e5633812e416426184c507aa58c609d8036ac5f1c9c3948cb8ac5b155c28e5573812e00dc0a29572ac57187c18086f2ac5303841db5627a192148a6f5c5511bd558963138d94abff008c1ea95feac471c8c973562186c60d5aaffc4c30992141c680c11b028931f66858d251a2a340463e848f2bfd4ca643f9328ac3f00cc011814aac3b13d46ba561b862a0caab0ac0292c29585e2479616a1cf04c4873561986020aea459c8b3118d585e3a588dd10c621fc25892df025a06a40e7561581ba10ba3c0c3ad0f01584ea1d854d110a23e43b454b58b5a1c94a5a47818e7e1e02ad7c5ad0e5656bab08c4b32c1f21a4451560d8e7a1872b05c3e307aa176a5cec5511739582639184f52c0f4ba4a1d56058c4a57acad8d5b111e9580e27a8d789be313d46f850e98d0e1894874560183d204840df55ffa0aa0c54afec5ad21891c0638084b0abf70f9c2f050cba0aa432c9bc5595873a5652afcc6270dad57de0d49479872e51e25d0c4eb17414366a1d848f09ea4362aa5d54b116d57d646e874cabe70e2c0d48382abe318c42d995e8ab4718fcad154cd8c625332af7c8b511921b52af6c6312a7d57ae39586870ed157a639c8612abcf1a043478d8cabcb0dcc1df4f8782b23e1aaf1c6810d1e38526f0c6810d1e3782af0c54d0aa236eaac7c4f72b1d577e2778d449a57344c6948cf91a56573c684543b891e50eaae7c48f28761c8cae755dd8e6e4a02aedc48f25be432c2575315a62a4a02aecc68f20cd575e9a288dcabab0eb4a3c55d38e220e0aae8c0fb2325573e8648748ab9b118c37850e5a1ca12d2ae5c4f509695726a9781a4ab8f0c0c15d55afab5e1952ae2c8ef0e9519562d6868f0ca9570e340862720c5570617e82baab7f546c6c955bd8c661772addc5350e121d8aadcc68121d11e6e3cd914eab6f4cd434095b5917223dc3b555b384661782ad8c8df22ad56be45e88b6ab5b1a1c9e755aba62a1df2729ce5315c556a62f59062ab4f08bc2f055a586ca0d5aad1c22f0bc5568627a84e914b5567e391906eab3b23743a3559b845e0aeaaccc4e919a5565e16f86eeab2b1dfc3be873d2a55564e39b877cab2313d42748d62ab1f13a456f558d86ea143299dc48d267622daac5c2df0d8945468a886c8a8e303d4a3847e385861f8a956c0eb255956260f88170a2bf076c8af5291832a4a42885c1df221543c603390f0914b18844524a4f8c46293aac3c0f70135490e07592428beb1cac2fa547f81ea51fa9c8c0fb27214f4e03393d2a2cf03c48b352d181ea4b42967c1e5259d4abe22992aea56b07b495a51cb857e472aac2c10522f545d622491748f2303d43c84f5581223d52a7cc67329f1560e022809ca88b1a04a22558183c2518a9e5c623279548b6077922caaff010c04d527381de49ca478c0f911e123b607b88ec91d7112c47548e9859623a2470c06911c1559e2a09566aaab14fcaaa550588865412a7fc1ed29fd53be0f694eea9bb010ca6e542d86e650b2a3bc12128ed55f6310937aa74f0b8c9d351f783e647da981c67526054a1e080928691ab019446a53338ce24cca959c1ed256555ee33b866f2af255ec06880ad01565594011842caaf719dc3379579085610a4ab28023015d55e65099571015555de02b8234aaeb10ac214849b2ae70f542645327885610a41f09326aae30084011956f8542038c214556d8ec21de43bf870f06fa14d2ab5c5f30f0955a6045808f011a21f445992f70ca6299437e8522aacf06e429b55658ec2558e0dc95618a6a1c5c1c34a13819e034415080350851) (ReplayFast.packedGroup 6 0xa4254842a965334745944df388c610aa68ec0291a2b19d4ab84c7d873a1dfcaa784630d5e5a442174b298032592ca278029083210ac21680e301c2118c94095dd006a00cc3bf87110e420e7459487610cee55ec1508387035206fc68a8c7d1a0e13d42758c349a0f347431196171a0d347668e88dd0e8e30746258d2587d2576a68ec87f25be2fa268acd0d2c3a37ca686cc5f2c2e310a594c029003210ac231877f073a10b4019802308ae2e84376964b01c205c4aee830104ee09e42858b2903463434ac88e529a1b068ca918aae9653592c0708171034a052a254c6771a49006600c80290856115c3b0859d003219dc2548c069397223442044a98052006421683e30856118c85184a92bd219dc0718035054219d420c89cb1652169c686968117fe123c32a8bd718a20c5439796389a1b2fa432a8bee965335a432a8c5a939719dc60644a98052006433b8419095231b468e8c468953106401480190cee55ec33a842b08c610b401a80e305421d844e580e10ebe2ca468a86932cb61c8c9c5848f1a1a169c60a8bd307d20c543c684a910c212ca9c5cc4109ea1c8c6098bd107d20c543a584a911ba218cae54d15806a0a841f183e12146345492ed645076e0e0470dc711165f18dc3094b29a716317a4e5c4190856038c216803505422fdc3498c4d18b231cc59a84f517be1ca4b0b40198052272c00c432787d234f200cc019165200a41938b2e99e304c42584b2f8ab643845974b29803200a4594841918da311c92e8cf11c35497662987232876153427a95cf110a21fc30f88f9112634ae3b496510b1534766298cf1ac1231aa594c029003210ac22b846325fa1064215845708c658ac6954019803200a44e5d3130855195624785ad0d1e1cac8a88655116e23cc45e8d1d0ed500660149571005233c42ad83270031156e22b842a80331064215842d01c603842318ba1006a00cc1e282a10dda156c00c90e11665006630f89cb0616006427385990a8a49724e5d0e11651156e8708b34864f00a4b2f4019891e1c8ca2192e711ba236c44088632ad2147496f84b10ab604cc09783270356234c3f085b10b4e272c00c565f885634961808ba09a2b1064b2f8d0b1a4a3452b2fc4192cbe300232ac5ad091e21fc45a88d325be5a2c32a565fac122fa2692d43b0a9a221447c8d252cb31a3c39587689a23510c46e96751a2133c667880292cb210b2678c0292d1233c2b2dcc4b091e5a3c2d38883110a22e497082890d262f7418a872f0e05581e18a952591a64c72a0bc3e926894e2e6219609189d34be12794169a1b123c2d38723287615344408883110a22f445c88f906264b849c590e299e333c4014841917ee2fa45f5960917e933c60148cf1060a2e842154cf1805234346784d1d87160c4c1c04d0d883210ac22b84631a1a345468e8d0b28762204441889f11724b84144965b19dd343666b872309ea581c68285a719d20fa4b15965e99e300a420c8d2f1a2e347c27a8d0d19e2123c1f484af10ce228442888b92a4a10f4970821f01320a2415c5691806a0a82b45c2892d1555c6b279571085d2b065ef8c3f02b22b02b47cc4b2876315ab46c4630dd95a2e0d48313070d5a26b31842aa4bb06fc92e8384aadb136c76055658ec2559499384632ad95a1e39b95932bba1de42148def07c214d41bd8718ad0b0a24970567d873a553ab2ec8af108100a601486772cfa5a12b29d65d114512a61f485a70652594ca9284a921f55a1633b8b20ad070c2c379568186361a4c1cb873b06ce42dc1ac567f8aa21da2b3ec76110a65592b3dc73b06ce0d628edc1bb0762476c29a514d8b4a1c948a65679862a1ccc3c6567784ba1d5ab3ac8b522a159ce31e86f4a2e345c437a567189ea2dbab37c36d0a1a1d52b36c131153559ae16f8380a3870c348e156698e7619041b58756ab57093c8db44398e6e1de2014c029087256ac58f8541262a4c9ab28c46b0cfa1bb25bfc7252ca110e621c956300522dfc592566788d619f437855d980ae02ba5bfc4392ac600a459780290872558cb218b7f2c9e10a422b84632c6a5984599846308ae1c743b186ed0a52187c1c2838b166a57645964b7f805210e4ab184192cce590c20c8b2b16662cd4a86921d163e14a43498b7f070e0e1458e88f30e2a0e2c397876b0cfa1a3caf48b2caccf558c5958b352a1a1c8c58f8b7f11ba1d2c2758b2696ff169c44e88b528922dfc32656658e225102ab1c5412ac551761f0945cacc70c2c5d056618c761bb2b1ac62f2c92185c12a86f2aae3115c23195618c7a1bb28a8c5ad0d1e19325bfc61f0cfa4cf2429d5792ae110e601484392c7e2c9221cc02922a22dfc14484192ac258fc597963f16564b8445b88bb113e214c591950d0871505e3a095488873512421c861f08d6505aab0c02922a22dfcabc828908322fc45f18bed2ac22c7aab8c1b9039955be24584b0aac30fa497085410372073c45b8535025a219424584b2a627115c23186410dd9454601880332add2dfeab8964f0852085410d821107ee178217ac057015100a604b963f16fe0bd4989921d0a520e141c3831b2ac24544aee842900520c1c07282b70202190437a515185ea45441db5561819a03842148023015258d2989d3132c7e5584ad58b52aac34c4cb1f8b7f22a22d4a989d63f2ac256ac5af8b7f2c7e)))) (q (q (ReplayFast.packedGroup 6 0x42dc1b0954902d6065431a56918a8e4134b4884c9027e314c5f58c41182a2adc61a839d20be553c3bf88dd051219f445a9070ad234134387968917d55a2e09a90fd03f55a261ce877ca09b151c826849b27f655540dc853908c255cc2be56638d0211b4b31564d8cea5932b43c3d508515a0e34094a8a09b15d482656778e3a0c842dc8718aceb1074a22504da09a303298ac5472629597e12b8756aae3152c9949054a24f0194893504daae24134aee965f17fd59862368d6ea09b5984ab895dd188e153482655ed88da364a9c6c5ad0d1e4e349e7504d97e231a46358c1908da57b435f8c630d0e12048265661aae25774b308c471892304c340846d186615442779663a32a52a2b30cc072cbf3024a22841d17f1596e3a0824f0b6618cc30a5571aae23162ad5c7412b5555c6ab88c40aca31c3c25b8754ac730e5c18d83612a920d940b556318a8e1c4c2dc85b72c621322ab8cc532bba315460a841d2ae14c4e340841d20e24c4c326828907161bf41c281a920d558d62ab94a8ac5b4ecc8ab56158d0e189436a538986364e22affc6190c2a57a6233840eabbb151cacac675267d55ce06f81f3218155c661a84910aae4e1c28e45598d021cbc8ab906711ba238c46d838d071e22d43ca9061266a193436b86d50ab216c407d8806a63b1244b164c7d8e760c6c1c08383216e06c40da8c7ca62b141c31a53138d02193437b876aa4bb18e4a1350a38c724242729c12d0395386e1448deb86360eb41c04d2987c6176a429c54110a6558a68fc15906e23e0a68ec3d50859346643888809a2f364c3138d829a2b5654b3e4ccb8e461ca46654695858a43ba254d0b7236d0066b1c842b095200646034635827e132a2ccc67d0ddd006600c86950c6a150c281859908ae156c214849b07aa4c2231ac6350d2a10ac216802307c200d422b84632a864c4c33b823501c60f8c85195e92836094caee9571083230345f58bef165215345f44d118a9a37aa31ac69500321c7c29f9687003214fcaaa8695093614d4aff96430852115c2318d110c6a1ce430b96770de5344600c849b0a7e14d434a95552bfe10a49898677083255546068b6f16e62ca42a88b2698fb0d84aa4836d02d51a5600c96390d2a150c2ad859c8d2b58e421683d507c2008c01a9615003231f4b1c842b08c6115c34a92fd1a211a56b1c80190d2a10b41f083d50a8e132409f80352c2a008c28996329667097c30b46958d2a2cca2dfc7410b7e1c62688c69516c531f62a3963317db132409f851297af42dc1c04b57870e0e0c16e82a08d2b58e400c8b570856115c23192fd1a1e31f421680350856038c22b846325fa0a8434983d507c60f841e280231a2a5854851871f08322fb42a3963309921d8c273812d0ca24bf468885a725fa345c3918e530e96237446d88df102a22d440d92e10c9a1a545eb831511a60cac1108223051620143fc912b066a019408b878897af2f5c5e88d1f17a5345e97e8c0c9a233184391874b11ba237c6218c4f116a34748a88711165e316a5f6c42b085a00d41ea83e1004600ccb0a8bed0ec2598a5f6d5730992130c0cc931e96af58e4b0a8019085610b422b803500462fb468792810e4210645ab85472c664c54273867716b31d2c46e887f17d62fa482a8be696af10645ac8b571a522d525f6d6390856115c00c8bed1a1f150c2ce4bedac7210b41f183e1004600d4215846301c2038cb0a90a3003210645f68d0f0a8e58cc2738ce30e46394c98e871f116a4b84144925d19b5343e019871f037e2d947298b5d2c8a0edcae98b2e97db58e421683d507c6008c01a842b08c6115cb0a90a300321064b2885472c66139c5f686771a1e2fb41ea83e308323444391874b11ba237c45a915107c6106468b8d051a32347e70d8d1c9a2f19dcb1a8cda9a2319dcb268d1e9a1f345c68796350bb6187c6884bed80522fb2b28c42b08c6115c851841916b22d6c5b28b570cea58d42a68b2916b9593e38a8380891312243a5563980321c7c29f87630cee5554590562ba0da1d1aa2bc53f0936130c9a383d528ad585e2dc82290bb957ce33a85b30c5e176aae7c3e7025a1322abdc31b07520e02ab4c71f0cee52829dec53f0936017c02d84c89a3b153444088f5264a3436af990e2805319d4b274019803200a468e8c2a805334340149569277955c63208371061609faab4c42b08c6115c3209682aa971a3c8a890f5279d550e33a9660a8371c6c18d873b0e3134360148d15277a343400c8029214610ac21680e308ae118c01a83e325fa0a84a0d92fd185d506e22b84630d264bf45e68729062a115c23192fd0832506c597871107020e1c1c581a92a8621fc611852309223082aa1c81d11ba0cc43a482370c3e185aa0dd2fd184e30c47298c28a5fb19dc97e53bd8052006421584a917c94e2e1db83809ca71c8c311954b22a10e2618d83889be74ef4a244d2989de550a594d15121ea596200cc0291a2a00640148df31651348618a941e96532ca400c944f1a1a34a468d8ced07d23482594c0191a1a00a47298d151651394e0148df3abba10aa686c029073a37cc3bf4d07a836228a594c0291652156c00c842b085a038c06880350066008c68e80ab05424a04390871101c2513c20c8e530ec216641c384e7035206fc6868d071896576c1f48cee9ca72c7c2a293149a3b) (q (ReplayFast.packedGroup 6 0xf4c12b8618adb31c443ab56cda6c20334a1f5361870e4d841c156b98e5635725f5c0210062564232acc6f0caa1cdc5f593138c7e5102678c3ad18f9195662c8c6f19e22facb5c96812bbe18d4b6a8c53182a309462a8bd3062a1cbc32a8c410a82214c2a496dd11e623d440a88632626314439c87570eaa0dcc2738ab7026212d419583e72d994c4e2d68b29117a1064b6c4655891e107432a8c510e721d5c3aa837309ce2adc09884b110ce218445c906110fa4c4ab6cc48b0a715ae633a863b2cca5ae270bc67f1c2d5b5631f8c6e99e331bc31a81a903722facb408c53184a305462c8c4117a61074247831525be19544408c5110ca18c439c87570eaa0dcc2738cf1156d598e16983809ca7394c258504d81a215f2637c635209a5b640dc96d528f22c2c42985492cc6315c6178c6b183a31cc6378bdd08da5b7447c88970b1613a461e56dd8d021cbc3b456638c6a41340dc96d51616214c2a494792db230045fd84f52dba3024b3187290e96236c4729061112e5a0c2c5846d183d598e5e5966317bd5b766658c69183211b444a4b0b873a2c2ab6ad6d517e95b6e1db90c0adb31504aca56d788c210a2b6ad04d0372150431a8beb17ca13d45f387270e9623744318e5326f1214e0dc854110a614dab69c38b23095b4647188ab0bed4ffe09893fead9f0844b5356cd843e177aad7c5b30bbd19562478655051256bab65c6752c915afe1ce92e6a5d319d42f14d2d8a3a34b4291504da5d24132973c36f077d4136b6596bf1802302c5ff84f5091e2fe45e4872925ce22046038be1083a413483556cb8c6a2fec6008c0b17fe5b2c6069609083a301ab65c48f09ea2f2c60f8c19062a1ca4b04854d25ce1d2c47a88dd0ed2191c4694895912a1d2ab64c3632d914ba69748c0aad8304c457652e997c25afca3c81b1036a5b040d492e918015b261cb83bea5d32ffc60684f525d15b1e247906aad8b11b434086d4ad87008401a83f6a5d31c8c97456c18d2642dc39f9638ad7f18d45fd56bd8d5a15dab5dc05305015ae6aef90a90bb94e6638e85b327315ade20e9608a5d34ba49f6c48f27d95ad631e82310bc55ace27a84f915c54bce9798748ad5f0c543948330abbf1c542dc8b56ab23052c0e54cb7a29e435c65b547b8be651eaab9c0d32ae553deb5795912bbe354a14dc027043a0a6c0724affad5e5644b528aff29ee371ab57cd492d5e35f2b58c1cb271e0682b57c4eb1ab15ab6049802d16ad331e39187290e4a331ab55d479072e06c4b54c16b06ad5a8e2dc82290bc159de2309686aca31cdc1ce9689219e11a42bb80d32d454ca68b0854b26514326215909d88c2118c21c504d8a3a34b60d48d2ca08b16b433f864e99df11842be4b598c32184c12686c4956b0efc13483c08c6b151c8268635156a126caaa81b90ae25a1c29c4ab58c6a0fcc1f88547209a1c7455a87370ec61754a5f9651098259dc8644ab598022d6431a83f1085a151c82695950a265a64677909d027605b455a96a5208955c61c18385012a424a822cabf09e230f255ad6990a26120455a4d2d8a92554a55acc091a5a2f446198ab518260564b308f9a9a5b301c5fc841d08da4112677c5130902235cab883771a5a33bc2369028ad2b024c04a8384a13b151c262870f213a5a225acc547209a18d409f96a911ae2fd4b548b59075a1cfcb4a877cad530e740e883c101fe4f92b52c4fb09de2b7ab50c1b516ad5a66aea81b52d315a7657184f31ab15a66aea96992d2f06c40b5509d83a2072c9f281b121395a56aea81b103a215dc06893e4ac63312c8b08c3ca19340940e881cb27ca06d40658036a01f161c807509386420c8c01b5025812602440e744a9875a1cfc25483808c6b151c826863509364fecaaa81b90ae214e4214803516ae1c44b4b8be098f31ca43938c7892f30e143c0d579039918d63c085490c6a424c98a89e112f259dcb5285470992050c09d80d708c2119410a963107c925e62a3904d2b2a18d4240878112f21c4c24e9695085a07cc1ce85772d3a034425c81d10156015c2ef8753204918d631a8bed8a8e2fb2585c3850706025438896968c6b1e0482686352d2a0e745fa905316b11e0682689790a8e565458584c309ce432439b96890f0140965f88be917c640945f95553aaa65a22b4dc39d077d43262a38b0b17db2fb42614b0ba09a25e42a395950e1e5a24864969d09ce1e065f88be917c62fcc3c08be695e32c2c20e8af0a1934134387968917ea413431a90c90e1e5a244bc957196b213bc27d8ad28f0311b43c050c98a8e413438796890c6a04fc98a84cb09ce2fd45accc750e522fc45ac8be9083a2f8a3c0c41d2ae118d638e831b075a1cfcaea838103621e0415093e30c6a592a3c0c3ad06360e0407182df0aee1e024bcc547209a5a6c86489792d415a9e16982a092f341345f5897918ae0e7486784692d4615dab52c577231e5a8e0f69572ad4343248268beb18ae5a7e39b9688ad3b18fca5f50c9a09a151c864969b89364fecaaa81b90ae214e4214803516ae1c445f59697873a43041c2969185be1dea864c5472d221524b4b84c9027e314c6208c15156e30d420e849120be432428e569986360eb439f8bd706c15a5eb48904d2d2a0e745f556958e2e1c3c1c181ed2d2715dc234877a8c6b127c38b870f0a8e0eb4aea838103da) (ReplayFast.packedGroup 6 0x31ac5ee8c3d0b4e1244b7356df97ea5a843b796df284306a461e851709225082b6fd0a518e55a865eb876f18964f860dc83830e3e126caaa97090eea4f82920c4ef2dbd32b639387291959315e5eb8bd518ae4904b5096fd28f206c40d48693216e0e5c27a8cb3189a123cb109639187e05443909704adfb31b427a85a72d7b3134247968ead432f549208c5718da2f54b84848b037251e45eb84f50b4e5a3eb038bdea4832f546184c5797aa2fda615c3b705ca0b8430b4bd7ad421dbc62b876f24822f545fa8c7318d6169c5eb871706362f74b848c4b091e5b9c440968f083a30725ebc76f18d631cc6158c4b091e1534b5e81a927da2204441888510ca22e447c93ff271a2afc63396e717ba0e5c1b2874117ad5b9e18a872f11795af6a3c838317ba0e2c18a872f27d2435a615c76f037215046158382a1eb0dbc98f4c4f97aa1c5cb844c2b83960e2c09696e68c9f43d43274bd58c6a30ac62796bd185618d4b7e8b0b035206e4b81970b09ea310c5ea872925d630dab85d31d2df942fe35690beae0718d46158c26adfb30acb8956bd98565a863b7863518bd5a068ae8472aca31a9ca2786ef24b21bb2a16c82d0f5141b60d493c299fb41b43a64807857e201a615cc2b186a33f498e8c2b285a578c275848d17a6581c2d38c52abc71dbc62b542d984a30ae67e931d161606e4615942d09ea578c61c85a71866123c5e796078e52581aaf1c4f5161606e40d4872725d6311c24687270b4e581c5e8542d985633f498e8b0b037206a43b78c3d091a5086a1085a718d55086b18928317b930ae67e931d161606e40d48c2aa63b0e7439f969906ca2f5a615cc211856169c6118bcd09224584941cc19110149063b78c2e99fb335ca108be517ea13d467e9283263933f627a8be717e22fcc393862719fa0ca49205421837257545f28bf509ea4c765f38bf1178e2f8c393848d0b4e34825fac76f17e94a0e1d6873f2baa592c3bd81b12d7949063a3906da0da501a7a4c7351e9133f627a874b11ba218c9bc84b1091e33f28fac67b0ec53d260ac8f48a18b0fa469f503789223d227e4c3e91a6d3d26b81851e982b47d444d476f982a1dbc31a8c4e918f50844634c158ede30546294f058716387270bd41909652f5e18d8bd72a913056b85876f1c2e594462c8c41186a5a042d38557092230545e9841d18324a0a70ec72d0922155c8aa876c9c2f1dbc66b4d1f883a4c72659c0312d4132beac997070aed318eaf18e171c39316e2a3971a98330c5439a88bc957306a40e5476f97c25a04b7e86350ede3184657970b0aea34446218ab906e60efc1c5876d11e6317461b8bd509220c5446985ad2e3e316a55cd6812e4230dc5ea8d1f15711dbe5f096812dfa18d4b8585752e2e43142a6876f1e0a0dcc1df838b196623cc4318c1918722f643968491062a234c2d28c630e7250b43ac8c2b09ce0fa4a7a4f058a9a5a04b9097188edf5a04862854d206e05cc1b983bf07860e6c3b7822306523f247a4813d24923e0c0eb807524823a34782810301551dbeafe876ea06f57f438d867b252a40dab90d38f02da00c41918b56a18b31b42d38c3f183e2f7c248841d062a1cd48629054ae3330e45ec8d1f15751dbe1b983bf071615342d396810ede30ec5ed97190e5a124418a93e88edf0dcc340876f11e62274a03957d0c3e1d5c39c8c04a06f1534b4097210d020dc4b8f86bf206d5c8661d8bdb157a430c616571f86e24972b8ed13d280d5c6ea16870f2e2132ce8a790d719655c668a790d719695c5eb858bfeae2b13a4b235385a70a193ab89c63519b132be396872f195d47662a691d8ae2304fc28384c4ae1f15342a88b02ab6b56d4b86c5a70c9d5c2eb7e854103725c2438b8b57070e00843c095730afa034405581cca7c34f845ab47818a8206e43c057098a8206e499685392ae633bab83d0cf08d2564ab82c54b22c25c0e68c84e0ae0311842bb56ffa5be5156a2a864ca3f701c48fd56fd97c22c2c0dc9650a7eb151c0dc93f4ad0b0dd450255db883a0fa4a7a95db10ce06a445c9685070d5bee2a5858cadf34a3c20b56f7ac1e173ab7ac48d19f95bce0e581cd00aa052ab78c48d28395bbe6a284f115b95bb68f681ccadd735642768ae28f031e0429b56e999de14e2b73cc7326ea30f2832d0650e95284e2a081b907361d8ca1f80d1142615f4ab356df8e4e4baab6ac0e1090510ee2c3843aaa9b16ccaa656658cfa152421c554181c60b7caa05591836211a42bb55418aee1dfa854cd1920a934ae44988f31a5531be230842a982f1a04b16485391ba236c45a906127191956286875c8c6b18d46378be12daa19540dc8853215215040dc87170e220c8c29c875708c20dcc21480232b2119566378be12daa550432a4b2988da302232acc07182e18d463796d50caa59946188c230a9a1074a228b29185a5b7c614566597fe1074b738c0d181219d4a1d888510fe23e44498bfd09d234ae39685511a5557f61b8931e982f18d46378be12daa1954aa08c17183154fe2a895ea982f54fc60b81a92cca42a260bd49b181e2f2c60f8c1327da123c39783152bfa305ab6fc6750e7257ccb2496df0ead5b9e20e944518195b962368cdeadc711b46a841cf80b2073ab70c4910a9642eaaefc3750ead42a6aef8b572152008401a83f70bbd5b7e02f85b307ee))) (q (ReplayFast.packedGroup 6 0x2faa3c0cc2f0f02342c60e95db18d51e060dc8c4f26c212a42a281b916ae00840e58387216e00d45f587810ace5bb42d08429031e066429c870f06b9313e254854501c215ac9939566979712a42a2921d0cf657f462781a903722f2c6238cf918da33fc24785570a3e220443294f507d233b25e5cc4f037230cc5e58cf32bb6339a5e5cc4f0352314c5e595db17f12f2e5e58f0518f92f2e2488bca986730cc2d384a90a8a487433d8c4d19ea59a4246872d19d2348463d4c539862576c6a14c4f8952151490e8b57070e5b3410d941b20ba2faa61ec1b12ae51c0e60c831511021c0c28f88690352394a61bc5110b3530d63968c670ed12f8e423885697af155c7a44bd58e5a155c24891550ed12f4e068857e97a30e741e086df219d2f3e1d881b107052f2e6728cf918ee33cc83585a725052c1e63f8f4915b51e6e1d786af0ef5191e2548cb32d5a15143238b0b073a0f040d8838105a60a84010802727a207443cd87050ec619ec36f90bd142715b43bf479b873a0e041e082d3077e5a248e494d70b41191e3238bf117ca576c5f146478c8e342c3238cf1188e2f446118c331826169c18a8735091a507a3b7c48f0922371a325c3af2d220e02323c4a90a8a15a4ab395652b7518d62a384c4895312a431a8d750c6a12a462e8635179e1e6c38883130e2e1dbc2548a130c962f4c2a3864709ce13bc27d84c5027e2c1a323cc4318c230dc3918d110e96124446e88db10fe22d446990610c8e4152325c4a90c6a1e6c38b8bcf14261dbc3888bd318c234445e58c430626309c61b848d0e461d2cb0488dd11b622d446990610c8f192c32393848f3718d43cd8bcf27c21dbc2548bd509de30da5eacc43186e1c9c8ec854b0922315c630479b895218d43cd876f17aa2f2c6308d1118861c8c3a58c27186e1234686479b8c6a12a43b78bcb17aa06e41c1838b18c21c8c3cd8c36979f12a4b894bcbac3a2ab62778dbe8edf18d4254876f18bd22f61ce8b0b0ef606c485f44a9895230022acc5a72c0e189cae185190ab112a62548c0690df2f445e690e71559193e85e83c2895321bc254831b0e220c4c38b864f14262f4c5eb8ab30b4e2fd4391854d2b8630d45e78491179622f420e888120a930d62a687232c0e1d2c248954118752fd661f84912d1d2f5e6198c4d09de32b255bd6bd186125e624795248c9f193c43785a709520c6c5f48ab32c45193e2548c4f0e2e06e4b84932d0ae2150429c864f027e0c6c437831317ce2f1c55784ef02b225e41c588e690df2f5c2a385a709520c6c18987170ede2fd45098bdd187a312c39a854b0922234c45e886f110242ecb188ab7157d2f4e1ce8b0b2d1256443bd4ab783524352509c1b916165c22327c5472ae912a62548c532bc6169c2548a132d2e4f846598ab70d2651e498e8289216e06c4b1c87210e8230d46208c5918a2155c347864f0ed12ade2d38547186a31045e984912c0e139c2798ab7027e0dbcb5855e38952578aa83c5bd2a0d284e509876f29ed284e5098bd709525b4c61287230e963104b508c34ada72f542548c5894272f54b4b97090e1206e41c38a130705525643690610922155c270876d02a25252b55c1b907055a8624796998aae3432b4bc4a919ad319e8a984e0988b189cad896828953319c2548ab389de2ff2254cc4518ce12a4559854d0e4630e42488c56956712a46228c6717e231b48ec8c38895331146338ab3095157de87a8c2c9567169c2a695c317c22accafb84912c0e4bacb2cc39727c557de87a8c3aa5d743d45ed4ab397c21534ae18cb325d657dc2488ab318762f3caa09072abef1c8c62bcd0d0e9530462d3864d25c20a24165838107165abc104828b100a1fe43c4912b0446188c9bd44a998ae151c6228c67182204fc25481cb03525afc9208c3e8953169cb1184a917ed30462d38c4518ce59646088c3f09225a3cafb924098230e7498e91d907022acc5e7828920e6237445a8653083a3042b2cc5a72c465a645fb562397ce1244b038bc6ab8b123c686c8dd11b621fc8308d0d0a3d476639391d8a5d71a4c85b92eaa3b34764852554191b64184b6990e2a7c70d941df52eb86c65aaa695c8631a5547660d492eaa0c71c8cae24dbb87160e0c0d49240996f0b0c07d90ee988b32dc6338dbb27c2311465684ef186532b6623872323b230ccae18c490e960c2c46d90612ab6453a622cdbb27c2319c62284ef1aad31166dd93e1189a319c65b8dbb27c242941ce931d03620e0465695410542311c144871f0b4e2f44b03874b091623749f188b50e7a5c34622867f230a31226ddccb718ce32cc62b96232cb21a4ca3c90b7036258e43a08c471b7647648318c44acb3311c6dd85a718462f44619848d2c0d418e347862320c5588e0dc8383070e2f54b848709142550868a7962311e932dea108c67196632dc391965927c247646238c3309de1d2c46e88db116a41849c690e3188a0e2c3a0824f07060d848db9696acb332dcb2c8be89b7713bc27a8dbaacb3319c0dc838307165964610c4ef09ea3082b2cc7230f362f9aa14d42911b5508665b876517d206e41c393612ae61e0265bcc5727c22fa2633d6a10a2e1dbc6598bf5196e4c743499479216e06a40d896390e8231cc2a68c67110a58c2633c8f918d659646334cb7ad421dbcb6f94210a9a0e0c1c58cb711ea) (q (ReplayFast.packedGroup 6 0x50da5f2cbe529ea2fa29f7c69f0ccd4f8604993d7812a0e1a79bc0971e6d4e160f98382a6c31c3caff4c77a3d2185a0dbc1b718ed4c9e2be8536a63b0b4c16c8666a5d70334b6a52839b86371c377525f8716419a92dc1e902d5403e02f85da9f7f403c7df522d808e48b28aac1e9024205a279bc3d5006d3cae8aa8f371c8e05ec7954e5b85a21d9c2c6858b03b203e40fc87eb0fce1fb43e78e5b00ca057c00688989cb73e4ca3f8e5aa3eb04340af5159860a0aea8aace6b1cb206047b84e6b82ea05dc73550d58c920a3a866c3e1084d21be38b871510dd2f4e0668bd2a18307040d350bf85ca1b2285cc4db27ad31f62a084a3036e31f4832d6d70a7131f62a08c7d0a6a10a40db8214836706cc29a505d82763d260da81ca9ca7320464384f51921370e37a8dc30ddd389639193ef21b5382e3a08dbf0e31381e01e80769bff5a94b4e4dfd86ba37e60928718984330846004c41a9ea31026dfc31d1b7d379e02c91ec9b9707c40d24dc7819e03443644dc388ba120a6dfc31f006d36f622d84829b63397426d8e989b4b1c8c8324d478e4653ca690c06729912c46af08b1094ff29fc537854b14bd346652484e914bd34462a39059006e04ec2624d0d8e2e0d62685cce119eb334427a8cd6962336f42ab8dca960b5c3c5888557160933ceac796ee96272c4c2a58b0e8f7301a43dc4cf180ba052a673d52903e20d5a65ac81f11e932ce2a2921c995b047408f87189953151c0e84c7d8a8214ca63dc0a3039931de251853498e71c946fc4c6dacc234d2635c22f05713186248852298bf56c4a544c5d90021f9a62bc67318ae316638e948498af0a642da86730cd6199c23195a7084d314e1cc925a989f06c41c24c4b8ce630f62a287629867028c18182b6982330cc6aa44ed89da3342569cc1109d6304427c8ad289db2b3c2768cd2986735942768aee985f4cb4ab38c23894210a260ec4f315f9304667984f315a12fd66a98aed09da358a57dcafb09f22ba257dcdc309e62bea5f5cbfb09d62ff24b8cd4f09d6357a3c0cd4709d6355a10dcc3d0afd01fe254854500fe1c7c5f0876317d619ec2ac8781043612a44b8850517ea1c8c3a588db10da30746238bd90e46304260ecbc917f22ac45ff8bdd17f92fd663685a717e91e0610d84a90a8a06e4aaa81cb0a92050c3c0838b20c63032608cc3905362aea5facbf518992fae5f084a90a8a01fc38f87630cf6086c5f585a108fe50fc0dc897097d712a42818c0a97bb1cd4248841d0aae0a6c68c851c979b334c63a8159159d2ade39187271bfd28363918729199925e60dc853892e312a42a2859b0b4230f423e857e8f0306e49fd84a90a8a07343c090c0917b190c140486f87ca424a3cdc43128e1193e1e984128c8f11f423f93b68a33169c32644978e5a525203fc07f180d0a6e2ab879a843712a42a2829b0e161c44506876280ff169c2548be100fe151410d871706261c2c388832306361d8c24b8a0d0c9e146455b872312f22ffa28cc3230a8a1b2cafb830b2de60dec1e044978952151410d870b23e9086e2d38be100fe307410d86cb0536156455b8723092e2ffc28c92eb10dd146624784998b4e581a24bc7230b4e308c4b88973179a581c24b84990e960c2c46e88db0782227445a906110360e2c60885190ed915661cb9184853712a49f5839d17d60e041e0870505f622f401382a084372f8460e85a700fe086cb64829b17ba123cb038bc88537169c6118c2d12e22f342ac8ab6843712a45f093eb00fe2f3c1ce931d07020f0414490b705a60a84323821b0422237445a970d0cfa1dfc2b68309053530760dc8c1c97d712a49f58545179e0e741c083c105f6499c15090e1004e43325eecc49189a189cadc8b0717af0e2ca074bd182b23e025e5c2d7076d2c1e34093b328851e6e24890b88c8f1d2c3a687270e52189c65a407f89521514323871706261c2c3888323063601fc3cd876319c22834617864f18d6169c625848f15e65074639872f17b92bce1f48d408c9f15140dc8539294a4fac2a281b9265a15ac2b3943f2de6193c23f8c52941b0e741e086df0ef51e6e323870b095215148fa4781819e02aa36ed15924bd01fe2548545243a19ecafe8bf10952151490e867b00fe2f94579831b064630cc2478bcb0a125bcc0d48bf717ce2f1c5eb8aae81431424b79407f8952151490e867b17a22fac25487170e0643243888545243a19ec3cd83f506360c8c38a8bcb0a121e04b7981a906f606c441090cf2b265c1c91e867d0dbe1b742a483e5160e28340729093014201fc0844b07960e123cb7a4b078b4e3354b7f841d160e339a5f5c4a90a8a487433d8be509521c449f589e911792f2e388870b0eaa48942d04af386361c5c254854503724cb429c856b012e5b6c067943e8f0300740a590248e0715a499646478c8e2f2c3c08c4f17d61c0c6fe8db71c4a381c24683e90aae12bc430887d0a3e06a460e4703895215142d38c57183a06a438195db18951c0e6d88dab0ede155c396851f0e06220464d8865072e4fe41df836515e5315e70595db1b71314e98285a097d712a43238bcb0f0215140dc8bea989f191c5e587811b8e379c6d285a7183a06a40dc8dcf0ede10748358881110622e497082890d2630646544c1d895215145f5cb57070e072c0e6802127a247b41e185a10332) (ReplayFast.packedGroup 6 0x50a4037849b00da2504480892906360f3c1b04941804a006c99681449277126c2f749338936037406c857d13f215442f7492589ce27e453d84f112022472481c7110e1e06e4976932c8eeb15040dc9304854f1d2c472889711b621b446e887f0922490482a858b09c2022c221912682a7043424a84e080c301844dc413388a6080c896406193f25c9c03081330eea0a9c0a98a5f14de2484248905f2482236c0d4886d217651e44d94153854e240c3ba80dd01b204cc2be806113f25c9c3a281530a2624920a9c7211266417c8318d4711b60b4443689f30536417c46d886d09224904270815322d524ce388890f1b76418a153c9030eea04cc03082a72e4d1d0e1b7902e854f27bc06e80d90afa27e43a2872100de01b40358a1d0e96351c83189f311ba236c47282d107161244920887f10da225c1538f8920aa138426f858b0e8626342f2832f0f2239e2492c07100de400482095a914a61d044cb85af20c5240eb9389f909de1c3c2738a3b09f624344a289018a8e4c3247ec13f12b91dd606e80d9026615f4387932d126516be037806d20020cbc7cf44d78cc210a21e7c38b20c50a9e037806d2b4904ce382871101ba03640998577054e42942938762854f04cc3ba80d901ba15dc1e782a70ce62492153c71101b6009c1c082a1054e0f0226ac9610cee264caac89a8879f1c4438789790a5e4292099c73d00c25c9c39087050e2227e406c80252aa60e74aa781a90efe04cc0df83cf09aa151c51d8a3523b228c226ac0dd01b61d8c32c86c3298212a21e7c4f50e962374431887f2786292c9fc969b06de243a099d55300c227e4b9387210e1e04cc996853f0a5228ec3a588dd11ca218c44b858b1282251400d80cb015242b449d843708623c5a030c9f92e4e0f3c26a89ef0e7a152c2a4806114ce1cf4387932d12a10186390873f09de1d2c46e84d709b6152c481854900c227cc387932d026614fc4a041338e0a1c3ca52406190c613bc3879379144204cc0308901265a23f2099c70f133a4cb4494406182661c8418a817300e201ac030836f2e2e3a1411c807b11a61e742d787829443045c08684b09207240c27784fb1219240e39f8a21128a24a40ac890294431cfc2a48a431442265c2a5899c94431524390874b11ba290c45a87051efa243452590e714620e74aa785470ec61dfc14486590cfa29548388a209efb152c0ac890e94871c3c99644d589aa29fc2a4870f0bdd13564fc855114fe1524387932d12b90f3e1e784d48bdf4cb44a244d5ae4a27e21e7c9ef0e7e1cf42a489f92e4e1c84277854b0a9e13544d18a67062a532c47388db10360cd41e7848d2e5a290a1e7c2cd10da138c105878d079e4a2a26ac9f92e4e13bc39084d50e96236c40d886d09c63df418a83350bde581a7bec73f131913564fc854b2e4e13bc2a4874500e201b426a8f9113e65cb4287836f1ef95cb6382870f0a7e52962998763294a3452b95c17b0b1956a62f995a8a853418c197942929953e0e036832f1f0529fe4fc8a7f0aa21534525572992421544486572793f228644f087372e4b27bc2a88a1cae472a4c2a88a5aae430dbc0d2571b843e55f2b8cd3b10e915c5e038806f2e273fb49edc4db1fe939b60bb81751cd94a9601f93db2549062e07a80f903155c46b86821f05120ad2b87c6a126655c2e33b83050ddd5c269a188dcae0b01c4037806d0e825c0ea92871506c15bfe17383bcadfb4c1c14c964ea60f19cc9834a7b947629142748a7a914b1cac45255878086561a9c8c2c527215bd60ba96f4a7df19bc9f749798a8225e2ad1c5472e21560e33c95a29eab07cc7aa40ed81da560aabfc0eb2afd06de2a081b6a99319e4a64535f8a7e4d7ab5ac73b06da5ad288cc06522314b160ec92c4a97303c4a5c54b380ca52caaa6c7392a9944b62f9912d28e55bd60eb91f4a8ff1fec3d18077000e08fa95ec17b28fe425c4678015000a4af2b77c05104250c0e18182f301c95a7629e969caddb01748558146adbf0e741e0830316155b6e39e86390ea95b5639384f30e8d5b4ea2786a7104218bc92c86eead9b041424256bd8e6e5ad62848758ad6301741fb56ad8ade1672b52c5052a414c3e356930e874b0efc1d383a501c95a86282859aad3b15a42ce5171a2e21bb2b01d6031a9d23be4779442ad2f153486b55c78146571ab48c05900ba0722b47c0cf01a21b12b30c0df01c21b12b24c6752c631c7461e56238126025c29c560986b6095c1b055f782ca0d72941c70f0e2204aa5f2c6750c7a1c745f2822f060259242ee85b52505578e2d995e18e82093caff55db81fa02aaae1c5b707e2176a3f1c0ed0fc556ee2f185dd0b6e0fdaad8c67507e65ad2ad3c7150e1a0d6a941cc3d250556463ee879eab1f13ac6b255738c1a1c62ab2c48f0965550622b8482aa4b1d0430c4be58cea1c7494a86750c7a1c7461e84a90b6a177411885db269a19ac5f28de727a21bd25f2c71d0cea30f425485b50c7a4d342ed85dd0ec630f42548be50cd553ce041828497cb150461e94f307ce2fdc6858ce121b623744318be4a9e742ac55a90f506fa33c40e454d78a8e409409f918ea0bb151c82e8036a99316e411585dca92b07440e6811b2751388601b81b52ae131ce7108c72a83f0df40e4540f8d4a199a799ccd109d6334a720cf271cca3ccc7204be9827e))))) (q (q (q (ReplayFast.packedGroup 6 0x217c239420d88c2083292dc7e90fba4792920c46128c948ae1ec83f8a30346041745229a4ce041c242521989a613f28fec3cb0896101a8ecc0cd01c212128e3c4572d0d44b600f912ca32302340458ed2a2d717ac8004803840a200a896c03307f1449e0ba8eb2a21f0afc17750dd906e1eca86cc673196542ee07c922aa0e316cc31885dca0c7048492d505582de05b40669041803e0212800d2dd080e3f4e0088fcd802e43ca4e5c9cb0d313ee622a84490b1528ee33a8a3a892b19c424a4f9f8b6656f27c8c4550d393e26032806706693e0e875827c9efb19dc15a468b8a7a15a429a45538d16154c3b44f7b90c64fe2796c5350a7211841ea8c532ae13a5e39291fc9cb70b8c3604e59888611d26ddc6a90c29346625e8762996f13bca104ba187460efa549c7130a6a14e41f196d694ff4fa43b64a7b8a824872537c461084d28763438a1c94cf1b5446585c894bf1a046f9851908621b5252dc5bb0c2929560f384472585294e82c84c294972e8435186649493111c0f38cb6948b22ac47b4a35ab5a28d436b4a4385fa53e251dc30b0c7a1bba51ac38b2dfd28c621285329443079c1c689c2943b55f44f4889d07162324a1949f38c4a455a4f4d5ad227a55f24edd71f06e218fca4d905704fd270e07d844721dd26ce2d388a111725c442e549ad8d02497c1e082e72c5926a618283c0933b57bc326499780be3cda4cac4eb2e12436a4c9c51b1f55261e160953292c3227443185cf065212ca4aec29d052212a24abc1c1037d25460319190928b00f408780f1035e564403b49418862540249dc1e509a247d2499c451249924b622284d3249924a6082806b03e6471a492c09505b6039248ec44b07961012489c10f03aa06ba487c43524e124262c281db22cd1f5e09094ee8f8700f43e1479383ca48622f7c10509c316546de44d58cc2562a24ac5b50ccd082e35086ee83171a8433340dd8a7e542206cc3292af901864f781ab00c227e4038806d09aa1e4c06c89e1297e15243bc85ef13c227e4105858701ba056448540dd80da508c7cd40d989aa0c543c98735035601844fc80dd01b201bc036806b1212286447f890b20be056446e88db11ca39647bd88e7102a218c43687d7071652043be89e90a9215dc9a384e1292604b424a84931f360cac0c592a4921313bc278891c8f2713540d585131216056403089e10a921df41c589f90a961cd418a8333103a218ca4089e913e65a24aaa892c89ab1e4c487854913c2036406e8577035627e44898909135a13c482f88dd11ca218c44b9481132a1c7c29f84d50ec5244e1b19482921f06ac03096890f2706ac86e8986854f1d4c7b9420b80e201b47b884db1f9906ae03081ab041627bc153879311fb0dbc4dc47938356082c3a28512854f139c4fc94cb11b6418406e80d90afa1e4c1538a1c8f27139c3c989f901b201bc01288fd2c7226ca47ed4cb11b64184037806d229e0e2c1ab898c8f27037406c857d0f26261c4fc94cb11b641844ed82a780de1544153914e8f2701bc03694908b5f16ec98344898e5a1e4c8a7420b943227e4b9289e08357037406c857d00c227e4036806b0356082c0d184890b5e23f448e890dae52278247ec4f12a4516be3ac8a5a891301b403581a30912243427d9522891301b403581a309de548cb94902e841706ac06e80d90afa27e4038806f00da28742448723121e436c46d906111fa15448a78e97208240047cf8f2d0b5e0b3426c95a9021a078c0bb815d041648a247ec90f035601b403588fd00da01ac0cf490f891227e40d5806d00d613bc27d819f121912264fc8a1d091215444f08a18891312244fc81ab14b6278453f9347146213dc1ba8912891328740d580dd01b215f4036806b0912296c1ba88fd9e562432244c9f900e201b4035855113c23a5c7cf8f2d02ee067c48e41ab81ba03642be8025003606ac52f8489121e23f44908145124a2a4c4f0955514fd249652f80dd01b215f44fc806d29962394aaa889714fe3a5cb958f9e921f27e4038806d09de2a4c4f085ef89a2133c2c28f6e891306ac52f812d00c227e4036806b004a006c68c8a49029a052c9bc886911ca069452f80dd01b215f406d94cb152627849ad836d14fe0edc99683cf837259020d5c12d01ba03642be89f900de01b4012801b0356052c0b983cf0aa23a5c4f08a7b20023e7c7e980f103ae186c2a8906326ea29121e7c025003606ac0a5817313f204b406e80d90afa28c41e784890bde5c8c1ba874380da01ac0d245ef89ea1c8c3a588dd0bde218cab7448993f2037406c857d13c256843a189c2879f27e406e80d90afa01c4036806b14fe292c4f0848f2b42296c82084b10e464364430886308964184449876d1cb652a20d5c1ab13dd0a9e7c18ff483570f3c53f80dd01b215f40d580dd01b215f474b89e113f201b4153891d09e224a47cf42a793c204fc4ab41ab8e5a27e4277806f200201b47cf807120821364a1480d9004a006c1538145037e05cc7dc81dd022a443c3e687dd03550a9e39689f909de01bc800806d1f3e01c482084d928523a5c09f848902f603c40eb890f09de1cb483182cd054d12264fc84ef0e5a12221e7c0dd01b215f4499893b1d2e278424d806113f201b41e78957124a24047cf891d125305ec7e943cf8e5a01c4037806d09de41048008f9f09b2) (q (ReplayFast.packedGroup 6 0x27824b6c5b30d4e1cf45ac86128d3b25b44ec869c9d27069c954819e9413093c1424907803a00b411a8e77120d163e236858e8963123427584b08d3b285434e861f0c4e18945018a090b665b4c4b64e77803a00b473b4e7b81f6200a73cc091012a477273bc301046939d620e94550a3939c606b80d3012e024c993469d96b21a72635c3010ddd2d6606b802f081d2a2e339925093cb1c4438a861293b30c0448349cf807618b49b4896591621e9a483c091012a4fc245fd2530cd11a7634e8a1b0c3e241c45f96851263035406980950126273c1db8384917f463c45f4907812a024cb1d9440917f007401581450c3e241c49880d30056526c1b881691e4d1d6e95086f48d3b273c34e861f0eb622fc2d996d312ca035406483112d96095473a49658b665d5c06b809501265a541ce83870e220c2c5ac48bfad2a1a7430f80c901aa27943ad88bf062219d406983b712ca09a44ec49658d3a1d6c4b280d5005a094c30f8a05151639cc2f58e84917f187c34e875b12ca02540499695073a22fa4f2c69d0cf2024404a8c6a92cb024404a89650cf231aa4b2c2750c3e25924ecd75f0bb9259604a8093070e5b644c1475b8d3a0254049861f2d2a1d6c4b289d9070e1c44a20898293b3187c06a80d3019200741db89e513b12596b4a869d1ce20e743ad89649ce339c4b4a80d501a60254049861f076e22fe1c388bf0e2251045454e71ad2a1a7430f875b1cee39c44c14e77873a259273ac095012639841c348bf81aa1a74bab80d70d9200b412988bf1ce939c6bab80d701aa57c473886750d8922fe2f588be9ce316cc39c86192cbe52c23adc091012a503234ec69d0eb6286a730c7112a752796a5f89e5140938de75585c71d6d30ae2be853d0a711d6ea0a875a9513065c0424147832e051a3adc61f0eae1d6c064801d13cb066c042475b8c3e032400e875b06ea021234ec69d1436187c96949cf86364f8234ecc2b13ca0354069861f282a1a7445f85eb15165a54a2083b6917f035406b8095012622fc3648e37203d22fe06a802d04a6025c73b8093012a3a4c73d85e7151238dc336469d81aa00b41298097012a1d944e78e611ce239dc7498e7b08960f2c2f382cb0d3a5d8445f4e618bd628224e7ce610bd62a2c2f5861f140a0dc44e74e618056034c06a802d04a639840b88e509cc3035401682530eca398489c8e789cc3024c73081dd012e39dc1e5844b09b6146c2b28889225e1012a0ac71127c1407e06b80d5012e0254a0a4e939ce2192473d4c2b812a024cb1d80950126187c6158e370c2530ae30f8e932ece407cb4a80d701aa034c04b809524a64bb433993e106925d94615501f81ae035480f5767812a024c71b96951d26034c30f861927c20d24615940b2ecb5c7c4c15763805e00741fc5761a25e101a749c09501263a4c1c2575d849e186438a83589d273a4c30f8a0514353a4e1ce8e9291c323848dcd1b92b013a4e30f873d2eba3a4abafc71527c15d76048809504ae09741598964a2731ddcb4a4e9ba27244aa749c093012a186471bc715070d2796017801d07f2024471b80971d2a3a4c21a89e49ceb3a6c2f48e749ee319dc90e4c198922107460c88b70c990a9e7b882a71ed958aeb159448aeb719e499f57598b6a00cc14c8323260e48ec1c38463037a109ababc095012e48eaad9c67907e656cabaac29929f20ae407f80a8aea70fa4a245751846e17da120c20304815d3e44e85ceae9b20e443a574b837251e2ba4c303078146ee8dd891cae8f0404ba2c45709091a4e14c8692a1f743ec2e4574384f20f0aba0d1bb00f54b5e077891d08664b5ab9fc0f522ed503e383875f281d5cf60cf827b03415cee6e984fb15f12c5e27a84f9162d5ce60988b98963313d427c8b18ae6f1abc3774b1385f2092c1424b05960a2c4c58d57358e820d82b8ed71d26c95cce33985bb0ccd433e33786a1219e1bb2b98c63b0cea550c867d0cf0ddd4bce2d6867f0c4a4bcab97c37125e15cb608d94eeae57028c15d572785ce26cab91c71f25295c661f0852b085d37f61ac835d03de37f40b5571787464bc2b88c39d07795c269a2959ca43f008490f56ff81e645f2b69c22f2d1719e42ee554daa9a10e2b20c6a70c5e19d4b6986ecaac319d4ab0538583da4e12af7c73d0d6218527f3c2cb058e0afc7f355db8b0e07f2adec06301e60afc06351238586448aad4d18122f956963138bb0a9431c7ca5050cf8872496486755a18a9a52a2858c7270a9642c2633c72d18ce1db2ab7c48d0e5a453c2a884e918cd55ae28284caaa6704340eb968aaa4714f42a281be94a7151c529546d87921084a3683ecaa130134aed54a580ae47b260ac48f0b4e0fa42e4841d1829524e02e84c2a9231244a0054838ce60a641c283810e2a049ca77866aa86711a497653ef8b764fbaa14c6e32a55508e08d811f0a6950862a384c8a7d31884343872b21654b1e34f92c6a7870b341214d0d8e1e34329bac4532ad54da60748078a6b71afc36184690ef94c3622c8414a09318f4a9c503f86c6093c13f4fff8c824da27fec5030ea93fee7fd8ffd207a17cc8244ffba07e3fec2f38ffea07f17ac2f4903ea46f1b1491b86c6a60b5c6436d52ed85ca1b12961c1fd101f1fb4407502ba056061c0bd8f80a453116c91452978a864a5a952c03b01354a2e08a815ea4cf) (ReplayFast.packedGroup 6 0x2343078eb900d217fc76180e701a2033406780c90fe238cc08297eb1d7a3aa475884450da60afc88b82eb1026217cbea96b91d7d1fc6102821f0c1e3ae42ff8ec30bca039c068803f00f24b543ce879f1d76200445787f11d624e5411286452d0e38da457c1071d7a22bc22284491d72183c76248af9d52041c75e80e701a2033401f85e5011a389c4578eb925a25efc3d187ed234e030416482cb1d6a3b14303860d2ff23a940bd84db1d821ddc2be858103fd5fe61a781711bf3048c6fc51a780c6444c44c8ea503aa07647538eb5069e4e3a457c1071d7a034401f97bf0bca087c3ce87a5221a22bc8d38ead0c1e180c7628ec30d9a18a49118e36a34f0814163823ea1ff43fc03c4351820e3af4bfd80e7020638cc0838ebd1d525fe4756808d01a2033c71391a71d725ff4129911305923ad41a483512df1469e75481031c6605ec0eb808d00c6041c75e80e701a2033495e84db22fa3b043ce87a70f42226442f97e705963ad476292170eee1b2c8d3857caffb00d40688416aff7110c2228ebb26b23ae2bfcc08d02f6075c163927b2226186c196844708923acc75a8ec11d8a47de1dc91f6afef05cc0bd81691d495fd615f828aafe7136cbe157f183b63aa28c5c447231530ae0f987770cc230ac2bf539d9d66095c755416180d61fdc3fd9137212e05840af832f27423acc75a826f03d64e8c755939d1d5d5fbebc48eaaafdb17942f586c70dc63b0abf5c06b02060392bf4c1d905862262a14d52b28521b8408457e7811a0b2489953c39d264f0cbf2c1951d653a4e0c98e92a35f0b041638eb1235e3ababf1c45d0eee16542be4e93afc63a4c75e57e3888a110cbefd2af1d714f0e0d383431d5a38cc0b9832d016e110471381a7068e0cec19f8eb51d263af42228eb900fa5be43ce85e527853a4e0b281672fbe041474957df82ce01b40b9832d1c4e5dbc71981a706860d1c19d8ead2fbe3ae4bf0d28f20e94f0e88693c2afbf02dc06284410896114c75d8ec5012e039416f8eaf041208f487f807cafbb0f6c83a57db9d660d0c756539fa3824e7abecc06f1c4e45f403b8eab0072083c020803723823adabebceb306863a92beac1d303ae07547528ea7032604840b557d39d7e064c8b657d1869e3ab2be7d7711d855f36160844500d203ec068846908c63b0475d808f1d52076c2c3889922662154897844508e624749da84db099e5144be5cea503263afabe4c4070bd63b0abe3c03f2f7d5f1601f92d4af8705c4752556da4ae55b2494c45112523b02be0c2791d615efe07a8078af7b0b0c75a57afaf5e101abddceb12f7309d475957b781f61b4c23c57b585be118c330952b085210ac01a852929820a82bd9c3431d655ec62f38e3727265ebeb2e8628af5b064c83c57abadf23ae2b8cc4612e315ea60b3835aaf4f0cf4759469786f21d9406882dd0546545c18886450d6e1b2c34b8ec4a98f0234a6357a58486446c8868003299d5e2ebcd978aaf4717cc229912f0ff2101cbd0c01728e55e7e75f979d83363acabcdc0fb059e4dd2bccd1c71d6d5e5e22d806b020a495c34e8ec32f2b1b8424249298896111475d8ebd012e24a2bc9c6cf2f1a5e46046808b1d5e5e3e1be8ea6af1b0b040339116a82b17a49469414af1738ccbc4c26f1d655e1e75e85e505824a343da84452f0b47a475c528d8006003c9465783811e110c3da578188864abe8f48eba908b4e442f382c50da203ec222880d1012204c897884510be4e4c20492af0d3611e41e283cb0aa2191475d96d71d815df675882c501f64dd4756977d2eff095c759577d9d620b1436880fb1d5600fc03c977b85da1e92bbcc2651d655dde2298def1d895dd675481d5271e3a9abb9d4731d715dc613d8eb2aedf0644759576d8be60f1c229840aa58744840ec92c2aed70ab46f345f98bf617e2bb4c0a303a12a8618686f5020a0a1a54fca9f154213d4555576789f213ec6e84f6d8d820a1a0bfcfc71cca05fc7b64f2382fe06140c38f22aecb0acc58f5761952e04c459241b38a8206cabafc60f27995b662488e749ea34ed47a84f59adb23d6421a8ebcadb310dc2188ebaa41303d49048e58ad7311142c48478acbf15b4940563b88aa2262af8c055029954ee2188e590c92215c4238420a8ab01740a64e5988623962a0ac2cf0f6939de73b82b8a4ff077484b87e10fda057c93f81aea81b03d423c93f1a31201da9b9d15d08e9296e34f8a5aa64f20f4a5992a9802a10124ecc38703d60e0225ecaa502622e4a257c71b13b212bc337907f097949460808dbca30f1c5432f8386a273087ca7c4e718af639c407250cf8b8e352a25ec45b25d615f2257c71b0cde1d8c37684af0eaa1c4435189d9097a14f49c2857e897b19bc25787550e221bb435189d9270a15f2257c66f095e164490e44af8cde12f493686ed0d3e1a8c33e86f50a9227642be857503e652842574b598e5a5ae2257c4e713b219bc2868b59095e1cac3b488f310c657946698ccf19b2591c66844af9a9a12bc69d83e91b012d66180830b17ed12f625e859116b134ae9b994f4897b34ac5ac84bd0a1934ae33786ed0d461bd44ec85090a0e15f41fa9539270a09a4b6c44af9aee35746c88d4d091a34ac257501f822a461a793d34d07e91496292924096b319bc90e49d98cde52fc93486a1219e10e437685490b2a))) (q (ReplayFast.packedGroup 6 0x9c756806703a6280475a81eb1d4e022c404819b226644bc204419b804e3ab41608eb102c23af4754844501f24af40cd480982c23af4754844501f24af4719802710123ab2690c27b224d28060b08ebd1d52111407c92bd1c66009c75682cd048a20262f597ce82c305847588d2103375ee47194161a3b234847198ea901ee009c75682c122ee3b0c03381d3019a1b2cbc48eab0406058483c80851c6e4ba40118a010336203440487f9113208fcc0a85e520f63ae20cdcea901ee009c75682c105dd05860138ead1a4238cc8bb8ec32f123aac10182e704fe3aa407b82c100ce074c07080cd02e6066c0c88ebf1d4a55b440688ed1d6a07ac0f98ea71d82022c268913302c26054226823f1d7258ee75d85e526b155b60138ead058203843fc823f0bca17acc05541588a2505475c54e7aa223aaa8bbcd211f235dc47194d21804e3ab403381d322ee3b0c7c88eb503d607cc9e98ea91d4e3b04078808b1a423ae4a0a8eb304ee49dc7588eb705820104888541588aa113476293a71d7534867c88eb503d63a9c0458ea901e207cc76081ef1d4a4e849e991771d86009c75681d308a2136ca748d21212e3ac43d1917d2ad93e468bb8ec31f225a1a9d3c3db2a053e467c894e71d4a3aa407881e91d4e022c0f88ec122ee3b0c0e980e1019a4e9c0ff8581090e009c75682cd00ce074c36586e111da3b14b1d8808a74f3e44a738ea51d5203c40f48ea7011607c476080271d5a0b3403381d30fce1fb444c947f08a217949d38eb89f23539c7528ea901e207a4753808b03e23b040138ead059a45dc761806703a6038406681731f2250547628eb30dc2121c3a9858130523ae422880c70fda07f2a73d819004e3ab419782cd22ee3b0c75480f129aa49eca73556d84da3aaaa73ceab04da3ac28bbd177252303c47545177aada009c75681d322ee3ae42f59001059a3ad49e994e7220201f28bbc0271d5a55b40e98e2723d23aec04791771f22505476293d31d6a608c75295e900664a447595823859a0cbc88d85e527994f4e0f79822a2ef47a475d982b1d8255b407093d322ee1fc29e9c08f004e3ab40e9879d0f421f6c9e98eb503de07ac7528ea72742518aab6c0b730563b04228956d1d7160ae0138ead03a607c40f98ea52a6e3ad2c0ac0c5004e3ab42f5845104863b040f881f31d4a0cbc75a556d889a4abaa9bd5371d514e9e22693591d75009e75480273039421e3b086f4804f009c0e9817b1f2203c47528ec51d6607bc0f481f104ca095c12e8eb51d4e3b047618eab1d620b0c045803f274e421c75e956d1d7211444a8556d8c1e4c32843c063088e421a9d3c02702f63a940f88ec10b02161c9758ebc804f009cc0b518d81ee3aa2013ceb304c638ccc0a87a51022009c75a91211d51009ec1587cb231a074c0f781eb29ce3a949d08eb92ada057c7628027274d539e0e981ef03d607cc75293a129ce3b02c15c79d302a6072c06c2c530196056c0b80f300f94636bbf8eab302e5f54719803f065a03cc03b879d0f9660540f781eb1d5246347525825af4e3ad2be0d7c11d853e467c894159d7e061c7544f919d525f7ca0a8ec31d663e44a85c2651d593e4607081732fbe5054761817b1d4a3acc3a980f103a6018c0f78eb505a207a4753808b018e222c3de888d03e23b043b398251f2219147608ea703a6038428985110b02542c2b0851b08563aeac14d223081e144c28883dd304f150c26458258bca17ccc05c4151d715056c0594151d59608ec0c8ea4b0431b2c2435415859e074c75480f12829602e031807303a655b4c058ea503d23a9c754808b01e2603e44c8eb31012603abefc453089e5f7ac0dc4db081155b6c0d8ea92ada607e0bd981dafaa38cac0dd7d51c666054c0cc17b1d516056c0a8ea8b02f604475857fbaef23b0aab6d7d503e63b0422a81eb1d4e022c0e980e11c6603c4ab682c530165feac0ad811302946368c68ea6b02b3ac4ad4ce331d6a0b0c078977f2b523aaac09d17d1d55604612e8eb2b01f0974758980d8d9e0bbaab6d0b92ada3ae2c05c0e101be187c71980b505960b441628eaf1d6a3ac410b81ef03d607cc7548ea51d4e4e84760817b04aa3aac01f8077232e1e7419687cb04a653a412e8eb9033a182491185df1c6e2b92ab6c08b22f201043f8d2231d6d0d46167844108ca116422f869b1d823af475d80f52f06155423c403581ea2542013c2171d5e083c755802d004e00d430787f12ada3ae201ac2171d5e083c7558035005a009ca348eb909b6134c7608ebf24ae07cc1a897e3021160263079468b00f0b2c76282bf1d621fc41a8539d818a02d415e806f0d3a0f2c9ce85e520ae094c3608eaf00623aac15f803f1d6201e43ce8839080a601475284db06a2495c760580583de05c29cec0b525aa00fc9ce580385860b447588ec5020e11748d552b18bd64ac2c00c46d03fd5ffe22197fd87921082bfdcec32ff3098475857b19d6e0f1cbd8426784be099c75888451d855f561318eb2a987530c11256879d62597613b8eb28c5759743155497882e0f4c75b424583c601941979497226645043fc80130489525e006800f292d428636880fb057a0b8416e8ead1d5e42848955461857a0b5416b8ead1d6a082419787d1848a1f44a3055d18da25742968d7f703fd469e0eb81d9115f3a941a78eb48fe3) (q (ReplayFast.packedGroup 6 0xc405f956d04a61acc07285ff1d861a7c35895171d72030408595912ede38ccc0c9797804e53a40af8ec109a615f475f859530220422bb7c26304be04140418ea91d623af489386d315d55a1e0ae981f1d51564615e86c529ce3b1401880bf2ada094c2ff85e52a2e3ae406280b50066007c3ea909710861e8c203800907960f1c03c8ebb1d6e38cc32b83f904b252c2ab9cebd020a3aa4719817b00f955b605f98111d620b0cc1255319d72094c12a85e50ff63aacbe28e32aa2f02fca8b94e71d89545e0199808a9cf539c05f46c5817e1b1476294e7858a605a9cbcec1241f560475d5099a132058a362c0bf057a042c01886c508ce11a42318eb91d823aec9078253065a4e5c75284db0f26426684c891ca72f00c405f82bd241e094c18f8121069e0e0a907c6c508ce3ae42318ebb079611a476080bf018a042c019801f004a00ac71385e5080e20ec3ee90932b02181c0948ea68d8b00ac15e8025004e039405f8033003e00c471390930d8a181c12986c30d920c341d697bd1d61181e30395728d8b00cc0158025003e424c05f82bd021600c40138125094604a4752842f1d4e3aec36285e50c1e3ae41c188e1241e3b02362c2532baa1b2205fc0b5057a042c019801f004a00ac01880271d5a0b3c16682c1058e3b1475a8eb11d5e02fc07297eb1d5238cc849837d1d4e539c1509517060e3aac9cb86c50d8600fc76087732a6204942518ea5085e05ec75d917d2b225602a98c5e5016a389c38c86051d724b546f78ebaa9cf3ab41638eaf059a3ad41be80bf059e3b1401394e72a033b04615c7771856128c2bf54e79d5a0b1c75782cf1d8a198475d8645059a3ad41be8ea7018a042c019851b2b021f944258423079657a475c40bf9d5a0b3c76284631d76119c75c83cb08d23b0401282c71d5e0b0475882cd1d6a031405f80bb021600cc00f802b21260df4753851b2b021f7c3f2912f1096108c32295171d56080c3c4803f1c6609e4be451af859e3b14013845d235d462e3bc870d0cc920ae0ed918a86a317a4167823f0ffe217c4158350a96700c401397c30bca52cc1248eaca967517c5008201005a009c16794b3011a023c7578ebb05a6084422f8eab2fd638cc754823f02f644343ce917ca9670b3c2248a01040243caa2fc1d71d511f4616784db0be61f429e9c06500ce5f4475252af8892114c2278ebd1d723aec04b88d0a54f1d9475481d7065a039c064802700e605ec0848eb3067a3ad4c018395104a1e8412b9812a4ff078c0328a010f3a003444c82cd0586605c75651cd807e45de12a8eaa92830b0475480f708ce075c03389410bca105c9ac923d078a0f4c75d8ec11d6e4f549da827b105e54047614941858203dc101823f0fee43dc41889411d82111ca2f90d5811e4aba4a0c467247a47a4918840f0bfa3aec75b83c512823b0a83dc5eb04f63b0a0cdcead04063ae4a3987ff108641ec0cd8ec1099e136cbe5419b82e6066c75e979f14023ab475c820328e61ffc42f8ea92d721b4436697c0a0f7114c2f984089c6f0b648a54b3381e2061c03b48098cfa0ffcb2e86168ff709e459947b5859643520cdc10508b6066c75c8ea900d6009cbb88ec30d3a0394bdc8eb101ee1ed4bcb82e305be3ad47568eaf03b217ac89587fb0ff21fb440681ff221e1604c1047b59d863ae476285e700d60414013869d01ca0af43da892504b209341598c048f6b3b0c75c8ec50bce114c7548eb101ee3ab430b978920022b9c13f81d703223a921efd4b30809066ebe7922f07b63aec1e98eb7078a066c75e8f5908862b6cbce8ebd1402187c7548ebf0b1234dc239885910665404755826b1d621b4c69f90870b41066e9178023020a02140cd976f1d49066e91783d30bde041401180850c3e0f7c0a881a104de0dbc71b85df19b1058687b9458804f058475e802708863aec0cd9784804f058475e8a0110123aa43da8e3322ee3ad40f781eb03e63a949d08ec1004e41ec8af8ebea0f71ed4719979d0f6a38cc0cd8eb901c203348e64027a0f6058475e8a01004e3ab40e980cd02e6449c90182751d56529c758517782c23af450088090f6a38cc83d8ea903363ae40138ead00ce074c07080cd059a031c3f691771d4a07c4760858703fe05cc8e6c40f004602128bbc0271d5a058475e8a0120f6074c16691cca0f7066c75c80e1011e3aec1ed840e8f6b3aa40b08ebd1402009c75687b50116000c0068ea703d207ac7528eb502f654c495347b59d52058475e8a011012009c75681d330561ed476082cd1d6a07bc0f593d31d4a3a9c9d0807d24fe1e8a500c0f91d5120262f2819b1d72038420a419b804e3ab40cd8ea503de3ad416681611d7a3aa407c88091c6611143c285f31d8a058475e819b1d4a3aa407c844503d23a9c04581d3004e3ab403381ef1d6a0b340f88ec10b0e2024719918b0d96031c44580e101be179436387650ac2145c28d8ebb12a251940208eb69013009c756806702c23af40cd8ea51d5203e422281e91d4e022c0e981ef1d6a0b3489987f91402064c404832d20a928060b08ebd03363a9475481f11d82161c75f859f099e35620cdc1611d7a11140138ead00ce074c75480f90336136c76081f303da3ad475393a1059a0cbc045913322321fe40b9817b1c6620260138ead019a480ca73419b82c23af475480f9088a) (ReplayFast.packedGroup 6 0x182475c8065017e042c012802b004e11740728ea92ae604143ce8e330f9622640bd84512f2e1ddc76045ffb0223ac40d4869b05c2545c1c98ea503ba022c3048eb900ca02fc22291b90f7a3b1440885ff1d861b4c17755178c120e4c8c6976f1d62098434b469b8d365fea964c3931d4a022c03292c51d511a6e0d486091d720e4c75280250056009c30f869705c61a6c220844501ca3af408381051d523ac44f2ce3302f656a234dc3930c1206a430f869705c65dbc2f283931d4a077404586091d7202fc75982630f1638ca34bd28313ca184c389812a8c130e4c7528065017e389c96495170d2e3ab430786031d8a3b0c3048ea701160774c0792c90d2e3ab412680250056009c0738a0101ca116475e4609824e04a4304469787263a94019869703ca48bc7604697806600ac1c98ea50d360cbc75a80bf25921794a8b9581065a009c75995911d620ee44688ebd14020edc03294c71d5e0df4753808b21e61ef4101888d1d561a5c2075591ab22119c9225591817e4634a8b92c90bca531c75783931d4a1a6c1978eb52b225e34045978eab233b1401986d120ea3af2ac0c2d705ba3ac4757918d298d55b6bea8eacaa2f00cc220840eaa033ad49d18eaea94f0e4c75280250056009c92c81071d6a46ac1978eaca92f0df47575469817e415c757808d12a14b2601984128d3700cc209924508ca3b041c98ea50882079422c8ebd1402042c05f845f1d76023c8a080650f7e217c3de888d21ee119c76285e50d363b0c30182431d591a6e36684790aa21a6a405c80b00f1208e964880b800e08f2404d28d22351ff6c088eac8c233aa40bd910288231f7c3fc8209065e08f21c9c03308223b143fe94690c22104476282d91d620b8c756806702423a9c1728eb505be3abc104918d1012022c05f810b101608fc2f58eb31d8609ec719949702e601f4754879d0f461e9440088230fb622643f6881105de0e4c0ff828f035e112ca2254978c22104476282e31d5a202c16f8eaf23620cb4013816e901718442088ec505c63ab403381211d4e0b7c757820905b23ac48c6880901c6022c05f810b00661fdc3fc91370fba44cc14781af08961914a4b47fd8c22104476282e31d5a0b7c757820905b23ac48c682e51d6a038c0908ea7024a048c05f8e270bca181475c979d0ffa08fa208c61110163ac416982d51d5e3ab4a5387f7082217948954411a94e1fdc308880b1d620b5475682d31d5e0824bb9861101c61042a53c1211d4e18444058eb105a63abc16a8ead0412202407180bf021600cc89b87dd051e06bc3228649292f145c2178eba9017525c75c880b1d5a18440718033049a105aa4bc80b1d5a525c719806302423a9c30882db1d5e4634404808b017e114c3de8811231a200cc069516a92f18444058ead05b63abc8c6880304b23aaa8c3d18d0be6529cbf74ba58082525a405c0332ada4634404806702423a9c04580bf226618440718033081e5e8c75c480982421b163628ea68c2300cc4048611081e3ae2308c80b1d8a00ac01280271012039407386111d5a048475380bf0be6114cbd0480b824204940918e272f7a202c8c3871890172e9440497b90d8e1b2c01381210246564475a97bd2f823aec015802501ca039c75380bf02160d4c1c383b7217a3ac4177880b0fba5604a8057b99c4e048409181252f7a5f0475d85e50c0a5ee475c57c18cc20e1abdecba51012564475a8125024600cc71390bf0bca181475c97b908523aeabdcc02b004a009c40480e501ce184475681211d4e02fc22597a18d8a40025d2c02b004a009c40480e501ce564475a86111d5a019c0908ea70116049409180bf021600cc71387730eee1c6476081e12f423aec2268ba4af4319742145397867e3aca5d2c0c70fc25602404d3970c223ab40908ea7024a2804bb78ebd1d8a116422d84571d723b0429d8ebb0be6146c5d28e3301e63ac44048d6a974b3a9c5008ebd08ae3aec22d8ec10a3611647628ea9039203dc7588ba504f2185a5d2cead14023af422c8eb90be62e929cbd5911d6a4e5c759833f2ee94e5e22086111d5a019c0908ea7011602fc06387bd22661f8487b912f272e3b14bdc845f1d7217ccbd08441080d5ee60908ea7011602fc22086111d5a019c06387e1272e3b14899912f02163aecac08ec108ca3ae42f9979f8796101a9cbc10b08d2118c9cb579d83be02fc08580330412531c89581af08961fdc28b8ebb226e10bc322828ea8d351a475c576f804a00ac01380e71402039422e8ebc9f9b3f34205559182420e2c0918382aadb11242298ebd20ea3ae2308d7b30c2154c601f8950a373114c1338e332efa09843c585e71d85184609281230062389c12991b91d72182630486110e3146e67138125024600c412986071d8a17940908ea7017e0ffcab697d51c6646e4ac881e11d82118422d8ebb1d7a54c4bbe51b988a6042c5008ebd08ae116c75d8ec1079646e420355919c4e181cbea8e331d8a114c2f2808b0f1555b67138125024600c412986071d8a0094015802701ca55b47198267020a3af2ab6c02b004a009c07280e71c4e0494091803104a6181c76284530bca0484753808b017e1b143c555179d86539e12d8eaa8d8b075475440bf8062389c15e80bf29ce3b14ab682530d8a3a9409181250c0d1b1601582bd004a009c36294e71d8a)))) (q (q (ReplayFast.packedGroup 6 0x38cc75481d704ce3b1430385ff04a60cb488c42678c12099c75c469b8c123ae41c98ea50aca0d6c760840b017e042c01887b928be1a6a3dcc35b1d8210447538033011e3aec3c9c4610f1714bc213469b80ca44643df9179065a210c00482530bca230a2b2c35b1d82102c2088ea70c123ae41c98ea500ca02fc012802b004e3af422d8ea901ca075c0828e3302f615942698ebf0b2a15dc2978ebb011e22643ce95728acb182475c80bf0f71102e012802b004e039c50080e508b63af21adc5651d5a0d6c8c6981686b71044753835b08160cb401885651d5a0b84129837d1d5e02342f283931d4a07943048eb900ca02fc3df88433035102e2b28ead06b60b841c98ea503ca182475c84db08223a9c05f810b0816450404694968817182475c918d2ede1a6c758840b1d890d6e2b28ead0c123ae4012802b004e1e2c1ad80e71402463475e8eb11c6e0b54762869b0817179c1308ec286b73ad43fb86091d72042c1c98ea50f161e4c3ea88430f9e159475681e509b61044753812700ca02fc01891412fce0044757840b05b617942ff82531d8a0d6c39f876714c11fde3c586091d72042c1c98ea50f261f5442185651d5a079426d80bf04ba3ac4202918d002245023c5c5651d5a0e4c75281e50c123ae426d80bf065a60447588eb3231a098c12b8e331d5600fc03c87a728d2254442185e5295d159675485651d62182475c87f71d8a17cc1c98ea5017e3acc47080f10f1523860f284db09a91fde2ff87f71d5117fe2088ea7006617fa3fbc5651d620b64bb783931d4a07943048eb909b602fc085883d02f6449c3c5c2751c6515961c98ea503ca182475c84db017e042c8c685651c663aa4a6c8ec30f16348441e478b811a1e2c75747d18be613523c5c4111d4e182475c83931d4a042c1be8eb5065e4f7c3c94565a31a0e4c75281e50c123ae426d84111d4e02fc01984d50be63b142b285ff811a023c7578ebb08c619840de842e8acb0e4c75280bf03ca182475c84db0216606441e44d5a5ba3f4c20544118c123ae41c98ea500ca02fc04581dd0bfe3ab44748eb10aca46342f284111d82136c22887bf10863f32208c7d11d6a00ac4748eb1004a46343fb85650f163b142ff839303524a0c3048eb90066007c3bb84110896111475d8ebd2eee186437084d511c110463c58ec50fa23ad43bb802b11d23ac42088025004e46343fb80e507263a940ee808b00ca02fc08587b70fba06bc28b8bd28fa323a475885ff1d5a0e4c752832f0fa123a63c58ec50bfe3ab41c98ea503ba022c3048eb9017e042c012802b004e0b64bb787f701ca5fac0838e331d523af40bd84451d6642e488c8ec1065a0cbc8fb8eb48fef1e2c76283931d4a077404586091d72019405f844108c611a43df8ebb1d82210c3fb45658f163b141c98ea503ba022c3048eb900ca02fc758918d11d21efc421856508c611a475d8ec10fef0f2c26d84048acb06a4019801f004a00ac47086091d720e4c752802703521e2c7628eb108221fdc2ff8ead065e3ad44948ec109b600ac01280e5231a077405f808b00ca23a43df888f0f6e1f74085803318561d942b285170a363aec330842e9857371c330920e925300ac01280e50066007ca33909318560e1a474c3931d4a17fc75687f7065e3ad475884110f163b140d486091d7200cc00f80250056009c2208451089603947608ebb28ce1984470d093070d1fde75884110bfe3ab43048eb907263a943e88eb50fee24a471988c51d511fde75887d11d6a46343c58ec507263a940ee808b0c123ae405f810b004a00ac013914109b6134c7608ebf24ae485ca3397e30cde0424bb886f48fa310448c685ff1d5a4b243048eb907263a94012802b004e110422280e51d7a041471994d51d5110468c6878b1d8a17fc75683931d4a07743048eb9017e042c019802701c60b9416f8eb51d5e0cbc20892c9035e114422585171d823aec21786b90afd1e2e2ff8ead07263a940ee86091d7202fc2f9845311c21f44758918d0f160cbcac08eb48fa3238407186091d7217fc75685f307263a940ee810b004e0b4c16b8eaf1d6a0824a30832f0fa2134c474878b1d823afc3fb8a010fba3af494e81ae91c3182475c85ff1d5a17cc1c98ea5021600940158027230e039c50080e51d7a116c22b8ec111c23aea8c3c6091d72114c2ff8ead0be60e4c75281dd0116019405f87bd0f7e43dc421878b23723ac48c394731c66005c003840b02b244428dcc3931d4a17fc7568eb30c123ae422981dd017e022c03287bd21ee17cc13494751d551e2e3048eb908a60e4c75281dd017e022c2ff8ead0be6446a34dc6091d720e4c752810b004a00ac01380e71402039475e845b08ae3b049678eba8bff182475c83931d4a042c012802b0062009c2ff869b01ce28048c68ebd1d620b548d58e372392094c22b8ec51d820cb41308ebb1d86179c967469b835217fc34d83931d4a077404586091d7202fc8dc8ec51d6609941318ec31c66179c3c551b981160e4c75281dd017e01940d485ff0d36031c84b810b00620b8c129832d2d0d1a6e3048eb907263a94012802b0062009c220845308a211147628ec11d7a0b8c8e4825301ca0c7c082812b1c66128c9538bd28d2f1ddc5e945ff83520e4c30485ff2ef21a5a2ffc5ff1d7a06a434d82e12a2e0e4c75281dd0116) (q (ReplayFast.packedGroup 6 0x3aac9d78eae8f17117c75d84651d82119c762918d0166094c34d866330391a6e0f281e7115d198e031808f058a1104ae88951276a00e41e982148c133ac4bd38eb50c12024c1c446098c12469c196918d01660c6c966882510521e8489297d906aa3a92304c17b2fad005e886883928e6005c9c945ff88d60b048c685e52f065e1c75d44d5a0fa3ada243c5b50bc109ee01f82c5231a4dd403c8ead0f3a01bc4008027058a4e549ba8eaf124a3ab2132cec307263ac4759827b04ca3ab413884d5090e3afa26ac1051c663aac01f82c1019e3aa48c686e108ba02cc01385ff0c12179403c86c30f3a191440084d5272a3a9475791132852023c75d460984060b048c680b3004e08fc886879d22fa05cc0bd860782d63a922ffc0b3282a3b04016927d1d49121e761827b020a38cc1c98eb11d66099475682c11d5246340c3918100f909ee7598ec32a163b0c1c98eb11d663aa48c686e100ce0b0413d82711c663aac10184871d7e061c8be879d0f4a20048868811047e44842f28eb5242e5fd47608eaf02c254ac75d448785823aa4370845d090e165476094150bfe3a94a6a91132f223ad22ffc0b3004e13560ca816a882307640ff440b87a6540a1c9d65d1d8501ee41f8843212e1e9c03d94e886b74a4471942678166009c0b5407b800a01ea131c80104ce098c7574267889e5fe4047918d04ce415c1a793d31d4a22640ee978e84cf20e42f286032f3e3ae2131c6492ff24e54a734245804e01bc3d288110d3a03948d582e31d623b148c6980c82c3076c9ea4129820e38da016cea91c6605ec05b80c3018a00b403781291d5a3ac475981611d6a47dc196910282c302dc061806f02af186c756402d805a009c0ab82d9239100b6059802d003a00bc04b869d1d763b0c2258eb90bfa51aa094c17b016e030c059802700de3ab446294d5065a3ad403e87a30fda4b442c0812882af3aa47198eb102ae3ab40b089e482c71fac3d08b3282c33aa471981571d5a110401380bf0eee15f47548e3302f60544013859525c63afc0cf92170c1e3ae42698ade82af02fc0bd80b7018603140598027118a53541968eb50252160497192d1242e1fb42f2947e82531ddc220857c817f0b8c1728ead29aa3ad2059c0330c123ae42088ea701661104228844b02c23b02059c4111d4e0e4c75280bf02160094015802706b63b0413180b302ae3b142ff846901ca04a475e91d3020a3aa47588e3302f653aa094c0b306b63b040ab8ec50bfe102c13181291d5a182475c83931d4a02fc0858ea903ae4af426a883d1c6641ec89341618f163aea0abc0b306b63b043048eb902523ab42f9840b04c60e4c75280bf28be1352059c26302523ab43048eb907263a9405f81570166099c76285f3048a3ad416b82dd1d623abc850912b1d7a1ffc42193d92eda3aec83b8eb68167038c13181291d5a0d6c76086091d720e4c752810b016628048c68ebd1d62529c16c82d302c63b1475787d30be60582133c26302523ab41c98ea5017e042c17282df1d6a3abc0f1832f2379055e13181291d5a0d6c76084111d4e0e4c75280bf021614bc75d808f02ae099c76282e51d6a078c8cf426782ae1044753835b1d8214bc75d851704c604a475686091d720e4c75280bf0be609149ee8eb50c920b74757415781c6098c1ad8ec107263a9408580b31402463475e8eb1294e0b6416981631d8a3abc3e6884702ad098e0948ead06b63b043048eb907263a9401384d31d7e098c500918d08163af475880e30b2a529c16c82d30aee3b1475785f328b2468c0ab426387263a94a2f81291d5a182475c86631d6a098c16b82dd05ca3ac47578ec5011a0824a3d426384c617fc1338ec484c70e4c75281291d5a098c0ac86631d6a182475c8065017e44cc3d0860702523ab42088ea7017e531ca4b46078bd601f41cacf911d85098e3318eb50c123ae41c98ea509a63afc0948ead06b63b0405f810b004a00ac0138263072a3b142ff84692fc61ddc92b91190c0e3aa4bf6912720f60422331c6091d720e4c75281291d5a019405f832f072a3b142ff91330f421fe430385eb1d86544440585651d55181e05f812922363ab22b2c2731c650e5613181291d5a182475c80bf0be6446c133c6091d7204a475685f30cfa0d6c76084111d4e00cc012802b004e02340478a071d5e3aec230852f085e03945e986632c19098e0948ead06b63b042088ea70c123ae4019802701c6098c046808f1d5e3aec16f852f085e3b142bf86630be65834503426382523ab41c98ea500ca02fc89987f904c63b1416f91b11d5d098e3048eb9017e17cc121412986b63b0409482db1d5e0b8c762808d017e0b54758918d07263a9403282e11d6a078c3df884b02ae22643f387bd105244cc3e780e30216009c7548267107a233c89382631c65099e0f185770afe16043b281ff02b20e520abc4111d4e182475c85170a5e23ac75d412986b63b042088ea70252049c1c98ea5017e042c012802b0062009c713840b02ae099c76286070bfe11a412980e5065a45040f18eb50eee06f45e942678aca099c71986091d726044bbe41578aca0e4c752869b02ae3b1413398191c65055e1c98ea50d36055c0ac835b1d82102c03280bf021617fc06390972d0d1a6e2b2835b1d82102c2088ea70252049c1c98ea5017e042c0188e270d36) (ReplayFast.packedGroup 6 0x66c7198017231a05a475682c10f0a09162f985eb04ca3b1211fc1e11d7a005c0b48ead0582066c719918d1d4a08fc2f282451d8a1e142288214848b066c719801702d23ab4160918d26e908fe752801702d23ab4160819b1c664634031823f1d8a17cc22987d1140e43cc88d8899000e0564a67423f9d4a078475e801702d23ab40cd8e3304ca17ac5038987228a08560168ec083c30ffc00b81691d5a0b040cd8e33231a009cbcd8395088a3b140f08eaf012a0b7c072806d1d4a517c47f8063113244cc4a891a90f3a1fe4003807d02b208f20f0c1691d5a066c71980172f363b141ff839503c23ad4172821528be3a9493a80930d8908560b48ead04120234222819b1c66005c160918d00c602cc0138899226646a43ce87f900fa08f40b981590c0d07860b48ead04120234222819b1c66005c160918d00c602cc01381e1113244cc3ce87f900fa08f40b9832f0c0d07860cd8e33002e05a475682c1231a02cc01381e31d4a078411e910d0f3a01f40b9816a83c3078c752832d2ee905a600b82e7033638cc0b482e31d8a085475e81e12efa3ae20f0d77902d2005c16d8eaf057a46340cd8e331d8608fc1268eab26b2078211fc03f040a467403c421582d20b6c75782e31d8a005c8c6819b1c665de476186cf2efe3aac89f910f0c8a19244068ebb0f42471c9658eb683c3083c00b819b1c6605a416d8eaf05c63b1407180d500de02cc75d8649048a4b2c75b805f006e0f4c1ec8eb90cda179c1268d8a82d301bc01381e11d7a447c75d821502d23ae210ac1e11d7a01bc013845901ca00bc34e8ec30c0647fa0b4c1e11d7a01bc01381691d82116c49280e51d5e1a741328ec50c921a741328ec51d86116c00b819b1c6609eca7341698896023c0f08ebd00de005c8c6819b1c66085476182651d8a0b140b48951007e539a0b4c19b1c6602cc013869b03ce079475a8ea504c605a43ce817300f9085600b819b1c66009c34e80e508ba3b142f382c52fe245920f0c06f002e0b9c0cd8e33004e5de4761869d01ca07843c58eb9108a3b143dc846908c6094c7608ebb065a1a6cbeb84db2132247400288430f4e5efa0f0c19b1c663b0c00b918d0166009c10a8eb90c1e119422f8ec51d823aec127824902e2078433142158bca066c71980170da62114762846908c63b0475d9199225e216440541e183ca3a9200bceb1002e0e4a06dc46b1eb248241e497bf0cfe1e744168420802f1ff400b869d004e17a42f58ec51d7201ee16c91fa802f066c71981e100da01bc0388ea525223ab475c807b01b6268c1978eb51d6609a47558203007e01e43ce8839221a005c11f8ec5018a47dcc0d8ec081b707840cd8e3300de3ab4948832d01b63aac1348eb280f7066c71981e100e201bc756806d2522187c730807b065a1d041ae82691d56036e120803f21fd01ee75981e1042a01c4037861f0c2e066c7198eb900da3a9406d80b3004e47dc1dc8ec1076e1144c0d97f303ca1d9441f807b111605cc2b1858100c108560cd8e3300de3ab403692911d4a187c05980271d6a5c140f187d30c3507863fb8ec50d3a066c7198027042a3ab416781e1223a0394757835b05ae44ac75a910d0f3a01f40b982671d4a078c19797df101108561a887f71d8a1a740cd8e33004e46ac10a8eb904aa3aac94887fe85ab05cc0b4421585aa1a74059802711a211942068ebd1d82204c01c821504a252ca409c19b1c660b5434e802711a23af436697bf0f4e217c405c8f11d510d461a887fc8fff066c719803f088202cc01392d500f23aec3ce846110723b04204981b2fae5fca1a8c7f71d8a066c7198027059e078488e8eaf06b644ac886879d06a23ae4229878486a3066c7198ba500f10786167869d033638cc01380e308821ffc3c28eb911a2119422f8ebd1d823aec366978306a207840f382091d4e525c75a47ff83360d6a3fbc69d033638cc013812905b23af40728a010882119c2318eb91d764664420884321ee1e9c96a803f1d560954756819b1c6602cc01392b100fa0cb43e9d7f71d511ef6162913283375eecbc4819b1d8a3aacab697711d864634101921a83375dc4761869d00d61ef475e8105004e066c22c80e5231a0b7c757978910063aaa0cdc7bd1d7a0414bb88ec30d3a3aa403580271d721f4c0cd8ec508ba039417182df05ca3ab47578eb522561fe4406912083373ae43de8ebd2ee23b0c36797891d565ec483c97d503351f4e08297711d861a7403580270bd6179c7568ec505c6452a3ded56d2ee23b0c36980b3004e1ef475287d30fee204c42f97b702e23a4c0b547f79d5202cc4768eb51d6606448a347bd85824634bb88ec31d52075c3de8eb9088a45aa3decea903ae0b0403397711d861b4c8c690d52f021ef440888ed1d6a3accbc9826f1d8a250475543df888a075c0be84d307be004499343df82fa0f7a3e9cea90166161c2c497d31d810f7e0eb84d307bd15962229200872b3ae475685651d561f4c762979b108a0e522b2c2c100d2280422080b3004e5e2c762846308d23aec760808f07965fc480087bd113244cc2f590f70f3a44bc76184052fe60cb440585648fa70b042318ebb08d23b040478a0108825f34719803f2fe225423dccec508d23b0410080691402110410b8eaf2fe2201a3c5ceb10da64634233845f1d8a3aec3c5820f042e))) (q (ReplayFast.packedGroup 6 0x7220aed32d12f24e14677415783e615f2084c673053219aa06dc7150e1a0d62065c679045e3e7a062c44703ce226205fc11b12ad02ce07b87bc80fb07ac0e4407181f249e2016d3c9279654546cc402780b23cda00bc6bf0d8e118c3354007804e01c475680071d6a0b0cc0b400780e23ab4c08807d065a01c475680171d4a066c7198ea902f6009c062800701ce3ac408482c5057e00b47628eaf1d72099482b939d0c3e17943068ebb257e51f4bcc407d802e3a940cd8e331d5205ec013800701ce02cc75882bf05863abc75a807d06fa1e748f98ea6816701c47568027002e3a9400380b31d5e601c8bb40b381663ad40388ead002e3a940cd8e331d5205ec00380e706fa3a9c8e691968167001c0838ebd00e23ab400b8ea5033638cc754817b004e031406080e7239a01dc3ce927f295901c67598027059a3ad41678ec5000e032c8d78ebd05823ac400b8ea5033638cc754817b018a030407380711d5600fc8be87a30f4e1fb442f80b323ee3b042c388f1300251c2059c02705823ac413b8ec3002e3a940cd8e331d5205ec00380e700e23aac8be879d221a0b3475a80c501a2389c1968341066e090495885e52f5501c601382c104d23ac2016c02705863ad415f8eaf058a3b141608ead2f4e41a2013c02d0336009c003810900e23aec059978480e3005c752819b089e11340384027817e00b406180171d4a001c07380cf033638cc0138107255e3af47548ec5088e036c0bd8ec11d5a3acc8fb861b1d6902fe01680c3002e3a9400380e7033638cc19680bf0c223ab205fc32d01663ae406180171d4a001c073819b1c665dfc75580db1d7a041c754817b017e449430493a1102246d476181572ebe3b120abc00701b63af40838eb11d521b3c476837d1d69036e0598eb9088e11247608ec50c1e48f2059c0171d4a066c222845308a23af4038c2151d8900b600b8ea5033638ccc0c802c807317942bc402d805a5e4400b8ea5000e3aa40eb80e7033638cc03188990f3a01f2016c0171d4a001c073819b1c663ad40f18ea902f6055cc0b800701ce066c7198063002e3a9475a81e300e244cc3fc88990f3a00b4756832f104500b601680171d4a3ad40f1819b1c66018c00380e700e222643ce815d1d6e036c01c803f1d56083c00380cf019603240cd8e330166094c2f280371e6e0f4c75d91651d71036e00b8ea51d6a078c0cd8e3300c6001c073807111321e7406d415d833638cc020800701ce066c71980b3004e1f4c03b40719d6a3aa40cd8e330006005c752817b255500b675a802d00e23ab206dc19b1c66001c0738078817f0574880917c80e301c40068003065a005c75281e3000e039c0cd8e331d5205ec9f3807680e30cb400b8ea503c6001c073819b1c66018c44c879d017e01c411f8eb6817f001c073819b1c66018c75e81071d524b147584071802e3a940f1819b1c66001c07380cb019202cc7138eb306720d1403895311d5501c6107939e805b005c7528eb503c6001c073819b2a6e38ca00bc0b3004e05c4bed802d002e3ae4003819b00e209140844071805a3ac4160819b1c66005c75c80b3004e05c40b593c3000e039c3c2402d8166009c0b8802d272e3ad2016c007002e3ae4059802702e205ac9e18173065a039c0cd8e33005a3ab4166927b1d5602fc2f58070817f001c073819b1c660b3475481d9101101c61368ec2805b02cc01397b302e1005e059802702d65f94059802702e205ac9e18173065a001c07380d1033638cc71380171d7a041c75481a71d620d0c19f834706763ab475a96f9058207642f297a4802f02cc013817102d64f0c196800701ce03440cd8e331c4e005c7588ea9034e097419f834706763ab475a96f9059a07642f28808802f066c235800705ce0422003c1e11d72092400384652fe23b02003c1e11d72005c0b48ead0492001c75281e31d6a0774753809300e2079476092571d8a02fc75e86d105824634bbd824c800f02fc75e802d03c23ae4038801702d23ab4160819b1c6602cc0138171065a09343ce910d236208f41218eaf000e179404a93590af2039475d8eb705be036c762424d817e3af40f08eb9033638cc11f87f0849300b40f08eb9002e05a475682c1033638cc8c682491d6e01044a8928d011e58ea124c1e11d720f4c0f08eb9081e02fc75e802d03c23ae400b81691d5a4634233845f1d8a3aec368808f2f1908fe02097be817f00b40f08eb900e2005c0b48ead0582066c719918d00c6009c22c80bf04ca1a7407282df1d5e023411f9133298e1e842f292cb09a908fe05f81e11d7201c422c802704ca1a7407282e5047d02fe0f08eb9049a02fc75d8ec503c23ae422c802700e2092411f93a31d5e19240b48ead0412005c160835f2255092605f8ebb011e078475c8459005a01c400b81691d5a0b048c6802704c6531c124950084c7078475c824d8bca4c32124c02d002e05a475682c1033638cc8c680630166009c879911b000e0cb4197911105aa3a9211fceb503b23aa205fc1e12f0900b611f8ea503c23ae40388017033638cc01397df1d8a00b47608447089a3af475d911f017e3aa2016d7df1d8a08fc752819b049200b475e4249833638cc06181e11d72005c0b48ead08863aec2ff9358847f02cc013824883c302cc01381e1018608fc124c16b278605c20f0c1e11d7a) (q (ReplayFast.packedGroup 6 0x1c9c65c51fb888610cc239915da2ba02728fcc08d0112023c77c51318a86132a7cbd05909913e4e034845322613e3e7cb8f8f089a3e4a7cbc45108963e5a1f7c4ad00920fba7cac7190947128c7ca50098a8a072a7cac4a1006d3b2e81986d120111fde76587f71d9a10dc7ca51f788921b4423c51f3823e549a73ac5ad0cfe39d28eed52728aa178274bc63f25a5200e392867f16fe476c74b8bd111c6200c3ca80fb0da9476e39292f2a273042423193069f470b9c89c4f6ba9f217fc24380ff25b13da6983917902113a8e23f86f09b6336c475145c38b8607540ee8f6a8b873e8c7b442978ce6170c14b866683cb07944e1407980f224ec01e80069c330a648ee4c6398c6386260ec4eb1839135e23184d6837b06f4251812aa3ab0254aaf519b8116466a8e8c44301f205848fc511181e6018c16284532221473e0749374a39b15342a58d64a37b10c43264f7383b607947b951b98ad2513213dc27b155146d601e80f1030201da8d8c08d057e44ca8d7cdff1afa13c457651ad8ec216828d5d24d00825d0277bc08d01123bda8d4d0fd235a24728d3c2990929468e1f49653066d467e6ff8d62a33b1c4438a8614a32f1cfc2b4877c8c3b1fc430e5191863e47428c6c72b0a9a1db28c3c46d0db5460631b8ec2a2f3118c2135177845e0c048b5d2e9221a3f3415d516582fa38ea8afc033004605328a2d1450fd5456602f91d4a297089c1168036901f03dc174880f03fd45163e78eb8a28342aca2a4aabae722aaa79ccf391cda3dca89fc5b5225718fcb6942c9859a0b247f151258c7a4492893cdef0a65449611792e8a243048cc02511d8e2a1c4430a83490ef5446e248855709bd32e639487231971446609c8141006d3aee0ea8eba928b18844a251138c8231aa3fec1d50ff9058e0208162a21b19d4b39510388a2606a1efc0f907bd440607c96b8a1ff1cb4b3f496d8c5e25b263ec08d2b79292e3378a4a806300c463e4ec58e263b1203fc5c500fd3b0e76188208fc7077c3f150fd8896528a87bc4312ffd34862a18d2088271c1c20949a3820e268a879c445249943763209546a1ab065c8bd50c58b26494285cc777286542861b19716a13316ecaf74f7d860a3df249dc03b26d105e60bc893a9267133c499418b8cde062a5fac74517e941ee33b9158a0d314fc98c502b8ce249b2800c66f258d3f4e04491909f9b040496c4f91a15633c27c5c06b2ddd3db6282935698fb007c63e4ec589424d82654c13f19510a6e396829a9d875224b284e6b8a8e58ca639c1791cd52fd63918c72925324a45fa45bf8ae6476a18ec31d0b7d3b066ab8d730aa2359a75fc6650cd6119caae4ebd9eda0a12132c52f04c9084e02d82129d7703ac0fd4eb983ba4a2a5f1c44d0862161ca828be32251294e02d8037028a4ea411a83f114a53ade02c83d507f13ad602990792572379c11783f907ea0f5c4804eb383d64e8a758c2df0cc24bea757c17d22bd3ab60f387672811104e386871508253aae0a1813b2a0d29162d2862309d62912754c3e909ea5c22753d5d70e993a9633b97229d270e2c8694e618e2e1c3cb44852d214938de2b892809c671534a474e278e7252c412b9016948b29148564dc986ea5af2690c503098933ce0b596b502e133be2a2937d077d30ae282890097a34ecc3a44ba58a8a168255cc12d15712c5e1b0906307052c3e16a83f895bf13cc5e84a6787d2591c522d60f0b9128062a196a093cb19e417e963c9347117494f48ef83b6076447749878c7a5b4a4abcdc909f22c3a4a2c5a52bd629142fa49418cd6199416f86c6918f231c36a42458d0e0912494c92909e613e46a2492995ba13ac56f492599e65bac6a4421d853e0872484c05d098242ac0a548ff8c7623b633a85dc91d73eec7bc817b1ce523a61708252890f19c424348e188da2fe2468c04707d6437404e48cf8b461bdca098666918b13bca6548af83722f4a422c3e91a8521063138d9c907b43146a8482986120f0a412c4f313dd202e0f987771016073423481b90afd208e22292bc9027075c0fd480b8a821514a9446df8dbe1d8a404c18321751ffe0c192148ffb06044a247f98e7a15b435d87788fef3b2c7c547f1a51e103a3e9c63925a51f46340970c816f13f443a887710721fac20280c3016e07ea3e1c4510b0a133c202974d09f91ef639e877c8f73115c213416382c624223c5c183217643f490a4785821e1f0a37fc44d27551b160e6805503951a6e8e790bf070119b6339921c8cc7046c0df4413a51e104a30dc56b0365184631390668c1f011c07593a5035d18360cb95848c1319dca1f46078aea07cc4104603a636177a2ffc67305320ae22bcc46d0da9158e1f1842c89ab227440a86ff0b950ede31d866f2606017c93643958cee08b4b0c43938d421dea1afc49d2bc10d6e33792c727de4204a3e435185f25cda1a3c69f0b5d0d1633b83050de90ce6352924a866f0fa42e4432f8a86168216dc46b0b3d0b560198023028909ee0988b9684cf2c5cb9d426583da5c02131d49b2cf609841de424d8cee1212124c41d270e1482122c6210b4a299a121c66f266648ac332417fa05605fa120c49b0e464d1c26484e707ce58aa11fc31b02b908f633c85e0842b1244b4c420f8f8a04d20f1c15909e638920f0c4eb2c8d066e3399733056a19f4a1841698156) (ReplayFast.packedGroup 6 0x12042369559209615248429688a5971e5c2768dc916d126f618789bc8f2f13b43cb8c2f8616521a4decc2f24b2284a3cbc9bd29ee1e5a95ec39d2d265a2268ace611a2a14ca3cbc4ed073a4b9c3cb4a51ad2a0c248e24797937a145495e879714a235ec7548d3694a33b0c2e492cb14a22b6a761c6271ac229445754797937a35d46ad8ae529021e5c46249bd89da26f4b5f8928943b15149b78a1d0b4215b40678484943b4dbc50e8ba4937b13b44de8dc916f22ddc7548b669b930e74b4a8545077e521c1b782f70a224dbc2d08a1d8ade37224dec4ed0356361c6ad8d690e4e439cb5f8ae4835715a40d544ed89da334237bc0ff015913b637b84ed14391bde2768d0b19c2336437b8ccf19ae26f42e4861f0c46336c761866f0cee3e5e2548b1e943b287437b401b80363e5a8eac01b23a90e9600d83a49f2b006c7ca44a38036128a109c01b0425452e00d914aa233006c88c4ebf80363afa755c01b1d553ace00d8eb299df006c6774a538036294a8e1c01b2385180e00d8602a61f006ca83433980360ce288fc01b223d009e00d8026a5e7006c9cf49978036265a094c01b02514b8e00d97489c17006c70552dd80364c6a738c01b1ce1471600d91c4a5ab006cb2052c980365cc2181c01b06053cb600d8f2ca4b3006c9874e2180363882437c01b10dd417600d905c9e6f006c79b4c538036314a688c01b1a21191e00d86469b7f006c6df50938036424a92bc01b2ae139ae00d8e6aa3a7006c9d151c980364eda7b6c01b1ed90c1e00d8306a1b3006c97150bd8036495a82cc01b24b13d9600d91d29b93006c8e44c2f803642f2597c01b1ec9039600d80e4806f006c01b4a4580364162276ca451b921bdc66c8a450e3613b44508b4e948b1bdc66c8ce1199e0fa46698d07148a218466d887d0e7a1a9ca27891b0a923354a488b2f19b922862a294fd26ba01fa37bccd11142335c66f8cd925920fd42408ccf185e5a14acc861f0ded30be66b8ccf08da0fa456784f70a1a40ea450ccd925922d3c66f88a11b922b3a450cccf07d2334c9fc8867114248ac66d87f9185e43645f04c2f999e337428e8cd50ad230ba968c1b92ba94b3e1f48adaa59b25a498352bd89020fd46cc8d4113f24af46be52cb9ac635847548d32a593334c66c92c9199e33847548cdea59313ac6704a1d8c822872611c5690d16308c29b52c787d22d9a683cd07199d062e35091690ef21c3c386853506fa062a962c3e9199d467e3508569123619748b4870f03160df434548cb919615e2037c53d00dd3aa6313919e9a0f078466946f98dfa0cda37bc3e9268a224c46495592cca15e2192c32511a517261f48ea90dee1be468385c8a57b11b481d52b1a82e5672957c4f9233d207640e90d2a54f0e2c978526b8746514a934c7952e4e1b5a8f1cc8f0c4e32428e7ccdf0c4e3382889c6772225242e935890b03152cbe2dd900121022cba8c5c01b0cde1a84376820b24d2462c33292590e1a0e4a8d7c01b0e7e456c92c8778982b5b8c6a4451d883a0fa42478c150c3e52fc27394f510ce218445c887d0a32599428e4c1587d2107460a966526a5467ea0b95f4a1a31cdc8684df98e7a52f26fbc2992c9e0422579c3f31bee132232dc71f03724fd4a42865b070929be057943500ae121a1e7c3cf12f128c638b8978943b52fcac68a0493f3354c5798d8693c3006c2518a31006d197629e85690e261c34299865d123526e629f850300dd25a600d91e292431ac42d7491b8ad21de248cc3e919a1245e132866492171704537482581463862382d1af233d082e337820a83575a24382870f073a1ef43bf954f2aa614f4bda853282ff0dbc1dd406f8ad2166a036c01b2ac64cb414a84a280d71ac4a2640619bf205aa012d6e711e9006e41289b906e2006c0308825004a242c036806b02fd01860d589b900de01ac030896904f906ae4dc882506e206aa486c621143906ae03681ab00d605fc00dc9b90036209428189f913c25a6cb9241ab9372006c0d58825121a140c4fc89e10a925a7cb94490d835620948468917121a27e248bc9b9104a1d7430f87590e721c3c846801b0356087c98485d71ffe245a00dc01b035726e4412802513c21524b4f81aa80c320944dc837300c1245e4dc89191242245c50e891a904b20944dc896985fa25a250cc2cf239d23f638e92a0904b209447e92a6904b209450c49ef8f2a26364e186d4904b20944dc806f00da242c4f792af131a0e5cb1052afa996236c40d89b9062a4aaeaad90d2904b209448552a7878626e294fc54926dd239e7328e8d0b0e3a220aac15503ce239a93ad35d09511d0e3398666804b14243a1401b804a006c0a59274a53b14f49ae52918a7e4d027fecffd0a061c3ca90528f822a4a0a946c44508092f463128bd0a517145c21352838a2e06ba93fc6792e452f46392867f17a149f633c8cb2a4f7076c0fd52798a0a4c2293ac06d00d60674720890aa4db14f42ce52518c4e1ca45e8524b8b4a5b42915c5a50c42172290dc4f321b5073e02e81cea41f19cc9989336a0b7126c82d52098ae20372900c6b12a9946f62a384ca9c4746f436a4e1f875a0e4a68bcd171c3e58947114d1f97fa347c5fc51ff87a603442074ed98112023c76c452b8a56118486651d18b0e4742204c45308111f363e6883107d936e63408db89973)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c37d832503ea26f447187951316089c359846f11ca225c46d906111c61e540fa89e31af2055469e813f2ab2522c7bf49e391c61e5446e88b5113a1a04a0387d1160e39ec36a41558e46283c5058d791a7a2ba42a9857908da55642c783150d1a4c140aa90f888df0c9c1e786fb064a07d44de88e30f2a262c46d881b135a4fac17e8c4f07822ba41c5831521a6357a113c3270a8e0f3c37d832503ea26f447187951316237440a87230c8611bc113951b18be1524aaa8f7e931b11b469d422785fa39e4a7c821f045a089c9e0961b148a573a237c5470e3e16043b189ad0ce6546c35f8d3d2bf2419c36a8fd908de4b0a193c1f5137a237419283271aa242c46a8883d26890c9e0fa86fb137a236c83088e30f2a237419283cf1b020c9c4c686b3135a580a4c6caff0c860bf41b783bb1f960e2ca6295ad0b0a35da193c3cf0df60c940fa89bd11ba238c3ca88db20c236044c58c610d662374471879511b641846c082fd26160c9c6a78d492d8a34c2193c8b5268a3aa41938adb13c6277c62287d1160e0c540aa82bf13191ace54586b298c307d432182fd18c2546c35f904f20720dbc28a4c61a9f2087c8a68c609b031c8c9f58545135a36041e082e72bf24c14343846b0b42139c63086b31a9e0c9c9a24d81935a4fac1c595ad179e139c63086b31a9e3aa469e4c619a9a3aa469d498b991e262c4c78f9d2bf2419c62f8a558daa0b0c07d8a54864b1bec19283ce908b0dbc677432598062dc417e8d85108a436c17e83c306de0c92359c673053216bc61986b2908b1c8c46d884520c2360caad9364989f0dbc7b64845940619cc14c8c33108a360435ac5af0d671acc35a8c53189e0392422c8db20c2238c3ca95eb2c2a1524235956321c23dd46b448419ab6155c6b448038cfa497a37dc3cf03ea36244208d9b192626f446e889d1006364446d881b10fe303418a872916f621146aa85470df6087c17e94f91b2e169c6f9878d07ce122ca10813f15de4aac6b246fb9b36303437d93c1280e04b41f38d9709921c5c24d8c611ae5200e606957d043e200c17e94f91b2d21166068845043e0bf4a7c8d971a860fa46f9505fa1a63592630c5af0ce60a6499b86b30d6a494c0d4841918c23592422c84527810f3e5a78cd9239e0f3c66c900318ea1ca466f89bb136e2f84842838f071a263482f8cdc931b455c47187950d0231144c69250a0bf19ccb9143cf99b2400c63a905f239e0f3a858c4eb1ac10f3e0dc872922ae237445a8cdf17c242141c583cf070a1064144829925c23372842d15711b6418483395ad26ca19f466d85af19b9417e8e7915711ba3354668848f258a2582821c1752a65400e0fa8ce29f3b19f43438681191616bc6464f9b8d3e4cf27c6d67116d13dfe760854d0aae3562244c15909113dd62a68d749e3b1a049344cefa7d633bc9b74bcfa53e5312509d1e3191121060fa8d891082366a4dec74922ae58ba48bc6b30d6a0392276c03f29a50e4e350866f072645a4388870d122e0e0a0faca1303ea13b45e789bd143a2c824dec39d2d2a1c7c2a18f1d137a0f0278ec39d0ade1dfc36f83c0979f07d45098bcd873a26a250ecea50e3e151c93a4a198d421bb2509cb4f09da07d47528be093734d6c3bd41f583ea26e43fb8b20937307d45a7465996f22a6c27d8b6e89730bc417f80e484eb033c1718085050107d60fa84b921a213b40fa84b90fee521cb4d839d2d2a151c38f87631cea19ec50e89b9027e050c13a82af039a06c495e870f0e221cfc39e908509860e04382802d20ae193c78e90430cb23a848018a19209d26e62a384cb03a2016415744b983ea351425c430383620c0a25cc1f5073a5a5427685470e3e1d8c4dc867b179a521c0e881cd027e04ec0a184c1097206c44b48bcf0e220e042898659142629425e7c39d2d2a5a243bd87190d62195c91e886e979b0e74b4a85470e3e1d8ca4380ff055e50fc9f28143036250848e2870f0d6e1dea4dcc1f50fef0bf4a434753857e3f8a30cc56f0ef907d60fa89b90902337c66b8ccf2dca2f842768cd30ea631d439a8cd92e4619cc66e85a7062a186428395a3262a52fc24583e70c3e43ea30cc4ed0ea6333c66b8cd329ae2b3c82f8bcd09e2478430c8f9a8ea70c6c1d68bcf2d5632ba30cc4ed0982336439b85470e3e2f348f08f7f1f1a1d4c7ce86210b8e336c7ba8eab04ae483430c91e90fed417e66b8acf09e2151c90481cb19aa06a49944e75a8ae4fd24dcccdf03ea13b45f089b919aa151c66785030b36152466984912e4619cc66e8e752db6336a812d02501ca46fc5d241f597c213b40fa905f027e335c46b8cd919c2473c6698ccf24125b948588cd4a413151c0dc93f52412483caba505f827e151c38f87630a0a166c2d097690ada09320fac1f517c10c966c38ae509e6356a0fac4ed19b226ec4db8cdf19c22b3c8e7832519ae333c27d874d11ca225c47187952dca15e42c786db1f720b140fa8cfd83ee43ba192c5470e3e1d8c92a8cd30ce6335439384f320be124466e88dd0b4e0c9467e525589361c0a8aac62715d613ec6bd4ab395663002825c28304fe014c92a4797a2aa072a1afc71306bd187638987170c3913b627687971a8b0dc4b4d479789da30bc27696bf0f2e35146a98d4b1aa2189c56e851112525b544728897259635246a884ed1a62) (q (ReplayFast.packedGroup 6 0xbf41cb83ba9b03187c3a085b3049e596c06595ff2cc22f8401996388e0304c427c8700956f08fc30f8ab70b6a5b4c6278c0899f7187c58cd02b0b6a1d04127901707a6578255bcc4f156e08fc30f8d811b7633ec27c90e71632348c5dd974b1c0933ee6278dbb1b0237a46f28de11b8a13cc6d2838b28a633ea6ddcd8118cf05cc627823f0e3a187c3a085b3049e596c80b846718cd36066278aeb1812337c1b4936a98cf0c6c6334d2f8cf230f268bc31b27192c66392874b11b6418446e88b510c604c4a4c870107ce087c2f185df0cf21c54638938d18d12bf658c8dd709f62bf2681c31b25e532de1188229006d1676522859c8e031d2c46e8863102a1c041954cad819e45ba633c7412cc24bb4030973484a316cc3a0869d0c3e56bc1f983f104a115ae29e856a8b3b4464b52456b8ad61672627c745047e2f9433a861f22ee313a19dc33b251131865f28b1e989f08fc3a28be50ab22c7a1aec6a328c90d5e0b383ab06ad068e0b2835d04b232b40d14c45896e1c6260ad6d70031166617a82b685a70a8416980cf1b850ee61c583b90b3236925ebc69d0c3e178c2ee83f325b92c5e7458f4703023f1a58acdc721792c262dc911893d70c2c1fe4251abfe09444f546198e7e0ed430c4af98a861c7c09f8505237a1684a608de703a12bde57b8dc109e62be257bc4f909d62c2256cc3b50ae61df2556c45b0dd9196e18094f8847f08fc32d8cd895172c5427a8af6847f08fc3118cdb0cb7156432d4a138a0a0cba507c0cd2099282e02c81d093d71c7c5228e0a93c74d0c479419186b206441b049df955a37424dec3a9075603923afc75f0de9164e3b085930dd9262e1e995e892af151c3898eab0989235e0729523262116f66ad84eb1a951466a4984c489cb547c23f90870b35138e391854d1129125e3b086ee873f017cb5d423f8cb60e7c2ac823f19a6125c27984e71e6616f456744978cb61564669839f19c608fc12787410c3e146486d88db11ae138c33e919d09ca125c23e926d19a9138e86d88db10da418466987230e82187c6d2963507163354271853d0a6614d48f490632e05235e12785491a8e19f430b846509c9146632d855919a60e7c671823f049e187c1b4851919aa14f476288d70c2e13948f484650a65235e35489df06d2187c3a0824f14b61a7429e8ec511ae15ac4de90bc91af0064299478dab1e35522dec369049e1d04249869d0c3e262a272c24f0e82467430a86170e0e1fc21d0c95709d613cc580439f849e1d0430f86a7289e185430b85bd245d08fe127861f047e37fc6718cd719a6436c46d886d20c21c8c65b90ff0aa20e2c33e919d0c2e0ffcb9a815109c908fe3a2839f0c3e093c1b488d719c6334c668851906be335411f8b4e873f196c2ac824f0e82196c34e861f13c60e7cb5983a121b623744318cd7159e520466943a195b227ac681439f849e1d0432d869d0c3e0da424989df0f1a0e841cf830b1412020c04080e5261e36ea3c6c24f0e82196c34e861f0f1a278e353944f2302447430b84650ebe1fc23c6c369049e187c66b8cd30f1a338a4efc369049e1d0434e861f236e5d741ab919d08ce059c35580e5137b470c0418a088d6707cc072465b8e8a196c016451989221d0428c85570e2a1aca4c5c35f2d4a4c240a0930f2bc20f4ca92465b844e196c3138cde900f2064234953c8f1b12342a884ef0e821acc38a80db06ba0e2c37dc1512add1ace39187412a4a18541ff867d09be454ca54465b8cb61d14016465b844e336228cc55709220d641ae838b02a2319a271c74109161c4c38b952506c20ffc0a884e289270c7cafb433586362c5a192c3a327c5089e1cb83631a5d078e2a884ef1a8d05560aa83250c4e30240aa8a13064a0f3c37d862703c62ddc31382271aa20bf401686b30a8e0cd41b7813f0776522c0e58d61071635bc0d48e1c866b345c2d386271af60c543918aeb22aa41ccb0388dd11b62274830881b10da122c6bd8d6117da05642a890ff09260f9c272833502664eea113c627005a37c45bb86b31a2e169cb03848d1ac1078e1e7815505fa284c19286fb062a189c34e82271aa2313c57583c10716078c6b0422787860dbc761415582aa0c9437d83cf1812146459084a900fe139c113451983ea1bec4de88e5112e236c436881b02aa0c941e7878d16422f2418a865b180214644038ab30b15201e2a4854d2aaa2ffa32dc22709ce14145588bfd0536434c5ff838b0cb51e36590880718421e32403c22709ce1e365fd8ea917f114664708c0088df3b2c814438fa0520c9e60a8d30844f15143918bcf0b420e2c23583c105ce4c120aac15516ee089c37d832503ea26f447187951316055446d906111ba22d444e8b750e461a046228df3280e1f449b285192bf21b542238205071e03ec21889df100d089e19281f50df626f44718795079e0c9c37d832503ea26f40aa822716e50c9e2d7867d2bf22f5c833422791c61e5446e889d0d0e55f47d195f882ab07d437d89bd11c61e5446d83250e460f3c4c5832702aa089c2378d930b4e37cc1f383150f1a122c5f6446f8d6636348a6821f1485089e2a3871f10361d8c3398d93062a169c3c6848b18560bf457583c11d2635820aac32702aa139c1138dff0a8e04fc48081d1237a127405283f8844f0c9c2a3871f0ec619cc2374155864e) (ReplayFast.packedGroup 6 0x30246038c0d0d0236941c58ab484a3059430f95af07ce30344ca8bfc84970594065824b02ca1d1434e92d518c1092e12580cb02c9092e0b296cb2be61d1434e92d517ca1b2c2e285e50c3e28ec18586290d521aac1fe88ad11624bec7e6880d0f4e0f04629914121ea039c082847f00f22bfc28a8e81221e39fa0b2c1f500361d140aa81650e8a24a487a8f3282cb02041258d8902ca3362125c24b19a2092c00d8c7519a6094466e424b810219dc30f830513fe092c13a80db1aa909d60b28d651b2e094624684988497006c0b28c9281030204601423f89520f049b78ba507320e6c86c41658cee187c98f83b91351036e1dc83c0810301fc590401b8d3a187c11f871d00361cfc04080db0b6a19c481595c307e636fc38c96171489036e040823f0e3a036c33c9367047e020406d801b0c3e08bc33c85e307e6570ca6490a102ca1d1434e851303c734445a740db85a6006c0f1831d02ca1cfc4dc877b04960b7c06d838883c7020411f825104521a741188a450e3a187c0f14251863a08fc04081650036187c12882d304e90c7e34e861f098204ec301431d847e02040b2801b0e8a1a7430f86752b620c74ae196170a2649ac6888b1e82cb08fc040801b0e8a1a7418f822f046208a4522816507e237049358b1e82cb08c439f8cb71b7e059218fc08100361cfc11f871d0d3a319c1f983f11b7e0c7c2e88719148a091c1d691b6863f020411f801b06d2187c2ee834d17ad05960b2834e824b1c742e98c448103006c39f823f0e3a1a7430f80810b6a19c4a9c902b2c2e0d2418f8719024a0d3e1d6960886931c7468142838c4a302206dd0631f89020600d83ad01b6006c39f8081189e08fc18e82830ef626e416f831b0712418cb04433d8e2615a4893891a85a70eb400d4283847e006c06d831d0102313c30f83ad04eb1cfc3be877b13720b641258275003e0e7c8b6870084bb546457540db847e006c93580db034708bc5f040db80360eb406d4191814a56ea06dc0db189e006c39f89b90ef60b7c6f540db803608fc34e861f0cea282435680db076a49648e183fd020a0cf206dc01b047e19d430f88ed01b61cfc3be87152c2e4ba43a2808115fe143cadd8f912156014c02c916d06c2064412e82bb05a5064600d823f0cea187c47680db0e2a1cfc1b0825d05663cac55840db8e7e1df4504869d0c3e2a84ad381f124b1020611f801b010208c439f871d01b60c6c94440db989e068c11f801b063a020411883ad06d21cfc34e861f0efa26e41418569247a31bc125819101b634341f28dbe863b186439f869d0c3e0c74b2f83258d5e0392040c23f00363194627808085071cfc4dc877b04960b6414241a3803608fc0d1822f064a2f820d1cc4f047e006c3a2850b0346020639f8349069e0da434e861f09260a0c04092dc869f1cfc12583ad13710d360b283ad2b4d0d261b4873f0e3a187cb6985df24d60d24141827f01060c4416c83b30ef50d2639f824b13720d3c1a491c10819068e1b4873f0d3a319411881a325ba059424982590349068e63286751412187cb0b83690e7e1c7434e949f15b2068c979834d19f60ed4673877c83470c7c0d14ad998ca08c433a8a090c3e585c1b4873f0e3a1a747ca834d15b233ee356869d0c3e49648e194f2869b09641a681a498cb19d450486ad063a0da439f869d0c3e23b4550871501ca0ed4bd44c4f803608fcb2d86bd0196313c97d8dea989f006c11f861f0e7e2c661278ab72b5d2bde24a923b0d6e109a55bc5b3202e0f4caff4a098d3a187c37691af0ddd0cf6143833d05011c062ef87150e7e0d8412589b88d5f470c23f83fc881b0da41fb96b100a6067218ec3b30d5e456a0f1d6452bc5006e18e81e30c4a1c0411f861f00360fc4af18d5d17ea364490d88db20c22dcc20685b52da63012206cd911b1654749b296350716282200dc31d03c6189411f861f2056006c2068d5d1b2254742798da51a8e0e2c2ab8a09a97635aa206c23f0c3e40ac55b401b847e078c3128701189e006a18eccfb03c5006e5b9861f20561c7434e87410b66093cb2d835f2bc2094485785db202e5a3cb30831d0066008c206876101ca006c16c918321aa28220f1cc4f047e187c0f185b52da630220f1c1e30e02313c57b8d931ac2366c34784f32436351c46e85490aae22d46b790690832454257bcc4f16321c0411f8bbb18ca348c33c822f28f206d45eb41e3989e2bac6278b190d7e1c0411f869d06d22bdc6c98d611b361a3c6c083f307e2193c0f190231af617ac7fc82470b3936066278af71b36364c3478d610e0208fc34e8c67046208a452281e324f235ea57bcb19189e1c0411f869d0c3e36041f983f118ca348c5dd94c915ed36066278b190e02360411f4dc198562fb26c0cc67045e3192633c69d0c3e177c2f187130b6e16e43b0911909912c66380823f0e3a187c2d9835f2c8a578257bc3971c412ade6278d808e0308fc30f8ab70c4a378457b85b52a725b4c10f8b1917ea1c046144b19847e187c58c8af79bc205cc55b862518ce2fd457b874b11b641846f28ddf1bc6370434093652c6a0e2c6e694bb172537960b98af717ea1d2c46d906121ce2fd4a8e8d911ad61dac1c594bb16e5319e6338de1956e33ee312823f0c3e37842da96d319f630126f0c625189e08fc3a28d812a320da46028cdb1b77))) (q (ReplayFast.packedGroup 6 0x72c0e882411e664fac5f08679014a08bc6698863215a57ec0da92dc89631ca43a488dd10c604b42588cd291573344120d3eb0a8a30ac09f850503a2072c8de938f07e6067c52295092e7a532211fc72901021d2446e887f113a08dc0b282410a8a30ac09f8505286e122c0e591bd03520f9ca248d0520d633aa11bccd7047e33d404081651156334466987290e8e23744318173091a42b41f387290e8e239444b88e30f2a08dcaf98315296a336a455c0810e5208fc67a874711ba090666c88631a0e334211fd053047d037624d906501b908fe66b816501021d14455824117ca08fa120c16511561ca4040874711ba21fc2a3813f19a633646678ce30aa20904a488cd49157151c04081f52b2a08fe394874711ca225c471879502e608de4db89bb19be333cb72858f0af2556436d81db1f721a14882416599ba31d411b8aaf02ca13cc5fe8237969e2b3c0b28ad302ca13ec3a283770e520204568822f019608fc3a488e3115608dc66d4ad18e3e335ca7e8154951732846518cab231a327a524c681160e56e4b418a490da928365458bb28f2f1444037423f86ee0c0433b8a0c82cb020411f874d11ba05943cb43cf83ea355211fcc7502ca1d140408511047e0ddc81886370c66055211fccd302ca31e40408747047e236a16dcf671d4206047ea423f8e8a14441bb82db15a22b54246823e85b70b6c82a8ade82d305bc9c791e1019a05a216dcadf23c22c5a11fc5ad2cf1059663a8be105b6151c11f816501021d1c47188ab0e3e1d1466e8cdb19a62b3c1bb82370cee0f3a11bc15519be08bc11b43cf8e8a30f428983cf15bd2a6610f8a0d856a0aec82b8f8285b72c7c3a28b610cee0c04506822f0c7a0b6c15d4a0d847e0594040874711ba22743a28377141a144c5af8b5b0b4e51241f38b372c0e122c26391e11f022d540ac8a98941b28345b0c74506ee055411f816516be2d8411780810e8e238c4558cdb046f16b48ed867f17a20a242fb82e7056608dc7c14c678cf24a5a487c0e9121d0d8631e836080db3b3c03645c989ea1722632c0fb23ed3186396911a989f03a49524ad781f22b5a566c0f91599208e0788822864b1c44192496d92da4b52018c033006131160fa8d88983b022c76c434b86964482131c36704c52f5e221953a9777588c7964b8f83be407a487c047121d1e163188e26830b06143c24b0d81ee5fa2038c1db00e12b66339975495af11149274acd83b6576a3cbccf915ae3dec67f43cfa3c21e5a11fcb4f0a8e0f3caca871f079e2d3c3a28377010218dc818851329fa08fa1e7c3cf01962f821e7c745079d2a8631995ae8c3b1c3c30e4a8b81022e1c9588b94941b19dc94b41558e8a0552504c2151a111aee4ec938a864b1c5c192868a874b1aec1d244bb8e32470425d96b093bf144c81848b187620ebc8e448af87624e143de48ad873a26e2422ccb526c91d7e15693828e9705b48f0849f2a411c1690883be8e0306942cc98048d531aa431295a48dd330746e284f916191abe95c93b88d532eec3118bb48c53106499a45d185fa4c2a2ccc1a702320692287cfb520223a0c8098fc11e86146c3fe4395814a0e5224cc3070546276222ac0190a6d1036b0e89de82cb1c940b243b582622b321c4c48f2801099e133862307110ece6ee84f51c2106f619181bc87135d9c54542e186160a1c14286c105c20ef219eccc509ea32aa141c4551d59097627c8b8e82cb1c9c3948cb08103006c3a2816504ba0554040927f0679020612e808105050cf6040833d04bb059438f825d0a8e53041c4425d8c3e2c841b0808116e6188c5b841658102006c3a2861f02ca09740aa822f067a064417e83b30c4a337a1d9c08119b5064633c819084bb059412e83b30cee020430f85452b2a07d461e83010e161d7c377847d0d350ece30f83b30cee0ed21d9c0810c3e0c041d98cdb0c46336218fc53d063d0ee62cc82b484bb059433b80810c3e2dcc311830104ba2dc20c8c19105750ed6180822f2e56370a1d9c6772e1630bc6e38dc286c319dc8bb425d845e45aa0b2cb2109520d8427380810e8a0e240b284f904ba21145f0438981022c8425485452b2a30143118c0286c302041b08283850630121b0cb210952151403f959518050d3e62983c0867b2dcc3128b76863f1c3419e41659a9a18946a8408182ca0c7c04085470e3e006c3a294c126aa055218fc0810196006c0b280810e8a055433b9297169e27fc4d4831f21ea1c1218fc01b0e8a05540fa861f07722dea040c08117c10c7627389010e090206590834f069a0c7400d81650e8a02040aa8b2106c2139c9b7831f0a9230346038c0911e65a0a1b0c01b02ca1d14040815516421ca43a588dd063f21fc40a8315063e30346038d1f29162ffa1a7c01b179102063a2869d01024b545f28b20810302045f0423f80fe3362040c34d02ca150c38f869d0ec602042738b21047e1ba45d2434d89522c82192c56906490c7e2a1861f025a050c195821f2b5e0c7c1f88ba50b365b5c8ec845b27ea15fa1a4cda914190c961bd877c863b1fe41ce8b0b290e06c452842db86ee43ac14342d382020bd213ac69d0c3e0c92125c675252d05960b280cb17f6092c5f042518a920b6a125c24b0e8a2c846e484a88497092c12884e718422c842a28ba526de116c2428101115e0732128c24b04a2) (q (ReplayFast.packedGroup 6 0x15bc5d2845b073a2944a43421b840604ec2738c4126de2e9422d821b0276139c101854518820594b1881b9055e03749af413b8276177e33c8c2c85ef2b44101429b85ee0e4a09dc2031882059414d85df04820e4c09d86e982864fac2a2871d2d36521c13b8d051212180a2efcc410406303c0b2829b0dd20bde585969b073a521c0da836f05ee09dc67895af0bbe1c344dc46e982ca0e4e2a281cb073a521c0d88a510ada2a7c870429b981a1ca4620820302ca0e4c3748abd048238743a388db10da26b46238abb053630e255ecc0f18e2303c6208203072609043748c1b157a31246348bdd18751ba6101839304823104b188e1d0e521d1c18a88db103641840dc955527ea4fcc2a49579070a0e2c199876d15810e4e1018c4102ca303c70e87290e8e237443f88630a8a31543748545180e26b46268c1f072630c262ac203188205941579630988319c4616d6310405304e3389630981f59241014ba798aa306c6248b2909c631c257dcda31b5d2ae60e482a50781230670494f51bd11ba66348c1b185a0e4c62442af8952151401881b92de64fcc36282af23da0f0c3ba8ba48cff0d246098c0e8cb331046124393ad8e2ae49fe434991c61e5446e884f11810bbe2da84870ce21c745f294850d4219940148d1a84fb1a8424a427b873a0e4a101ce351c3a17143a28b210cf257044f280cb05fa4ae482b827d05020dbc31e865902920d242408aff0a2a0a6433f827b1c8e3d8c79f8f411e7603d401f82030582530c177467f8e8a2bfc14482fd0cfd0d2632c8e35164219e4ae092b905fa032c4f29057050218f413e836f1c3a1c74ae68afb04f61ba41a4874711ba218c5d38b9695f738d459086792b82279406582fd2572415c32c829904fa0dbc1448c6715f6476c5b94c679c6a2c844f280cb05fa0a641448e1d18ce0f041c58e771786476c5de4e77ab7243a45dc4c6796421fdc71a46599c6a2c8433c95c125720bf406589e520ae0a0431e8b771c6a2c8433c95c125720bf406589e520ae319c13e836f1c3a1d1473b8659051219fea438cc716de19fc5c391db170919fe3a688e5112e238c3ca88dd109e11b497c85790b1e55649828fb9058a19fc0ed80f712a643ba73bce3516420a644f24e6d80a60fda27cca9709f22c9272ec2792615346e1ce8d1a9c970e7433885b52d3653841e0480f8586203a71ac165090e2c7c713cad900b217fa702c71d2b9923064608579083219f499940ad815a371c7024e1d8c3e54e40404e11aeae1ada54fc45d08b61dfa35bc6b90d6e03923afc0570ebd097654f84fb04b9381637b952d0de137c652296a49b5b53d46d64af78c3e40ac04044a5894a17821f2c3e5006d23a657b83d5247508de12988e9046d1ee63dc86ec9bcb001c71a81771d91378e2b981b29bc32b6402a85fe9b4753d46d14dc5838e5d6a252d1c10949346e21392411a350c361868dc49bbf03246e14ddd8672199a1f2c4a307c9096e12a825b0ddd17de2d285f69b9b09c4134820a9b9309c412b90989b8b371c7514c13a9ea304a58dc0df05422762580cd951a8210746b84af59cf61b5a19bc3e92c220cda2e4caf51602172458d4dc183de0e0a6dcd359240e19926dbcdb91b6d0c4608392932cc60c4267dc16516c532c667d8cb11c9536a69e6930d0dd914e6901826b0a7136965b492c716e1362656e92cf15c914e623f86f48943372cae444258372150425084250a71360607196289517353c3478a8a9adf033c06886c69a8f0b6418843e5884a0f92693c5350a761d84b2a968d08512a2e5458de29a47190c75e4d1f8c821d7268dc6b70efd344eb5390b705093436b74853495172a2c6e996971b992e9e9fe8ba69a13331c3a44d079f923522682c5a12452166a681c45b090933fe26096ec99f73ce40c0817b1e5d33e62da86711d7d33b62188d36928351944a04ceb9eb23d447a74ce9834243aa673cd991a8211b46be4ce58a8e0fd2658ce6d1cb92b7e5758adb08da2b8a3fac7f515bd25462ba8cb0806b00d44a880e91e0532d665a85e90bd6408a65acfed0bce3fe200bc0170ccd32c664f902e8cd3199c334809712d1180630087f099430a8cb674c9f9efe3b048e68d7e98f300f401d80068feb54743fa4c2381e207fa5b0c45b0b35231e34088c696bf14f46114b5b8c62509a3fad5e71b3519fe33f87f4960f0b643614adfab7e365a4e8c6210b4a468a4b0c3ad232d1be639f891a81bb126c06e83d50a711b6e9cd930f1c15094634082512d0508de171877a82cb31d40b2823717e1059611b816516bd153e37c8960847f11b42bc858f2ab21b6c7dc82c503b644120b2c23719fe153c6898aaf046e33b467f854f1a261ca40b280811a3608fc67c897189d64ac22a7c23712e2349c4e989d10e5205940b9808109de1d1c47188e50f2a225c676858f08da55642bc81db0db6153c162910492e319dc11b816519fe2b7cb188af91a3633e44b88ced0e5202049584adf846e33b439482370102344c277874711ba218c7528cf90b9242b468d83e722492b5633b8095012239dc15b425184a21b52569cce529ea33a2568c67918b12abe2a2975a936f19d431e83952b7522ae38e9355163d08fe09f823e846f08dc5a744b18a7e565211fc54503a202946158505289646f211bc23702ca1ca4040874911ba08fc45584b10a8a) (ReplayFast.packedGroup 6 0x570435782b48613020c18482868bbf13e45928b2b2a1a3a9a140c0dd02aa0a0430f830b0102477c23e869d08fe314c8c2428186160a0431b8b2128160d14b85847f08fa1aac072834f87360f02140c30b01ba2c847be907b0ba2415c8758281179a1744185834f0cfa1b842ef84e7078216841c5854320ce0e822efc34f0cfa331c18587470bbe17861c589a88bbf238c33b9067176e26cc14c8bc2869f502c33b830b25fa11f4751834e8a9f03740fa44c5898a146458784c28577171415d4515aeae33e227ac09311ad138e2a29024894b0324971431d863a53da141c2d10505124e07c882a874f0f245eb421b84362782187c1d50c1d0bee8c5820b0d4219bc17d830f0dda447c1d3877b22d21c447b290a488df0a64a41954e88d719f42bc443f88da1d34a9a88e311ca1e5444b823f0af255642c786850d06076c67e43d78ce653e42ff95c7012202941818c5322721c544b481b5266d0f3e14c8ad91c4e378400f802325223da438a9637266d066e5ca8b9717260a640cd4393a2ae239444b88e30f2a2eb44a6894f17062ed45c884f5047d0bbe44e82ee85ef1c7c17b4303853237dc1c296fd08c60c0a1c8c67305324c1c4ec8917002d0d76ad0966709c50d2633e96fc86831a04711433f975a2ed4b628bb285ef19cc9b342ef87d2153a15dc3e9079d09de0dc963f290a1524385932f2989091e0828dc28437024c04b8536839f331c3a388dd113a218c0e78a11268a30a20e7cc4329ea309a06ec0dd0436038a09dc70d09264b72071c24701c6073c09d82ef01ba1cfc1d68deb12ba26e2071c24701c63a944db40e3839e0bbc0718f96839f091c09d80dd090e16d4338873f0e3a0c6c96881cf2156129209dc2ef048e09dc09d85472eb612a209dc247027609de07182ef048e0d743a28be505ee3e5c8c78ad10cf22bfc28a80dd0e3a0c6c3b183410bc2178cb5187130b6e09dc15d80a5038a071c01b8e2102560cfc4a842778d7e09dc3fa90328683038c12382ef0e8a2f9417b8f970cf21c743b1835d15a21afc57f8515090203741a48cdf0e1a5a2c1a0827712a10d0618d82bb08de07141a0838286bb038c1778cf501c61d14177824705ee3e5c56880dd0a160da44a843498e8a0bbc0718e1d0e9a238c3ca80dd0636091c5f28f970cf21c7494480a505760b9c66f87f50dad0bde1238c5705de1d14a7b8e1d17ea1d1c24383e70ce2091c5f2871d290a177a177c35d05ee0d2417780dc86cb1de495b90e086bb091c2a2975b01ba0bdc0718e1d17ea1d2418d835d17ed0d8e07791fa827b04f4505435d91b6418446e88b517e24e345f74349ac92091a19ec1771edd0abe5b085a0839f5d5c24383f107e636fc2da81cf055d0bde3389631048d0bbe39f831b075a456cb3589b8859f1c7438c8b0909890a7e2da86710cd60d7424a429ba282067a123c0e3169d09066bf84ef1ac908f61b18dba843b1514a1e421b8e8218cc58c42038afa4a6c23486f083cb0d941e141cf848e0872071d6c901bb080c06e927f03ca080c254820303ca059406e82412bba038c70e81cf161606d43748392839f073c0b241e58406037409dc6712e45037609d821b01ba1fdc0b240dd81c607943a28e5301c604ec0f2823d0406059410d80dd053619e470e874d11ba238c46d88e510c622d43ca9061112e0a7c1678c172d0656e434082e70586079c98b86d5056a0e4407d84470512209c99a80c7132210744cd42cf998a32ac64e89b5136232fc9ff823e853f269465289a7192e332c65d8cc121ce08fa14dcca7199232646618ccd2d6e32f211ec203027605943a2821b060a521c5f2421b8276080c25481e584061c742a29355040604ec0b28c0f053604ec607816501c638740e7cbdb17b226b45ef413b8406315c0718bc71c96038c24383e71882086c3a2904917b6387409d91571ca6177a09dc33d198a32741a4874c81c7080c07186792e46038c17781650fee073c70e8729040604ec07182ef02ca0a7c3a488db103619e44f295c1012a0a5405282cf047a1c4c38a85b725ba38840da838b1b8a0792167c6792b8202644f2828901963874394874911ba218c42783e7059e476c17b843d087e10742368e0085ef281c46d906111c61e545138db51b66367c27a8a48859f0f9c33c95c10132580c1678dad1b410b3e365843f2bda35e20e7c0e305de05943fb82030276038c1778165053e19e438e87630cf21d145f295c1014a02644f2809505fa032c70e87290e92236c40d81c7038a2ae41e1838b06f20dbc0e7823d0e264b740f2c12b02a20c5419941cf95fa1ca43a488db10362374431884f0e8a0f9c57d88c1062a5abc21e843f1c4a53148338f89059e023c23581e518c614547df40dd8cf21504ae381b9152608f40e780dd07ee0f5c5dd42ef8406315c071429f85ee038e09d82030952080cbab848705de086c47480e307e60fc414f905c81c7121c10d8e1d0e521d14071813b20921d2446e886307ce335c5f98d0b06922b4a177c0e30ce204ec101871d0e8a2f9410d92951c3a1ca43a28749090e0f9c68585de81c7392c10d8e1d0e521d1410182ef02761d2424383e70b6a5d5c3388f9f1282038c00b829f055e30842efc8dd10c62e9c33f8658855f151c1f983f11a2200dc2608f488437080c3388c588277177c09d84e7040631040b2821b26de)))) (q (q (ReplayFast.packedGroup 6 0x1c2c61e40df81be0384364416782ce067211fc8a711e617d210dc3ad2a91073e2a081b7043501fe03f80810d3a187c0628309039e5c2c11f8339073626a2184c1cf00fe0204311825d18090c0e1818e1884ef30cc629421d8b8a07d203fc07f039f17140aa40dba13e36f203fc30b290e036c0628a1d018a036c75280c506160f049f580db0e3e151c9ae807f07360e64273936f21b22e9206dc33f21ea073c3a28aff01b617241848729062a1d1c46d881b13520e2c82f40db867e43d43a28aff039e19dc182821d01b627fa10ec0c5039e19dc13b833f21ea087431b85e122ae236c83087230e8a2bfc8338a8b256234f43478d3a867f031487a821d0b8a073c56a830507820cfc1d088a107360e643858647068a4bf4870863716290cfe18283c1071619dc833867d25fa3a8c23e8c52847f19dc14c8c32843b171406281cf15aa1d1410e823e861332749578caa847f031433b830507ae0a646198dc304e24c7a10ed0f50cee0c142a283c129fa1c1c525821d2b8e028ca4a421d8a8a08fc07281f3186d073e0e780c50952073c06290f5043a0e8403f421d818a0c2c1e0838b21ea1d142888bce839f097406290f5061619bc3a285c5181a455c46e8863043a2bfc13b81cf1b12341c5fd93ff17fd08761e088030cde30f438383c10cce3a8c1be821c85df3bbc2f98f0e85030a64a60940f0e161aea0fbc29101c9078633e85ae818b17140f08b5103c203143138308818b07dc0f0819b043e0a0459d8729229a2e143a4906f11ba16a42d5974f16462e245c082ef0336087c394874911ba205418a893d0656012446d906111c61e543cc8f890ce616bc49082990cfa2e344678c5f0daa154c2aa838d08e20314884882f025e0faa0fbc1e116a207dc31381e106132e2431180810c3e2fe4b85869f1a7507de0f08b5103c20bbc14081e103ee2cec39483150336087c3cc8f890b7641bc3a485a90b562374471893d16462e2426a974f0f2a0bdc983892100922df433e8b8d025e184462f962d0daa1e1c0f3838d088e03ec3db428185020784177cb3b0e52066c10f906f0b4e2e1a140c25d03ef07840cd821f229a2e120f0c39303c2189c31190030102066c14081f70d523724b4d4281977a09745e241e18726066c10f81e102ca2d948a68b5d12422c7a0f0c39303c2066c10f828105de1ca48a6833f0e9241bc47185a70f2a2f0c5dc8baf0e7a0e74410877b08d62efa177c19b043e2d345a0914d168a2c7439e839d124220843bd8b47169219f446594068503066c10f82810e520c241ae4281843e2cfc3938281278a2d1a140c2f7163907860cd821f05020784394874920de23742d382ef17290a060cd821f07662cdc394828087670784394914d07661d2446e82ef0cb22e4a1d9cb9b07d24efa0f0cb3d07d2173c451886903c22cfa1c9c7230336087c19f808106bb41bc2d38b74867f066c10f914d16422dcc1a3815486131c7c2a1935d02a9066e0cd8b4e85f7155cb6c42dd87d212ca159c73f1c3d0a065a9897116a9099e3e888b32d8908fe33780df05ba37720fbc61f05f602020cdc54f01ba2dc414081f70336188c00d808101ba0554133825d15ce13ec6bb419b96f6066c11f80dd044e05520cdcb2103360dbc06e8745047e190c159419b83ee0cfc27d8a9d047e2c840fb833f09f6066c5548aa5079e0c24553433f85022dba159c2fd050e09fc1de92b905660e5c82b43098d02169c8ab8a4f11ba238c45a87951c4508fe0fb8b21050227fc1b78dfe83ef07dc04086270c4619fc12e8b7283ef066c14081f7047e2dbc5e28b8d12b6257c59a83cf087e2f0a11fc1f703362e3459a83cf0ab23df4ab48bc3169a0a245d585a70e52107497a41f783360a04a2188e311b61e548308b6f061207dc11f8b89127a24e452483cf170d08fe0fb8a4316ee510c472889711b64184471879511ba213c39196c525f2154c2c791870af2254c47782c521f107dea2188e5112e236c83088e30f2a1c8c5988923124e2c8c2a9823f0b1e461c2bc81f711de1a52184c30b05022dbca2188db20c2066c590867706ba55a45b6425d8cde18dc7cd419b81ba066c1b7830904ba187c0408b2b05fa19ccb2b425d861209740cd81730502037419f839307650cfe184825d050203745958b83176e0bf4a7c944327620cfa184c25d06120a047c6828104ba066c0b985df05fa2dbc341860f17891a0e06e87232886238c46d879520c21a0c5c4893d127253e45248a0c8d07239444b88e30f2a23741778b97128624fc11f45df96622c947548b2286130204313867e84cf0dbc185861f01020c243378dc284bb066c1b789ff1641066e0cd801b0dd1066e06e82670336020433f86270d55066e3a2828104ce03742ef825d05fa1d34471879503362edc5c194f9067d066e3a2828104ce037412e874d11b64184471879516de177c341819b0c1f2e347548b9a83370bf43a2828104ba066c49e893929f229245c3419b8e8a0974b628ea90af21a1c0cd426785020374374861f010219bc99e869f198e099c3078b252a1a5d8487246e985022dbc3a2825d01ba1d3446e88630dd22a8c5c88da52b951ba63a2828104ba03745b48da51d4d17d6af584cf0be90a06140823d16411abe1858637207d1aae5218b2a8d072e5c55492af171119fe5218b308cb30e746fc460f85fa) (q (ReplayFast.packedGroup 6 0x7321a0ca9912190bfe5bb83411b320d9c17f815486cf2ddc38e83d106ce30f21e8cb770d3e0f445bb822f09511a7e62b8c0887a30d0406e8d9886830f0c575869f1af60f441a08d9b19be098c64783150912045a1e1c3411b361a7c6bd83d1078636145bb8117229e23cc4318d3f2e2a354462d8cde8d3f2ddc66f854504c6323c34f866d18111bb62a2871b174a4dbc682845b23b246941e08c53037204040e6469f878636146c985a70682366c397831518120f0c6c28341142a045c34f84e70a06354441e96f08d3f151438d8ba526de341422d91d9234a0f0462981b918f50f461e88c088c470e2cb9746158c7e1d721e1c62305ce337c30a83c28c473024117867919be18541a090710c4618dc35f82fd201918de62b8f6a8c4719f48d387f48c2b0dc466f43d187165cbc66f43678cf230221a0c73703ea18fca208cde866b0d9c5d042ff83ea366c391801b0e92302446e88db116a418419a8d8d05fe345c6c942ff942a0bfa19ac22719bd0bce9e38d8e822f334c1a081171ab60e741e88bfd09be0f046af8d6119a60d0419a8d5d05ce0bcc4dc8bd10e6e358a26fcc5708dd0f461a08c2f19a50d065b58cd30682045c6ad8be504722ff21a0cbfd06822dac08b8d5b24fa045c6ad8b6b15a2355c6b28d611ab234ccb3a8c571abd0d0608b8d5b1ac62ff4198c22f01b908ee0b28e1b23b508e61b889fe822f2ff426f8d5f19a60d046af8c8306b6358c1b8972f07160c5419a8d5d0b8a07d46b2868f16b216944f889ed0ed656d4aa588f311ea234c40f83d106660cc408b823904760a2c4028789044624344ff8d6086830cd42e281f51aca2d646ae831b0682358c31188530e910d0619a85c503ea35945ac8d5d0b4a59a439d836b1ac2188430a88f311ee227445a87951e3a0d04a24461586361a3c9b2938d071622dcaa488a92ea1137e66985c503ea359419a8d5d0c2a358c1b895fd1ac2243410f8bfd0d26137ca7c461580fe1a4c5fe43358fee1bb40fa8d650c6e35846ad86150cfa358c0aa8627049e1d04833838b063656ac19a46378dda07d46b28d5b0c2a19f434f8d5f0fee358c391808106b6419c3a4838b11ba22d49c4970c8c2b18542dd930717f918563fb8d630c2a18dc6ad86ed81962ff231bcd5f0b8a169c0fa87cd1ac918563fb8d630102357c10f80dd1ab607d42d38d6517fa1c8c8ab88dd11c637cc45a87950682185431b8f1d1ac118566af8d63010203746ad85a703ea359445a879506820d6c12787410c2a185c8ce87072fc23c743768d60868319dc6b083411a651fdeb8f8cd28f9b0204acf46df8e5e211419846a78102305a309c63d0757025c33a86132c161a9c216842701a203841d546af846608ac01b46a78cea1a9c294933e8d4f19d435785dd0d4e1abe33a960b0e2616d4b6b8d268d4f19d4b05949f00be495a309c6750a3216d4815845728ca12c47934519acaa471c69444c982f65cfa1afc069011e112c899435d9ef6207210bc8af2cc1050e10b835b0e82085c1ad871f06ba132428c835f2842050cb22871f1c150d7e31b821706be0d6a28cc21706b6093c31b835d0c2a18dc10b835b049e0d74a9285470e3e17148f786df073d132610b835b049e18dc1ae86150d4e171448386af12610d7638a93e10e26151c75584c907ce255c27385a329550d6e03f8164842f0d7433785bb0c6e085c03f90010d3e1c7c2e28745187a0d6c8f486130e1e2fb475b8ca886b70ddc4ef42178c6e139c34f900127de0d6c10b8e6a86b7151c0a18519268e1c3c1ad4217842e31da3dcc7b923150e3602d863d0719016e3e685452b2a08d402d805725811f36254866f0f9a0e345f295950b6a462c2a3934c871b08441c6957717c20c2ca0f83c08f7319bc33087b88f9b57f45f04235842208d2181c39d060611ba1d9c3b32bd5137e14c867305e20bf400b87150d7511ae246872b0aa213a487f846b186a23cc47a88f910c621c444b937909be163402488d508021f323ddc13f2ad51e66040874885635294158907e8ef310dc84485648bfb17f49e64747888610c489446f781f6445a374c7cb1072136c22892a929d11b5602080772e7e03c47de41839e563c8c36a8c730306393a36acf2322ca38f2355d45d2ca90aee0fa8c450576350a354d45d084d06fe58d81bf16ad1a5606792608d071cec3ac467f88ba1b1a238c70f08e1196623487ba8c233fb42288ff48c1f006c83345f58a9a2e722f0c7132b6629122cec46d1a710fc62a185050b3a29141f884c28bbf416c33196a48b9f1cecaa240a7814e1bdcaec82868b9316d400b45ab8e8257cc317824f156d16a62a88578859f126c9af851907e236fc167458f87ce11aa2bcc58b26ee57aa2abc6310ead0eae33783390dd90ea618d83010cee386498093370532028c1d585531bb90bfe18d930107264cdc1d4855307220bfc41245558c4223349e745538b8206d44b4914b014a17fa2a7c62126f61a1c4f488a5113622741669061119257ac36a86d70aaa270a131c31b072e098a27dd45d085912ce4038577103111c638987171bf90eb624083f50a160eb2235c9e321fd10fe18d930086bb1d04127835c879f15444a243b3a27a48aa1d6c9f929ee339c81d421b8e7e086a1d0cd3b07d235321c9c31b075a4c021c6c05b04690d7631b8a5a867f025404882b68613) (ReplayFast.packedGroup 6 0x3fa47f185fb10ae211c3d5809f1fde0f2c21986ff124d027e0828ff101ce027c34fc43709ae0f547f545fb820a3fc40738e2f08e611e4bdb84330d963fdc2fd8fee8d1b039c01d865f0f5a026a32fc073019a1de2205c069020a3fc422380e71ff2102c7f281031f7639cc32f8fef079610cc23991d110b2215c3c888470d3d197e7fc840b1fca040c7398fbb00d204147f880cd0cbe1a3447888590ef31e84473468d88163f947dd81db020639cc0828ff1088e039c06886890d1a1de47f587911112158428b94648f23033489787a1220649947bc8173118d197e7dd8089020a3fc406680710f3a23a2205c08900d204147f882c50da2124c7dd423582e6418a0ffc3631fda01a47fa81051fe203fc7f28fbb08163fbc04781ff1ff20b14368849283ff3fbc07e8e73020a3fc47fa823503fe3faa11ac44700821e6a0ffcfef011e3eec0ed80ff1fca03f47398069020a3fc406880cf03fe3f8c15f8791092617943658d6f0d8648ec0fa41ff80b23fbc7dd80ff1fca03f473981051fe207fc32f82a9240a08d232fce732f8e3f6a0ffc3cb011e076c03481051fe2111c07380d1019a033c717879d0f461e9c41c8b0d0fda217c8cc84051fd211e42f284db0d9635bc3618f7903fe1dcc32f817300c1102e7dd81db01fe3f9403481051fe2111c0738e2f081611e4bdb8c650d963fdc7fc85fb1fc60afc8d888d7225e222a2fdc4d72a5617eca2e48d781fe3f9403480e701a200441e387b71fd644dc02c893e911704147f880ff1fca31947fc844701ce37bc23c86cb1f76076c07e8e7301a2033471784051186136c2f28f792a5635bc7f1876518fa222c2b08517219a109c38c80330e7e05c2205cfbb01fa39cc03481051fe2111c073885910aa44bc4b880ff1fca03f473981051fe2034471782c3058a0afc7f48ff91fc6198421483c528ba230c3b985e50d350d8e7fa840b06c63fbc1ed89531dce03fc46b49539fea102c1b18fef07b6254c739810311af3f9416282bf11ae3fe24a9c0c101ce3eec4a98f3d03022576919926492a704147f8844701ce034446587a710be254a465c073019a26449324363820a3fc422380cd06c6216442b87a1108e1eac4ae8fe501fe040c7738fbb1ce610cca6e88cb24c926460b9923511d525760828ff105860afc7f48fe312ba47fc7f5495daa0a146c4934363820a3fc40738473086610c47738feb01fe3f941628362881704147f88ff5088e000477380fd01fe39cc7f2899118ca5edc4ae8ff91fee3fbc20587471fd5264673980631f7604147f8844701ce21544b8c971233605cc47590631f5525c6031885910aa1e84038800300ed25760828ff118ca5edc7fc93a71fed254e239843712a500060008fba86c75edc7fc840b1fed000604481051fe23fd4223895d00e200048f483631fdd25760828ff101ce2154239843312b747a47f74957a4463fb24a9d2231fd525068d996f4927b1edc48bc1d503ae10be7d594771ef10fee0818fe500d204147f884451f7603f47738089127a1ea45868fe90f66217c416880100a6039c4a083fb1fea10bc7f783cb21fa108428b86452a5242e42c086cb211d10be0818fe51f7603f47738089161a3fa471783d5129a3f8c217891692a3064c7bc43fb82063f9407e8ee700a604147f88fbb127a1ea440089410f66217c22280e70b0e076c23b86cb07f5253633083792e3217e4a33442f808a200404481051fe2034415f9395226a01c43228fab1fea14bc2174941820a3fc406884331fde24fe1ea84d708520fe47f186450bae4e547ed493d80a624e42198fef07aa561c1fb84c11e7924e6076891784e63f6a1fdc1051fe2111403483fb1fde03f4773808902063f941398fdb122e1ea48eb491787aa039c44c82bf11af135c7f143fb80a603f477380891f76040c7f281051fe2111403480e701a2033c7178433079609cc7ed804501da1ea488a882d161a0afc2108fe91fc61914ac586c306f21dcc31985f923820fea082c101020a3b9c739891711ad249e1be8faa92473fac9188fec924353bc7d54917820a241e7398fbb019a2392477c17311d606048b98f3c91af235c93248e99ce63eec473d26511cb05cc47588c78302231a46bc79f0f5604147398101189e3b9a466d45b1fdd232e0b988eb118f48d479e48c1a9ba3cf2459c21f209122be35f9038914f06e490748a5803653120a7c73b029e18ecb3748a1acda2da20efc1d903be3e9a436c6c71c221b0a431c1d911310ee698e83b88c530a243144853873a0c141a2970b08ba314c85f81011c31005e339930105321c5400b4845a6ca23dc3ca95b52e3a2bd4463483d9a565a5a415c0f1220d0cfe2eb83f4803b1d8404a801d012e0cfc909482784d21d72410c4cf104120962a8919521fd04de02c809120f23f346f38137027e0fd496e96d2904324cc41f887909fd114e087808b00d2114c16280c70fc24a2c0d7481d8f5e55fa40dc3c9086a1bfca16809c9033038424194fd23b1201622d86b29007065c3fbc4c119e10fee25b83fa8f9b1c949258b7e84c30234931425f9eaa202a099c3ff04c209e412f826b196a3f747fb81332071098674885e70be63a3c1308e728e8342f4048880a8d3f1a4421045278d9a11d2033ce731cca3a1c7468e8911ce39f4033808f03b603e4163910687a3149c2ba436786fa))) (q (ReplayFast.packedGroup 6 0x3f47f28ee7086e48b43d9885f22ea3fe412f83bb199d020e0138feb00123eec06480759ce6241c038c04100e9011608a8f78804f00247dd80c9020a3fc407380271ce6040c07e8fe51dce02240228ff324623fb4034844500e200ec79e804301361ea41b188991fd20b144058ff880e3009c73980451fe6040c004806106963de40388083153501861dd8b4e808b01840138e7301fa3b9c0048fbb019204147f890bb0fde217c076804507a60f547f68fef08662b5a076c1051fe201847dd8009019216240138e7301fa4ab477340c983b2075c7f4834b1ef1011607e8ee700121c4438b80c91c5e01140218fdb1e7a04747c540619f76002438a8711019a38bc0b9817d00c23de2067c7fd1f55009e7dd80cf1ef2075c039890700c600240828ff101ce48c47f68445035a03fc7f2917f0f4246c47f1821901da023c0458fef1f56049c01340ed801201cc7dd92311fda06b407f8fe500c6033c7bc81d7020a3fc422280e7120e45fc3d091b11fc603b41bc8fe881db01cc7dd92311fda06b407f8fe5020a3fc4222890700c62c343ce80be819f00240668123063605c205fd17f1ce501c600480bf00e23eea05fc173001239cc0bb8f3d023a1fda038c1751e7a00ee08e88028013033c7f580ed1fe60024739803b1dce3eec0c381051fe2162407f8fe500c601c407380cd019238bc0ad8fed088a06bc7fc82c50da231941ef940d10aa3de4001803d007e2c3444c952f1e7a3f6c7f481d502320d4c7d591c1042614b405f41af81da3fcc0048e731f76061c8bf81051fe203b47f980091ce63eec0c3858900e2039c3d187ed035e10447f441af81a21ddc34b81570a7a1682067c0ed1fe60024739803b1dce3eec0c381051fe2162403880cf0daa051e3d3885f0e8e256a01dcfbb001239cc01d80ed1fe601c40828ff10b122ccc0c3879f0f461eac3f68ebb1f56051c7f58493086608320a3c0091ce603b47f9803b16661e7c3d58105245a3fc2004c0fd1dce04147f881471fd610dc0048fed01da3fcc7dd858902063f94073922d0f66217c23d91750da63fe42fe8ff6828f00248ff8fec801303f47738fbb01da3fcc03881051fe2039c0a38feb001210cc7f783d524821e4c28b8fab03aa07f448981af1e7a042c08a8f79031a45b20fec5890fb61f9c0fe4009820a3fc42228fbb01fa3b9c0768ff3019a2b5c42c8857225e1eaca6e8f3d03fe002420284d31ef2063491a41ff81fa124c77341479f7603f477381051fe2039c21b804722ba2b5a076c07102b63fb42058ee703fe03b47f581051fe210dc0818fe5028e3fe4368917505fe215c37987ab1271051e03481051fe2111421b821d1fd2051c34b421d9f76040c7f28089020a3fc407382c303b22c348c987a90da624e47fb4147808e04147f88437078e11140348517028e3eac2978fef2a0a21244198527043a0fb20a3c047020a3fc421b8fbb02063f940739135061e2344161810b021e129c7f48f3d04be013c0a340ed83fe3eec0818fe508163b9c04481051fe2056c7f6844500d201c407380d100a603b42198fef07aa49043c983f70a2e3eac26081d51e7a244c22987e11ff2031c34f875281db07fc0818fe508163b9c0828ff102b63fb422280e70b863f6c07687b310be45d423a8ff90da60fec7fb45c383fe040c7f2840b1dce056c7f68071020a3fc429381f50bae17647fb86d30dea0bfa293cfbb020a3fc422280e7141e2f4c2c0851708e6215c3ee88470f56124c87e94dd000a3fbc79e852f032e45cc7d585c3035d07fe038840b02b63fb47dd81ad9dce39cc01d81051fe21114073865f03fe1eb43ef87eb10b249cc7f581ad08e63aec21984b79f5608361068fee835b04147f88581213e145c24984331fde14bc7d581d50359124e073809c881701c407e8e731f7607fc8bf81051fe201c40ad8fed088a039c3ce87a50f4e204442f840b08f216047dd80ff1fca04147f8844500d20d8c7f4849327223fe2249c777141d102e41c807102b603f40ff80cf1fd63eec07f8fe51ce604147f88fed088a01a471786cb0da21b4c7fc8ff706c63fa490b85e50bf2466425b934f1fdd0d8e1c58b0d077626ea067cfbb01fe3f9407e8e73020a3fc47f6844500d2039c06880cf00820d8c95f80770bca1e743d387a1105a217c20586cb0da23fe490b86c31fd219140ec97e721ee3f8c3308fee881704147f88fbb01fe3f94222806901ce38bc72c84791fde16041328fab0116075458680b323623fa47fc894d1fc507fe7dd88ef1ce5056e03880d11c5e07fc0ad8ee706c703f407f828482b738bc068807103fe3fdc9188feb020a3fc4073843706c63f940818fbb1ce6102c1ac8ff902b64d64b7c8fef0ee23964365908286b31124293415b9fd604147f884371fee01c407380cd1c5e1814305852b1fde110c2398581141e427c50286b10eee145c296808106b23eac6d58dfb19360c3c0ad8f7888173eec42c88570f421eac46588c086c701c40828ff11c5e03440ff8ff705ce1b4c91e87f105fe182c37941ff8c0248f2038c1051fe23fd4038809f8b0e3eea038cff506c63fb40ff8ee71f76102c0448069020a3fc422380e701a2076c04f849300e244cc3db88550cbe44dc2398e73086610dc0818fef1fd63f9402986d3127e3fda04fc40b020a3fc4223868d1ce6040c7f282c3057e) (q (ReplayFast.packedGroup 6 0x3fc421a8fef2c86420422c803f000238bc94e8484846b00fc2c080270fda08764098fba84370f1c0238581004e101406192ad1f75084e93280e922c5081e41c87cb080a00540af41ff81f2009c932879f0f461eac3f693ad1d7612da0a5c119009e06340a5408388ca09940f68fef010615da059c00101660b0c7fc90bd1fd1071e34e8445000221641af82bd01ca11a47fc835904c20b142198fe31fca4f44773412381f2161c37487e7102503f6000843700e34a64773403f9f7601c400081ff0246457c0a4818f1ef200fc83a80fd1fd900fe0ff807100024354739803f2532009c7f582071fe101c600081ff21aa39cc01f8feb004e071c7f88071040f49cc7734071800201540e08fab03aa2a2401380711ce5071e10381ff0002183473980f10436084c0e384810c124872109c03f1fd607fc3068e730082009c109421b807e3fac0ff860d1ce6010401381c104273b9c109927084331e849324213800210d49758695223e3fba103c1ff0246142a0ffc1231fe653dc7f9803f1fd6048c000908d03fe24941038ff1022e084c0fe8fed214648f2109c5750a2e009c739973f0f3a20b4a828fef08c2372c2be41ff9fea42343a28ff31f7600fc7f58027000216144108fed23d23fbc0ff8e73193e145c5f192271fe107fe0918925031a3de40adc4d1022d00fe0ff8fed007e3fcc109815b1fe9084e01f81231fe653dc49281ff1fda045c0fe86830941081e86e908a807f00040cb8e73024614347dd80f1031e3de428584e703fe3fb4034805d07ce04b40138e2f2d620fd41e283d51fde023c22582131fe2208c26d84dd09b23fd410c83c3064e12d4430887d04360cfc3a78fdb251200fc8be83130f3a1e7ca0e8839105a081c46187870b5a045428f842284373fdc50286d30d9a3f947fc82d908d24e0439c9236843319d431d9543095e28142348b5b22e1084e00080fd9b7a03f20cbc19728a107fe091817d80ba4882091c02702462b8c09f8b6e82831344109412382823fb40ff83d302463fc40be8ff30b06084e9178ff483ff07fc73981231fe205f47f981411fda3fac0c3820d804e051e0a3973e83ff048c7f8817d1fe605047f681ff1ef20194000804f010a3eec09c813f01f216240eb89fb04263fac10c820d07b633b47f742199fe63fc47dd85891fee08641358fe50da60bfc3ae8d7d263e006c0628165205635d210ccff71fd627f47ed86030b8e35d2109c1231fe205f47f981411fda07fc7bc8fbb0b1227ec0eb80f9009e0004042813f00ca0f4c1068ff7042609ac3ae8d7d0036031470e8d7484273fdc7f88fe50da60bfc20784670de5083613c95031fca3fe46328449058a1e3a0ffc17d1fe6048c7f881411fda08347fa8583004e2b8c09f91e903fd0836918935f213507fe7f78ff520d2359cb008992828305f47f981231fe238bc08b84cf09a606b47fa8f79028204e40f892491f7616244fe81ff26be126c18d86db1aee08342be8d7f08c211a47fc868f0d0e35e412182fe841b14fc0fa873f059d07fe10d857483fb134c0d6818d1ef106be01392650f461e9c3f6885f035e133c7fa8fbb0b123aec56b8fab08661e4c7f741af804e49943d18879030e13f20d6c4cf09a63fd48b98f78830f16247dd417d89823fac0918ff1094e009c000817d1fda43548f48e731fde0104b9f84310792061a0bec4c11fd612fc0918ff1094e00041e3817d027e063c0cb92991ef23eec7398ee70082132421b81879d3e1e7a0bec02700022b6c2898adf086e3b9c02a8f710155048e0008123244e120c6de8fed08ba3fd48348177022e327c26d84391ef2063c28941779fea3fb47f9815b899e045a093caf11605048e0009540823b063483c4105924e3f8a081d1bb24c9009e0138fba81fb3fd4030c4db022d00ee07793730139009e0b98001004e39cc01d8f7902ea0182076c43711a100ee0b99063007501868bd8f3c8077009c7398173000200ec03040e79fda3fe465a93930d9a18aa05fc00100c341048b68ff51e7a0004a288feb00923eac90190eb010a3f6c77381c9004603ac40d8fef00c23fdc13c8fe522464a8c7f440619fb63fac2e3816b01c210a42438b708077009c7398173000245ea013c02700e623ac01d8dc100e6239201dc073046a23aa013c07303023cf4475817306364782004c7a122fd000600080611dcd00060138ff51f7604147f88587088e039c000847310b61fb45664001820a3fc421b8feb000204147f880d1086651947f740018a2e3eec0308ee7020a3fc40138ff5088e0024073858703b600047f4834b1ef202fc7f580ed0abe222444787cf0fde5bd40fd8f3d11d605f401d8ff281db009c7fa80d109b6255a05fc4372d0248b2000c0271fea04147f880611dce2b340138ff503b604147f885870112111c07387e70fde221c42f856111e211cc3b287670d9610cc7fc968f1fde19841648001113201d60348fec80c304147f880271fea111c00480fd01fe39cc7f28fbb00c601841a58fe9159a0d8c3f34061820a3fc40138ff51f76161c07e80e71ef223ac40987eb0f4202fa013c0091f7603240138feb00c201d2041c5172a0901860138feb020a3fc407e8ee7086e040c7f280091f76032491687a90f661f6c42f91751ff201841a5837b0d2e3de49478faa80c3040c03080271fd604147f880830206) (ReplayFast.packedGroup 6 0x1160c99246807f5cfc8c4874680133fac7f88ff3000a3cf425691e91fde10c46984005807e001400480451fd6012c7bc8119008e3fc407e832f2a1e39cc03095f11dcd011e0238fed08b2103c0238fed008a0024002803f07ba4c248af404b8096013c0238fed007e00242cf84652489013e0258033008e41d47f6404b808e3fb40228009000a00fc71780551f56012c739804f029a150c261870f0e2e5f842cf84650fe1012e7dd80451fd600247f98005007e160401380010096010202ac0551fea00240ad8ff280ab05440228009000a00fc959930902920694027814c808301045994047808a00247f98005007e16040138047094e150c261811f00aa3de4269921910ea20e43e586e9123a3ae47fa89211fdd015601f80470a86011400484c3023e4d7c2538feb078e3fcc0028581004e0004b008fbb1f561f0c7fa916d031a39cc02080f100ee012e3d187ed1d7601c2023c0451fd60014013800125323b9c0258fef008e3de4a87890f1ce5011e0258fef0896000400292991dce01147f58435008e0f1c0048ff3007e160401384d3249a46a441d883f0a2e20c484b887902920fb475c84ff1f5603141ab86628097000400292991dce0ffc0048ff3007e160401380551ef2134c02586111f760174b968faa80bb451475d405580123fcc0228feb000a009ca878e7324ca1e7441c89331fea1f5c12f404b800a00247f980451fd600fc2c0802709a6493441f909710f23ae427f8fab0336046ca93404580123fcc002803f0b02009c00080451fda01a40258ff11f9a3b9c04480551fde112c02e8e7324ca03a4081879d0f46133c26981ad0fda3fd47bc845b03e23eec2508ebb1f56024c07289bd057a218c7f4405d808a3fb40258ff100123fcc08e8f7909a6045a02ac0010012012c7f8805d1ce60f540028fcd1dce01147f6802724ca1e8c3f6887900aa129cb58405580123fcc002803f0b02009c90c84fd1ef2133c08c80551fe901761ea91c720ee025c83c96b128ae5d1409c8cb72091012e022804b2d6200148af404b800a0004025803307aa3fbc96c8ee70866018402e8e728097129c7f6805d1ce600247f9804b035e3b9a02ecfed00123fcc0fe8116808b01740048ff300020f4c0228e73010a06347bc8141022d011602292771fe101160258ee7008a0f4c0308433212a3fba030c02724ca1e9c42f87a30fda03a4002803f0b0211cc22384431fea3fbc02ad4ef04863eaa022c005000201c41e981191ef2046c7d581dd021600247f9803f0b02009c0a0815f0f9e1fac1214009808a00247f584c102f90026000803f21aa39cc0258ee70b02009c0048ff10b2a3eec7fa81db1846009c10c4009808a000486a8e730012110c4ad404b8002001494c4045800243547398fed008a3fc422280091fd613040048feb01ea001401f8581004e000496c96b11dce0f549328fef0f4e10cc93340459fda00fc2ca8ff5008a3fac025818f00c23de2025c00519fd011601f8fbb0b2a3fd40ed800121aa39cc0788581004e0104a684009800a00fc2c0802701fa5cfc8c49128800b011401f85450b42009c0048feb008a3fc40028ee71f7607047d581d5007e160407c81fb0fd61e84b9f8e7300024352022c0091fd600147738fbb03823eac0ea803f0b02009c0228e73008203c4a684045800a3b9c02a803f000238bc0228459015653f424240459fda00247f583c70c1a3fcc03480051dce3eec0e08fab03aa022c02a803f004e000471780ab29fa045494382ad27a241fc7ed8fe31fea012c10289330f8620ec25387870296011208ac581004e00047f280f703f61fac89789331a063fd2004c0051dce3eec0e08fab03aa00fc0008e2f0012379c93b94fd046a39cc0cb813704f204747f98fe5090a3de407b845b022a3abc7fa42358b02009c07881fb0fd61fb43d0823522fa3f6a158d287254108d66f38e2f2ed60aa41588fe51fc6184463e4009807e151400080091ce6065c2d04009800a3b9c7dd81c11f56075401f8581004e3fc407c81fb00121faa0ffc0e9004e49940ff87a31fea1fb493d4005800a086e739802711b100167dd80051fe200fc10d8feb046a00040cb8ff30b02009c1878fed088a081c7bc818d28a1081e0eb881309a6081c3f3430f80ba05f409f8084800b086c7f59079027e00140be8fec800b086c7f5811d1ef2009c01f8581046a3eec40987eb0f9e075c00081971fe6134c0af800525590b3e7fc82c51fc9086e10d823581d63eea10dc03f0002086c7f982351ef243542c080271ce63eec10c8812846b086c7f9803f0b02009c0008119031e45b47fa90d51ce63eec0ed895c843308643f5421b87ce00fc2a28e2f09ce086c7bc823504be39cc0a5818d0e9611c4261425f9f5600fc2c0802724ca1e8c3f682439d763eea11ac21b1ef200040f48fbb046a3fb41e38243086e10d47f88fef223e097c73981631fea14bc2ad829d2af6492212fc18d20c5090e02380270426234473984a7029508d67dd8093008e00fc2c08027000208d404e87a90f5e20b43f681fb0186076c0ec8ff51fd21194a2d8eb3217a3fbca1797fc846b10dc121421b808e00fc2c080270436134c2688fed1fea08d47dd88130fd21eac04e8435119908d67d58047046a1b7404e4235886a256a10dc03f008e08d441f87af043648b404e8fed0487))))) (q (q (q (ReplayFast.packedGroup 6 0x9c04d87ad0fe621dc112812f2096064c7f982ff0c4e061c28040c184363f6c0028f3d013a043c7d58093021a3de400a8ff101de010c013800104f251447f2819323ae3fcc7dd87b10b124ab489188110182076c7f482eb1fea42f4091409f9fea047c7dd409d804e027446c8e72813b02748f4809e828f0f54a719080813f3fc400a809f1fe602740028f3d0086009c7f6814b026a1f043e487db10f6051c7fa84cf0b0613f20a3c3d5000a3cf43c981468297027400a83d500a6537a0a0c4e9022d03b68f48fec813b027c7f880ef000a3cf402180271fde10cc04e87ad0f8a03b409a41238da23fe2076c015004e001479e80431fe23fcc7f78433042639cc02984a701de02743d9885f088611cc27492d724423fb204fc21b09ce00541f38ff101de001479e80270002014ca288fbb03263de40418fed088a027c7f783d501da010ca6f904281db025c01d8ff101de16042c38ff508c209947d580ed08da0bfa076c065000a3cf40218001013a44d45c782bd0d663fa204fc44500ca03bc021808908660f2c04e92390f5a1ea43e78789105a5bd418b842109b213742d8941c810700547dd800128a2064c7bc81d71fe2001479e802724623fd48f485871fde10cc92140159fe23fac91687a9105a009c9398e73086e001479e80430132027c7f98015094e12ac07681231fda00248f481171fde541469b8b670a9607240418ff4824748b43d68833225e1ea421b808900d2048c1e390f30aca0fb43c187310442188418b913a81db001479e810d021e10ba00ad22d0f5a1f14077804301da005409a409fa45a1eb43e280ef095a485400a80ec80773fc407780051e7a010c013809f1fe600ec7f584ad245a03b43d68015041d00ee3658ff1000a3cf402181411fde10cc221803a828347a404f8ff30d963fc40028f3d00863fb4222803b08663fbc1ea8fbb088a001479e8043007610cc7f780ef004e1624880885b0fda07ec75d81db1f561e4c7fa4123888a050204fc6cb1fe203bc0028f3d0086048c7f691e91fde10cc221809d0f521ecc416885f08ee052c918809e829716048f48fef1fe23faca8285170296027e04f8ff4829748f423286070aed048e3658ff1000a3cf4021844502463fac0a0c4370075048e7f884450d96001479e804302463fbc219803a82470504000945103263de47dd805307aa3fc4002802702463fd41fc83f708c214acb6b86710c2618f4b528a1902ad05063658ff101de001479e8043004e39cc9398feb24ca084c3ce87a708661f6c42f8fef23d23fb422284790b0205047fa8265028f49047d5851712263eea0a0c8f11f7504e608d8fba826f01c47dd411f8b0e07fa03dcf7900f6075c0028f3d004e04747f584352486160408a411d9ef2001483c927703423fb42f793da822b00049138dbd2e2501ee0028f3d2dea425c40e40719fda115c0008e2f00e2045473985ef090a120c7fa807b1dce013405594fd2571045607881150f461fb422b80010906046e01385810b2a07ec0ed8ff4822b00148da8f3c80e3001479e802700e239cc01e80f123e201c473980f11f56075422b8027000253b40fd40719f56115c00280010906165c0388ee7009a072c05440fb800a3cf408780271fe603ec90a8e7301fa3faa085c0051e7a1f7c8f24105804e0b64081c0e31fc903f61ea805329c903ee0028f3d03aa20247f880f1030a3fac83b85170ff9039ebee8fec81c703dc0fc407b8b023eec044845100d2001479e80270002076c075910703f60af43f5911f0f9e07a47bc84db23e901c60028f3d0b02009c7dd925b1d75017626d804f20c63de202ac05500d23f9444c82c5057e3fe47f187db000201747f78095217a3fd40028f3d06fa01867d5810f28c501761ea84d680ab0234045810480973fc40258279000209cc029808500123fb408b804f1fea017402a80610c660fd2030c581088a3f9403086cb000201c416f91d50ade1b1a038c3f501c618fc2ea82b51815018607d800108f2217442d88110fda443c02391d51fc501567f280551fe101767f28ff108d201567fc86d105fe18f41fa404b8002014c04283e71fe200247f68ff7022e39b41e2804b009e3fd4234856d196a185c0738d4d132a3642027c4cf09b625447f9404b9fe23fdc73683d90d3a000402586cb0d9a1b4c7fc8fe505b209ac07283f52da654e46a39661074a2c1a025ce6d07b20bfc1fa83fd04d623b2004c00907a639b400483d30b023fc40028f3d004e39cc01e80f5081e0384220804f1fee4fc4025404f9fe200241e991e91fde013c73980f5000a3cf401e8581004e01549f8908e80ab00248ac8ff107a647a47f7804f2bd23fe4327840f0ff2038400083f50a2a03743188db6809f10cc1fb80591dcd012e34e800108f25edc3668fe500f63fe2023c02703e208747bc40098b023fc40138feb0012011c02581d301c23fac2c08ff1000a3cf4013800123d2103c7f78023011e110c21880851f76064c07c92431ef23b9c03292b90a8a204c88396ad0fd21fbc423885f21ee11dc32286850d9659847fc404780123fac2c08ff1004e3eec023804b828e39ca023c00523d2011c7bc9477032602fa023cfeb1fe23fbc2188443011e03e42c080051e7a009c000806503ae490c77380911026441c3f487ef057a211c42f80e521ee11dc23386851ff1) (q (ReplayFast.packedGroup 6 0x444c82bd016603947f284691ff20984041d3d11fc5012e03a808301320004a2885050095026604180151dce3fc407c8075122e014c03980711fde00247f683cb089601a404780991f5607b405584691ff2031c7f2827902663fdc8fe912f038d031e16286d10ded02ae04880f900e601c47f783cb089601a40478027000215dc0728517057a1edc3df80c7220e211c42187ed083e101c082846d02661bdc7f2409981220004a288053000a06a496c80ab039647ac67290ab0a164b7489540838002138203ac00100ea116c04c848280eb01c47f780091fda112c1e58feb013201d442b879f0106101c034808f004e3fc436a80f908623964739893d0d9617940028f3d009201c47f782bd0d123fe423486c30d8e19140fa85c528d902667f580711fde00247f6844b000a3cf401385810b2a3fc407c8431007e11cc739885710b61eac3f694dd1dce43ac0c988131ef1020e0388fef00123fb41e5844b107644bc42c80750b0216547f880f9086211ca03ac0051e7a01240388fef000201d46de8ff080eb20c442384312a0a0fb428b85c503ea15d2004c001000a01d49188465081e0f7404198270011020e91e925d08ca103c1ee80230002001403a92310a16144c9489421213602a40ce80831dcd01d623294b680e347a404c8ee71f760054038807481333eec01380cf1fe203e404c846101d1026607680ef00ea001471780991ce64ae4a8480f30b22072c990852f18dd03ce04c8e73257201340678ff1088a01a40778fbb01f2001479e82651f56072c045810f03aa15042bb842b03e63fa48858fe30cc24f447fc8fe505a21b4488b4099819e3fc404c8feb01de3eec0028f3d004e5cfc3ce87db01e6160413280f5a3ca3eaa079c027019e3fc404c8feb2e7e1e8c3f6844500d203bc7dd80f9012e000402380e5057a03cc7d5852f0f2615fc215802307c61adc98380aa81e7022c0ea882a81df3eec0678ff101f2009c074cff503b6161c0fd80ed0fce009c04c8feb0fd61e84b9f8e73225e3fd47dd800521e6017402786e9017f02fc7bc40e7a57253f4a8440cf9f7601d40008e2f08ae01c41ed90812e8e033c91340b7888a027ea7484db0faa210c926409981323b9c00a807523d204da04cc059000202a49f283d507ee49fc75b4075800a0264773809f009a02dc03a81471fd502de05b8176813f02dc7fa84191ce6027c0788fba816f02dc7f580759f76001479e8ff300ea3eac0878027242a1f1408540b781323b9c0008e2f27ca1494990967680eb03a47f88ff300ea3fd4230852f28ca3fac0028f3d004e02dc7bc810d242a1f0441c892d21023fb205bc0751fea07b423080991dce025c00087d7024202dcac490c1137a5aa205bc0991dce013403a8ff50a5e048423081ed012e0004a84842b259a1adc8d0407581d23fc404c8ee71fe610640028f3d004e160c0778fbb03b602dc07c81fb0fd61f9c3f787cf10ee217c0bc8f7903d2048447880f308be01d407340f3812e000407280f3085103be73980f5013d03a607785311c5e000404c8ee701d23fd47f980fb03664ae47e68fbb1ce6058c7f540fb81de14a400293470002026477384571fe63cf488f80fb015254b47e682f500463fac0cd8429095a19b45cc40fb81de38bc00080991dce03a47fa84571fe6025c20c81b71f76076c05b842901e639cc078809e81e7191415e804d2a1200dc1498201052e3f8c1478c5d020902de2c280051e7a009c1e283d507b63fac7f684ad099e02da077ce2f0002026477380e91fea115c7f980051e7a009ca329081084e3fac7f683c51f7612b43e140e9812e14bc0f687930ab6008c2e080ab0ce64c1c83f86b7229102667f980051e7a000404c80431f7603ac07480151fea03bc7d5852f03da41dc88f8feb095a03cc7bc90430b020992079c52f08ae1f5c215829d258253fc4858cac81df3eec0028f3d002a3fcc08781d502161f143ff80fb1fd61fa483b87dd250503a620c80e9000a3fcc01380011c5e03ac0ed8585002a07ec07e87eb1fd644bc49980ef1fd903a673980e9013d03be1ed845f2102121424180cfa93a573204fcff31fde001479e8e73007a018c013809f1fe2160c2238077281a1e743d1883910f2039c0678feb126608347f640e7910e20e422385831fde009c22f84631fda3fe426786cd081217c4343928d09fe1a243a4855d079a466cb1340cf9fe6027c7f885831ce6111c01380051e7a00f403b879d0f9605e47bc87a310f2025c031800128ca145c9a380c101ca0af48cd8fab02420fd4b6191e9132e3fb406e84cf09fd03060028f3d03d2033c7dd409f8002115c2418ff3000a3cf4739803d004e01dc3ce8839013e3fac49980e6813f115c00283d520ee471c9a380c1013e527479385b507e903060009744813f39cc04f8fdb004e1b2c37586e11fca3fe407982c52ef65bfa04fc0011c5e175c04f847d0dce00ec3b1409f8bae017c0028f3d007a009c00097451fde023c24291d92ec647bc896845d013e3fb47fc816b1ef23eec13681d722223f9204fc3f5243e37c204ed2771fd900ee241854307e9005601d8e73002a001479e809d021e3eac7f88043004e084c2198fef07aa1e4c04f403b818200ec7f882731fee09ac7f286d305fd03060608ff704363f6c0028f3d013a04347bc8013002a00ec7f880ef0086) (ReplayFast.packedGroup 6 0x39ca01ec0711fde002422681db000a3cf4013800100c600f407880770f3a1e8c41c882d02c21fb415e81fb01ca117422c8ff91fda0f2c48e91fd0a961a4421140418012001479e80271ef20104739803d01e201dc3ce86e90139010608e81168073002c7f9800900e23fbc0028f3d004e043c28d87fd122639cc3ef90790f9e064c7bc94e90139002e00481db000a3cf401380011c5e139c2c2800b1ce6014c83c81a1007207ec07580f71dce3f947e68eb51bce09e41808819008212040909008807300240ed80711fde001479e87e90fba01843f487ab00723f340008e2f000a3cf400481db0b0a002c7398de71032014c2738eb50fce41e40d080711fde11340138121038a010413c92251fca5b3407b880f08b23fa402a8fec808302440388ff704fe04a425c928727a21164334942f0ff632d46c54039800a3cf4abf8ee6801700f4599914322cd00260388fef1fea002c2258fed001248c47f540099fea00240388fef0016113c7fc8ff3000a3cf401c8e73007a2ccc3d187ed0f3e20c40618441000212b41e483eb086a106c77387fd01223eac0f6810501c900e67fa800900e23fbc005844b1fda110c7f8844f1ff23fcc0028f3d24623fac256801303e248f483a85fd212200cca378ff71aa6006c0b84013800a3cf47f984ad00e23fbc0138f790342043487580411dcd002e0098ff900723fa40ec80091fe63fd40388fef011e001479e8001001639cc01e80f1166601d43cf87a305860b243d587ed1fca4754021804703da3b9c2c48fab054a3fc40c28de71fd5002e0098ff900723fa40048ff31fea01c47f780051e7a000404c800b009a0b0c1648fe523aa09ac0f681f11fb63eac0d0810f009609e483c8ff71fd6171c1e487ff07de20dc3e4404b800a3cf47fa80131ff2000401c8fe90132002c02682c923aa07b47d5810f03e23de40ec80091fe6009c7f885890f16081c491400b80123fcc7fa80711fde001479e800b00d23fb404d8ff124623fac25684310095026e0348fed1fe6001479e923120ea3faca3784ad13cd02667fa8009000a03e407580f71fe23b9c7f28091025207c4674404d80263fe401c8fe900123fcc0ec80711fde023c44c87e7004e441c07190bb0b023f944d18ff080870014abf8f3c802700e47f481d900123fcc7fa80711fde023c0028f3d004e19f416880131fd60134773804301d601d49188fed00d20f2c7c992db02661f9c081407580c643b4599404d80263fac01c8fe905a200247f98ff5000238bc9188fed00d201347f8845b1bce093483f8482809b07640388fef011e009c07c8589220d004e01c8fe905a207640048ff300e23fbc04780051e7a009c1f384ad007e39cc009800b00823b9c95c91bd13cd012e0388fef0792001479e8049004e0fac41a87c70269010621a9238802701c47f7808f00123fcc01c8fe903b20b4401f8e73000a3cf425683e71fea004c07c80eb01ee3fc47738fe5009a09e49438ff704d643147ed85e30996433a009c0711fde023c0ec82d1007e39cc1e480051e7a12b4024802722661edc96d87c5106644dc3f383eb086a3b9c02680e3242a3f9400993d10f6a3f8a01fc06301e243b4020403980123fcc7fa80711fde001479e800103e600e422d91d31fc600fc7f58049095a0f240258e73034e018c07880410f3e1e8441883eb086a3b9c04890bd1ff209840ea81d71f563de409089bd24dd012e0028f3d00123fcc01f8feb095a3fd40388fef004e00040258ff91eaa42f47738093086a48e40878faa8097001479e803f1fd601247fa81f3000200e422d91d31fc600240388fef0596012c82c809301223eac0e48ee711f610d489a404b80e23fbc7f18649000a3cf40008e2f1fca012c1398fdb040a472c773848301ce1212025cfe51fc601c47f786490cfa001479e8ff31fd612b47fb86cf05fe125c26594111a9d00fe7fa81f3000200e422d91d31fc601c47f7803f1ce648c47f683cb00963fdc34e90bd20b23fe4a178fe7196a3f949c986cf1395012e0f9800108b6474c7f1827304f23f6c7f2804b2f2a3fe2025c0f700e23fbc00093af0d96121201fc0f1000a3cf401e8ff5007200247f98b330f3e1eac01f809b1dcd00fe3ce880103e6000422d91d31fc601c404890bd100a50bc15e828c807300247f98ff500e23fbc0028f3d004e00047f880150b123b9c04890bd1ff200e4739803d007e2ccca068feb0f3a1b4402c88011fca4f443af8fe31fb608143da403980e23fbc7fa8ff101f200247f98589002a3b9c01c8fed079601cc0008091217a3fe4025827902663fdc8fe86cd225e2164880404b801200547738ff51fe203e47f985890002024485e8ff91fca319416286d105da217201cc001012242f47fc81f300e23fbc232804b01ca474c15e82d71fc63f9463286d110ba0e9c4468feb00721a62025c07100023d540f991d3285d00267fa800109c2009c0028f3d1fea012c739803d01e201dc3ce87db0f4201d40048fed002a3b9c02c80ab1ef2075c04c81ed01e902ae7fa8075002a3b9c02c8091022e00247f680711fde112c1e58027000a3cf40258e73007a03c403b879d1072101c39887a100d2139c04780011c5e07c404c81d5019207647d58fe902424e3c85e83531ff247042f6803704021e0c088811310e6054a04cc09100e23fbc2258069011e))) (q (ReplayFast.packedGroup 6 0x1c54386805314024a22015c6750c7a09ac37a847f2c2e01c4117805d2a120024137937f0dde0964b24930b00ca00ac0d0800100f602040b2900520163c1c7a5832d21e101eeb00898300a3479c1c2402b80a219d431e826b001209bc9bf800500ca166c2a19649261601c4377867d04b2549c8a0802b2c9a168c09d816500ef2f045d18ba9171630645a540658cea18f413588fd0de9002631e80050cea14e42ee92e90b6e014c83c8d0f07ed001631e808300ee15b42b794bf2c920d840028009238609a406e8982801319d438e907f2219001633a863d2c2e01c403b964906c201742b6856f06a209d44b680a700124434377847f000a4ad4032400980e2020c03b964906c218f405386752c2e01742b6856f06a209d4a5f830b2386260c06e816504aa09ac0044077810618f4038867500ee02145f28d1f2696431c134807a810b19d431e807701060214048407780ee035c2bf40918c7a19d4038871d01be1bbc2c98d04810b2f4c03883610cea18f4b0b808501065b2caf990c70b5605944c1807703e2024494b91410342480c4948b17157d0246118837704de0fc414d40858cea18f438e907f13d5020e2c8959480f7037c377407797a646945974009865a3a3c78390050012000203ac0d501ae1b22038c63d00ea01c433a86ef2eae1bd423f834f067101d6aca85452a7208bc58f40718c7a01c42da86750bb64a5c79340738c7a1ee2038d3330cea16d437195390cd60a8c1c6830b163d019680a8fb7200a402c3f18f0680c3084402e405f8ec61c2c1c0405d85425a9cacb405583721504a6089030e1638dcb558c7b1161013e518838680971cb42468e1680931a04422404786ce0ada022cf2f0bd63c92021c1cd0d8a04040254041845e18da01fc29107320e1201ec0811be500e639c94cd20e2155c3c2805f2441005601c8c2519ee08e417e83712e3e00f431f8dd12e22005201ec03919ee5c7c1b88c25047228143ab80150e1a44ac6e840399bb200e401e8dd100fe33da01ecdd90662309201cccf71bb2309434985591baa006c1968a39147a375c01c8ddb22ae1a9c34088e318be183c3ca8a548073309451f953d0746201c39f831b0c9622b410b92e2804f150445340159ba6376c51c8a3d1bae1a1c3108c25002a376403f860f2c0a27ccb1687cd03ce238c16089ee802b374c31086870e565cbc1b882fd0716243410f884529f23752009c6c105c6096a005c56912360b943be4009a41624ea000c0011f7500162348777217d000600080151dce00247f885870a92001403280631ef239cc87581930b3e27da002c00900023fc42c380f900e23fbc22681db011e009c883800b1fd600e4002898b1ff20b140098fe4800b3fb40388fef07961e8489780011fe203e40028f3d004e4a3401e8e071ce500e600080091fe2161c07c81db004e1fac0fd401380020054773800b1fd601641658082801700040048ff10b0e01c47f7844d03b6009c21880f908e6216c3f681fa8003004c01c800b1fd600240ed80711fde001479e80270086013c0008ee701d610d4a6e80410f5a1ea43d5854b0f9e058402396f500c63fb47bc8e7308b207a4022400180023fb401c80051e7a002c7f580490012076c0388fef004e00fa027c03900e23fbc0058feb000a3cf40248009089a076c01380551dce00047f6803f807e0d7c89787a100ee247401e8e7280030004717804e80ab0f2421a94dd285a107a027d0750046013622c804b244e30f4054404b849a47b2023c03900e23fbc004844d03b6023c034803f0f6d010e00980711fde002c7f583c90012001479e80271f56146c48987df0fca1f3c42586ff086a3b9c3fe8e732a264ae47bc9009022a3ae2020c435248500fe009800b1fd601c47f78009089a001479e802701d603c47738e732a263de4086809e802700e40388fef00163fac004844d03b6023c0028f3d1fe612b401f8e7300823eac0218517002607a40909601237a00247f985850a923524a91859a80873fcc0218875000a3cf40388fef0012002c7f580411f56023c22681db007200fc73984ad0b0a009c00984fd1c5e133c9c78fed08b241d420a83dd2c89010e0388fef011e002c7f58009089a076c01c803f1ce60f240008e2f107220b4499841f1fda10d422c9227090a039c7734041821e146c3ff94db122500e60058feb001215240388fef000a3cf400082bd022e00e4739803d1fda116483a8415005e0f7407280411fe6004ca3790a3095a07a47d5853b0a361e046e74041807239cc08b8001007a3fb483a8023010a0af422c802f01ca01c47f78e2f032601047d5807b03d63b9c7f482c305a23f947fc82b11345010601c8e730012045c000803d1fda41d4011808503263de405a80711fde001479e851b12261f6c3f3811b022900f6004800500ba136c02780be8073002c0398041016a001479e8feb00920024013800100ee1e8c3f680391fda116409c84828073009c0028f3d009202d403b879d057a01c47f7844d00020ffc95f86e90bca3de401e8fe5008600e422e86e50cfe21b40fa40399ff232d43448ff700720bfa021c0711fde07a44c980c080833fac00480051e7a009c7f981a70b0a12b4571913115b900f600082c3057e0b147f48fe31ff202548f340398dd61b84167400b80163fcc01c8fab012601040f4803d2f5a) (q (ReplayFast.packedGroup 6 0x1c6c39b8718804314f4031800b0ad214cc32b80532d3a50142df81290d7225840c5865d00de1834a1180650fee1e5c0a2803500422bcc12988bc80cb14140cc91dd1a45018e29e85690356002c0c5865d064a01bcb4e860d08721be448d877f0e1e1a2c1be84950e860ebc18886431d7a06641bb400b80a614f42b494232d3a018c48d845d00162d7a031d69d00de15a429e870f0a6601860309654801715a43be800b123607ac27a86c280c30b54282915e80a7240cb4e853d0ad2508c005891b08ba014c299868b0c3613d41b28657187a1c740fa405383721c24b4e891b08ba002c2b4853d0a6e014c1b286571879014e8cf8b5e808b1a0441240398d6e4b3201bd0a92dc100d624d853525224ef4680402f95a20d82011c3e90b4a18849158a67113a08fa00fd6c900fd002690883c0800319d47028000800b314c4de8164800318f4002801f007200042a185030b35000600f8e970cea007c01788ff0046004c032871d000201c468e805100c60fdc1e28061006a0f9c00480050b8a1b2c0298117008a0ffc01b97af191605647c740458bd601147988e3f02f600da009d2d30025019633a80010e3a30f44504037806e2b9c5708add15d22b6c2d685e72db21934267933a80c300d433a802f00a201c40118d1d003e000400480050e3a01847fe80631962045c01b904709b63e62031d0ab02da523439d833a806b19d403880231a3a007c0008009006a00e46d48061207a3f3c74c80631ead00e633a8038806b19d400f80350073431c2818038806b1a7400f802f11fe19d4011800500e201847fe90ab2d8600d42cf859b297e1d5423e85450e2206fc34d84990ddd00d600f86751b52018401a8065005e23fc38e82690eb50196004807100463474000901d1f863a14031c181006d01860118001000a014e484859b0a8a150c0a440358012007c33a8da900e2008c68e80011ffa3d4c7218f3521563a5c0b68062805f008c00f8001216a42ac0178e9702d900be0178023003e42d438e87150e1a4a2402c875509ce16dcb5885b30826174c2dc87450002002400280710b0200d4029800700ca019c7248e3b09b601dc2f585e71c7e018472640779bea37b420e8da680cf171436589ce80cb390c79a80639e5205ec01b405380e2002400085b3082600bc01b805300c6399c0ba8e5480c7060419e40538b02171403880050012000400f87450b66008c2e990b5082616dcb58871d0e2a1c349448059005e1d542738035006e1b2c0298181139e3792029c02f0b0201c400280090002007c2dc85b30046174c85a84130b6e5ac4386875509ce00d401b80530bd6179c03181751cc6018473740639cbe3944030c2e325a6094a029c01f216a1c742d980010cea30f425e403795c22ba420e8ada806b32c40938db1006a3f5c7d084ed1fc100d67b9803509b63f3c2768fde806b0a9ca5c8f76805f007c3868757004642d438e87152512016485585b72d6216cc20980711a3a1d140008009000a17143658581257600dc01a8f5f208e3f4481e8cb11f323dcc017403780b24aec6799063228e05b4b488c1d2b260d0c06f8ffb097a3d747228f4d1ec2018c1414035a5761b2c01a807912ca18b201ad2bb1cd23a747228e951cae076c0ba802f89b62502011c01f0cea1c742ed870d0eaa4a8400f86750bb642d403885630bc6000400286f521c21d7c0a488a119d62d9a00fc023000a438400f8b788047592400f802f00e2008a017c67500e2146400f800104962aac49481490a223d6a011cbc1175210745c5401f81ba08bc0388005003e008c015d64b02c9008e06e867500e2007c00280612cf9007e000867517ca007c5f2800900e2020400080230496144427c82da80472f940008a96803f4a5c0a440018046007c33a870d006e19d400f870d0bb6008c282805107ee00bc85596c3269a177438893390a1205cc004800500e21c7401593990e7e2f941178d1316260c34053952723f206740b39601247e0d54072850f0002110423e82cd03be019c63c8034805701c401185050cea007c38685dd0bb642ac01581650a123382015c0090cea1c7461e9527033a0c2c0bf81e53009007e011801f005619d401bc71d29c21d6a015c71d004619d42829339003e00242ed90ab0bba5924a93819d2c0201c411796c31a261c641a58384803f19d438e8c3d0046141433a801f2b76168c284800900e200dc0159601033a0dbc1b4826902ca1bbc33e8076806f008c2d98009033200dc18581e505c100de0118199031e1c7438a8505003e4a242d9841300e2158c0b98009000a00dc0408e8f204e40d481090191f0a113426d91aa806f008c2848b628057008c2828675003e01c42dc85b726721424004802b00a600dc8c88cfa80a71c549eb402b8e2a19d42d985b90b6e4ce401593e1006d00ae0959191032a0b8200fc6750e3a30f400f85b90e2a01c41b081be804719d40158051000a008c38a859b003e00842a18545001201c402992e92d62067c0d3836902e20d8458d4053846200aa028d00f0bb900ae33a802b0bb600142cd854307ee00bcb6195bb09ca1514038859f001208bc8a0805d033e069cb0094e100a21bba015c0050b3615142a186752b760024038870d0b6e16e43aa802b04d24c2c1b48cfa8057166449b80368013001433a871d001218f401585dd25d2) (ReplayFast.packedGroup 6 0x29d47068c511c2a4bc41c5804910520e641c88e128187428c60240a98eb21c3c67780a90a86347c06180c72eb61312061c0c30a86284cb9082af2d99031e67790a3165902a63ae863f19de008c85180a9114621a406780c7173e123416e8b84819f33bc8518b92815333bc8518b9319de008c3ae861f2146031c6778b9f091a2cb45c283e92ea602a45dc821f1bc2389c7a240c7a1462ec2061d0df01921d2a054c3e92dee0b72011c11701861d7431f8fff0152008c3ac812d0e1e423486f80c9018e4d1c263912d02da03362ba80a7193e5092063c481124a0e3a061c759025a1c3c677952111421d7472e81a6815302a47ff82fe815304c406480a88047033468f90df018e030c5a48b3f019e1d74011863f1685008e0118b3a8187031c06190df1679031e06190df190233bc68f80c9019e033486f8131158a031c56340cf8186428c86f8ca30262032456440c3825a1d6438790a321be18d45a287590e1e04b486f93471a42131c31a84a71a3e0334390875d190e0f9c846812d1692187c0678c9501860ecc02d40cf8d0e11b42fa90b2819b423486f8b4d211a1d6409690df0e1e18d406483b5195503263ae90df2bca5d0c38040c7826204b486f80c7159657941c586fb0341031e2a884e92bd61a1c2bc88f308da227406c846a818715442a58cab268e32fa04dc62105fd00f601e80c306de033c06480c3007a2804509969b1eda034c9fd91a4807b033c06480c309ce059401e800b0e7e186418d964b2baa192c2b685df027e138a01ec0c3019e03242a1811717c200f45b293eb1856026c24e80cd027a0fe201ec3310186033c06484e7169e30ac57c8be901360f9c38b80810e4e1d2450480810e4e1d2401e80c7042a380a067cf33019e16f4061965906b5033e06f819b019e13ac5b480df81921514bad8bea8193032406f840d01ba08bc61040df81be032467a40df86b6032411e8c20819303241ad8079022e13bc06180c920a20c5439384e70102037410f874911ba2054195812d16de12a4480942b0199033e1178b26819b127c24e86af01b90326061965920a5031e8ab88e311b61e5483082508187029c2798116818319dc3208e0e817f1cac3108048816b16d43a185c91ade0ee2059cf7100321504637404f8372013a055c01b0e91029e0538ae9016602ac03c40b395622b3c059801f15d902ce56780a904720bfa054c0a915da02cc03c801f159d02ce0538ae901572ac462b8a9a81532b3c0548263158502a656780a91a8a2bba054c32d159e029c57483712e3e2b9c558867300c60bf41a08078814f2b3c05380a900c62ac2054c0a70c8a07d403c8aef15622b3cb8f82392e5e2b9c3fa82ff07161cac3108844814f2bb43228acf1562029c03c823d06b5029e57683311561028613d84a8813f1c2430e409d8c7a27aa04dc5470f75026606684a48127123ca0c95648123315c03c408380f2016cb648e9719c2068c06e405b80f2020c17f8b390002024c5f2805b004212a202dc6752c2e0edca9c913f095e40ac02d81cf053d020e03c809118fe020c64940938c7e024664880dd045e2f22041cbc91672315c568927d191a3214b3a8c8680f7006c8ab4079980601e466c807b0472361a03dc07919b20c1433b8a03188a020c6c1808122ae237443f8b712e46352c048870b0126152403d8d75078243841cc839b0c8d024e46d9061188a438cae2838b2d5635a2048c0790cee5c8c6a59485012235a41c48d38812330f403d8d7481070c14a7c8e1901061c2c38a8109260e19f43528085068a187c13892a720cd021616981011032447a041c30529f20d1c980885304e24daa03cc03100f23222018cc45006221040418b7100621524aaa40838106352c0188549065a05546c3831516e201ec6ba937115ca0d7408b4083865a05546c3808519b101ee03d8c4480632dc419681551b0e07d40418d750062140c9b78ba508b6151438d8763008606e40d891a48063336419681551b0e00c4042c38b06e20efa018cd4b010635d42a28cd9065a05546c38c45140607d486b88f3102a21fc042812d2c36087c60183d71b0634e41c48d69037200c405086ec810b522c0e5906d1ad1020e66c832d02aa361c17f859d010605046a58c5b15ca13c408b4083988a1cbc17f948f0b160e2c4488c0320c25b743b483491b0501ee2a8811680f35b2466c402186c208bc752802080ef16d40849759132d01c631e80cb2816214c4d4406f8b5a500a035c55900fd019e392955680cb0e7426f406385fa279411789da80c328144574053882e193c2db964c805748ac44e88c91136418434395ad048a57ac51086d6804318ec1b083010321002e2b4800b00d606ac015802100a606ac5b14053a916002c2b4853d284607d402990692ace5154a938aa080a715a4005806b2d3a1cf402987090e2e1aaa029c00b0ad201ac037870300c10086005863900161fe42b4806b16be06e40058a0500421c6ca02873d23721af4b4e831f0ff215a40358b5f01ca040402987bd03560c9438c837d1d8a095cbb24053820e5a72010c00b0ad2513c8ec856a8017002ca458020806b0bbc7904021835614f445581f48017002c03186b900a65a7429e856903161974192806f0c1a50144b085bf02520084384870f093612ec0a48509033247cc2438d228043002c32e83250042)))) (q (q (ReplayFast.packedGroup 6 0xf8423189dd2836072406a837f09f61ce45039057008e2c140988b1081ab02240468f011dfa1d9c77a4039810e386414c96fd1fa6118c01c40d1811602240468c6f29fe0a6476940cd8006022403680c7011e023477c8c1d06fa06c47848caf0162074477189dd01660f4478b40b3811e02243b38f1b08ba3c4c2c389c88163000c044808f183a06c4063857b1e2e27744e3854d139101b60638003011e0224046806d1df230741be82990362070c7848f71016232bc044808f011a3be4ac5857b1e363c5c3b380e28163000c60e808f0112031c0468ef906fa06d40d880d12e0e023c0448ee3016200340b585751d9a3c5c5828eaf02f63c5486a8e3880db031c001806d213a02cc21680cd039a151cb0f40cd818e070c7b880bb9392037c06b40b3810e0a6489c85531fa501b6043842b1c320a647e98039836212e2007d2df1481000e05980d50146029438d80b1001e000c05d80870116023c046803900da43247d682a9054a03347d48fb30b8a08943f9880d05d10336043871b01aa02cc03680cd139901b605180a50a8216fca42806d055615c41c283af01c9033604380a5014600e4045808f011a43247d682ab2e46033201cd33705320c8c1c283b1007103364df89c7138214744e940b381aa033433b8ea514f6277405989bf01b22732059cea50cee0294045808f011a18ec62b80b31f5a0aa4add40d98116023c04480d914c6005496f83e9269103664e3808b011e0224992888310a210f41f489c0819b033406c80e39502038c51740d981aa03344ea80a3014a2724043808b011a036499b867305320c8c24086691f5e0e1485e8fa50b0e3ec206cc08f01b2288ca228a28819b272417f8027137e274c06689dc81bf037c071c08b011e02245488a7114c24bbc97f916081bf275406cc08f01124bbc066884d10fa554206bc08f145628bc51494450372288a06ac1c501a90326a109291093a10b2023ceed1e3e17cc78640118022011c05c8011008e0324004850909ce1c6c32895cd120a04c499189488193004402380090a06250a05cc6511965011e4ac8011010e02e44c08047151a312c3839139017b19cc14c8276808f260405c838b00221514047808d073a0e6c1cb8399152a26bc39795b7151e530433b83050e16011c32380a321c21d0437840b987820bf44c0403798961c2c9804011819227ec01b80d9123e5afc06489fb006e2a5452e89fb019200dc06f808f011629b406b8a4725be21fc449888110e2123c06c80b1002202f405c84e917aa1cb486596fb18c240dc0fc87eb225e1f3c20388d50bda5b9a06fc0c913f600dc536854b14b9035e06489fb006e194406b40d993f6032401b8a6d0ca2036406b8a4681b304c427b932281af5c8c4ac403781ae036405380df0ca2038c047803704c6263a071ca332e46251a06fc08f01164b7c440886527fe029a06cca4d01ae244406c8a3712921944b9140d98012139c047808902624fe4433886b10a21f64131899f02b2430c0c4843b1445035e4fa811706e65a6c0458a1f1e0a579206ac65124390326064871b0ca2521449a40d38ca2528201aca0701160224046803501a63b447728ee92f6a179c7784035940e033c0458089011a3b7c77f97b50069034e04485e90bd63c443308ef6819f023c0448f0b1dd503260678a8d12b2150453e80c90116023c25481b9007e31ec0698a8f298211543858e2d270a118473840d3952a033451640cf92b2021c21281b913020a641eb93371fa6015c849402383721504043808b011e022404687632c7e1c2c7158e2d1c52118401184d701fe040437840cd811e0224046932b25dd032606480cd073a39844ac81b912f2240c9968de3070a1dec8ea86612dbd0336328871b290a0cd4a50892b1286033448283732d35033639b96890a92430c4a340c994fa252c063c71b0ca25212061c9c713ba002c4e440a9818a0d6c054871f0a8e4c8403f8be0815301fc667835b00fe171448c8a4f02aa2f841a38cda812f01fc03c4095812a025c06a80d7117d01a61798d9c8063199c8bc866a8047314c1c1400986e2002468f82fe801300c4011800907ce02a43ae861f211a1a1c041922b1136227483088c9146900c63ae863f0046002403480a90d0e1d7430f82e707ce1b2c36b88c9113a48ac018406980121d7431f80a900461a1c1f387590e420ef41c5876b11e622749158078804701a4011908d21be030c0648117014e35fc0ac84f11f0247847a340c3818601a4011908d21be03247a391e115de3e040ac8116818703243ac870f0c2a33bc8468c110a861312034d08d21be324a004d08d21be0024649811721be4234004808300d2321c6778b3880d302a486f855127d211b463f4009815200243ae863f0eb2030c011861f0e421a1c18a8079022e16941e785512a7e01a4200840307664fa447988f511ee23e49b1846d09aa234c40f8795112e088c26684d90dae16341f5833305ce0d8c41740098eb21c3c06185810e22423486f811716f6002460640c38eb21c4438790df0c2a423408b80c316de3004004c2fd26da057400480cc8187045c05480230eba187c3ac870f19de4c245b480790b4a123419b8b6681531d7431f90a3211a364484690a30eb21c4438687210eba187c0548fff018e428c86f80c325e20e2c6458117062a4db424480a6818f) (q (ReplayFast.packedGroup 6 0xa601a970f005209f42588072806b16d4b2697572e1e00a413e8039006a41241c685d7196e05241058dcd023209ac0d24035ae1e00a4350970f0b6a5d5c31e90492ac200d41058cb708ae06f48e181ef075500e6bab86a1259200042854035ac9a41dcab040318062006c3a6803d01561c9cb64839317cd00c600d874d22ae1e3400d915701561c9c61f874d007a0bdc120402b805653c2001c0030a9d00ae00187868047141c004401980023e5a008c39d156900365ff800d066207d46b9400d9ae600346b8400f91921b641739486801b1cdc0fa931319a9001e001802a800b0a6435a4003801a000c00f8079000a001c001833112fd001e003800d000618f404e8a3b0662003c008808100362bdc12e907720fa379c5038e5b019d0046006809d00060cc40078a3b0c7a023c044808d294a3bfc7588f18801f037400140058006001400780ab0d9605540018005001e1d243128a07019625aa007c0030e4e1ca44cc80030e4a281c113800c800f000c006803900fe001c002800f150a26ac38e87290022573453c88c514b100460088002801f000c002800f00ce281a007c0030072001c0aa8039000a000c38e800f0016573465c80118ce21e62007c0d30006037411480870462128c2d9863301961d1432894f70a16023c044934d12f202bc78a4007800e15640064007801a001c33a871d290a000c044808d0c7a0cc404e9617001e004402e952d1dfd00460028003001a0c2c12e820b1a11003e51d809d00060cc431e86750e3a020470e8af70b6a097472d8db91bce281c01a80ce800f000c04b800c800b003400880070062003c00c8003010e022c0478089011a253c2a081b90ca21d8c714963f00461c2c7168e2b08c21094b559579000a0aa4ae3400f91ba21fc001808b011e011c2ac807f001e2992023c8dd10fe22d4001804700d6022c0468a651506289483586fd27ed011e33797232d92000c03f894e8063000c00f8a84800f237443f8003000e0bfc19880470b6a000c3a280370e3a19d43b1808b0112023453780550052017c01885291da5017e02a8661147501560018745006e29bc06e85b50cea40043328a071cb618f48159207019d011e61780030e8a00dc023805501ba429c65083c080ab000c0408675011e022404690071df218bc05640478052305201bc00101422f92003c71d0116023ca3c855912fe19e44aa8c3d037206c453c8a6b0966001c290401191ba0034001803900fe011c02a803700be019443f884f011e02240368a6900160042036c08b011e148c2488a5680bf25f40438a83073a0c0c14c846f070a071402f403791ba011c02a800300fe236c830884f011e022403689a115062a1c3948299129e01f41c5803714e64bbc512407d8ed656b433e9733140d00460088a7680f70a6405a406d80060cc40234055800601fc45a808f011a4cd43299045262e1bf4503867d25ca2a1c33c871d10fe022c047852314e252144af404791ba011c45a93170cfa02348228a07011e4cd49728984808f000c03f897b12fa1c74023897512de023c04588dd10fe4b7c4b9884f25f24d9c4bb40478e3a2374427896f25f257344bb4039ad92003200cc01f000500469778a28801b258c497801900222754001808f011a00e446e88db116a418402389dd266a274c21f838b0c1e56b400640478072237445a887f003200444ea8003010e022c047831b072637ac96889d304760a544e392f7140e4b7c4e689c10bc24e6201cc0030032006c3a48727138900664b1800302ca00644e68c57125d006600189890e52059400889d50116023c06286270e92237443f8027138e148c24889c48023000c045808f125e00442c08001139a26fc4b18ea5003227040618f331a4900660018765002200640b2892f0a8a0a0200cc011125e151404380190cde258c99083090e0e0c045258e192602028c4de4019802200044e68581125e000c045808f13a64bdc4b188b711763a9446f8885138201ec96f80c28023000c0088019116627340548963125e021c1d4401993a600e446e887f116a4bdc02389cc8023000c00889d3010200644e6803911ba21fc023c00302ca24bc043808b011e12a418d95dd1382037496f822b0466271c251805502b900e60018081007a1d3200cd40726a24bda008c9c9125e000c00889cd0152258c18d82b3004e4c044ee89c7071615344524011925e315c4b140038022000c497400d83c2281a001c01113ae004405c800312c5001e548855114b1000e0018089011e001c0468ef9183a0df40d880c7001a32bc2ba400d800e023c04480031e2e023477c8c1d06fa564c78489dd016202cc7714007800e05cc0638003001a022c044908100720a64637855b0ac63474216842b003200cc1f080e1283605c40238ed71dba3b5476d80b71d8d011e06390c9017500e600380c700063f4c0d8806d008e00e48648c6f003202ea023c37b008e42746c0406d811202341b68ef2808f1c6c21586a91c321cec39b8bca800f031c001871b019a001c39b909d21921aa414c803906f63f4a003c0cd00da031c001871b01120234068804700fa507c7e98efd06f6001c21586a91c321cec5e5400780060224003808d08ae3bec0e88ee10b0e151c00a81311229011e00180c7019a0344840808900da001c38d80390ac63474216842b0192) (ReplayFast.packedGroup 6 0xdc4502951d0d7e4dac33d85c500b6003c9bf834c801f045cb6480a70e0a3e1a001c00305fe002eafe80008007000c365864500020dc400581f526d63032005c00106e25c7c989863f0e6e1fd403040038d9619140008681000601e4b8f83710c7e0182002cbd5022d000eb64800300025c7c645872f0092188c60240038b8a1b2c322800100060e2cb97867a80071cac024400180060004002866f0ce619c40aa96c917c100160018005003e00c446d906111ba2274008800f0eca002c000800312620a6462b8079003e10fc00c838b0bfe233c10f801b0b95007e00580010022315c01980028033028c052843f063626f499b9139036a25a2002c0110006001400f80028023000c0078723001600045f0801f00f200dc60982ff180200445ff854d0032238444a4019801600045f08003003e01e46098ab28023002c5f08003003e316403c400f801600040078be118ae400a007c00b0002000c008801f01223032005c00300022d3c5908299003e279403c4001801e002c5ba8003001e002c000835b0062237444e8081280e087c0cd400f800600041ad85c503ea400c11e8c0c80170004005800306b600c446d906111ba22d418d938d001e2f841138c04801f000c000835b0062236c83088dd116a002c18d938d0e462274040944911c61e5411e8ccf19b6297c48c814305fd002e001800106b600c466e974b063635b410a81168003000c000834d000b0cc403c400180f2000417f80050016000c0408be1002226b4606400b8662000a002c71d16ea34bc603400399c22de401080030952365400781f51b3a35f400c82ff1a8259d46b8800b2aaa0eb2001c00f03ea367403c801905fe00846be8a1b142e302c14c83d70ce630cc10f80050006363a007c00f1b2a315c605400f804235f400c82ff0c8a12a433c8d4119ce00ac0168d71160200a4b3a943910fe36746c7839d0e7a1dec33e800e805b008432284a900320bfc00585411a2a558cab386291b3900ae0108645095235f400c82ff117622e444288f70052002cba585411a2a32446ce80352db900a60108d7d1a82191400c82ff1ae22c04b3a8d9d2e461dbc696402198165b246488021073a3674397838b00320bfc55780790052026c4f48049043e0f5c6ca4029873a3674397801907160c5417f8a1b1b1e00a46ca86810dbe56d410482c71d360a2a014c0bd0b7644e2010c3c105fa302a00cc0190ab2338200cc02b192200840fa8d9d0e5e00646b8831519c200a46a990f52d8227e4049402b9816008403c85a70b4a36541a38d8e8053302c33b972316f10086605863d299200bc31b8077205500666058ce10cee002cb1f8b7880170084385800b0cee01c418295cd03ea0d3c101400b822e008418d8c910e6a0c8438a87110e161c5c50d854905fe002c6be8b79037215044bc831d007e31ec23080e50d8a006467380291b3a01146ca400b85fe002c29e975b2642367403c8d950d02169ca23841912f22de2010c117143615249c2802b0016159c6ce802d0e5a0e2c1cb876d192223d418a881f21a60082015c039270a2de40dc8541214a4cdc0158d0c8073338433b9385143601c4182956903ea080c4fc83f50a7a159cae68e31005a314c23f85a10a221dd45bc402d870202640fb402b9b3a365417f86810a92045c396876911ea122c01585c50196363c2d696e7010500ae6ce8d9505fe1a042a481170e5a1da447988b511ea1c5c389870f091601e401585a70fa25b9c1448c910702093c85c8659013d00ae6ce872d00f20bfc50b8d8f00d200b4af585a5128a23cc47a88f70802227446988a92dce1e54abe8317063217dc36b8223058200aa019c0a900f100a621290931f2900862e88aec802300440fa40198ae606ecaa9401180220372009c6750c76004c00c882726950066009830b0cea0064b918b4e8033004c18596690052006417c94fb0c76000428683752bbe1c3447f964d04d6067447f80210c7619d49a6803922810066010863b000252fcb4280188053004c1858021000200a413493031f2d00a600986750c761d5c386805100420004b0b96690eba593447f826b006600a42868f37007245040ce938f2ba500e6000838d247612a2019c0130c761d5c38688ff04d6593433a80510eba59a418580210a0e13040538e4102d22d3a014c63b0eae1c34855964c802718ec00086750dea091c009863b0cea1bd4377845d24ee57cc02940138cea18ec019801306e20084000802920563e5a019c78516b500a6019863b0cea000400983750ea200e482480290a1900e633a863b00260dd401c4013850a004c1434039806618ec33a86f50dde117401080010d2a1b2400cc0190a1900ce31d86750eba4d2c13790dd2cd21bd400080a700664bac0b78182806718ec33a90c70eaa1c34b268021297e1bbc01c934b0462002486e961714a600cc0f183f6805f18f401796d2806b045c2a88d9c805f0d8438a802f27c216dc31e94c9072a3882017c02f00e2000401a8d8106c228740a78be4806b16cc01787150d3618f433c8c6a805f18f433c802f130e1c5438693e1006a00f43be83b111620c1c1fe81012b3500f600093850aed00e6bab8074806b1ab4556928080530fcc33a95c3000204941348ddf212500660148019006a28ec1858773078100d633a94a1073a00043be80db0139))) (q (q (ReplayFast.packedGroup 5 0xc53d80008037001400b82ff001a000c000871b191a31fc6598c872cea52146424017800217940078011000a1c6c060911329fa11746e38482801b003c6718017001e00146cb85ad0006000438d9485001a098cb918cb3192635546a18d7f0e660c54247841d239a4a1200bc00f16f50016002800f19c6001400780010012139c00b80790b4a000c38d8b7b290a5c8c0068d550576123ca7a886104c659e4649401780820042002c01100020014311800500360bfcad688f3113a1a1c008800f0bca000c00e807b002d007662b83d72e3601e2002c01b05fe1a1c00880052b5a23cc5a7889d18ae005e03c957d1f461552002c01b05fe1a1c008800f0bca0e2c00180950532005c98096fd1bee0e1416c871506460c849ac81a929f238644cb805707ca001466a401b803600040098011001e08e40608301222659a411686a30d4a000c000871b0ec60a6470c86bb003a04040268085007621ba00dc65b002100662478a7e802300045f08009001e303400c80230a12045c5fd8c01003601e4afe80108037000400484e70006004c989863f05fe1c34343858f0bb500665f0800106e257f400880790c7e0004001871b164230f4b91865480230bfc5f0800f181a00041b8800909ce000c590890d2e460ca45fc89d117f5003e00081f51d2e00040fa800f002218fc00081f500061c6ca5f8d192b0500460058be0801f002c5f0800b000207d400987370bca000c31f913f045e560cb0b95bb046e0e7c17889b9169e0164b48837d0571002e6a28000800f333c2368cd68007000c3b0800700f25d6c5f0400780062f84001867319ba1714001900300021d847b882ff0006001c66b8ccf2dca002c30f809b19b61ce43aa84e7008a045a005c003199e00043b08f7105fe001c66b967519aa5b9434085a704ce26741448b4f0832013a003c5c50006400c339800319ba00043b08f7105fe1a0400580070ce617140fa800306d61f4c2e786bf07ea246480d400b8006333a003c003199e00042e28003000e002c2738503022e400c2d380030e5a003c18a8cd112325bc2005c00700021d847b882ff00160044001876100022d3c8d6937108b6010c2a481a90372092466a40118b8a000c801400b8b8a000c80180a7000e169c001800b001e246418a800319a204c40258116801f000c63a400b80021d847b882ff0b8a001c34085a7022e0bec0018b4f1cea3352003c67319ba000e001800106e24daa001c0012e3e3014b648bc9000601e4005809b00020bfc0fa800909ce30344b38bf9000e0fa45fd85031802045c59485a88007000c3388c0680075b2400582ff00025c7c32280030c3e) (ReplayFast.packedGroup 4 0x1e45f083150e5e002440b800e8013004444088b7003a3354004943b27da0e2c20c81a9070a37dc1448cdd27ee333a007c72f17c2004444f88652dce003c2e6961a8023168c2d38cdd004e16bc0848cd50cfa1064b09400f86524de408b400d894e002c6718007000218c42d98be10002004c17f800318ae007c99c934d12f100262a68018800f001466d800d00f20014645800b000e00145b980051aee3644000871b000652146b58d4d0012139c28695e507160e8441e40078006001a006c0051916002c0018001002600340078007ae46001a007c005000200246c8872f0a1a2dcc000800909ce0bfc0028d771b22000c38d94852bca35ac1c5898d1c6500360028cda801700140058cdb000207d400592010b6644ac7cb400796e60016003800516ea003c0068011000208e4b97806305fe0e2c05f8078801f2d3c003c001002a59a400080031966120400785e5000a005435f87f500020dac81680150002000c65982ff04c6001a00ac001000632cc00d8005002e0bfc006801d003e5c8c00a8d3d1a6a34dc69885ad0a9a123c01295ea802b000400484e7001e00142f287f50d7e0bfc00680151ada35e42a695ed0af1005624082ff000200546b38c6d06e240b200ac5ad2cea01bc00a88b7091e5b9a00fccdd19aa335cb3a8cce803b)) (q (ReplayFast.packedGroup 1 0xc0008cb3169d001e0028009000e5b2466d4009800e1f4c00040078002001cb8f8b4f001233442a38003243a0002004cc7519ae002c6718007001a) (ReplayFast.packedGroup 0 0x2002400280032e3e2dca001c0070002000c6594009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42029 : (runProg 6 (evenMask 217) (s42029,get4 s42029 0) p42029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h80 h84 h90 h93 h100 h102 h107 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z7627,(R u1 Z3 1)⟩,⟨Z811,(R (R Z4491 u36 36) u100 100),Z811,Z811⟩,⟨Z1779,(R (R (R Z5251 u22 22) u36 36) u100 100),Z1779,Z1779⟩,⟨Z2647,Z5818,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z181 84),Z3737,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1019 84),Z4671,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5444 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2827,Z6835,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z364 71),Z3943,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),Z4867,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2268 u36 36),(R (R Z5623 u32 32) u107 107),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,(R Z4247 u22 22),Z557,Z557⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5005 u14 14) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2454,(R (R Z5693 u36 36) u100 100),Z2454,Z2454⟩,⟨(R Z3263 u125 125),(R Z7253 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7752 u28 28),(R u65 Z22 65)⟩,⟨(R u26 Z873 26),(R (R Z4518 u102 102) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1894,(R (R Z5268 u22 22) u107 107),Z1894,Z1894⟩,⟨Z2667,Z5868,Z2667,Z2667⟩⟩,⟨⟨Z284,Z3780,Z284,Z284⟩,⟨Z1072,(R Z4744 u14 14),Z1072,Z1072⟩,⟨(R u121 Z2126 121),Z5466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2853,Z6879,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z424 65),Z4046,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5643 u32 32),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3018,Z7036,Z3018,Z3018⟩⟩,⟨⟨(R Z595 u80 80),Z4347,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1585,(R (R Z5025 u14 14) u107 107),Z1585,Z1585⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5713 u102 102),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3353,Z7290,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7827,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z4567,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,(R Z5285 u22 22),Z1977,Z1977⟩,⟨(R u84 Z2710 84),(R Z6738 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z4783 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z5490,Z2177,Z2177⟩,⟨Z2873,Z6898,Z2873,Z2873⟩⟩,⟨⟨Z481,(R Z4082 u14 14),Z481,Z481⟩,⟨Z1374,(R Z4959 u14 14),Z1374,Z1374⟩,⟨(R u126 Z2384 126),(R (R (R Z5661 u36 36) u100 100) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u121 Z3059 121),Z7124,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R Z4431 u32 32),Z683,Z683⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5052 u14 14),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R Z5756 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3412,(R (R Z7444 u28 28) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨(R u84 Z1003 84),(R Z4619 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2018 71),(R Z5302 u22 22),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,Z6766,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z4841 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R (R Z5596 u32 32) u36 36) u100 100),Z2212,Z2212⟩,⟨Z2910,(R Z6934 u80 80),Z2910,Z2910⟩⟩,⟨⟨Z518,(R Z4194 u22 22),Z518,Z518⟩,⟨Z1393,(R (R Z4988 u14 14) u32 32),Z1393,Z1393⟩,⟨Z2425,(R (R (R Z5677 u36 36) u100 100) u107 107),Z2425,Z2425⟩,⟨(R u126 Z3207 126),Z7162,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5235 u22 22) u32 32) u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z5780,Z2611,Z2611⟩,⟨Z3446,Z7564,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R Z7693 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4496 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),(R (R (R Z5255 u22 22) u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,Z5836,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4696,Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5448 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2832,(R Z6843 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z386 u80 80),Z3990,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1225 84),(R Z4871 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2287,(R Z5628 u32 32),Z2287,Z2287⟩,⟨(R u121 Z2952 121),Z7003,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4319 u32 32),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5009 u14 14) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2472,(R (R Z5697 u36 36) u100 100),Z2472,Z2472⟩,⟨Z3321,Z7262,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R Z7759 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4539 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1920 u102 102),(R Z5272 u22 22),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6038,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3787,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1108,(R Z4748 u14 14),Z1108,Z1108⟩,⟨Z2140,Z5471,Z2140,Z2140⟩,⟨Z2857,(R Z6886 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R Z4062 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z4929 u14 14) u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2330,(R Z5648 u32 32),Z2330,Z2330⟩,⟨(R u57 Z3022 57),Z7046,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4358,Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z5034 u14 14),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2515 57),(R (R Z5722 u102 102) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3372,Z7314,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7842,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z4586,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R Z5289 u22 22),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,Z6745,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z3827,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z4808,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z5503,Z2187,Z2187⟩,⟨Z2877,(R Z6902 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z489 u90 90),(R Z4091 u14 14),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1378,(R Z4963 u14 14),Z1378,Z1378⟩,⟨Z2401,(R (R Z5665 u36 36) u100 100),Z2401,Z2401⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7134 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4443 u32 32),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R (R (R Z5210 u22 22) u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5760 u107 107),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3420,(R (R Z7450 u28 28) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z4635,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2023 71),(R Z5307 u22 22),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2769 u125 125),(R Z6787 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z4845 u36 36) u100 100),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2243,(R (R Z5600 u32 32) u102 102),Z2243,Z2243⟩,⟨Z2920,Z6964,Z2920,Z2920⟩⟩,⟨⟨Z540,(R (R (R Z4206 u22 22) u36 36) u100 100),Z540,Z540⟩,⟨(R u84 Z1428 84),(R (R (R Z4992 u14 14) u36 36) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2430,(R (R Z5681 u36 36) u100 100),Z2430,Z2430⟩,⟨(R (R Z3232 u61 61) u64 64),Z7175,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4474 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R (R Z5239 u22 22) u32 32),Z1729,Z1729⟩,⟨Z2620,Z5787,Z2620,Z2620⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R Z7735 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4502 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),(R (R (R Z5259 u22 22) u102 102) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,Z5842,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3758,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),Z4727,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2095 57),(R (R Z5452 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2838,(R Z6847 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z395 1),Z4019,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1232,Z4876,Z1232,Z1232⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5633 u32 32),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z7021,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z580,(R Z4325 u102 102),Z580,Z580⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5015 u14 14),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2481,(R (R Z5701 u36 36) u100 100),Z2481,Z2481⟩,⟨Z3328,Z7274,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7764 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z4554 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,(R Z5276 u22 22),Z1925,Z1925⟩,⟨Z2694,(R Z6538 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z302 7),Z3800,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1121,(R (R (R Z4772 u22 22) u36 36) u100 100),Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5476 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2862,Z6890,Z2862,Z2862⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4072 u14 14) u32 32),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1363 u28 28),(R (R Z4934 u14 14) u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R (R (R Z5653 u36 36) u100 100) u102 102),Z2339,Z2339⟩,⟨(R u57 Z3032 57),(R Z7069 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4365,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1595 93),(R Z5042 u14 14),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2525 57),(R Z5730 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z4595 u107 107),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5293 u22 22),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6751,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4828 u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R (R (R Z5588 u32 32) u36 36) u100 100),Z2196,Z2196⟩,⟨Z2888,Z6919,Z2888,Z2888⟩⟩,⟨⟨Z493,(R Z4102 u14 14),Z493,Z493⟩,⟨Z1385,(R (R (R Z4980 u14 14) u32 32) u102 102),Z1385,Z1385⟩,⟨Z2407,(R (R Z5669 u36 36) u100 100),Z2407,Z2407⟩,⟨Z3107,Z7147,Z3107,Z3107⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4453 u32 32),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1677 1),(R Z5214 u22 22),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2592,Z5768,Z2592,Z2592⟩,⟨Z3427,(R Z7477 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1011 84),Z4647,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2050,(R Z5311 u22 22),Z2050,Z2050⟩,⟨(R u126 Z2803 126),Z6806,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R (R Z4850 u102 102) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2249,(R (R Z5607 u32 32) u102 102),Z2249,Z2249⟩,⟨(R Z2928 u128 128),Z6970,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4213 u22 22),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1438 84),(R (R (R Z4996 u14 14) u36 36) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2441,(R (R Z5685 u36 36) u100 100),Z2441,Z2441⟩,⟨Z3254,(R Z7198 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4479 u36 36) u100 100) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R (R Z5243 u22 22) u32 32),Z1746,Z1746⟩,⟨Z2630,(R Z5799 u107 107),Z2630,Z2630⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7746 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4506 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5264 u22 22) u102 102),Z1871,Z1871⟩,⟨Z2663,Z5847,Z2663,Z2663⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u93 Z1058 93),(R (R Z4738 u14 14) u32 32),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2102 57),(R Z5461 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2848,Z6867,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),Z4030,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4886,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2306,(R Z5638 u32 32),Z2306,Z2306⟩,⟨(R (R u121 Z2964 121) u125 125),Z7025,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z588,(R Z4335 u107 107),Z588,Z588⟩,⟨(R u93 Z1581 93),(R Z5019 u14 14),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2501 u128 128),(R (R Z5705 u36 36) u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3339,Z7281,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7768 u28 28),Z35⟩,⟨Z932,Z4561,Z932,Z932⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5281 u22 22) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u84 Z2701 84),Z6725,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z308 7),Z3806,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1127 u94 94),(R Z4778 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R Z5480 u107 107),Z2166,Z2166⟩,⟨Z2866,Z6894,Z2866,Z2866⟩⟩,⟨⟨Z470,(R (R Z4077 u14 14) u102 102),Z470,Z470⟩,⟨Z1369,(R (R (R Z4954 u14 14) u36 36) u100 100),Z1369,Z1369⟩,⟨(R Z2346 u125 125),(R (R (R Z5657 u36 36) u100 100) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u121 Z3046 121),(R Z7080 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4422 u32 32) u36 36) u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1637,(R Z5047 u14 14),Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z5752 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3385,Z7392,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z4611 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2010 71),(R Z5297 u22 22),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2749,Z6760,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z327 71),Z3854,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z4837 u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R (R Z5592 u32 32) u36 36) u100 100),Z2204,Z2204⟩,⟨(R (R Z2902 u54 54) u64 64),Z6926,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4115 u14 14),Z503,Z503⟩,⟨Z1389,(R (R Z4984 u14 14) u32 32),Z1389,Z1389⟩,⟨Z2415,(R (R (R Z5673 u36 36) u100 100) u107 107),Z2415,Z2415⟩,⟨(R Z3120 u128 128),Z7158,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4464 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5218 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z5772,Z2605,Z2605⟩,⟨Z3439,(R Z7488 u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3729,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1015 84),Z4663,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2055 u36 36),(R (R Z5434 u32 32) u107 107),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2816 126),Z6815,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3885,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),Z4863,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2258,(R Z5613 u32 32),Z2258,Z2258⟩,⟨(R u57 Z2940 57),Z6976,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,(R Z4228 u22 22),Z550,Z550⟩,⟨(R u93 Z1484 93),(R (R (R Z5000 u14 14) u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2450 u107 107),(R (R Z5689 u36 36) u100 100),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7217 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4486 u36 36) u100 100),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R (R Z5247 u22 22) u36 36) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2640,(R Z5810 u107 107),Z2640,Z2640⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,Z7628,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4492 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R (R Z5252 u22 22) u36 36) u100 100),Z1782,Z1782⟩,⟨Z2649,Z5825,Z2649,Z2649⟩⟩,⟨⟨(R u84 Z184 84),Z3738,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1020 84),Z4679,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5445 u36 36) u100 100) u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2828,(R Z6839 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z366 71),(R Z3974 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z4868 u107 107),Z1222,Z1222⟩,⟨Z2280,(R (R Z5624 u32 32) u107 107),Z2280,Z2280⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6996 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z559,(R Z4248 u22 22),Z559,Z559⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5006 u14 14) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2459,(R (R Z5694 u36 36) u100 100),Z2459,Z2459⟩,⟨Z3317,(R Z7254 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3606,(R Z7753 u28 28),(R u65 Z23 65)⟩,⟨(R u26 Z884 26),(R Z4523 u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1897,(R Z5269 u22 22),Z1897,Z1897⟩,⟨Z2668,Z5869,Z2668,Z2668⟩⟩,⟨⟨Z287,Z3782,Z287,Z287⟩,⟨Z1103,(R Z4745 u14 14),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z5468,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2854,Z6881,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4053 u14 14) u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5644 u32 32),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3019 57),(R Z7038 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z596,Z4350,Z596,Z596⟩,⟨Z1586,(R (R Z5027 u14 14) u107 107),Z1586,Z1586⟩,⟨Z2507,(R Z5714 u102 102),Z2507,Z2507⟩,⟨Z3355,(R Z7294 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7828,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z4570,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5286 u22 22),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2713 u100 100),Z6741,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),Z3824,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z4801 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z5491,Z2183,Z2183⟩,⟨Z2874,Z6899,Z2874,Z2874⟩⟩,⟨⟨Z484,(R Z4083 u14 14),Z484,Z484⟩,⟨Z1375,(R Z4960 u14 14),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R (R (R Z5662 u36 36) u100 100) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3069 u107 107),(R Z7128 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z685,(R (R Z4434 u32 32) u107 107),Z685,Z685⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5053 u14 14),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R Z5757 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3413,(R (R Z7446 u28 28) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z4623,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),(R Z5303 u22 22),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2764,(R Z6780 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),Z3862,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z4842 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,(R (R (R Z5597 u32 32) u36 36) u100 100),Z2213,Z2213⟩,⟨Z2911,(R Z6940 u80 80),Z2911,Z2911⟩⟩,⟨⟨Z519,(R (R Z4203 u22 22) u32 32),Z519,Z519⟩,⟨(R u84 Z1425 84),(R (R Z4989 u14 14) u32 32),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2426,(R (R (R Z5678 u36 36) u100 100) u107 107),Z2426,Z2426⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7163,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4471 u36 36) u100 100) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,Z5782,Z2612,Z2612⟩,⟨Z3447,(R Z7568 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R Z7695 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),(R (R Z4497 u36 36) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R (R (R Z5256 u22 22) u36 36) u100 100),Z1791,Z1791⟩,⟨Z2656,Z5837,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),Z4704,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2083,(R (R Z5449 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2833,(R Z6844 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z387,(R (R Z4002 u36 36) u100 100),Z387,Z387⟩,⟨(R u84 Z1226 84),(R Z4872 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5630 u32 32),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u121 Z2953 121),Z7016,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4321 u36 36) u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R (R Z5010 u14 14) u102 102),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5698 u36 36) u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3322,Z7266,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7760 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R Z4543 u102 102),Z897,Z897⟩,⟨(R Z1921 u102 102),(R Z5273 u22 22),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6246,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z296 u102 102),Z3789,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1112,(R Z4749 u14 14),Z1112,Z1112⟩,⟨Z2145,Z5472,Z2145,Z2145⟩,⟨Z2858,Z6887,Z2858,Z2858⟩⟩,⟨⟨Z436,(R Z4063 u14 14),Z436,Z436⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z4931 u14 14) u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2332,(R Z5649 u32 32),Z2332,Z2332⟩,⟨(R u57 Z3029 57),Z7049,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4359,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1591 93),(R Z5035 u14 14),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2516 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7844,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z4590 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),(R Z5290 u22 22),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2738,Z6746,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),Z3828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4810,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z5505,Z2188,Z2188⟩,⟨Z2878,Z6909,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u90 90),(R Z4095 u14 14),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1379,(R Z4964 u14 14),Z1379,Z1379⟩,⟨Z2402,(R (R Z5666 u36 36) u100 100),Z2402,Z2402⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7135 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4445 u32 32),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5211 u22 22) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5761,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3422,(R (R Z7451 u28 28) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z4639,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,(R Z5308 u22 22),Z2030,Z2030⟩,⟨(R Z2770 u125 125),(R Z6789 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3868,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z4846 u36 36) u100 100),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2245,(R (R Z5602 u32 32) u102 102),Z2245,Z2245⟩,⟨Z2923,Z6965,Z2923,Z2923⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4207 u22 22) u36 36) u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1429 84),(R (R (R (R Z4993 u14 14) u36 36) u100 100) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2431,(R (R Z5682 u36 36) u100 100),Z2431,Z2431⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7189 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4475 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),(R (R Z5240 u22 22) u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2623,(R Z5790 u107 107),Z2623,Z2623⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,(R Z7738 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4503 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5260 u22 22) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2660,Z5843,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,Z4730,Z1053,Z1053⟩,⟨(R u57 Z2097 57),(R (R Z5453 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2839,Z6856,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z396 1),Z4022,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,Z4882,Z1235,Z1235⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5634 u32 32),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),Z7022,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z581,(R Z4326 u102 102),Z581,Z581⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5016 u14 14),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2482,(R (R Z5702 u36 36) u100 100),Z2482,Z2482⟩,⟨Z3333,Z7275,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7765 u28 28),(R u65 Z32 65)⟩,⟨Z909,(R Z4555 u107 107),Z909,Z909⟩,⟨Z1928,(R (R Z5277 u22 22) u107 107),Z1928,Z1928⟩,⟨(R u84 Z2696 84),Z6713,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R (R Z4775 u22 22) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5477 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2863,(R Z6891 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4074 u14 14) u36 36) u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1364 u28 28),(R (R Z4935 u14 14) u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 Z3033 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4366,Z629,Z629⟩,⟨Z1597,(R Z5043 u14 14),Z1597,Z1597⟩,⟨(R u121 Z2535 121),(R Z5733 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4602 u107 107),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5294 u22 22),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z3835,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z4829 u32 32) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,(R (R (R (R Z5589 u32 32) u36 36) u100 100) u107 107),Z2198,Z2198⟩,⟨Z2897,Z6920,Z2897,Z2897⟩⟩,⟨⟨Z497,(R Z4105 u14 14),Z497,Z497⟩,⟨Z1386,(R (R Z4981 u14 14) u32 32),Z1386,Z1386⟩,⟨Z2409,(R (R Z5670 u36 36) u100 100),Z2409,Z2409⟩,⟨Z3117,Z7152,Z3117,Z3117⟩⟩,⟨⟨Z705,(R Z4455 u32 32),Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5215 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z5769,Z2596,Z2596⟩,⟨Z3428,(R Z7483 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u84 Z1012 84),Z4651,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2052 u36 36),(R Z5312 u22 22),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2807 126),(R Z6808 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z4857 u102 102),Z1210,Z1210⟩,⟨Z2252,(R (R Z5608 u32 32) u107 107),Z2252,Z2252⟩,⟨(R Z2929 u128 128),(R Z6972 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z546,(R Z4215 u22 22),Z546,Z546⟩,⟨Z1439,(R (R (R Z4997 u14 14) u36 36) u100 100),Z1439,Z1439⟩,⟨Z2443,(R (R Z5686 u36 36) u100 100),Z2443,Z2443⟩,⟨Z3255,(R Z7200 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4482 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R (R Z5244 u22 22) u32 32),Z1758,Z1758⟩,⟨Z2632,(R Z5805 u107 107),Z2632,Z2632⟩,⟨Z3491,(R Z7593 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7747 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4508 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R (R Z5265 u22 22) u102 102),Z1873,Z1873⟩,⟨Z2664,Z5848,Z2664,Z2664⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3775,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u93 Z1060 93),(R (R (R Z4739 u14 14) u36 36) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2115 121),(R Z5462 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2850,Z6868,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z418 65),Z4038,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4888,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,(R Z5639 u32 32),Z2310,Z2310⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7026,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z592,Z4337,Z592,Z592⟩,⟨(R u93 Z1582 93),(R Z5020 u14 14),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5706 u36 36) u100 100),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3341,Z7283,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7808,(R u1 Z36 1)⟩,⟨Z935,Z4562,Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5282 u22 22) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2703,Z6731,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z4780 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z5484,Z2171,Z2171⟩,⟨Z2868,Z6895,Z2868,Z2868⟩⟩,⟨⟨Z473,(R (R Z4078 u14 14) u102 102),Z473,Z473⟩,⟨Z1370,(R (R Z4955 u14 14) u102 102),Z1370,Z1370⟩,⟨(R Z2347 u125 125),(R (R (R Z5658 u36 36) u100 100) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u121 Z3048 121),Z7091,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4423 u32 32) u36 36) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5048 u14 14),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2544 121),(R Z5753 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3386,(R (R Z7413 u28 28) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),(R Z4614 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2012 71),(R Z5298 u22 22),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2755,Z6761,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z328 71),Z3858,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4838 u36 36) u100 100) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R (R Z5593 u32 32) u36 36) u100 100),Z2207,Z2207⟩,⟨(R (R Z2904 u54 54) u64 64),Z6927,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z509,(R Z4117 u14 14),Z509,Z509⟩,⟨Z1390,(R (R Z4985 u14 14) u32 32),Z1390,Z1390⟩,⟨Z2417,(R (R (R Z5674 u36 36) u100 100) u107 107),Z2417,Z2417⟩,⟨Z3121,Z7159,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z714 7),(R Z4466 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5219 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z5773,Z2607,Z2607⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3732,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),Z4666,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2056 u36 36),(R Z5435 u32 32),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2821 u102 102),Z6817,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3898 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,Z4864,Z1217,Z1217⟩,⟨Z2261,(R Z5614 u32 32),Z2261,Z2261⟩,⟨(R u57 Z2941 57),Z6977,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R Z4231 u22 22),Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R (R Z5001 u14 14) u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2451,(R (R Z5690 u36 36) u100 100),Z2451,Z2451⟩,⟨(R (R Z3259 u125 125) u128 128),Z7223,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4487 u36 36) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1762 u100 100),(R (R (R Z5248 u22 22) u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2644,(R Z5811 u107 107),Z2644,Z2644⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R Z7650 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4494 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),(R (R (R Z5253 u22 22) u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z5829,Z2651,Z2651⟩⟩,⟨⟨(R Z189 u100 100),Z3739,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1021 84),Z4683,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5446 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2829,(R Z6841 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z367 71),(R Z3975 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1223,(R Z4869 u107 107),Z1223,Z1223⟩,⟨Z2281,(R Z5626 u32 32),Z2281,Z2281⟩,⟨(R u121 Z2949 121),(R Z6998 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z561,(R Z4251 u22 22),Z561,Z561⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5007 u14 14) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2461,(R (R Z5695 u36 36) u100 100),Z2461,Z2461⟩,⟨Z3318,(R Z7255 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R Z7754 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4531 u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1914,(R Z5270 u22 22),Z1914,Z1914⟩,⟨Z2671,Z5871,Z2671,Z2671⟩⟩,⟨⟨Z290,Z3784,Z290,Z290⟩,⟨Z1105,(R Z4746 u14 14),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z5469,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2855,Z6884,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4054 u14 14) u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z4927 u14 14) u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2323,(R Z5645 u32 32),Z2323,Z2323⟩,⟨(R u57 Z3020 57),Z7040,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z597 u80 80),Z4353,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1588,(R Z5031 u14 14),Z1588,Z1588⟩,⟨(R u57 Z2509 57),(R Z5715 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3357,(R Z7295 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z7833,(R u1 Z41 1)⟩,⟨Z943,Z4582,Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z5287 u22 22),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2719,Z6742,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z3825,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4804 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z5493,Z2185,Z2185⟩,⟨Z2875,Z6900,Z2875,Z2875⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4086 u14 14) u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1376,(R Z4961 u14 14),Z1376,Z1376⟩,⟨(R u126 Z2390 126),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3071,(R Z7129 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z687,(R (R Z4435 u32 32) u107 107),Z687,Z687⟩,⟨Z1659,(R Z5055 u14 14),Z1659,Z1659⟩,⟨Z2560,(R Z5758 u107 107),Z2560,Z2560⟩,⟨Z3415,(R (R Z7448 u28 28) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1005 84),Z4627,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2021 71),(R Z5304 u22 22),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2766 u125 125),(R (R Z6783 u28 28) u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3863,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z4843 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2214,(R (R Z5598 u32 32) u102 102),Z2214,Z2214⟩,⟨Z2914,Z6959,Z2914,Z2914⟩⟩,⟨⟨Z522,(R (R Z4204 u22 22) u32 32),Z522,Z522⟩,⟨Z1426,(R (R Z4990 u14 14) u32 32),Z1426,Z1426⟩,⟨Z2427,(R (R (R Z5679 u36 36) u100 100) u107 107),Z2427,Z2427⟩,⟨Z3211,Z7167,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4472 u36 36) u100 100) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5237 u22 22) u32 32),Z1706,Z1706⟩,⟨Z2613,Z5783,Z2613,Z2613⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z7696 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4498 u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,(R (R (R Z5257 u22 22) u36 36) u100 100),Z1803,Z1803⟩,⟨Z2657,Z5838,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1047 u22 22) u29 29),Z4715,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u57 Z2086 57),(R (R Z5450 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2834,(R Z6845 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z389 1),(R Z4014 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),(R Z4873 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5631 u32 32),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),Z7019,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,(R (R Z4322 u36 36) u100 100),Z574,Z574⟩,⟨Z1571,(R (R Z5011 u14 14) u102 102),Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5699 u36 36) u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3323,Z7267,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7762 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z4547 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u102 102),(R Z5274 u22 22),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6270,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R Z297 u102 102),Z3795,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R Z4769 u22 22),Z1114,Z1114⟩,⟨Z2151,(R Z5473 u107 107),Z2151,Z2151⟩,⟨Z2859,Z6888,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R Z4070 u14 14) u32 32),Z440,Z440⟩,⟨Z1341,(R (R Z4932 u14 14) u22 22),Z1341,Z1341⟩,⟨Z2334,(R Z5650 u32 32),Z2334,Z2334⟩,⟨(R u57 Z3030 57),Z7050,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4362,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u93 Z1592 93),(R Z5036 u14 14),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2518 57),(R Z5728 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7847,(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R Z4591 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z5291 u22 22),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6747,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z4812,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2191,Z5507,Z2191,Z2191⟩,⟨Z2884,Z6911,Z2884,Z2884⟩⟩,⟨⟨(R Z491 u90 90),(R Z4097 u14 14),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1381,(R Z4965 u14 14),Z1381,Z1381⟩,⟨Z2404,(R (R Z5667 u36 36) u100 100),Z2404,Z2404⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7139,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4447 u32 32),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R Z5212 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5763,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3424,(R Z7470 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),Z4643,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2044,(R Z5309 u22 22),Z2044,Z2044⟩,⟨(R Z2771 u125 125),(R Z6791 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4847 u36 36) u100 100),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2246,(R (R Z5604 u32 32) u102 102),Z2246,Z2246⟩,⟨(R Z2925 u128 128),Z6968,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z543 u107 107),(R (R (R Z4208 u22 22) u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1430,(R (R (R Z4994 u14 14) u36 36) u100 100),Z1430,Z1430⟩,⟨Z2435,(R (R Z5683 u36 36) u100 100),Z2435,Z2435⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7192 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4477 u36 36) u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),(R (R Z5241 u22 22) u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2625,(R Z5791 u107 107),Z2625,Z2625⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7739 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z4504 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5261 u22 22) u102 102),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2661,Z5844,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),Z4731,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2099 57),(R (R Z5455 u102 102) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z398 1),Z4023,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4883,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2294 u100 100),(R Z5636 u32 32),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u121 Z2962 121),Z7023,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z582,Z4330,Z582,Z582⟩,⟨(R Z1578 u32 32),(R Z5017 u14 14),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2485,(R (R Z5703 u36 36) u100 100),Z2485,Z2485⟩,⟨Z3335,Z7278,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R Z7766 u28 28),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z4558,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R (R Z5278 u22 22) u107 107),Z1931,Z1931⟩,⟨Z2697,(R Z6716 u80 80),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),(R Z4776 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5478 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2864,Z6892,Z2864,Z2864⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4075 u14 14) u36 36) u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1365 u28 28),(R (R Z4936 u14 14) u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R (R (R Z5655 u36 36) u100 100) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u57 Z3034 57),(R Z7075 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4367,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1598,(R Z5044 u14 14),Z1598,Z1598⟩,⟨(R u121 Z2538 121),(R Z5746 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3382,(R Z7353 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R Z4606 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),(R Z5295 u22 22),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2745 u61 61),Z6757,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z3837,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4833 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,(R (R (R Z5590 u32 32) u36 36) u100 100),Z2200,Z2200⟩,⟨(R (R Z2899 u54 54) u64 64),Z6924,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z499,(R Z4111 u14 14),Z499,Z499⟩,⟨Z1387,(R (R (R Z4982 u14 14) u32 32) u107 107),Z1387,Z1387⟩,⟨Z2411,(R (R Z5671 u36 36) u100 100),Z2411,Z2411⟩,⟨(R Z3118 u128 128),Z7155,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4459 u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5216 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z5770,Z2598,Z2598⟩,⟨Z3430,(R Z7484 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3725,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),Z4656,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2053 u36 36),(R (R (R Z5431 u32 32) u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2809 126),Z6811,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,(R Z4858 u102 102),Z1212,Z1212⟩,⟨Z2254,(R Z5609 u32 32),Z2254,Z2254⟩,⟨(R Z2930 u128 128),Z6973,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z547,(R Z4223 u22 22),Z547,Z547⟩,⟨(R u84 Z1440 84),(R (R (R Z4998 u14 14) u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2448 u107 107),(R (R Z5687 u36 36) u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3256,Z7210,Z3256,Z3256⟩⟩,⟨⟨Z765,(R (R Z4483 u36 36) u100 100),Z765,Z765⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5245 u22 22) u32 32),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2634,(R Z5807 u107 107),Z2634,Z2634⟩,⟨Z3498,(R Z7594 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z7748 u28 28),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4510 u36 36) u100 100),Z859,Z859⟩,⟨Z1879,(R (R Z5266 u22 22) u102 102),Z1879,Z1879⟩,⟨Z2665,Z5851,Z2665,Z2665⟩⟩,⟨⟨(R Z269 u14 14),Z3776,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1064 93),(R (R Z4740 u14 14) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2117 121),(R Z5463 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2851,Z6871,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),Z4042,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z4922 u14 14) u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5641 u32 32),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7032,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z593 u80 80),Z4338,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5021 u14 14) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z5707 u36 36) u100 100),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3351,Z7285,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7821,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z4563,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5283 u22 22) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2705 84),(R Z6733 u80 80),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z310 7),Z3818,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,(R Z4781 u22 22),Z1129,Z1129⟩,⟨Z2173,Z5485,Z2173,Z2173⟩,⟨Z2869,Z6896,Z2869,Z2869⟩⟩,⟨⟨Z477,(R (R Z4079 u14 14) u102 102),Z477,Z477⟩,⟨Z1372,(R Z4956 u14 14),Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R (R (R Z5659 u36 36) u100 100) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z3055 121),(R Z7097 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4424 u32 32) u36 36) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5050 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z5754 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3388,(R Z7418 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R Z4615 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2013 71),(R Z5299 u22 22),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2757,Z6762,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),Z3859,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z4839 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R (R (R Z5594 u32 32) u36 36) u100 100),Z2209,Z2209⟩,⟨Z2907,Z6929,Z2907,Z2907⟩⟩,⟨⟨Z514,(R Z4118 u14 14),Z514,Z514⟩,⟨Z1391,(R (R Z4986 u14 14) u32 32),Z1391,Z1391⟩,⟨Z2422,(R (R (R Z5675 u36 36) u100 100) u107 107),Z2422,Z2422⟩,⟨(R Z3123 u128 128),Z7160,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4467 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5220 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z5778,Z2608,Z2608⟩,⟨Z3443,(R Z7529 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3733,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1017 84),Z4667,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2064,(R Z5441 u32 32),Z2064,Z2064⟩,⟨Z2825,(R Z6819 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z3899 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),Z4865,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2264 u36 36),(R (R Z5617 u32 32) u107 107),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u57 Z2945 57),Z6979,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R Z4239 u22 22),Z553,Z553⟩,⟨(R u93 Z1487 93),(R (R Z5002 u14 14) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2452 u107 107),(R (R Z5691 u36 36) u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7250 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4488 u36 36) u100 100),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R (R (R Z5249 u22 22) u36 36) u100 100) u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2645,(R Z5812 u107 107),Z2645,Z2645⟩,⟨Z3505,Z7621,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z7676,(R u1 Z6 1)⟩,⟨(R u1 Z821 1),(R (R Z4495 u36 36) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1788 u36 36),(R (R (R Z5254 u22 22) u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z5833,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3750,Z194,Z194⟩,⟨(R u84 Z1022 84),Z4691,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2081 u100 100),(R (R Z5447 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2830,(R Z6842 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z370 71),(R Z3976 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z4870 u107 107),Z1224,Z1224⟩,⟨Z2284,(R Z5627 u32 32),Z2284,Z2284⟩,⟨(R u121 Z2951 121),(R Z6999 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z564,(R Z4318 u32 32),Z564,Z564⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5008 u14 14) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2463,(R (R Z5696 u36 36) u100 100),Z2463,Z2463⟩,⟨Z3319,(R Z7256 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R Z7757 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4533 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1919 u102 102),(R Z5271 u22 22),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2677,Z6030,Z2677,Z2677⟩⟩,⟨⟨Z294,Z3786,Z294,Z294⟩,⟨Z1106,(R Z4747 u14 14),Z1106,Z1106⟩,⟨Z2136,Z5470,Z2136,Z2136⟩,⟨Z2856,Z6885,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4055 u14 14) u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2325,(R Z5647 u32 32),Z2325,Z2325⟩,⟨(R u57 Z3021 57),(R Z7043 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z598 u80 80),Z4355,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1589,(R Z5033 u14 14),Z1589,Z1589⟩,⟨(R u57 Z2512 57),(R (R Z5720 u102 102) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3359,(R (R Z7297 u28 28) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z7840,(R u1 Z42 1)⟩,⟨(R u84 Z945 84),Z4583,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R Z5288 u22 22),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2731,Z6744,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),Z3826,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z4806,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z5502,Z2186,Z2186⟩,⟨Z2876,Z6901,Z2876,Z2876⟩⟩,⟨⟨Z488,(R (R Z4087 u14 14) u107 107),Z488,Z488⟩,⟨Z1377,(R Z4962 u14 14),Z1377,Z1377⟩,⟨(R u126 Z2393 126),(R (R Z5664 u36 36) u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7133 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z696,(R Z4439 u32 32),Z696,Z696⟩,⟨(R u1 Z1663 1),(R (R Z5209 u22 22) u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z5759 u107 107),Z2576,Z2576⟩,⟨Z3417,(R (R Z7449 u28 28) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z4630,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2022 71),(R Z5305 u22 22),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2767 u125 125),(R Z6786 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨Z1182,(R (R Z4844 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2242,(R (R (R Z5599 u32 32) u102 102) u107 107),Z2242,Z2242⟩,⟨Z2916,(R Z6961 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z525,(R (R (R Z4205 u22 22) u36 36) u100 100),Z525,Z525⟩,⟨Z1427,(R (R (R (R Z4991 u14 14) u36 36) u100 100) u102 102),Z1427,Z1427⟩,⟨Z2429,(R (R Z5680 u36 36) u100 100),Z2429,Z2429⟩,⟨Z3231,Z7168,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4473 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1712,Z1712⟩,⟨Z2619,Z5784,Z2619,Z2619⟩,⟨Z3469,Z7587,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,Z7723,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4499 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5258 u22 22) u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2658,Z5841,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),Z4723,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),(R (R Z5451 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2836,(R Z6846 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),Z4018,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,(R Z4875 u107 107),Z1228,Z1228⟩,⟨(R Z2291 u107 107),(R Z5632 u32 32),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R u121 Z2956 121),Z7020,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z576,(R (R Z4323 u36 36) u100 100),Z576,Z576⟩,⟨Z1572,(R Z5014 u14 14),Z1572,Z1572⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5700 u36 36) u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3326,Z7272,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z7763 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z4551 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1923,(R Z5275 u22 22),Z1923,Z1923⟩,⟨Z2693,(R Z6410 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R Z298 u102 102),Z3799,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1118,(R (R Z4771 u22 22) u32 32),Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5475 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2860,Z6889,Z2860,Z2860⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4071 u14 14) u32 32),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1358,(R (R Z4933 u14 14) u22 22),Z1358,Z1358⟩,⟨Z2336,(R Z5652 u32 32),Z2336,Z2336⟩,⟨(R u57 Z3031 57),Z7051,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4363,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1594 93),(R Z5038 u14 14),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2521 57),(R Z5729 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3376,Z7338,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7851,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z4594 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R Z5292 u22 22),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6749 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4826 u32 32) u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R (R (R (R Z5587 u32 32) u36 36) u100 100) u102 102),Z2194,Z2194⟩,⟨Z2885,Z6912,Z2885,Z2885⟩⟩,⟨⟨(R Z492 u90 90),(R Z4099 u14 14),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1384,(R (R (R (R Z4979 u14 14) u32 32) u36 36) u100 100),Z1384,Z1384⟩,⟨Z2406,(R (R Z5668 u36 36) u100 100),Z2406,Z2406⟩,⟨Z3105,Z7146,Z3105,Z3105⟩⟩,⟨⟨(R Z703 u94 94),(R Z4452 u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),(R (R Z5213 u22 22) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5766,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3425,(R Z7472 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z4646,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2046,(R Z5310 u22 22),Z2046,Z2046⟩,⟨(R u126 Z2800 126),(R Z6792 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4848 u36 36) u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2248,(R (R Z5606 u32 32) u102 102),Z2248,Z2248⟩,⟨(R Z2926 u128 128),Z6969,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4211 u22 22) u102 102),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1437 84),(R (R (R Z4995 u14 14) u36 36) u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2437,(R (R Z5684 u36 36) u100 100),Z2437,Z2437⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7195 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u36 36),(R (R Z5242 u22 22) u32 32),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2629,(R Z5793 u107 107),Z2629,Z2629⟩,⟨Z3475,(R Z7591 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R Z7743 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4505 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5263 u22 22) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,Z5846,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3762,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R (R Z4734 u14 14) u22 22),Z1056,Z1056⟩,⟨(R u57 Z2100 57),(R Z5460 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2847,Z6866,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z402 1),Z4026,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4884,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2295,(R Z5637 u32 32),Z2295,Z2295⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z587,(R Z4334 u107 107),Z587,Z587⟩,⟨(R u93 Z1580 93),(R Z5018 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2491,(R (R Z5704 u36 36) u100 100),Z2491,Z2491⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7767 u28 28),(R u65 Z34 65)⟩,⟨Z917,Z4559,Z917,Z917⟩,⟨Z1937,(R (R Z5279 u22 22) u107 107),Z1937,Z1937⟩,⟨(R u84 Z2699 84),Z6724,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z4777 u22 22),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z5479 u107 107),Z2164,Z2164⟩,⟨Z2865,Z6893,Z2865,Z2865⟩⟩,⟨⟨Z467,(R (R (R Z4076 u14 14) u36 36) u100 100),Z467,Z467⟩,⟨Z1368,(R (R Z4953 u14 14) u32 32),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R (R (R Z5656 u36 36) u100 100) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u121 Z3045 121),(R Z7078 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z632,(R (R (R Z4421 u32 32) u36 36) u100 100),Z632,Z632⟩,⟨Z1604,(R Z5046 u14 14),Z1604,Z1604⟩,⟨(R u121 Z2541 121),(R Z5748 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3384,(R Z7360 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R Z4607 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2007 71),(R Z5296 u22 22),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2748,Z6758,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z326 71),Z3840,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z4834 u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R (R (R Z5591 u32 32) u36 36) u100 100),Z2202,Z2202⟩,⟨(R (R Z2900 u54 54) u64 64),Z6925,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4114 u14 14),Z500,Z500⟩,⟨Z1388,(R (R Z4983 u14 14) u32 32),Z1388,Z1388⟩,⟨Z2413,(R (R (R Z5672 u36 36) u100 100) u107 107),Z2413,Z2413⟩,⟨(R Z3119 u128 128),Z7156,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4463 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5217 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z5771,Z2602,Z2602⟩,⟨Z3437,(R Z7486 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3727,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1014 84),Z4659,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2054,(R Z5433 u32 32),Z2054,Z2054⟩,⟨(R u126 Z2813 126),Z6812,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3884,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),Z4862,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2255,(R Z5610 u32 32),Z2255,Z2255⟩,⟨(R u57 Z2939 57),Z6975,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,(R Z4227 u22 22),Z548,Z548⟩,⟨(R Z1443 u90 90),(R (R (R Z4999 u14 14) u36 36) u100 100),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2449 u107 107),(R (R Z5688 u36 36) u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3257,Z7213,Z3257,Z3257⟩⟩,⟨⟨Z776,(R (R Z4485 u36 36) u100 100),Z776,Z776⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5246 u22 22) u32 32),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2635,(R Z5808 u107 107),Z2635,Z2635⟩,⟨Z3500,(R Z7595 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7751 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4511 u36 36) u100 100),Z864,Z864⟩,⟨Z1893,(R (R Z5267 u22 22) u102 102),Z1893,Z1893⟩,⟨Z2666,Z5858,Z2666,Z2666⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3778,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u93 Z1067 93),(R Z4741 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2119 121),Z5465,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2852,Z6878,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z422 65),Z4043,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5642 u32 32),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7035,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z594 u80 80),Z4339,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1584,(R (R Z5024 u14 14) u107 107),Z1584,Z1584⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5712 u102 102),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7822,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z4564,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5284 u22 22) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u84 Z2707 84),Z6735,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z312 7),Z3821,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R Z4782 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,Z5487,Z2175,Z2175⟩,⟨Z2872,Z6897,Z2872,Z2872⟩⟩,⟨⟨Z479,(R Z4081 u14 14),Z479,Z479⟩,⟨Z1373,(R (R Z4957 u14 14) u107 107),Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R (R (R Z5660 u36 36) u100 100) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u121 Z3057 121),Z7103,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z647,(R (R Z4427 u32 32) u102 102),Z647,Z647⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5051 u14 14),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z5755 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3390,(R Z7440 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R Z4618 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R Z5301 u22 22),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2758,Z6763,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),Z3860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R (R (R Z5595 u32 32) u36 36) u100 100),Z2210,Z2210⟩,⟨Z2908,Z6930,Z2908,Z2908⟩⟩,⟨⟨Z515,(R Z4119 u14 14),Z515,Z515⟩,⟨Z1392,(R (R Z4987 u14 14) u32 32),Z1392,Z1392⟩,⟨Z2423,(R (R (R Z5676 u36 36) u100 100) u107 107),Z2423,Z2423⟩,⟨(R u126 Z3204 126),Z7161,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4469 u36 36) u100 100) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5221 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2610,Z5779,Z2610,Z2610⟩,⟨Z3445,Z7550,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3735,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1018 84),Z4670,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2076,(R (R (R Z5443 u36 36) u100 100) u102 102),Z2076,Z2076⟩,⟨Z2826,Z6825,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3927 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z4866,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2267 u36 36),(R (R Z5621 u32 32) u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u57 Z2946 57),Z6980,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,(R Z4243 u22 22),Z555,Z555⟩,⟨(R u93 Z1490 93),(R (R (R Z5003 u14 14) u102 102) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2453 u107 107),(R (R Z5692 u36 36) u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7252 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4490 u36 36) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R (R (R Z5250 u22 22) u36 36) u100 100),Z1765,Z1765⟩,⟨Z2646,(R Z5815 u107 107),Z2646,Z2646⟩,⟨Z3506,Z7622,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42029 ok42029)
